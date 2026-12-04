module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy

/-!
# Multivariate Polynomial Saddle Points, Lattice Decomposition, and Exponential Equivalence

This module develops multivariate polynomial Hayman asymptotics under standard Lean axioms over
canonical `Mathlib` `MvPolynomial σ ℝ` carriers:

1. **Asymptotic exponential equivalence (`Combinatorics.ExpEquivalent`)**: strict eventual
   positivity together with `log (a n / b n) / n → 0` (guarding `Real.log 0 = 0` and
   `log (-x) = log x` junk values), closed under reflexivity, symmetry, transitivity, products,
   quotients, polynomial-factor sandwiches, and finite nonnegative sums dominated by a maximal
   exponent.
2. **Nonnegative polynomial Rankin–Cauchy bounds**: coefficient extraction bounds for powers of
   `MvPolynomial σ ℝ` with nonnegative coefficients evaluated on `0 ≤ r t`.
3. **Quantitative integer-lattice decomposition and multivariate polynomial Hayman formula**: every
   `v ∈ MvPolynomial.augLattice E` decomposes as `∑ e ∈ E, c e • augVec e` with `|c e| ≤ C * (1 +
   ‖v‖₁)`. Combined with `PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy`, any
   multivariate polynomial `p ≠ 0` with nonnegative coefficients and a positive saddle point `z`
   solving `z t * eval z (pderiv t p) = β t * eval z p` satisfies exponential equivalence along
   any sequence of lattice-realizable multi-indices `k n / n → β`.

## Main declarations

* `Combinatorics.ExpEquivalent`, `Combinatorics.expEquivalent_def`,
  `Combinatorics.expEquivalent_of_pos`, `Combinatorics.ExpEquivalent.refl`,
  `Combinatorics.ExpEquivalent.symm`, `Combinatorics.ExpEquivalent.trans`,
  `Combinatorics.ExpEquivalent.mul`, `Combinatorics.ExpEquivalent.div`,
  `Combinatorics.expEquivalent_of_poly_bounds`, `Combinatorics.expEquivalent_exp_mul_iff`,
  `Combinatorics.expEquivalent_sum_exp`.
* `MvPolynomial.augVec`, `MvPolynomial.augVec_fst`, `MvPolynomial.augVec_snd`,
  `MvPolynomial.augLattice`, `MvPolynomial.augLattice_def`,
  `MvPolynomial.mem_augLattice_iff_exists_sum`,
  `MvPolynomial.exists_bounded_coeff_of_mem_augLattice`,
  `MvPolynomial.mem_augLattice_iff_of_zero_mem`.
* `MvPolynomial.coeff_pow_nonneg_of_coeff_nonneg`, `MvPolynomial.coeff_mul_prod_pow_le_eval`,
  `MvPolynomial.coeff_pow_mul_prod_pow_le_eval_pow`,
  `MvPolynomial.coeff_pow_eq_sum_piAntidiag`,
  `MvPolynomial.expEquivalent_coeff_pow`, `MvPolynomial.expEquivalent_coeff_pow_of_const_ne_zero`.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Combinatorics

/-- Two real sequences `a` and `b` are exponentially equivalent if both are eventually strictly
positive and `(1 / n) * Real.log (a n / b n) → 0` as `n → ∞`. Eventual strict positivity guards
against Mathlib's `Real.log 0 = 0` and `Real.log (-x) = Real.log x`. -/
def ExpEquivalent (a b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < a n) ∧ (∀ᶠ n in atTop, 0 < b n) ∧
    Tendsto (fun n ↦ Real.log (a n / b n) / (n : ℝ)) atTop (𝓝 0)

/-- Unfolding lemma for `Combinatorics.ExpEquivalent`. -/
theorem expEquivalent_def (a b : ℕ → ℝ) :
    ExpEquivalent a b ↔
      (∀ᶠ n in atTop, 0 < a n) ∧ (∀ᶠ n in atTop, 0 < b n) ∧
        Tendsto (fun n ↦ Real.log (a n / b n) / (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- Constructor for `Combinatorics.ExpEquivalent` from eventual strict positivity. -/
theorem expEquivalent_of_pos {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hlim : Tendsto (fun n ↦ Real.log (a n / b n) / (n : ℝ)) atTop (𝓝 0)) :
    ExpEquivalent a b :=
  ⟨ha, hb, hlim⟩

/-- Reflexivity of `Combinatorics.ExpEquivalent` for eventually strictly positive sequences. -/
theorem ExpEquivalent.refl {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) : ExpEquivalent a a := by
  refine ⟨ha, ha, ?_⟩
  have h0 : ∀ᶠ n in atTop, Real.log (a n / a n) / (n : ℝ) = 0 :=
    ha.mono fun n hn ↦ by simp [div_self hn.ne']
  exact tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm)

/-- Symmetry of `Combinatorics.ExpEquivalent`. -/
theorem ExpEquivalent.symm {a b : ℕ → ℝ} (h : ExpEquivalent a b) : ExpEquivalent b a := by
  rcases h with ⟨ha, hb, hlim⟩
  refine ⟨hb, ha, ?_⟩
  have heq : ∀ᶠ n in atTop, -(Real.log (a n / b n) / (n : ℝ)) = Real.log (b n / a n) / (n : ℝ) :=
    (ha.and hb).mono fun n ⟨han, hbn⟩ ↦ by
      rw [Real.log_div han.ne' hbn.ne', Real.log_div hbn.ne' han.ne']; ring
  simpa using hlim.neg.congr' heq

/-- Transitivity of `Combinatorics.ExpEquivalent`. -/
theorem ExpEquivalent.trans {a b c : ℕ → ℝ} (hab : ExpEquivalent a b) (hbc : ExpEquivalent b c) :
    ExpEquivalent a c := by
  rcases hab with ⟨ha, hb1, h1⟩
  rcases hbc with ⟨_, hc, h2⟩
  refine ⟨ha, hc, ?_⟩
  have heq : ∀ᶠ n in atTop,
      Real.log (a n / b n) / (n : ℝ) + Real.log (b n / c n) / (n : ℝ) =
        Real.log (a n / c n) / (n : ℝ) :=
    (ha.and (hb1.and hc)).mono fun n ⟨han, hbn, hcn⟩ ↦ by
      rw [Real.log_div han.ne' hbn.ne', Real.log_div hbn.ne' hcn.ne',
        Real.log_div han.ne' hcn.ne']; ring
  simpa using (h1.add h2).congr' heq

/-- Pointwise product preserves `Combinatorics.ExpEquivalent`. -/
theorem ExpEquivalent.mul {a₁ b₁ a₂ b₂ : ℕ → ℝ} (h₁ : ExpEquivalent a₁ b₁)
    (h₂ : ExpEquivalent a₂ b₂) :
    ExpEquivalent (fun n ↦ a₁ n * a₂ n) (fun n ↦ b₁ n * b₂ n) := by
  rcases h₁ with ⟨ha₁, hb₁, hl₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hl₂⟩
  refine ⟨(ha₁.and ha₂).mono fun _ ⟨x, y⟩ ↦ mul_pos x y,
    (hb₁.and hb₂).mono fun _ ⟨x, y⟩ ↦ mul_pos x y, ?_⟩
  have heq : ∀ᶠ n in atTop,
      Real.log (a₁ n / b₁ n) / (n : ℝ) + Real.log (a₂ n / b₂ n) / (n : ℝ) =
        Real.log (a₁ n * a₂ n / (b₁ n * b₂ n)) / (n : ℝ) :=
    ((ha₁.and hb₁).and (ha₂.and hb₂)).mono fun n ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
      rw [mul_div_mul_comm, Real.log_mul (div_pos x₁ y₁).ne' (div_pos x₂ y₂).ne']; ring
  simpa using (hl₁.add hl₂).congr' heq

/-- Pointwise quotient preserves `Combinatorics.ExpEquivalent`. -/
theorem ExpEquivalent.div {a₁ b₁ a₂ b₂ : ℕ → ℝ} (h₁ : ExpEquivalent a₁ b₁)
    (h₂ : ExpEquivalent a₂ b₂) :
    ExpEquivalent (fun n ↦ a₁ n / a₂ n) (fun n ↦ b₁ n / b₂ n) := by
  rcases h₁ with ⟨ha₁, hb₁, hl₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hl₂⟩
  refine ⟨(ha₁.and ha₂).mono fun _ ⟨x, y⟩ ↦ div_pos x y,
    (hb₁.and hb₂).mono fun _ ⟨x, y⟩ ↦ div_pos x y, ?_⟩
  have heq : ∀ᶠ n in atTop,
      Real.log (a₁ n / b₁ n) / (n : ℝ) - Real.log (a₂ n / b₂ n) / (n : ℝ) =
        Real.log ((a₁ n / a₂ n) / (b₁ n / b₂ n)) / (n : ℝ) :=
    ((ha₁.and hb₁).and (ha₂.and hb₂)).mono fun n ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
      rw [show (a₁ n / a₂ n) / (b₁ n / b₂ n) = (a₁ n / b₁ n) / (a₂ n / b₂ n) by ring,
        Real.log_div (div_pos x₁ y₁).ne' (div_pos x₂ y₂).ne']; ring
  simpa using (hl₁.sub hl₂).congr' heq

private lemma tendsto_log_add_one_div :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 (0 * 1)) :=
    h2.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']

/-- Polynomial-factor squeeze criterion for `Combinatorics.ExpEquivalent`. -/
theorem expEquivalent_of_poly_bounds {a b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (p₁ p₂ : ℕ)
    (hbounds : ∀ᶠ n : ℕ in atTop,
      c₁ * ((n : ℝ) + 1) ^ (-(p₁ : ℝ)) * b n ≤ a n ∧
        a n ≤ c₂ * ((n : ℝ) + 1) ^ (p₂ : ℝ) * b n) :
    ExpEquivalent a b := by
  have ha : ∀ᶠ n in atTop, 0 < a n :=
    (hb.and hbounds).mono fun n ⟨hbn, hlo, _⟩ ↦ lt_of_lt_of_le (by positivity) hlo
  refine ⟨ha, hb, ?_⟩
  let lo : ℕ → ℝ := fun n ↦ (Real.log c₁ - (p₁ : ℝ) * Real.log ((n : ℝ) + 1)) / (n : ℝ)
  let hi : ℕ → ℝ := fun n ↦ (Real.log c₂ + (p₂ : ℝ) * Real.log ((n : ℝ) + 1)) / (n : ℝ)
  have hlo_lim : Tendsto lo atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ Real.log c₁ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun n : ℕ ↦ (p₁ : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop
        (𝓝 ((p₁ : ℝ) * 0)) := tendsto_const_nhds.mul tendsto_log_add_one_div
    simpa [lo, mul_zero, sub_zero, sub_div, mul_div_assoc] using ht1.sub ht2
  have hhi_lim : Tendsto hi atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ Real.log c₂ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun n : ℕ ↦ (p₂ : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop
        (𝓝 ((p₂ : ℝ) * 0)) := tendsto_const_nhds.mul tendsto_log_add_one_div
    simpa [hi, mul_zero, add_zero, add_div, mul_div_assoc] using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hb, hbounds, eventually_ge_atTop 1] with n hbn ⟨hle, _⟩ hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : c₁ * ((n : ℝ) + 1) ^ (-(p₁ : ℝ)) ≤ a n / b n := (le_div_iff₀ hbn).mpr hle
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hc₁.ne' (by positivity), Real.log_rpow (by positivity)] at hlog
    exact div_le_div_of_nonneg_right (by simpa [lo] using hlog) hn_pos.le
  · filter_upwards [ha, hb, hbounds, eventually_ge_atTop 1] with n han hbn ⟨_, hge⟩ hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : a n / b n ≤ c₂ * ((n : ℝ) + 1) ^ (p₂ : ℝ) := (div_le_iff₀ hbn).mpr hge
    have hlog := Real.log_le_log (div_pos han hbn) h1
    rw [Real.log_mul hc₂.ne' (by positivity), Real.log_rpow (by positivity)] at hlog
    exact div_le_div_of_nonneg_right (by simpa [hi] using hlog) hn_pos.le

/-- Equivalence with `Real.exp (n * c)` reduces to `Real.log (a n) / n → c` and eventual
strict positivity. -/
theorem expEquivalent_exp_mul_iff {a : ℕ → ℝ} {c : ℝ} :
    ExpEquivalent a (fun n ↦ Real.exp ((n : ℝ) * c)) ↔
      (∀ᶠ n in atTop, 0 < a n) ∧ Tendsto (fun n ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 c) := by
  constructor
  · rintro ⟨ha, _, hlim⟩
    refine ⟨ha, ?_⟩
    have hadd := hlim.add (tendsto_const_nhds (x := c))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [ha, eventually_ge_atTop 1] with n han hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_div han.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp; ring
  · rintro ⟨ha, hlim⟩
    refine ⟨ha, Eventually.of_forall fun _ ↦ Real.exp_pos _, ?_⟩
    have hsub := hlim.sub (tendsto_const_nhds (x := c))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [ha, eventually_ge_atTop 1] with n han hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_div han.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp

/-- Finite sum of nonnegative sequences exponentially dominated by `exp (n * g i)` and achieved at a
maximizer `i₀ ∈ s` is exponentially equivalent to `exp (n * g i₀)`. -/
theorem expEquivalent_sum_exp {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf_nn : ∀ i ∈ s, ∀ n, 0 ≤ f i n) {C : ℝ} (hC : 0 < C) (p : ℕ)
    (hf_ub : ∀ i ∈ s, ∀ᶠ n in atTop, f i n ≤ C * ((n : ℝ) + 1) ^ p * Real.exp ((n : ℝ) * g i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hmax : ∀ i ∈ s, g i ≤ g i₀)
    (h_lb : ExpEquivalent (f i₀) (fun n ↦ Real.exp ((n : ℝ) * g i₀))) :
    ExpEquivalent (fun n ↦ ∑ i ∈ s, f i n) (fun n ↦ Real.exp ((n : ℝ) * g i₀)) := by
  have hall_ub : ∀ᶠ n in atTop, ∀ i ∈ s,
      f i n ≤ C * ((n : ℝ) + 1) ^ p * Real.exp ((n : ℝ) * g i) :=
    (eventually_all_finset s).mpr hf_ub
  have hsum_pos : ∀ᶠ n in atTop, 0 < ∑ i ∈ s, f i n :=
    h_lb.1.mono fun n hn ↦
      lt_of_lt_of_le hn (single_le_sum (fun i hi ↦ hf_nn i hi n) hi₀)
  refine ⟨hsum_pos, Eventually.of_forall fun _ ↦ Real.exp_pos _, ?_⟩
  have hlow : Tendsto (fun n ↦ Real.log (f i₀ n / Real.exp ((n : ℝ) * g i₀)) / (n : ℝ))
      atTop (𝓝 0) := h_lb.2.2
  have hhigh : Tendsto (fun n : ℕ ↦ (Real.log ((s.card : ℝ) * C) +
      (p : ℝ) * Real.log ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((s.card : ℝ) * C) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (p : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop
        (𝓝 ((p : ℝ) * 0)) := tendsto_const_nhds.mul tendsto_log_add_one_div
    have hadd := h1.add h2
    rw [mul_zero, add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [h_lb.1, eventually_ge_atTop 1] with n hfn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hle : f i₀ n ≤ ∑ i ∈ s, f i n := single_le_sum (fun i hi ↦ hf_nn i hi n) hi₀
    have hdiv : f i₀ n / Real.exp ((n : ℝ) * g i₀) ≤
        (∑ i ∈ s, f i n) / Real.exp ((n : ℝ) * g i₀) :=
      div_le_div_of_nonneg_right hle (Real.exp_pos _).le
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hfn (Real.exp_pos _)) hdiv) hn_pos.le
  · filter_upwards [hsum_pos, hall_ub, eventually_ge_atTop 1] with n hsp hub hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcard : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    have hsum_le : ∑ i ∈ s, f i n ≤
        (s.card : ℝ) * C * ((n : ℝ) + 1) ^ p * Real.exp ((n : ℝ) * g i₀) := by
      calc ∑ i ∈ s, f i n
          ≤ ∑ i ∈ s, C * ((n : ℝ) + 1) ^ p * Real.exp ((n : ℝ) * g i) :=
            sum_le_sum fun i hi ↦ hub i hi
        _ ≤ ∑ _i ∈ s, C * ((n : ℝ) + 1) ^ p * Real.exp ((n : ℝ) * g i₀) := by
            refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax i hi) (Nat.cast_nonneg n)))
              (by positivity)
        _ = (s.card : ℝ) * C * ((n : ℝ) + 1) ^ p * Real.exp ((n : ℝ) * g i₀) := by
            rw [sum_const, nsmul_eq_mul]; ring
    have hdiv : (∑ i ∈ s, f i n) / Real.exp ((n : ℝ) * g i₀) ≤
        ((s.card : ℝ) * C) * ((n : ℝ) + 1) ^ (p : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _), Real.rpow_natCast]
      simpa [mul_assoc] using hsum_le
    have hlog := Real.log_le_log (div_pos hsp (Real.exp_pos _)) hdiv
    rw [Real.log_mul (mul_pos hcard hC).ne' (by positivity), Real.log_rpow (by positivity)] at hlog
    exact div_le_div_of_nonneg_right (by simpa using hlog) hn_pos.le

end Combinatorics

namespace MvPolynomial

variable {σ : Type*}

/-! ### Nonnegative polynomial coefficient bounds and multinomial expansion -/

/-- Powers of a multivariate polynomial with nonnegative real coefficients have nonnegative
coefficients. -/
theorem coeff_pow_nonneg_of_coeff_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ e, 0 ≤ p.coeff e)
    (n : ℕ) (k : σ →₀ ℕ) : 0 ≤ (p ^ n).coeff k := by
  classical
  induction n generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x.1) (hp x.2)

private lemma prod_finsupp_pow_eq_univ [Fintype σ] (r : σ → ℝ) (d : σ →₀ ℕ) :
    d.prod (fun t m ↦ r t ^ m) = ∏ t, r t ^ d t := by
  classical
  rw [Finsupp.prod]
  refine Finset.prod_subset (Finset.subset_univ d.support)
    fun t _ ht ↦ by rw [Finsupp.notMem_support_iff.mp ht, pow_zero]

/-- Rankin–Cauchy upper bound for a multivariate polynomial with nonnegative coefficients evaluated
at any nonnegative point `r` (with `0 ^ 0 = 1`). -/
theorem coeff_mul_prod_pow_le_eval [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ e, 0 ≤ p.coeff e) {r : σ → ℝ} (hr : ∀ t, 0 ≤ r t) (k : σ →₀ ℕ) :
    p.coeff k * ∏ t, r t ^ k t ≤ p.eval r := by
  classical
  have heval : p.eval r = ∑ d ∈ p.support, p.coeff d * ∏ t, r t ^ d t := eval_eq' r p
  rw [heval]
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (fun d _ ↦ mul_nonneg (hp d)
      (Finset.prod_nonneg fun t _ ↦ pow_nonneg (hr t) _)) hk
  · rw [notMem_support_iff.mp hk, zero_mul]
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hp d)
      (Finset.prod_nonneg fun t _ ↦ pow_nonneg (hr t) _)

/-- Rankin–Cauchy upper bound for powers of a multivariate polynomial with nonnegative
coefficients. -/
theorem coeff_pow_mul_prod_pow_le_eval_pow [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ e, 0 ≤ p.coeff e) {r : σ → ℝ} (hr : ∀ t, 0 ≤ r t) (n : ℕ) (k : σ →₀ ℕ) :
    (p ^ n).coeff k * ∏ t, r t ^ k t ≤ (p.eval r) ^ n := by
  simpa [eval_pow] using coeff_mul_prod_pow_le_eval (coeff_pow_nonneg_of_coeff_nonneg hp n) hr k

/-- Exact multinomial sum expansion for `(p ^ n).coeff k` over `Finset.piAntidiag p.support n`. -/
theorem coeff_pow_eq_sum_piAntidiag [DecidableEq σ] (p : MvPolynomial σ ℝ) (n : ℕ) (k : σ →₀ ℕ) :
    (p ^ n).coeff k =
      ∑ m ∈ Finset.piAntidiag p.support n with (∑ e ∈ p.support, m e • e) = k,
        (Nat.multinomial p.support m : ℝ) * ∏ e ∈ p.support, p.coeff e ^ m e := by
  have hp_eq : p = ∑ e ∈ p.support, monomial e (p.coeff e) := p.as_sum
  have hpow : p ^ n = ∑ m ∈ Finset.piAntidiag p.support n,
      (Nat.multinomial p.support m : ℝ) •
        monomial (∑ e ∈ p.support, m e • e) (∏ e ∈ p.support, p.coeff e ^ m e) := by
    calc p ^ n
        = (∑ e ∈ p.support, monomial e (p.coeff e)) ^ n := by conv_lhs => rw [hp_eq]
      _ = ∑ m ∈ Finset.piAntidiag p.support n,
            (Nat.multinomial p.support m : MvPolynomial σ ℝ) *
              ∏ e ∈ p.support, (monomial e (p.coeff e)) ^ m e :=
          Finset.sum_pow_eq_sum_piAntidiag p.support (fun e ↦ monomial e (p.coeff e)) n
      _ = ∑ m ∈ Finset.piAntidiag p.support n, (Nat.multinomial p.support m : ℝ) •
            monomial (∑ e ∈ p.support, m e • e) (∏ e ∈ p.support, p.coeff e ^ m e) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
          refine congrArg ((Nat.multinomial p.support m : ℝ) • ·) ?_
          generalize p.support = s
          induction s using Finset.induction with
          | empty => simp
          | @insert e s he ih =>
            rw [Finset.prod_insert he, Finset.sum_insert he, Finset.prod_insert he,
              monomial_pow, ih, monomial_mul_monomial]
  rw [hpow, coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_filter]

/-! ### Quantitative integer-lattice decomposition -/

/-- Augmented exponent vector `(e, 1) ∈ (σ → ℤ) × ℤ` tracking both degree multi-index and total
exponent count `1`. -/
def augVec (e : σ →₀ ℕ) : (σ → ℤ) × ℤ := (fun t ↦ (e t : ℤ), 1)

/-- Evaluating the first component of `MvPolynomial.augVec`. -/
@[simp, grind =]
theorem augVec_fst (e : σ →₀ ℕ) (t : σ) : (augVec e).1 t = (e t : ℤ) := rfl

/-- Evaluating the second component of `MvPolynomial.augVec`. -/
@[simp, grind =]
theorem augVec_snd (e : σ →₀ ℕ) : (augVec e).2 = 1 := rfl

/-- The integer lattice generated by `augVec e` for `e ∈ E`. -/
def augLattice (E : Finset (σ →₀ ℕ)) : AddSubgroup ((σ → ℤ) × ℤ) :=
  AddSubgroup.closure (augVec '' (E : Set (σ →₀ ℕ)))

/-- Unfolding lemma for `MvPolynomial.augLattice`. -/
theorem augLattice_def (E : Finset (σ →₀ ℕ)) :
    augLattice E = AddSubgroup.closure (augVec '' (E : Set (σ →₀ ℕ))) := rfl

/-- Elements of `MvPolynomial.augLattice E` are precisely integer linear combinations of `augVec e`
over `e ∈ E`. -/
theorem mem_augLattice_iff_exists_sum {E : Finset (σ →₀ ℕ)} {v : (σ → ℤ) × ℤ} :
    v ∈ augLattice E ↔ ∃ c : (σ →₀ ℕ) → ℤ, ∑ e ∈ E, c e • augVec e = v := by
  classical
  constructor
  · intro hv
    rw [augLattice_def] at hv
    refine AddSubgroup.closure_induction
      (p := fun x _ ↦ ∃ c : (σ →₀ ℕ) → ℤ, ∑ e ∈ E, c e • augVec e = x) ?_ ?_ ?_ ?_ hv
    · rintro x ⟨e, he, rfl⟩
      have heE : e ∈ E := Finset.mem_coe.mp he
      refine ⟨fun e' ↦ if e' = e then 1 else 0, ?_⟩
      simp [ite_smul, heE]
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · rintro x _ ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      simp [neg_smul, Finset.sum_neg_distrib]
  · rintro ⟨c, rfl⟩
    let H : AddSubgroup ((σ → ℤ) × ℤ) := AddSubgroup.closure (augVec '' (E : Set (σ →₀ ℕ)))
    change ∑ e ∈ E, c e • augVec e ∈ H
    exact AddSubgroup.sum_mem H fun e he ↦
      AddSubgroup.zsmul_mem H (AddSubgroup.subset_closure ⟨e, he, rfl⟩) _

private noncomputable def ratAugVec (e : σ →₀ ℕ) : (σ → ℚ) × ℚ :=
  (fun t ↦ (e t : ℚ), 1)

private noncomputable def intToRatVec (v : (σ → ℤ) × ℤ) : (σ → ℚ) × ℚ :=
  (fun t ↦ (v.1 t : ℚ), (v.2 : ℚ))

private lemma intToRatVec_sub (u v : (σ → ℤ) × ℤ) :
    intToRatVec (u - v) = intToRatVec u - intToRatVec v := by
  ext t <;> simp [intToRatVec]

private lemma intToRatVec_sum {ι : Type*} (s : Finset ι) (f : ι → (σ → ℤ) × ℤ) :
    intToRatVec (∑ i ∈ s, f i) = ∑ i ∈ s, intToRatVec (f i) := by
  ext t
  · simp [intToRatVec, Prod.fst_sum, Finset.sum_apply]
  · simp [intToRatVec, Prod.snd_sum]

private lemma intToRatVec_zsmul_augVec (c : ℤ) (e : σ →₀ ℕ) :
    intToRatVec (c • augVec e) = (c : ℚ) • ratAugVec e := by
  ext t
  · simp [intToRatVec, ratAugVec, augVec, smul_eq_mul]
  · simp [intToRatVec, ratAugVec, augVec, smul_eq_mul]

private lemma exists_max_linIndep_subset (E : Finset (σ →₀ ℕ)) :
    ∃ I ⊆ E, LinearIndependent ℚ (fun i : I ↦ ratAugVec i.1) ∧
      ∀ e ∈ E, ratAugVec e ∈ Submodule.span ℚ (Set.range fun i : I ↦ ratAugVec i.1) := by
  classical
  let S : Finset (Finset (σ →₀ ℕ)) :=
    E.powerset.filter fun J ↦ LinearIndependent ℚ (fun j : J ↦ ratAugVec j.1)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset E), linearIndependent_empty_type⟩⟩
  obtain ⟨I, hIS, hImax⟩ := S.exists_max_image Finset.card hS
  have hIE : I ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hIS).1
  have hIli : LinearIndependent ℚ (fun i : I ↦ ratAugVec i.1) := (Finset.mem_filter.mp hIS).2
  refine ⟨I, hIE, hIli, fun e he ↦ ?_⟩
  by_cases heI : e ∈ I
  · exact Submodule.subset_span ⟨⟨e, heI⟩, rfl⟩
  · by_contra hnsp
    have hli' : LinearIndependent ℚ (fun j : ↥(insert e I) ↦ ratAugVec j.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      let g' : (σ →₀ ℕ) → ℚ := fun x ↦ if hx : x ∈ insert e I then g ⟨x, hx⟩ else 0
      have hsum : ∑ i : ↥(insert e I), g i • ratAugVec i.1 =
          g ⟨e, Finset.mem_insert_self e I⟩ • ratAugVec e +
            ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • ratAugVec i.1 := by
        have hs1 :
            ∑ i : ↥(insert e I), g i • ratAugVec i.1 = ∑ x ∈ insert e I, g' x • ratAugVec x := by
          rw [← Finset.sum_coe_sort (insert e I) (fun x ↦ g' x • ratAugVec x)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            have hg' : g i = g' i.1 := by
              dsimp [g']; split_ifs with hi
              · rfl
              · exact absurd i.2 hi
            rw [hg']
        have hs2 : ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • ratAugVec i.1 =
            ∑ x ∈ I, g' x • ratAugVec x := by
          rw [← Finset.sum_coe_sort I (fun x ↦ g' x • ratAugVec x)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            have hg' : g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ = g' i.1 := by
              dsimp [g']; split_ifs with hi
              · rfl
              · exact absurd (Finset.mem_insert_of_mem i.2) hi
            rw [hg']
        rw [hs1, hs2, Finset.sum_insert heI]
        have hge : g' e = g ⟨e, Finset.mem_insert_self e I⟩ := by
          dsimp [g']; split_ifs with he'
          · rfl
          · exact absurd (Finset.mem_insert_self e I) he'
        rw [hge]
      rw [hsum] at hg
      have ge0 : g ⟨e, Finset.mem_insert_self e I⟩ = 0 := by
        by_contra hne
        have h1 : ratAugVec e = ∑ i : I, (-((g ⟨e, Finset.mem_insert_self e I⟩)⁻¹ *
            g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)) • ratAugVec i.1 := by
          have hg' : g ⟨e, Finset.mem_insert_self e I⟩ • ratAugVec e =
              -(∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • ratAugVec i.1) :=
            eq_neg_of_add_eq_zero_left hg
          calc ratAugVec e
              = (g ⟨e, Finset.mem_insert_self e I⟩)⁻¹ •
                  (g ⟨e, Finset.mem_insert_self e I⟩ • ratAugVec e) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (g ⟨e, Finset.mem_insert_self e I⟩)⁻¹ •
                  -(∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • ratAugVec i.1) := by rw [hg']
            _ = ∑ i : I, (-((g ⟨e, Finset.mem_insert_self e I⟩)⁻¹ *
                  g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)) • ratAugVec i.1 := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, neg_smul]
        exact hnsp (h1 ▸ Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      rw [ge0, zero_smul, zero_add] at hg
      have hzero := (Fintype.linearIndependent_iff.mp hIli)
        (fun i : I ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hg
      by_cases hj : j.1 = e
      · have hje : j = ⟨e, Finset.mem_insert_self e I⟩ := Subtype.ext hj
        rw [hje, ge0]
      · have hjI : j.1 ∈ I := (Finset.mem_insert.mp j.2).resolve_left hj
        exact hzero ⟨j.1, hjI⟩
    have hmemS : insert e I ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨he, hIE⟩), hli'⟩
    have hcard := hImax (insert e I) hmemS
    rw [Finset.card_insert_of_notMem heI] at hcard
    omega

private lemma exists_rat_coord_functionals (I : Finset (σ →₀ ℕ))
    (hI : LinearIndependent ℚ (fun i : I ↦ ratAugVec i.1)) :
    ∃ φ : I → ((σ → ℚ) × ℚ →ₗ[ℚ] ℚ),
      (∀ i : I, φ i (ratAugVec i.1) = 1) ∧
      (∀ i j : I, j ≠ i → φ i (ratAugVec j.1) = 0) := by
  classical
  let b := Module.Basis.span hI
  let S := Submodule.span ℚ (Set.range fun i : I ↦ ratAugVec i.1)
  obtain ⟨p, hp⟩ := S.exists_isCompl
  let proj : (σ → ℚ) × ℚ →ₗ[ℚ] S := S.projectionOnto p hp
  refine ⟨fun i ↦ (b.coord i).comp proj, fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · have hiS : ratAugVec i.1 ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hproj : proj (ratAugVec i.1) = ⟨ratAugVec i.1, hiS⟩ :=
      S.projectionOnto_apply_left hp ⟨ratAugVec i.1, hiS⟩
    have hb_eq : b i = ⟨ratAugVec i.1, hiS⟩ := by simp [b, Module.Basis.span_apply]
    simp only [LinearMap.comp_apply, hproj, ← hb_eq, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  · have hjS : ratAugVec j.1 ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hproj : proj (ratAugVec j.1) = ⟨ratAugVec j.1, hjS⟩ :=
      S.projectionOnto_apply_left hp ⟨ratAugVec j.1, hjS⟩
    have hb_eq : b j = ⟨ratAugVec j.1, hjS⟩ := by simp [b, Module.Basis.span_apply]
    simp only [LinearMap.comp_apply, hproj, ← hb_eq, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm]

private lemma linearMap_rat_abs_le [Fintype σ] [DecidableEq σ] (f : (σ → ℚ) × ℚ →ₗ[ℚ] ℚ)
    (v : (σ → ℤ) × ℤ) :
    |(f (intToRatVec v) : ℝ)| ≤
      (max |(f (0, 1) : ℝ)| (∑ t, |(f (Pi.single t 1, 0) : ℝ)|)) *
        (|(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
  let B : ℝ := max |(f (0, 1) : ℝ)| (∑ t, |(f (Pi.single t 1, 0) : ℝ)|)
  have hB1 : |(f (0, 1) : ℝ)| ≤ B := le_max_left _ _
  have hBt : ∀ t, |(f (Pi.single t 1, 0) : ℝ)| ≤ B := fun t ↦
    (Finset.single_le_sum (f := fun s : σ ↦ |(f (Pi.single s 1, 0) : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)).trans (le_max_right _ _)
  have hdecomp : intToRatVec v =
      (v.2 : ℚ) • ((0 : σ → ℚ), (1 : ℚ)) + ∑ t, (v.1 t : ℚ) • (Pi.single t (1 : ℚ), (0 : ℚ)) := by
    rw [Prod.ext_iff]; constructor
    · ext t
      simp [intToRatVec, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [intToRatVec, Prod.snd_sum]
  have hf_eq : f (intToRatVec v) =
      (v.2 : ℚ) * f (0, 1) + ∑ t, (v.1 t : ℚ) * f (Pi.single t 1, 0) := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, smul_eq_mul]
  have hcast : (f (intToRatVec v) : ℝ) =
      (v.2 : ℝ) * (f (0, 1) : ℝ) + ∑ t, (v.1 t : ℝ) * (f (Pi.single t 1, 0) : ℝ) := by
    exact_mod_cast hf_eq
  rw [hcast]
  calc |(v.2 : ℝ) * (f (0, 1) : ℝ) + ∑ t, (v.1 t : ℝ) * (f (Pi.single t 1, 0) : ℝ)|
      ≤ |(v.2 : ℝ) * (f (0, 1) : ℝ)| + |∑ t, (v.1 t : ℝ) * (f (Pi.single t 1, 0) : ℝ)| :=
        abs_add_le _ _
    _ ≤ |(v.2 : ℝ)| * |(f (0, 1) : ℝ)| + ∑ t, |(v.1 t : ℝ) * (f (Pi.single t 1, 0) : ℝ)| := by
        rw [abs_mul]; exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)
    _ ≤ |(v.2 : ℝ)| * B + ∑ t, |(v.1 t : ℝ)| * B := by
        refine add_le_add (mul_le_mul_of_nonneg_left hB1 (abs_nonneg _))
          (Finset.sum_le_sum fun t _ ↦ ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBt t) (abs_nonneg _)
    _ = B * (|(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
        rw [← Finset.sum_mul]; ring

/-- Quantitative integer-lattice decomposition: every `v ∈ augLattice E` can be written as
`∑ e ∈ E, c e • augVec e = v` with integer coefficients bounded linearly by `1 + ‖v‖₁`. -/
theorem exists_bounded_coeff_of_mem_augLattice [Fintype σ] (E : Finset (σ →₀ ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ augLattice E,
      ∃ c : (σ →₀ ℕ) → ℤ, ∑ e ∈ E, c e • augVec e = v ∧
        ∀ e ∈ E, |(c e : ℝ)| ≤ C * (1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
  classical
  obtain ⟨I, hIE, hIli, hIspan⟩ := exists_max_linIndep_subset E
  obtain ⟨φ, hφ_diag, hφ_off⟩ := exists_rat_coord_functionals I hIli
  have hden : ∀ e ∈ E, ∃ (D : ℕ) (c : I → ℤ), 0 < D ∧
      (D : ℤ) • augVec e = ∑ i : I, c i • augVec i.1 := by
    intro e he
    have hsp := hIspan e he
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsp
    obtain ⟨f, hf⟩ := hsp
    let D : ℕ := ∏ i : I, (f i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (f i).pos
    let c : I → ℤ := fun i ↦ (f i).num * ((D / (f i).den : ℕ) : ℤ)
    have hcr : ∀ i : I, (c i : ℚ) = (D : ℚ) * f i := fun i ↦ by
      have hdvd : (f i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hne : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_nz
      simp only [c, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hne]
      conv_rhs => rw [← Rat.num_div_den (f i)]
      field_simp
    have hq_eq : (D : ℚ) • ratAugVec e = ∑ i : I, (c i : ℚ) • ratAugVec i.1 := by
      rw [← hf, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← hcr i]
    refine ⟨D, c, hD_pos, ?_⟩
    ext t
    · have ht := congrFun (congrArg Prod.fst hq_eq) t
      simp only [Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply,
        ratAugVec, smul_eq_mul] at ht
      simp only [Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply,
        augVec_fst, smul_eq_mul]
      exact_mod_cast ht
    · have ht := congrArg Prod.snd hq_eq
      simp only [Prod.smul_snd, Prod.snd_sum, ratAugVec, smul_eq_mul, mul_one] at ht
      simp only [Prod.smul_snd, Prod.snd_sum, augVec_snd, smul_eq_mul, mul_one]
      exact_mod_cast ht
  choose De ce hDe_pos hDe_eq using fun e : E ↦ hden e.1 e.2
  let D : ℕ := ∏ e : E, De e
  have hD_pos : 0 < D := Finset.prod_pos fun e _ ↦ hDe_pos e
  have hD_scale : ∀ e : E, ∃ ce' : I → ℤ,
      (D : ℤ) • augVec e.1 = ∑ i : I, ce' i • augVec i.1 := fun e ↦ by
    let Q : ℕ := D / De e
    have hQ : De e * Q = D := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ e))
    refine ⟨fun i ↦ (Q : ℤ) * ce e i, ?_⟩
    calc (D : ℤ) • augVec e.1
        = ((Q : ℤ) * (De e : ℤ)) • augVec e.1 := by rw [← hQ, Nat.cast_mul, mul_comm]
      _ = (Q : ℤ) • ((De e : ℤ) • augVec e.1) := by rw [mul_smul]
      _ = (Q : ℤ) • ∑ i : I, ce e i • augVec i.1 := by rw [hDe_eq e]
      _ = ∑ i : I, ((Q : ℤ) * ce e i) • augVec i.1 := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_smul]
  choose ce' hce' using hD_scale
  let linB : I → ℝ := fun i ↦ max |(φ i (0, 1) : ℝ)| (∑ t, |(φ i (Pi.single t 1, 0) : ℝ)|)
  let tailB : I → ℝ := fun i ↦ (D : ℝ) * ∑ e ∈ E, |(φ i (ratAugVec e) : ℝ)|
  have hlinB_nn : ∀ i : I, 0 ≤ linB i := fun i ↦ le_trans (abs_nonneg _) (le_max_left _ _)
  have htailB_nn : ∀ i : I, 0 ≤ tailB i := fun i ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let C : ℝ := (D : ℝ) + ∑ i : I, (linB i + tailB i)
  have hC_nn : 0 ≤ C := add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ add_nonneg (hlinB_nn i) (htailB_nn i))
  refine ⟨C, hC_nn, fun v hv ↦ ?_⟩
  obtain ⟨a, ha_eq⟩ := mem_augLattice_iff_exists_sum.mp hv
  let q : E → ℤ := fun e ↦ a e.1 / (D : ℤ)
  let r : E → ℤ := fun e ↦ a e.1 % (D : ℤ)
  have hr_nn : ∀ e : E, 0 ≤ r e := fun e ↦
    Int.emod_nonneg (a e.1) (Int.natCast_ne_zero.mpr hD_pos.ne')
  have hr_lt : ∀ e : E, r e < (D : ℤ) := fun e ↦
    Int.emod_lt_of_pos (a e.1) (Int.natCast_pos.mpr hD_pos)
  let m : I → ℤ := fun i ↦ ∑ e : E, q e * ce' e i
  have hv_decomp : v - ∑ e : E, r e • augVec e.1 = ∑ i : I, m i • augVec i.1 := by
    have ha_sum : ∑ e ∈ E, a e • augVec e = ∑ e : E, a e.1 • augVec e.1 :=
      (Finset.sum_attach E fun e ↦ a e • augVec e).symm
    have hsplit : ∑ e : E, a e.1 • augVec e.1 =
        ∑ e : E, r e • augVec e.1 + ∑ e : E, q e • ((D : ℤ) • augVec e.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← mul_smul, ← add_smul, add_comm (r e), Int.ediv_mul_add_emod]
    rw [← ha_eq, ha_sum, hsplit, add_sub_cancel_left]
    calc ∑ e : E, q e • ((D : ℤ) • augVec e.1)
        = ∑ e : E, ∑ i : I, (q e * ce' e i) • augVec i.1 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hce' e, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]
      _ = ∑ i : I, m i • augVec i.1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [m, Finset.sum_smul]
  let c : (σ →₀ ℕ) → ℤ := fun e ↦
    (if he : e ∈ E then r ⟨e, he⟩ else 0) + (if hi : e ∈ I then m ⟨e, hi⟩ else 0)
  refine ⟨c, ?_, ?_⟩
  · have h1 : ∑ e ∈ E, (if he : e ∈ E then r ⟨e, he⟩ else 0) • augVec e =
        ∑ e : E, r e • augVec e.1 := by
      rw [← Finset.sum_attach E fun e ↦ (if he : e ∈ E then r ⟨e, he⟩ else 0) • augVec e]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [e.2]
    have h2 : ∑ e ∈ E, (if hi : e ∈ I then m ⟨e, hi⟩ else 0) • augVec e =
        ∑ i : I, m i • augVec i.1 := by
      rw [← Finset.sum_subset hIE (fun e _ heI ↦ by simp [heI])]
      rw [← Finset.sum_attach I fun e ↦ (if hi : e ∈ I then m ⟨e, hi⟩ else 0) • augVec e]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [Finset.sum_congr rfl (fun e _ ↦ add_smul _ _ _), Finset.sum_add_distrib, h1, h2,
      ← hv_decomp, add_sub_cancel]
  · have hm_bound : ∀ i : I, |(m i : ℝ)| ≤ linB i + tailB i +
        linB i * (|(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
      intro i
      have hint_rat : intToRatVec (∑ j : I, m j • augVec j.1) =
          ∑ j : I, (m j : ℚ) • ratAugVec j.1 := by
        rw [intToRatVec_sum]
        exact Finset.sum_congr rfl fun j _ ↦ intToRatVec_zsmul_augVec (m j) j.1
      have hphi_rhs : φ i (intToRatVec (∑ j : I, m j • augVec j.1)) = (m i : ℚ) := by
        rw [hint_rat, map_sum]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [map_smul, hφ_off i j hji, smul_zero])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        rw [map_smul, hφ_diag i, smul_eq_mul, mul_one]
      have hint_sub : intToRatVec (v - ∑ e : E, r e • augVec e.1) =
          intToRatVec v - ∑ e : E, (r e : ℚ) • ratAugVec e.1 := by
        rw [intToRatVec_sub, intToRatVec_sum]
        congr 1
        exact Finset.sum_congr rfl fun e _ ↦ intToRatVec_zsmul_augVec (r e) e.1
      have hmi_eq : (m i : ℚ) =
          φ i (intToRatVec v) - ∑ e : E, (r e : ℚ) * φ i (ratAugVec e.1) := by
        rw [← hphi_rhs, ← hv_decomp, hint_sub, map_sub, map_sum]
        simp [map_smul, smul_eq_mul]
      have hmi_r : (m i : ℝ) =
          (φ i (intToRatVec v) : ℝ) - ∑ e : E, (r e : ℝ) * (φ i (ratAugVec e.1) : ℝ) := by
        exact_mod_cast hmi_eq
      have hr_le : ∀ e : E, |(r e : ℝ)| ≤ (D : ℝ) := fun e ↦ by
        rw [abs_of_nonneg (by exact_mod_cast hr_nn e)]
        exact_mod_cast (hr_lt e).le
      have htail : |∑ e : E, (r e : ℝ) * (φ i (ratAugVec e.1) : ℝ)| ≤ tailB i := by
        calc |∑ e : E, (r e : ℝ) * (φ i (ratAugVec e.1) : ℝ)|
            ≤ ∑ e : E, |(r e : ℝ) * (φ i (ratAugVec e.1) : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ e : E, (D : ℝ) * |(φ i (ratAugVec e.1) : ℝ)| := Finset.sum_le_sum fun e _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hr_le e) (abs_nonneg _)
          _ = (D : ℝ) * ∑ e : E, |(φ i (ratAugVec e.1) : ℝ)| := (Finset.mul_sum _ _ _).symm
          _ = tailB i := by
              congr 1
              exact Finset.sum_coe_sort E fun e ↦ |(φ i (ratAugVec e) : ℝ)|
      rw [hmi_r]
      calc |(φ i (intToRatVec v) : ℝ) - ∑ e : E, (r e : ℝ) * (φ i (ratAugVec e.1) : ℝ)|
          ≤ |(φ i (intToRatVec v) : ℝ)| + |∑ e : E, (r e : ℝ) * (φ i (ratAugVec e.1) : ℝ)| :=
            abs_sub _ _
        _ ≤ linB i * (|(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) + tailB i :=
            add_le_add (linearMap_rat_abs_le (φ i) v) htail
        _ ≤ linB i + tailB i + linB i * (|(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
            linarith [hlinB_nn i]
    intro e he
    have hr_le : |((if he' : e ∈ E then r ⟨e, he'⟩ else 0 : ℤ) : ℝ)| ≤ (D : ℝ) := by
      simp only [he, ↓reduceDIte]
      rw [abs_of_nonneg (by exact_mod_cast hr_nn ⟨e, he⟩)]
      exact_mod_cast (hr_lt ⟨e, he⟩).le
    have hnorm_sum_nn : 0 ≤ |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)| :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hm_le : |((if hi : e ∈ I then m ⟨e, hi⟩ else 0 : ℤ) : ℝ)| ≤
        ∑ i : I, (linB i + tailB i) * (1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
      by_cases hi : e ∈ I
      · simp only [hi, ↓reduceDIte]
        have h1 : linB ⟨e, hi⟩ + tailB ⟨e, hi⟩ +
            linB ⟨e, hi⟩ * (|(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) ≤
            (linB ⟨e, hi⟩ + tailB ⟨e, hi⟩) * (1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
          nlinarith [htailB_nn ⟨e, hi⟩, hnorm_sum_nn]
        exact (hm_bound ⟨e, hi⟩).trans (h1.trans (Finset.single_le_sum (fun i _ ↦
          mul_nonneg (add_nonneg (hlinB_nn i) (htailB_nn i)) (by linarith))
          (Finset.mem_univ (⟨e, hi⟩ : I))))
      · simp only [hi, ↓reduceDIte, Int.cast_zero, abs_zero]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (add_nonneg (hlinB_nn i) (htailB_nn i)) (by linarith)
    have hnorm1 : (1 : ℝ) ≤ 1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)| := by linarith
    calc |(c e : ℝ)|
        ≤ |((if he' : e ∈ E then r ⟨e, he'⟩ else 0 : ℤ) : ℝ)| +
            |((if hi : e ∈ I then m ⟨e, hi⟩ else 0 : ℤ) : ℝ)| := by
          dsimp [c]; push_cast; exact abs_add_le _ _
      _ ≤ (D : ℝ) * (1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) +
            (∑ i : I, (linB i + tailB i)) * (1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by
          refine add_le_add ?_ ?_
          · exact hr_le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hnorm1)
          · simpa [Finset.sum_mul] using hm_le
      _ = C * (1 + |(v.2 : ℝ)| + ∑ t, |(v.1 t : ℝ)|) := by dsimp [C]; ring

/-! ### standard Lean axioms Multivariate Polynomial Hayman Theorem -/

private lemma eval_pderiv_mul_var [Fintype σ] (p : MvPolynomial σ ℝ) (z : σ → ℝ) (t : σ) :
    z t * eval z (pderiv t p) =
      ∑ e ∈ p.support, p.coeff e * (e t : ℝ) * ∏ s, z s ^ e s := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pderiv_monomial, eval_monomial, prod_finsupp_pow_eq_univ]
  by_cases het : e t = 0
  · simp [het]
  · have het1 : 1 ≤ e t := Nat.one_le_iff_ne_zero.mpr het
    have hprod :
        z t * ∏ s, z s ^ ((e - Finsupp.single t 1 : σ →₀ ℕ) s) = ∏ s, z s ^ e s := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ (fun s ↦ z s ^ e s) (Finset.mem_univ t),
        ← mul_assoc]
      congr 1
      · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel het1]
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hst : s ≠ t := (Finset.mem_erase.mp hs).1
        simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hst]
    calc z t * (p.coeff e * (e t : ℝ) * ∏ s, z s ^ ((e - Finsupp.single t 1 : σ →₀ ℕ) s))
        = p.coeff e * (e t : ℝ) *
            (z t * ∏ s, z s ^ ((e - Finsupp.single t 1 : σ →₀ ℕ) s)) := by ring
      _ = p.coeff e * (e t : ℝ) * ∏ s, z s ^ e s := by rw [hprod]

/-- **standard Lean axioms Multivariate Polynomial Hayman Asymptotic Formula**: let `p :
  MvPolynomial σ ℝ`
(`p ≠ 0`) have nonnegative coefficients and a positive saddle point `z : σ → ℝ` solving
`z t * eval z (pderiv t p) = β t * eval z p` for every `t`. Along any sequence of
lattice-realizable multi-indices `k n` (`(k n, n) ∈ augLattice p.support` eventually) converging
at scale `k n / n → β`, the coefficients `(p ^ n).coeff (k n)` are exponentially equivalent to
`exp (n * (log (eval z p) - ∑ t, β t * log (z t)))`. -/
theorem expEquivalent_coeff_pow [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp_nn : ∀ e, 0 ≤ p.coeff e) (hp_ne : p ≠ 0) {β : σ → ℝ} {z : σ → ℝ}
    (hz_pos : ∀ t, 0 < z t)
    (hsaddle : ∀ t, z t * eval z (pderiv t p) = β t * eval z p)
    {k : ℕ → σ →₀ ℕ}
    (hreal : ∀ᶠ n in atTop, (fun t ↦ (k n t : ℤ), (n : ℤ)) ∈ augLattice p.support)
    (htend : Tendsto (fun n t ↦ (k n t : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Combinatorics.ExpEquivalent
      (fun n ↦ (p ^ n).coeff (k n))
      (fun n ↦ Real.exp ((n : ℝ) * (Real.log (eval z p) - ∑ t, β t * Real.log (z t)))) := by
  classical
  let E : Finset (σ →₀ ℕ) := p.support
  have hE_ne : E.Nonempty := support_nonempty.mpr hp_ne
  have heval_eq : eval z p = ∑ e ∈ E, p.coeff e * ∏ s, z s ^ e s := eval_eq' z p
  have heval_pos : 0 < eval z p := by
    obtain ⟨e₀, he₀⟩ := hE_ne
    have hcoeff0 : 0 < p.coeff e₀ :=
      lt_of_le_of_ne (hp_nn e₀) (Ne.symm (mem_support_iff.mp he₀))
    have hterm0 : 0 < p.coeff e₀ * ∏ s, z s ^ e₀ s :=
      mul_pos hcoeff0 (Finset.prod_pos fun s _ ↦ pow_pos (hz_pos s) _)
    rw [heval_eq]
    exact lt_of_lt_of_le hterm0 (Finset.single_le_sum (fun e _ ↦
      mul_nonneg (hp_nn e) (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hz_pos s).le _)) he₀)
  let q : (σ →₀ ℕ) → ℝ := fun e ↦ p.coeff e * (∏ s, z s ^ e s) / eval z p
  have hq_pos : ∀ e ∈ E, 0 < q e := fun e he ↦ by
    have hce : 0 < p.coeff e := lt_of_le_of_ne (hp_nn e) (Ne.symm (mem_support_iff.mp he))
    have hprod : 0 < ∏ s, z s ^ e s := Finset.prod_pos fun s _ ↦ pow_pos (hz_pos s) _
    exact div_pos (mul_pos hce hprod) heval_pos
  have hq_sum : ∑ e ∈ E, q e = 1 := by
    simp only [q, ← Finset.sum_div, ← heval_eq, div_self heval_pos.ne']
  have hq_mean : ∀ t, ∑ e ∈ E, q e * (e t : ℝ) = β t := fun t ↦ by
    have h1 : ∑ e ∈ E, q e * (e t : ℝ) =
        (∑ e ∈ E, p.coeff e * (e t : ℝ) * ∏ s, z s ^ e s) / eval z p := by
      simp only [q, Finset.sum_div]; refine Finset.sum_congr rfl fun e _ ↦ ?_; ring
    rw [h1, ← eval_pderiv_mul_var, hsaddle t, mul_div_cancel_right₀ _ heval_pos.ne']
  obtain ⟨C, hC_nn, hlat⟩ := exists_bounded_coeff_of_mem_augLattice E
  let r : ℕ → (σ → ℤ) × ℤ := fun n ↦
    (fun t ↦ (k n t : ℤ), (n : ℤ)) - ∑ e ∈ E, Int.floor ((n : ℝ) * q e) • augVec e
  have hr_mem : ∀ᶠ n in atTop, r n ∈ augLattice E := hreal.mono fun n hn ↦ by
    refine sub_mem hn ?_
    rw [augLattice_def]
    let H : AddSubgroup ((σ → ℤ) × ℤ) := AddSubgroup.closure (augVec '' (E : Set (σ →₀ ℕ)))
    exact AddSubgroup.sum_mem H fun e he ↦
      AddSubgroup.zsmul_mem H (AddSubgroup.subset_closure ⟨e, he, rfl⟩) _
  have hc_ex : ∀ᶠ n in atTop, ∃ c : (σ →₀ ℕ) → ℤ,
      ∑ e ∈ E, c e • augVec e = r n ∧
        ∀ e ∈ E, |(c e : ℝ)| ≤ C * (1 + |((r n).2 : ℝ)| + ∑ t, |((r n).1 t : ℝ)|) :=
    hr_mem.mono fun n hn ↦ hlat (r n) hn
  let c : ℕ → (σ →₀ ℕ) → ℤ := fun n ↦
    if h : ∃ c : (σ →₀ ℕ) → ℤ, ∑ e ∈ E, c e • augVec e = r n ∧
      ∀ e ∈ E, |(c e : ℝ)| ≤ C * (1 + |((r n).2 : ℝ)| + ∑ t, |((r n).1 t : ℝ)|)
    then Classical.choose h else 0
  have hc_spec : ∀ᶠ n in atTop, ∑ e ∈ E, c n e • augVec e = r n ∧
      ∀ e ∈ E, |(c n e : ℝ)| ≤ C * (1 + |((r n).2 : ℝ)| + ∑ t, |((r n).1 t : ℝ)|) :=
    hc_ex.mono fun n h ↦ by simp only [c]; rw [dite_eq_left h]; exact Classical.choose_spec h
  have hfloor_tend : ∀ e ∈ E, Tendsto (fun n : ℕ ↦ (Int.floor ((n : ℝ) * q e) : ℝ) / (n : ℝ))
      atTop (𝓝 (q e)) := fun e _ ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (q e) - 1 / (n : ℝ)) atTop (𝓝 (q e - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlt : (n : ℝ) * q e - 1 < (Int.floor ((n : ℝ) * q e) : ℝ) := Int.sub_one_lt_floor _
      have hdiv := div_le_div_of_nonneg_right hlt.le hn_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne', one_div] at hdiv
      exact hdiv
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hle : (Int.floor ((n : ℝ) * q e) : ℝ) ≤ (n : ℝ) * q e := Int.floor_le _
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hr2_tend : Tendsto (fun n ↦ ((r n).2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) -
        ∑ e ∈ E, (Int.floor ((n : ℝ) * q e) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - ∑ e ∈ E, q e)) :=
      tendsto_const_nhds.sub (tendsto_finsetSum E fun e he ↦ hfloor_tend e he)
    rw [hq_sum, sub_self] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [r, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, augVec_snd, smul_eq_mul, mul_one,
      Int.cast_sub, Int.cast_natCast, Int.cast_sum, sub_div, Finset.sum_div, div_self hn0]
  have hr1_tend : ∀ t, Tendsto (fun n ↦ ((r n).1 t : ℝ) / (n : ℝ)) atTop (𝓝 0) := fun t ↦ by
    have ht_eq := tendsto_pi_nhds.mp htend t
    have hsum_tend : Tendsto (fun n : ℕ ↦ (k n t : ℝ) / (n : ℝ) -
        ∑ e ∈ E, ((Int.floor ((n : ℝ) * q e) : ℝ) / (n : ℝ)) * (e t : ℝ))
        atTop (𝓝 (β t - ∑ e ∈ E, q e * (e t : ℝ))) :=
      ht_eq.sub (tendsto_finsetSum E fun e he ↦ (hfloor_tend e he).mul_const _)
    rw [hq_mean t, sub_self] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [r, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, augVec_fst, smul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_sum,
      Int.cast_mul, sub_div, Finset.sum_div, div_mul_eq_mul_div]
  have hc_tend : ∀ e ∈ E, Tendsto (fun n ↦ (c n e : ℝ) / (n : ℝ)) atTop (𝓝 0) := fun e he ↦ by
    have hbound_tend : Tendsto (fun n : ℕ ↦ C * (1 / (n : ℝ) + |((r n).2 : ℝ) / (n : ℝ)| +
        ∑ t, |((r n).1 t : ℝ) / (n : ℝ)|)) atTop
        (𝓝 (C * (0 + |0| + ∑ _t : σ, |0|))) := by
      refine tendsto_const_nhds.mul ((tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop).add hr2_tend.abs |>.add
        (tendsto_finsetSum Finset.univ fun t _ ↦ (hr1_tend t).abs))
    simp only [abs_zero, add_zero, Finset.sum_const_zero] at hbound_tend
    have hneg_tend : Tendsto (fun n : ℕ ↦ -(C * (1 / (n : ℝ) + |((r n).2 : ℝ) / (n : ℝ)| +
        ∑ t, |((r n).1 t : ℝ) / (n : ℝ)|))) atTop (𝓝 0) := by simpa using hbound_tend.neg
    have hc_abs : ∀ᶠ n in atTop, |(c n e : ℝ) / (n : ℝ)| ≤
        C * (1 / (n : ℝ) + |((r n).2 : ℝ) / (n : ℝ)| + ∑ t, |((r n).1 t : ℝ) / (n : ℝ)|) := by
      filter_upwards [hc_spec, eventually_ge_atTop 1] with n ⟨_, hcb⟩ hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      calc |(c n e : ℝ)| ≤ C * (1 + |((r n).2 : ℝ)| + ∑ t, |((r n).1 t : ℝ)|) := hcb e he
        _ = C * (1 / (n : ℝ) + |((r n).2 : ℝ) / (n : ℝ)| +
              ∑ t, |((r n).1 t : ℝ) / (n : ℝ)|) * (n : ℝ) := by
            simp only [abs_div, abs_of_pos hn_pos, ← Finset.sum_div]
            field_simp [hn_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_tend (by simpa using hbound_tend)
      (hc_abs.mono fun _ h ↦ (abs_le.mp h).1) (hc_abs.mono fun _ h ↦ (abs_le.mp h).2)
  let mZ : ℕ → (σ →₀ ℕ) → ℤ := fun n e ↦ Int.floor ((n : ℝ) * q e) + c n e
  have hmZ_tend : ∀ e ∈ E, Tendsto (fun n ↦ (mZ n e : ℝ) / (n : ℝ)) atTop (𝓝 (q e)) :=
    fun e he ↦ by
      have hsum := (hfloor_tend e he).add (hc_tend e he)
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      simp only [mZ, Int.cast_add, add_div]
  have hmZ_pos : ∀ᶠ n in atTop, ∀ e ∈ E, 0 < mZ n e := by
    rw [eventually_all_finset E]
    intro e he
    have hlt := (hmZ_tend e he).eventually (Ioi_mem_nhds (hq_pos e he))
    filter_upwards [hlt, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < (mZ n e : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp hn
    exact_mod_cast hr_pos
  let mN : ℕ → (σ →₀ ℕ) → ℕ := fun n e ↦ if e ∈ E then (mZ n e).toNat else 0
  let kl : ℕ → ℝ := fun n ↦ ∑ e ∈ E with mN n e ≠ 0,
    (mN n e : ℝ) * Real.log ((mN n e : ℝ) / ((n : ℝ) * q e))
  have hkl_tend : Tendsto (fun n ↦ kl n / (n : ℝ)) atTop (𝓝 0) := by
    have hterm : ∀ e ∈ E, Tendsto (fun n : ℕ ↦
        (if mN n e ≠ 0 then ((mN n e : ℝ) / (n : ℝ)) *
          Real.log (((mN n e : ℝ) / (n : ℝ)) / q e) else 0))
        atTop (𝓝 (q e * Real.log (q e / q e))) := fun e he ↦ by
      have hcont : ContinuousAt (fun x : ℝ ↦ x * Real.log (x / q e)) (q e) := by
        refine ContinuousAt.mul continuousAt_id (Real.continuousAt_log ?_ |>.comp
          (continuousAt_id.div_const _))
        exact div_ne_zero (hq_pos e he).ne' (hq_pos e he).ne'
      have h1 : Tendsto (fun n : ℕ ↦ (mN n e : ℝ) / (n : ℝ)) atTop (𝓝 (q e)) :=
        (hmZ_tend e he).congr' (hmZ_pos.mono fun n hpos ↦ by
          have hp := (hpos e he).le
          dsimp only [mN]
          rw [ite_eq_left he, show ((mZ n e).toNat : ℝ) = (mZ n e : ℝ) from by
            exact_mod_cast Int.toNat_of_nonneg hp])
      refine (hcont.tendsto.comp h1).congr' ?_
      filter_upwards [hmZ_pos] with n hpos
      have hmn_ne : mN n e ≠ 0 := by
        have hp : 0 < (mZ n e).toNat := Int.lt_toNat.mpr (by exact_mod_cast hpos e he)
        simp [mN, he, hp.ne']
      dsimp only [Function.comp_apply]
      rw [ite_eq_left hmn_ne]
    have hsum := tendsto_finsetSum E hterm
    have hzero : ∑ e ∈ E, q e * Real.log (q e / q e) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by simp [div_self (hq_pos e he).ne']
    rw [hzero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [kl, Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hne
    · have : (mN n e : ℝ) / ((n : ℝ) * q e) = ((mN n e : ℝ) / (n : ℝ)) / q e := by ring
      rw [this]; ring
    · simp
  let A : ℕ → ℝ := fun n ↦
    (p ^ n).coeff (k n) * (∏ t, z t ^ k n t) / (eval z p) ^ n
  have hA_bounds : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) + 1) ^ E.card)⁻¹ * Real.exp (-kl n) ≤ A n ∧ A n ≤ 1 := by
    filter_upwards [hmZ_pos, hc_spec, eventually_ge_atTop 1] with n hmpos ⟨hc_eq, _⟩ hn1
    have hsum_eq : ∑ e ∈ E, (mZ n e) • augVec e = (fun t ↦ (k n t : ℤ), (n : ℤ)) := by
      simp only [mZ]
      calc ∑ e ∈ E, (Int.floor ((n : ℝ) * q e) + c n e) • augVec e
          = ∑ e ∈ E, Int.floor ((n : ℝ) * q e) • augVec e + ∑ e ∈ E, c n e • augVec e := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_smul _ _ _
        _ = ∑ e ∈ E, Int.floor ((n : ℝ) * q e) • augVec e + r n := by rw [hc_eq]
        _ = (fun t ↦ (k n t : ℤ), (n : ℤ)) := by simp [r]
    have hm_sum : ∑ e ∈ E, mN n e = n := by
      have hz : (∑ e ∈ E, (mN n e : ℤ)) = n := by
        calc (∑ e ∈ E, (mN n e : ℤ))
            = ∑ e ∈ E, mZ n e := Finset.sum_congr rfl fun e he ↦ by
              simp [mN, he, Int.toNat_of_nonneg (hmpos e he).le]
          _ = (∑ e ∈ E, mZ n e • augVec e).2 := by
              simp only [Prod.snd_sum, Prod.smul_snd, augVec_snd, smul_eq_mul, mul_one]
          _ = n := by rw [hsum_eq]
      exact_mod_cast hz
    have hm_vec : ∑ e ∈ E, mN n e • e = k n := by
      ext t
      have hz : ((∑ e ∈ E, mN n e • e) t : ℤ) = (k n t : ℤ) := by
        calc ((∑ e ∈ E, mN n e • e) t : ℤ)
            = ∑ e ∈ E, (mN n e : ℤ) * (e t : ℤ) := by simp
          _ = ∑ e ∈ E, mZ n e * (e t : ℤ) := Finset.sum_congr rfl fun e he ↦ by
              simp [mN, he, Int.toNat_of_nonneg (hmpos e he).le]
          _ = (∑ e ∈ E, mZ n e • augVec e).1 t := by
              simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, augVec_fst,
                smul_eq_mul]
          _ = (k n t : ℤ) := by rw [hsum_eq]
      exact_mod_cast hz
    have hm_mem : mN n ∈ Finset.piAntidiag E n :=
      Finset.mem_piAntidiag.mpr ⟨hm_sum, fun e he ↦ by by_contra hne; simp [mN, hne] at he⟩
    have hm_filt : mN n ∈ (Finset.piAntidiag E n).filter (fun m ↦ ∑ e ∈ E, m e • e = k n) :=
      Finset.mem_filter.mpr ⟨hm_mem, hm_vec⟩
    have hcoeff_single : (Nat.multinomial E (mN n) : ℝ) * ∏ e ∈ E, p.coeff e ^ mN n e ≤
        (p ^ n).coeff (k n) := by
      rw [coeff_pow_eq_sum_piAntidiag]
      let g : ((σ →₀ ℕ) → ℕ) → ℝ := fun m ↦ (Nat.multinomial E m : ℝ) * ∏ e ∈ E, p.coeff e ^ m e
      change g (mN n) ≤
        ∑ m ∈ (Finset.piAntidiag E n).filter (fun m ↦ ∑ e ∈ E, m e • e = k n), g m
      exact Finset.single_le_sum (f := g) (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun e _ ↦ pow_nonneg (hp_nn e) _)) hm_filt
    have hprod_z : ∏ e ∈ E, q e ^ mN n e =
        (∏ e ∈ E, p.coeff e ^ mN n e) * (∏ t, z t ^ k n t) / (eval z p) ^ n := by
      calc ∏ e ∈ E, q e ^ mN n e
          = ∏ e ∈ E, (p.coeff e ^ mN n e * (∏ s, z s ^ e s) ^ mN n e / (eval z p) ^ mN n e) :=
            Finset.prod_congr rfl fun e _ ↦ by dsimp [q]; rw [div_pow, mul_pow]
        _ = (∏ e ∈ E, p.coeff e ^ mN n e * (∏ s, z s ^ e s) ^ mN n e) /
              (eval z p) ^ (∑ e ∈ E, mN n e) := by
            rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
        _ = ((∏ e ∈ E, p.coeff e ^ mN n e) * ∏ e ∈ E, (∏ s, z s ^ e s) ^ mN n e) /
              (eval z p) ^ n := by
            rw [Finset.prod_mul_distrib, hm_sum]
        _ = ((∏ e ∈ E, p.coeff e ^ mN n e) * ∏ s, z s ^ k n s) / (eval z p) ^ n := by
            congr 2
            calc ∏ e ∈ E, (∏ s, z s ^ e s) ^ mN n e
                = ∏ e ∈ E, ∏ s, z s ^ (mN n e * e s) := Finset.prod_congr rfl fun e _ ↦ by
                  rw [← Finset.prod_pow]
                  exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, mul_comm]
              _ = ∏ s, ∏ e ∈ E, z s ^ (mN n e * e s) := Finset.prod_comm
              _ = ∏ s, z s ^ ∑ e ∈ E, mN n e * e s := Finset.prod_congr rfl fun s _ ↦ by
                  rw [Finset.prod_pow_eq_pow_sum]
              _ = ∏ s, z s ^ k n s := Finset.prod_congr rfl fun s _ ↦ by
                  have hs_eq : ∑ e ∈ E, mN n e * e s = k n s := by
                    simpa using congrArg (fun d : σ →₀ ℕ ↦ d s) hm_vec
                  rw [hs_eq]
    have hkl_lower : Real.exp (-kl n) ≤
        (((n : ℝ) + 1) ^ E.card) * ((Nat.multinomial E (mN n) : ℝ) * ∏ e ∈ E, q e ^ mN n e) :=
      PaperLib.Nat.exp_neg_kl_le_mul_choose_multinomial_mul_prod_pow hm_sum fun e he _ ↦
        hq_pos e he
    have hmult_le_A : (Nat.multinomial E (mN n) : ℝ) * ∏ e ∈ E, q e ^ mN n e ≤ A n := by
      dsimp [A]
      rw [hprod_z, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos heval_pos n)]
      calc (Nat.multinomial E (mN n) : ℝ) * ((∏ e ∈ E, p.coeff e ^ mN n e) * ∏ t, z t ^ k n t)
          = ((Nat.multinomial E (mN n) : ℝ) * ∏ e ∈ E, p.coeff e ^ mN n e) * ∏ t, z t ^ k n t := by
            ring
        _ ≤ (p ^ n).coeff (k n) * ∏ t, z t ^ k n t :=
            mul_le_mul_of_nonneg_right hcoeff_single
              (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hz_pos s).le _)
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ E.card := by positivity
    constructor
    · rw [← div_eq_inv_mul, div_le_iff₀ hpow_pos, mul_comm (A n)]
      exact hkl_lower.trans (mul_le_mul_of_nonneg_left hmult_le_A hpow_pos.le)
    · dsimp [A]
      exact (div_le_one (pow_pos heval_pos n)).mpr
        (coeff_pow_mul_prod_pow_le_eval_pow hp_nn (fun t ↦ (hz_pos t).le) n (k n))
  have hA_pos : ∀ᶠ n in atTop, 0 < A n := hA_bounds.mono fun n ⟨hlo, _⟩ ↦
    lt_of_lt_of_le (by positivity) hlo
  have hA_lim : Tendsto (fun n ↦ Real.log (A n) / (n : ℝ)) atTop (𝓝 0) := by
    have hlow_t : Tendsto (fun n : ℕ ↦
        (-(E.card : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) - kl n / (n : ℝ))) atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := -(E.card : ℝ))).mul
        Combinatorics.tendsto_log_add_one_div).sub hkl_tend
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds ?_ ?_
    · filter_upwards [hA_bounds, hA_pos, eventually_ge_atTop 1] with n ⟨hlo, _⟩ hAn hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_log (by positivity) hlo
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_pow,
        Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
      refine le_trans ?_ hdiv
      ring_nf; rfl
    · filter_upwards [hA_bounds, hA_pos, eventually_ge_atTop 1] with n ⟨_, hhi⟩ hAn hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_log hAn hhi
      rw [Real.log_one] at hlog
      exact div_nonpos_of_nonpos_of_nonneg hlog hn_pos.le
  have hc_pos : ∀ᶠ n in atTop, 0 < (p ^ n).coeff (k n) :=
    hA_pos.mono fun n hAn ↦ by
      have hprod_pos : 0 < ∏ t, z t ^ k n t := Finset.prod_pos fun t _ ↦ pow_pos (hz_pos t) _
      have hevalp : 0 < (eval z p) ^ n := pow_pos heval_pos n
      exact (mul_pos_iff_of_pos_right hprod_pos).mp
        ((div_pos_iff_of_pos_right hevalp).mp hAn)
  refine ⟨hc_pos, Eventually.of_forall fun _ ↦ Real.exp_pos _, ?_⟩
  have hshift : Tendsto (fun n : ℕ ↦ Real.log (A n) / (n : ℝ) -
      ∑ t, ((k n t : ℝ) / (n : ℝ) - β t) * Real.log (z t)) atTop (𝓝 (0 - 0)) := by
    refine hA_lim.sub ?_
    have hterm : ∀ t : σ, Tendsto (fun n : ℕ ↦ ((k n t : ℝ) / (n : ℝ) - β t) * Real.log (z t))
        atTop (𝓝 0) := fun t ↦ by
      have ht := ((tendsto_pi_nhds.mp htend t).sub (tendsto_const_nhds (x := β t))).mul_const
        (Real.log (z t))
      simpa [sub_self, zero_mul] using ht
    simpa using tendsto_finsetSum Finset.univ fun t _ ↦ hterm t
  rw [sub_zero] at hshift
  refine hshift.congr' ?_
  filter_upwards [hc_pos, eventually_ge_atTop 1] with n hcn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ∏ t, z t ^ k n t := Finset.prod_pos fun t _ ↦ pow_pos (hz_pos t) _
  have hevalp : 0 < (eval z p) ^ n := pow_pos heval_pos n
  have hsum_cancel :
      ∑ t, ((k n t : ℝ) / (n : ℝ) - β t) * Real.log (z t) =
        (∑ t, (k n t : ℝ) * Real.log (z t)) / (n : ℝ) - ∑ t, β t * Real.log (z t) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [show A n = (p ^ n).coeff (k n) * (∏ t, z t ^ k n t) / (eval z p) ^ n from rfl,
    hsum_cancel, Real.log_div (mul_pos hcn hprod_pos).ne' hevalp.ne',
    Real.log_mul hcn.ne' hprod_pos.ne',
    Real.log_prod (fun t _ ↦ (pow_pos (hz_pos t) _).ne'),
    Real.log_div hcn.ne' (Real.exp_pos _).ne', Real.log_exp]
  simp_rw [Real.log_pow]
  field_simp [hn_pos.ne']
  ring

/-- When `0 ∈ E`, membership `(u, m) ∈ augLattice E` depends only on the first coordinate `u`
belonging to the additive subgroup generated by `E` in `σ → ℤ`. -/
theorem mem_augLattice_iff_of_zero_mem {E : Finset (σ →₀ ℕ)} (h0 : (0 : σ →₀ ℕ) ∈ E)
    {v : (σ → ℤ) × ℤ} :
    v ∈ augLattice E ↔
      v.1 ∈ AddSubgroup.closure ((fun e : σ →₀ ℕ ↦ fun t ↦ (e t : ℤ)) '' (E : Set (σ →₀ ℕ))) := by
  classical
  let G : AddSubgroup (σ → ℤ) :=
    AddSubgroup.closure ((fun e : σ →₀ ℕ ↦ fun t ↦ (e t : ℤ)) '' (E : Set (σ →₀ ℕ)))
  change v ∈ augLattice E ↔ v.1 ∈ G
  constructor
  · intro hv
    rw [mem_augLattice_iff_exists_sum] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [Prod.fst_sum]
    refine AddSubgroup.sum_mem G fun e he ↦ ?_
    change c e • (fun t ↦ (e t : ℤ)) ∈ G
    exact AddSubgroup.zsmul_mem G (AddSubgroup.subset_closure ⟨e, he, rfl⟩) _
  · intro hv1
    have hlat : ∃ c : (σ →₀ ℕ) → ℤ, ∑ e ∈ E, c e • (fun t ↦ (e t : ℤ)) = v.1 := by
      refine AddSubgroup.closure_induction
        (p := fun x _ ↦ ∃ c : (σ →₀ ℕ) → ℤ, ∑ e ∈ E, c e • (fun t ↦ (e t : ℤ)) = x)
        ?_ ?_ ?_ ?_ hv1
      · rintro x ⟨e, he, rfl⟩
        have heE : e ∈ E := Finset.mem_coe.mp he
        exact ⟨fun e' ↦ if e' = e then 1 else 0, by simp [ite_smul, heE]⟩
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
      · rintro x _ ⟨c, rfl⟩
        exact ⟨-c, by simp [neg_smul, Finset.sum_neg_distrib]⟩
    obtain ⟨c, hc⟩ := hlat
    have hsum1 : ∑ e ∈ E, c e • augVec e ∈ augLattice E := by
      rw [augLattice_def]
      let H : AddSubgroup ((σ → ℤ) × ℤ) := AddSubgroup.closure (augVec '' (E : Set (σ →₀ ℕ)))
      exact AddSubgroup.sum_mem H fun e he ↦
        AddSubgroup.zsmul_mem H (AddSubgroup.subset_closure ⟨e, he, rfl⟩) _
    have h0mem : augVec (0 : σ →₀ ℕ) ∈ augLattice E := by
      rw [augLattice_def]
      exact AddSubgroup.subset_closure ⟨0, h0, rfl⟩
    have hv_eq : v = ∑ e ∈ E, c e • augVec e + (v.2 - ∑ e ∈ E, c e) • augVec (0 : σ →₀ ℕ) := by
      ext t
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, augVec_fst, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, smul_zero,
          add_zero]
        simpa [Finset.sum_apply] using (congrFun hc t).symm
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, augVec_snd, smul_eq_mul, mul_one]
        ring
    rw [hv_eq]
    exact add_mem hsum1 (AddSubgroup.zsmul_mem (augLattice E) h0mem _)

/-- Multivariate polynomial Hayman asymptotic formula when `eval 0 p ≠ 0`: lattice realizability
separates from `n` and reduces to membership in the integer span of `p.support`. -/
theorem expEquivalent_coeff_pow_of_const_ne_zero [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp_nn : ∀ e, 0 ≤ p.coeff e) (hp0 : p.eval 0 ≠ 0) {β : σ → ℝ} {z : σ → ℝ}
    (hz_pos : ∀ t, 0 < z t)
    (hsaddle : ∀ t, z t * eval z (pderiv t p) = β t * eval z p)
    {k : ℕ → σ →₀ ℕ}
    (hlat : ∀ᶠ n in atTop, (fun t ↦ (k n t : ℤ)) ∈
      AddSubgroup.closure ((fun e : σ →₀ ℕ ↦ fun t ↦ (e t : ℤ)) '' (p.support : Set (σ →₀ ℕ))))
    (htend : Tendsto (fun n t ↦ (k n t : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Combinatorics.ExpEquivalent
      (fun n ↦ (p ^ n).coeff (k n))
      (fun n ↦ Real.exp ((n : ℝ) * (Real.log (eval z p) - ∑ t, β t * Real.log (z t)))) := by
  have hc0 : p.coeff 0 ≠ 0 := by rwa [eval_zero, constantCoeff_eq] at hp0
  have h0_supp : (0 : σ →₀ ℕ) ∈ p.support := mem_support_iff.mpr hc0
  have hp_ne : p ≠ 0 := support_nonempty.mp ⟨0, h0_supp⟩
  have hreal : ∀ᶠ n in atTop, (fun t ↦ (k n t : ℤ), (n : ℤ)) ∈ augLattice p.support :=
    hlat.mono fun n hn ↦ (mem_augLattice_iff_of_zero_mem h0_supp).mpr hn
  exact expEquivalent_coeff_pow hp_nn hp_ne hz_pos hsaddle hreal htend

end MvPolynomial
