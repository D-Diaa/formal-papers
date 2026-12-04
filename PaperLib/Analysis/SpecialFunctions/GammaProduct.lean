/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Balanced Reciprocal Gamma Products, Formal Gamma Power Series, and Cauchy Bounds

This module develops four interconnected tools around the complex reciprocal Gamma function
`z ↦ (Complex.Gamma z)⁻¹` (which is entire by Mathlib's `Complex.differentiable_one_div_Gamma`):

1. **Balanced reciprocal Gamma product bound**: on any finite nonempty index type `ι`, if
   `|∑ i, a i| ≤ δ` and `∑ i, |b i| ≤ δ`, then
   `‖∏ i, (Γ(a i + b i * I))⁻¹‖ ≤ A * (4 * |ι|) ^ (∑ i, |a i|)` for a constant `A > 0`
   depending only on `ι` and `δ`. The proof is elementary, combining compact bounds on the strip
   `1 ≤ Re z ≤ 2`, `TauCeti`'s factorial decay `Complex.norm_inv_Gamma_add_natCast_le` for
   `a i ≥ 1`, Euler's reflection formula for `a i < 0`, and elementary factorial/multinomial
   inequalities.
2. **Formal power series `invGammaPowerSeries`, `invGammaDivXPowerSeries`, and
   `gammaPowerSeries`**: formal Taylor expansions of `z ↦ (Γ(a + z))⁻¹` and `z ↦ Γ(a + z)` at `0`,
   the functional equation `(C a + X) * invGammaPowerSeries (a + 1) = invGammaPowerSeries a`,
   factorization of `X` at nonpositive integers `m ≤ 0`, and multiplicative inversion away from
   the poles `-ℕ`.
3. **Exact formal power series reflection and Todd identities**: the formal power series form of
   Euler's reflection formula at `γ ∈ (0, 1)` and the Todd-class factorization
   `rescale (-(2πi)⁻¹) (gammaPowerSeries 1) * rescale ((2πi)⁻¹) (gammaPowerSeries 1) =
     rescale (-1/2) (exp ℂ) * bernoulli'PowerSeries ℂ`.
4. **Cauchy Taylor coefficient bounds**: uniform exponential bounds for products of Taylor
   coefficients of `invGammaPowerSeries (1 + l i)` and shifted quotients
   `invGammaDivXPowerSeries (1 + m i)` over balanced tuples `|∑ i, l i| ≤ δ`.

## Main declarations

* `Complex.norm_prod_inv_Gamma_le`: balanced reciprocal Gamma product bound on finite tuples.
* `Complex.invGammaPowerSeries`, `Complex.invGammaPowerSeries_def`,
  `Complex.coeff_invGammaPowerSeries`, `Complex.constantCoeff_invGammaPowerSeries`,
  `Complex.hasFPowerSeriesAt_inv_Gamma`, `Complex.mul_invGammaPowerSeries_add_one`:
  formal Taylor series of `z ↦ (Γ(a + z))⁻¹` and its recurrence.
* `Complex.invGammaDivXPowerSeries`, `Complex.invGammaDivXPowerSeries_def`,
  `Complex.coeff_invGammaDivXPowerSeries`, `Complex.X_mul_invGammaDivXPowerSeries`,
  `Complex.invGammaDivXPowerSeries_zero`, `Complex.mul_invGammaDivXPowerSeries_add_one`,
  `Complex.constantCoeff_invGammaDivXPowerSeries_neg_nat`:
  shifted formal series `X⁻¹ * invGammaPowerSeries m` for nonpositive integers.
* `Complex.gammaPowerSeries`, `Complex.gammaPowerSeries_def`, `Complex.coeff_gammaPowerSeries`,
  `Complex.constantCoeff_gammaPowerSeries`, `Complex.gammaPowerSeries_mul_invGammaPowerSeries`,
  `Complex.invGammaPowerSeries_mul_gammaPowerSeries`, `Complex.isUnit_gammaPowerSeries`,
  `Complex.isUnit_invGammaPowerSeries`:
  formal Taylor series of `z ↦ Γ(a + z)` and unit/inverse API away from `-ℕ`.
* `Complex.gammaPowerSeries_reflection`, `Complex.isUnit_one_sub_exp_twist`,
  `Complex.gammaPowerSeries_one_mul_eq_todd`:
  exact formal power series Euler reflection and Todd identities.
* `Complex.exists_prod_norm_coeff_invGammaPowerSeries_le_of_pos`,
  `Complex.exists_prod_norm_coeff_invGammaPowerSeries_le`,
  `Complex.exists_prod_norm_coeff_invGamma_or_divX_le`:
  Cauchy bounds on products of Taylor coefficients of reciprocal and shifted reciprocal Gamma
  power series.
-/

public section

open Filter Finset Topology

namespace Complex

/-! ### Balanced Reciprocal Gamma Product Bound -/

section BalancedProduct

private lemma prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

private lemma factorial_sum_le_card_pow_mul_prod_factorial {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) :
    (∑ i ∈ s, f i).factorial ≤ s.card ^ (∑ i ∈ s, f i) * ∏ i ∈ s, (f i).factorial := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.prod_insert ha]
    set A := f a
    set B := ∑ i ∈ s, f i
    set k := s.card
    have hchoose : (A + B).factorial = (A + B).choose A * A.factorial * B.factorial := by
      have h := Nat.add_choose_mul_factorial_mul_factorial A B
      rw [← Nat.choose_symm (Nat.le_add_left B A), Nat.add_sub_cancel_right] at h
      linarith
    have hbinom : (A + B).choose A * k ^ B ≤ (k + 1) ^ (A + B) := by
      have hpow := add_pow 1 k (A + B)
      have hle := Finset.single_le_sum (f := fun j ↦ 1 ^ j * k ^ (A + B - j) * (A + B).choose j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : A < A + B + 1))
      simp only [one_pow, one_mul, Nat.add_sub_cancel_left] at hle
      simp only [one_pow, one_mul, Nat.cast_id] at hpow
      rw [add_comm 1 k] at hpow
      linarith
    calc (A + B).factorial
        = (A + B).choose A * A.factorial * B.factorial := hchoose
      _ ≤ (A + B).choose A * A.factorial * (k ^ B * ∏ i ∈ s, (f i).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ = ((A + B).choose A * k ^ B) * (A.factorial * ∏ i ∈ s, (f i).factorial) := by ring
      _ ≤ (k + 1) ^ (A + B) * (A.factorial * ∏ i ∈ s, (f i).factorial) :=
          Nat.mul_le_mul_right _ hbinom

private lemma factorial_div_factorial_le_pow {P Q : ℕ} (hPQ : P ≤ Q) :
    ((Q.factorial : ℝ) / (P.factorial : ℝ)) ≤ (Q : ℝ) ^ (Q - P) := by
  have hnat : Q.factorial ≤ Q ^ (Q - P) * P.factorial := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hPQ
    clear hPQ
    rw [Nat.add_sub_cancel_left]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc, Nat.factorial_succ]
      have h1 : (P + r) ^ r ≤ (P + r + 1) ^ r := Nat.pow_le_pow_left (by omega) r
      calc (P + r + 1) * (P + r).factorial
          ≤ (P + r + 1) * ((P + r) ^ r * P.factorial) := Nat.mul_le_mul_left _ ih
        _ ≤ (P + r + 1) * ((P + r + 1) ^ r * P.factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
        _ = (P + r + 1) ^ (r + 1) * P.factorial := by rw [pow_succ']; ring
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hnat

private lemma exists_pow_le_mul_three_halves_pow (D : ℕ) :
    ∃ C > 0, ∀ Q : ℕ, (Q : ℝ) ^ D ≤ C * (3 / 2 : ℝ) ^ Q := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let B : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun Q ↦ (Q : ℝ) ^ D / (3 / 2 : ℝ) ^ Q)
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun Q ↦ ?_⟩
  rw [← div_le_iff₀ (by positivity)]
  by_cases hQ : Q ≤ N
  · exact (Finset.le_sup' (s := Finset.range (N + 1)) (f := fun k ↦ (k : ℝ) ^ D / (3 / 2 : ℝ) ^ k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hQ))).trans (le_max_left _ _)
  · have hlt := hN Q (Nat.le_of_not_ge hQ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le.trans (le_max_right _ _)

private lemma norm_sin_pi_mul_le {a b : ℝ} :
    ‖Complex.sin ((Real.pi : ℂ) * ((a : ℂ) + (b : ℂ) * I))‖ ≤ Real.exp (Real.pi * |b|) := by
  rw [Complex.sin]
  set z : ℂ := (Real.pi : ℂ) * ((a : ℂ) + (b : ℂ) * I)
  have hre1 : (-z * I).re = Real.pi * b := by simp [z, Complex.mul_re, Complex.mul_im]
  have hre2 : (z * I).re = -(Real.pi * b) := by simp [z, Complex.mul_re, Complex.mul_im]
  have h1 : Real.exp (Real.pi * b) ≤ Real.exp (Real.pi * |b|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self b) Real.pi_pos.le)
  have h2 : Real.exp (-(Real.pi * b)) ≤ Real.exp (Real.pi * |b|) :=
    Real.exp_le_exp.mpr (by
      rw [show -(Real.pi * b) = Real.pi * (-b) by ring]
      exact mul_le_mul_of_nonneg_left (neg_le_abs b) Real.pi_pos.le)
  calc ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ = (Real.exp (Real.pi * b) + Real.exp (-(Real.pi * b))) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2]
    _ ≤ (Real.exp (Real.pi * |b|) + Real.exp (Real.pi * |b|)) / 2 := by gcongr
    _ = Real.exp (Real.pi * |b|) := by ring

private lemma inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub {z : ℂ} (hz : z.re < 0) :
    (Gamma z)⁻¹ = (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) * Gamma (1 - z) := by
  by_cases hpole : ∃ n : ℕ, z = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hpole
    rw [Gamma_neg_nat_eq_zero, inv_zero, mul_neg, Complex.sin_neg, mul_comm (Real.pi : ℂ) (n : ℂ),
      Complex.sin_nat_mul_pi, neg_zero, zero_div, zero_mul]
  · push Not at hpole
    have hΓz : Gamma z ≠ 0 := Gamma_ne_zero hpole
    have hΓ1z : Gamma (1 - z) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by simp only [sub_re, one_re]; linarith)
    have hrefl := Gamma_mul_Gamma_one_sub z
    have hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hrefl
      exact mul_ne_zero hΓz hΓ1z hrefl
    have hmul : Gamma z * Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) = (Real.pi : ℂ) := by
      rw [hrefl, div_mul_cancel₀ _ hsin]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hΓz, hpi]
    linear_combination hmul.symm

private lemma norm_Gamma_add_natCast_le {w : ℂ} {δ C₀ : ℝ} (hδ : 0 < δ)
    (hw1 : 1 ≤ w.re) (hw2 : w.re ≤ 2) (hwi : |w.im| ≤ δ) (hC₀ : ‖Gamma w‖ ≤ C₀) (m : ℕ) :
    ‖Gamma (w + m)‖ ≤
      C₀ * ((m + 1).factorial : ℝ) * ((1 + δ) ^ ⌈2 * δ⌉₊ * (3 / 2 : ℝ) ^ m) := by
  have hrec : ‖Gamma (w + m)‖ ≤
      ‖Gamma w‖ * ∏ j ∈ Finset.range m, ((j + 2 : ℝ) * (1 + δ / (j + 2 : ℝ))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hwm : w + m ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, natCast_re, zero_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hnorm : ‖w + m‖ ≤ (m + 2 : ℝ) * (1 + δ / (m + 2 : ℝ)) := by
        have hm2 : (0 : ℝ) < m + 2 := by positivity
        calc ‖w + m‖
            ≤ |(w + m).re| + |(w + m).im| := Complex.norm_le_abs_re_add_abs_im (w + m)
          _ ≤ (m + 2 : ℝ) + δ := by
              rw [add_re, natCast_re, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]
              exact add_le_add (by linarith) (by simpa [add_im] using hwi)
          _ = (m + 2 : ℝ) * (1 + δ / (m + 2 : ℝ)) := by field_simp [hm2.ne']
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ hwm, norm_mul, Finset.prod_range_succ]
      calc ‖w + m‖ * ‖Gamma (w + m)‖
          ≤ ((m + 2 : ℝ) * (1 + δ / (m + 2 : ℝ))) *
              (‖Gamma w‖ * ∏ j ∈ Finset.range m, ((j + 2 : ℝ) * (1 + δ / (j + 2 : ℝ)))) :=
            mul_le_mul hnorm ih (norm_nonneg _) (by positivity)
        _ = ‖Gamma w‖ * ((∏ j ∈ Finset.range m, ((j + 2 : ℝ) * (1 + δ / (j + 2 : ℝ)))) *
              ((m + 2 : ℝ) * (1 + δ / (m + 2 : ℝ)))) := by ring
  have hfac : ∏ j ∈ Finset.range m, (j + 2 : ℝ) = ((m + 1).factorial : ℝ) := by
    clear hrec
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1)]; push_cast; ring
  set J : ℕ := ⌈2 * δ⌉₊
  let c : ℕ → ℝ := fun j ↦ if j < J then 1 + δ else 1
  have hfactor : ∀ j : ℕ, 1 + δ / (j + 2 : ℝ) ≤ c j * (3 / 2 : ℝ) := fun j ↦ by
    dsimp [c]
    split_ifs with hj
    · linarith [div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ j + 2)]
    · have hJ : 2 * δ ≤ (J : ℝ) := Nat.le_ceil (2 * δ)
      have hj' : (J : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
      have h2 : δ / (j + 2 : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      linarith
  have hprod_c : ∏ j ∈ Finset.range m, c j ≤ (1 + δ) ^ J := by
    have hsub : ∏ j ∈ Finset.range m, c j ≤ ∏ j ∈ Finset.range (max m J), c j :=
      Finset.prod_mono_of_subset_of_one_le₀ (Finset.range_mono (le_max_left m J))
        (fun j _ ↦ by dsimp [c]; split_ifs <;> linarith)
        (fun _ _ ↦ le_rfl) (fun j _ _ ↦ by dsimp [c]; split_ifs <;> linarith)
    have heq : ∏ j ∈ Finset.range (max m J), c j = ∏ j ∈ Finset.range J, c j :=
      (Finset.prod_subset (Finset.range_mono (le_max_right m J)) fun j _ hj ↦ by
        simp [c, show ¬ j < J by simpa [Finset.mem_range] using hj]).symm
    have hval : ∏ j ∈ Finset.range J, c j = (1 + δ) ^ J := by
      have hcJ : ∀ j ∈ Finset.range J, c j = 1 + δ := fun j hj ↦ by
        simp [c, Finset.mem_range.mp hj]
      rw [Finset.prod_congr rfl hcJ, Finset.prod_const, Finset.card_range]
    exact hsub.trans (heq.trans hval).le
  have hprod_f :
      ∏ j ∈ Finset.range m, (1 + δ / (j + 2 : ℝ)) ≤ (1 + δ) ^ J * (3 / 2 : ℝ) ^ m := by
    calc ∏ j ∈ Finset.range m, (1 + δ / (j + 2 : ℝ))
        ≤ ∏ j ∈ Finset.range m, (c j * (3 / 2 : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hfactor j
      _ = (∏ j ∈ Finset.range m, c j) * (3 / 2 : ℝ) ^ m := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ (1 + δ) ^ J * (3 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hprod_c (by positivity)
  rw [Finset.prod_mul_distrib, hfac] at hrec
  have hC₀_nonneg : 0 ≤ C₀ := (norm_nonneg _).trans hC₀
  calc ‖Gamma (w + m)‖
      ≤ ‖Gamma w‖ * (((m + 1).factorial : ℝ) *
          ∏ j ∈ Finset.range m, (1 + δ / (j + 2 : ℝ))) := hrec
    _ ≤ C₀ * (((m + 1).factorial : ℝ) * ((1 + δ) ^ J * (3 / 2 : ℝ) ^ m)) := by gcongr
    _ = C₀ * ((m + 1).factorial : ℝ) * ((1 + δ) ^ J * (3 / 2 : ℝ) ^ m) := by ring

private lemma exists_strip_bounds_Gamma (δ : ℝ) :
    ∃ B₁ > 0, ∃ C₀ > 0, ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ δ →
      ‖(Gamma z)⁻¹‖ ≤ B₁ ∧ ‖Gamma z‖ ≤ C₀ := by
  let K : Set ℂ := Complex.equivRealProdCLM.symm '' (Set.Icc 1 2 ×ˢ Set.Icc (-δ) δ)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hmem : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ δ → z ∈ K := fun z h1 h2 hi ↦
    ⟨(z.re, z.im), ⟨⟨h1, h2⟩, abs_le.mp hi⟩, Complex.equivRealProdCLM.symm_apply_apply z⟩
  have hcont_G : ContinuousOn (fun z : ℂ ↦ ‖Gamma z‖) K :=
    ContinuousOn.norm fun z hz ↦ (differentiableAt_Gamma z fun m hm ↦ by
      rcases hz with ⟨⟨x, y⟩, ⟨⟨hx1, _⟩, _⟩, rfl⟩
      have hre' := congrArg Complex.re hm
      simp only [equivRealProdCLM_symm_apply_re, neg_re, natCast_re] at hre'
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.norm.continuousOn
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hcont_G
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z h1 h2 hi ↦ ?_⟩
  have hzK := hmem z h1 h2 hi
  exact ⟨(Real.norm_of_nonneg (norm_nonneg (Gamma z)⁻¹) ▸ hB z hzK).trans (le_max_left _ _),
    (Real.norm_of_nonneg (norm_nonneg (Gamma z)) ▸ hC z hzK).trans (le_max_left _ _)⟩

private lemma exists_single_inv_Gamma_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ a b : ℝ, |b| ≤ δ →
      ‖(Gamma ((a : ℂ) + (b : ℂ) * I))⁻¹‖ ≤
        M * (((if a < 0 then ⌈-a⌉₊ else 0).factorial : ℝ) /
          ((if 1 ≤ a then ⌊a⌋₊ - 1 else 0).factorial : ℝ)) *
          (3 / 2 : ℝ) ^ (if a < 0 then ⌈-a⌉₊ else 0) := by
  obtain ⟨B₁, hB₁, C₀, hC₀, hstrip⟩ := exists_strip_bounds_Gamma δ
  set J : ℕ := ⌈2 * δ⌉₊
  let M : ℝ := max (max B₁ ((1 + δ) * B₁))
    ((Real.exp (Real.pi * δ) / Real.pi) * C₀ * (1 + δ) ^ J)
  have hM_pos : 0 < M := lt_of_lt_of_le hB₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨M, hM_pos, fun a b hb ↦ ?_⟩
  by_cases ha1 : 1 ≤ a
  · have ha0 : ¬ a < 0 := by linarith
    simp only [ha1, ha0, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    set k : ℕ := ⌊a⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast ha1)
    set p : ℕ := k - 1
    set u : ℝ := a - (k : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one a)
    set s : ℂ := ((1 + u : ℝ) : ℂ) + (b : ℂ) * I
    have hs1 : 1 ≤ s.re := by simp [s]; linarith
    have hs_eq : s + (p : ℂ) = (a : ℂ) + (b : ℂ) * I := by
      have hp_cast : (p : ℝ) = (k : ℝ) - 1 := by dsimp [p]; rw [Nat.cast_sub hk1, Nat.cast_one]
      apply Complex.ext
      · simp [s, u, hp_cast]; ring
      · simp [s]
    have hB : ‖(Gamma s)⁻¹‖ ≤ B₁ := (hstrip s hs1 (by simp [s]; linarith) (by simpa [s] using hb)).1
    rw [← hs_eq]
    calc ‖(Gamma (s + p))⁻¹‖
        ≤ ‖(Gamma s)⁻¹‖ / (p.factorial : ℝ) := norm_inv_Gamma_add_natCast_le hs1 p
      _ ≤ M / (p.factorial : ℝ) := by
          gcongr; exact hB.trans ((le_max_left _ _).trans (le_max_left _ _))
      _ = M * (1 / (p.factorial : ℝ)) := by ring
  · by_cases ha0 : 0 ≤ a
    · have ha_nneg : ¬ a < 0 := not_lt.mpr ha0
      simp only [ha1, ha_nneg, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
        mul_one]
      set z : ℂ := (a : ℂ) + (b : ℂ) * I
      have hz_norm : ‖z‖ ≤ 1 + δ := by
        calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ = a + |b| := by simp [z, abs_of_nonneg ha0]
          _ ≤ 1 + δ := add_le_add (lt_of_not_ge ha1).le hb
      have hB : ‖(Gamma (z + 1))⁻¹‖ ≤ B₁ :=
        (hstrip (z + 1) (by simp [z]; linarith) (by simp [z]; linarith) (by simpa [z] using hb)).1
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z, norm_mul]
      exact (mul_le_mul hz_norm hB (norm_nonneg _) (by positivity)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have ha_neg : a < 0 := lt_of_not_ge ha0
      simp only [ha1, ha_neg, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one]
      set q : ℕ := ⌈-a⌉₊
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (neg_pos.mpr ha_neg)).ne'
      set m : ℕ := q - 1
      have hm1 : m + 1 = q := Nat.sub_add_cancel hq1
      set u : ℝ := a + (q : ℝ)
      have hu0 : 0 ≤ u := by dsimp [u, q]; linarith [Nat.le_ceil (-a)]
      have hu1 : u < 1 := by dsimp [u, q]; linarith [Nat.ceil_lt_add_one (neg_pos.mpr ha_neg).le]
      set z : ℂ := (a : ℂ) + (b : ℂ) * I
      set w : ℂ := ((2 - u : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I
      have hw1 : 1 ≤ w.re := by simp [w]; linarith
      have hw2 : w.re ≤ 2 := by simp [w]; linarith
      have hwi : |w.im| ≤ δ := by simpa [w] using hb
      have h1z : 1 - z = w + (m : ℂ) := by
        have hm_cast : (m : ℝ) = (q : ℝ) - 1 := by dsimp [m]; rw [Nat.cast_sub hq1, Nat.cast_one]
        apply Complex.ext
        · simp [z, w, u, hm_cast]; ring
        · simp [z, w]
      have hsin : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * δ) :=
        norm_sin_pi_mul_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb Real.pi_pos.le))
      have hG1z : ‖Gamma (1 - z)‖ ≤
          C₀ * (q.factorial : ℝ) * ((1 + δ) ^ J * (3 / 2 : ℝ) ^ m) := by
        rw [h1z]
        simpa [hm1] using norm_Gamma_add_natCast_le hδ hw1 hw2 hwi (hstrip w hw1 hw2 hwi).2 m
      have hpow : (3 / 2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ q :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le q 1)
      have hM3 : (Real.exp (Real.pi * δ) / Real.pi) * C₀ * (1 + δ) ^ J ≤ M := le_max_right _ _
      rw [inv_Gamma_eq_sin_div_pi_mul_Gamma_one_sub (by simp [z, ha_neg]), norm_mul, norm_div,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      calc ‖Complex.sin ((Real.pi : ℂ) * z)‖ / Real.pi * ‖Gamma (1 - z)‖
          ≤ (Real.exp (Real.pi * δ) / Real.pi) *
              (C₀ * (q.factorial : ℝ) * ((1 + δ) ^ J * (3 / 2 : ℝ) ^ m)) := by gcongr
        _ ≤ (Real.exp (Real.pi * δ) / Real.pi) *
              (C₀ * (q.factorial : ℝ) * ((1 + δ) ^ J * (3 / 2 : ℝ) ^ q)) := by gcongr
        _ = ((Real.exp (Real.pi * δ) / Real.pi) * C₀ * (1 + δ) ^ J) *
              (q.factorial : ℝ) * (3 / 2 : ℝ) ^ q := by ring
        _ ≤ M * (q.factorial : ℝ) * (3 / 2 : ℝ) ^ q := by gcongr

private lemma balanced_pq_bounds {ι : Type*} [Fintype ι] {δ : ℝ} (a : ι → ℝ)
    (ha : |∑ i, a i| ≤ δ) :
    let p : ι → ℕ := fun i ↦ if 1 ≤ a i then ⌊a i⌋₊ - 1 else 0
    let q : ι → ℕ := fun i ↦ if a i < 0 then ⌈-(a i)⌉₊ else 0
    ∑ i, q i ≤ (∑ i, p i) + (⌈δ⌉₊ + 2 * Fintype.card ι) ∧
      ((∑ i, p i : ℕ) : ℝ) + ((∑ i, q i : ℕ) : ℝ) ≤ (∑ i, |a i|) + (Fintype.card ι : ℝ) := by
  intro p q
  have hqp : ∀ i : ι, (q i : ℝ) - (p i : ℝ) ≤ 2 - a i := fun i ↦ by
    dsimp [p, q]
    by_cases h1 : 1 ≤ a i
    · have h0 : ¬ a i < 0 := by linarith
      simp only [h1, h0, ↓reduceIte, Nat.cast_zero, zero_sub]
      rw [Nat.cast_sub (Nat.le_floor (by exact_mod_cast h1)), Nat.cast_one]
      linarith [Nat.lt_floor_add_one (a i)]
    · by_cases h0 : a i < 0
      · simp only [h1, h0, ↓reduceIte, Nat.cast_zero, sub_zero]
        linarith [Nat.ceil_lt_add_one (neg_pos.mpr h0).le]
      · simp only [h1, h0, ↓reduceIte, Nat.cast_zero, sub_self]; linarith
  have hpq : ∀ i : ι, (p i : ℝ) + (q i : ℝ) ≤ |a i| + 1 := fun i ↦ by
    dsimp [p, q]
    by_cases h1 : 1 ≤ a i
    · have h0 : ¬ a i < 0 := by linarith
      simp only [h1, h0, ↓reduceIte, Nat.cast_zero, add_zero]
      rw [Nat.cast_sub (Nat.le_floor (by exact_mod_cast h1)), Nat.cast_one,
        abs_of_nonneg (by linarith)]
      linarith [Nat.floor_le (by linarith : 0 ≤ a i)]
    · by_cases h0 : a i < 0
      · simp only [h1, h0, ↓reduceIte, Nat.cast_zero, zero_add, abs_of_neg h0]
        linarith [Nat.ceil_lt_add_one (neg_pos.mpr h0).le]
      · simp only [h1, h0, ↓reduceIte, Nat.cast_zero, add_zero]; linarith [abs_nonneg (a i)]
  constructor
  · have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hqp i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have hreal : ((∑ i, q i : ℕ) : ℝ) ≤ (((∑ i, p i) + (⌈δ⌉₊ + 2 * Fintype.card ι) : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      linarith [(neg_le_abs _).trans ha, Nat.le_ceil δ]
    exact_mod_cast hreal
  · have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpq i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_sum] at hsum ⊢
    exact hsum

/-- **Balanced reciprocal Gamma product bound**: on any finite nonempty index type `ι` and any
`δ > 0`, there exists a constant `A > 0` such that for all `a, b : ι → ℝ` with `|∑ i, a i| ≤ δ`
and `∑ i, |b i| ≤ δ`, the product `∏ i, (Γ(a i + b i * I))⁻¹` has norm at most
`A * (4 * Fintype.card ι) ^ (∑ i, |a i|)`. -/
theorem norm_prod_inv_Gamma_le {ι : Type*} [Fintype ι] [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ A > 0, ∀ (a b : ι → ℝ), |∑ i, a i| ≤ δ → ∑ i, |b i| ≤ δ →
      ‖∏ i, (Complex.Gamma ((a i : ℂ) + (b i : ℂ) * Complex.I))⁻¹‖ ≤
        A * ((4 * (Fintype.card ι : ℝ)) ^ (∑ i, |a i|)) := by
  set n : ℕ := Fintype.card ι
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  obtain ⟨M, hM, hsingle⟩ := exists_single_inv_Gamma_bound hδ
  set D : ℕ := ⌈δ⌉₊ + 2 * n
  obtain ⟨CD, hCD, hpowD⟩ := exists_pow_le_mul_three_halves_pow D
  let A : ℝ := M ^ n * max CD 1 * (4 * (n : ℝ)) ^ n
  have hCD1_pos : (0 : ℝ) < max CD 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨A, by positivity, fun a b ha hb ↦ ?_⟩
  let p : ι → ℕ := fun i ↦ if 1 ≤ a i then ⌊a i⌋₊ - 1 else 0
  let q : ι → ℕ := fun i ↦ if a i < 0 then ⌈-(a i)⌉₊ else 0
  set P : ℕ := ∑ i, p i
  set Q : ℕ := ∑ i, q i
  obtain ⟨hQ_le_PD, hPQ_bound⟩ := balanced_pq_bounds a ha
  change Q ≤ P + D at hQ_le_PD
  change (P : ℝ) + (Q : ℝ) ≤ (∑ i, |a i|) + (n : ℝ) at hPQ_bound
  have hprod_bound :
      ‖∏ i, (Gamma ((a i : ℂ) + (b i : ℂ) * I))⁻¹‖ ≤
        M ^ n * ((∏ i, ((q i).factorial : ℝ)) / (∏ i, ((p i).factorial : ℝ))) *
          (3 / 2 : ℝ) ^ Q := by
    rw [norm_prod]
    calc ∏ i, ‖(Gamma ((a i : ℂ) + (b i : ℂ) * I))⁻¹‖
        ≤ ∏ i, (M * (((q i).factorial : ℝ) / ((p i).factorial : ℝ)) * (3 / 2 : ℝ) ^ (q i)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hsingle (a i) (b i)
            ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ i)).trans hb)
      _ = M ^ n * ((∏ i, ((q i).factorial : ℝ)) / (∏ i, ((p i).factorial : ℝ))) *
            (3 / 2 : ℝ) ^ Q := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hq_div_le : (∏ i, ((q i).factorial : ℝ)) / (Q.factorial : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (by exact_mod_cast prod_factorial_le_factorial_sum Finset.univ q)
  have hp_prod : (P.factorial : ℝ) / ∏ i, ((p i).factorial : ℝ) ≤ (n : ℝ) ^ P := by
    rw [div_le_iff₀ (Finset.prod_pos fun _ _ ↦ by positivity)]
    simpa [n, P] using (Nat.cast_le (α := ℝ)).mpr
      (factorial_sum_le_card_pow_mul_prod_factorial Finset.univ p)
  have hQP_ratio : (Q.factorial : ℝ) / (P.factorial : ℝ) ≤ max CD 1 * (3 / 2 : ℝ) ^ Q := by
    by_cases hPQ : P ≤ Q
    · by_cases hQ0 : Q = 0
      · have hP0 : P = 0 := Nat.eq_zero_of_le_zero (hQ0 ▸ hPQ)
        rw [hQ0, hP0]; simp
      · have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
        calc (Q.factorial : ℝ) / (P.factorial : ℝ)
            ≤ (Q : ℝ) ^ (Q - P) := factorial_div_factorial_le_pow hPQ
          _ ≤ (Q : ℝ) ^ D := pow_le_pow_right₀ hQ1 (Nat.sub_le_of_le_add (by omega))
          _ ≤ CD * (3 / 2 : ℝ) ^ Q := hpowD Q
          _ ≤ max CD 1 * (3 / 2 : ℝ) ^ Q := by gcongr; exact le_max_left _ _
    · have h1 : (Q.factorial : ℝ) / (P.factorial : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_le (Nat.le_of_not_ge hPQ))
      nlinarith [le_max_right CD 1, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := Q)]
  have hbase : (3 / 2 : ℝ) ^ Q * (3 / 2 : ℝ) ^ Q * (n : ℝ) ^ P ≤ (4 * (n : ℝ)) ^ (P + Q) := by
    rw [show (3 / 2 : ℝ) ^ Q * (3 / 2 : ℝ) ^ Q = (9 / 4 : ℝ) ^ Q by rw [← mul_pow]; norm_num,
      pow_add, mul_comm ((4 * (n : ℝ)) ^ P)]
    exact mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith : (9 / 4 : ℝ) ≤ 4 * (n : ℝ)) Q)
      (pow_le_pow_left₀ (by positivity) (by linarith : (n : ℝ) ≤ 4 * (n : ℝ)) P)
      (by positivity) (by positivity)
  have hrpow : ((4 * (n : ℝ)) ^ (P + Q) : ℝ) ≤
      (4 * (n : ℝ)) ^ n * (4 * (n : ℝ)) ^ (∑ i, |a i|) := by
    rw [← Real.rpow_natCast (4 * (n : ℝ)) (P + Q), ← Real.rpow_natCast (4 * (n : ℝ)) n,
      ← Real.rpow_add (by positivity), Nat.cast_add, add_comm (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hPQ_bound
  have hdecomp :
      (∏ i, ((q i).factorial : ℝ)) / (∏ i, ((p i).factorial : ℝ)) =
        ((∏ i, ((q i).factorial : ℝ)) / (Q.factorial : ℝ)) *
        ((Q.factorial : ℝ) / (P.factorial : ℝ)) *
        ((P.factorial : ℝ) / (∏ i, ((p i).factorial : ℝ))) := by
    have hQpos : (Q.factorial : ℝ) ≠ 0 := by positivity
    have hPpos : (P.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hQpos, hPpos]
  calc ‖∏ i, (Gamma ((a i : ℂ) + (b i : ℂ) * I))⁻¹‖
      ≤ M ^ n * (((∏ i, ((q i).factorial : ℝ)) / (Q.factorial : ℝ)) *
          ((Q.factorial : ℝ) / (P.factorial : ℝ)) *
          ((P.factorial : ℝ) / (∏ i, ((p i).factorial : ℝ)))) * (3 / 2 : ℝ) ^ Q := by
        rw [← hdecomp]; exact hprod_bound
    _ ≤ M ^ n * (1 * (max CD 1 * (3 / 2 : ℝ) ^ Q) * (n : ℝ) ^ P) * (3 / 2 : ℝ) ^ Q := by
        have hpos1 : 0 ≤ (∏ i, ((q i).factorial : ℝ)) / (Q.factorial : ℝ) := by positivity
        have hpos2 : 0 ≤ (Q.factorial : ℝ) / (P.factorial : ℝ) := by positivity
        have hpos3 : 0 ≤ (P.factorial : ℝ) / (∏ i, ((p i).factorial : ℝ)) := by positivity
        gcongr
    _ = M ^ n * max CD 1 * ((3 / 2 : ℝ) ^ Q * (3 / 2 : ℝ) ^ Q * (n : ℝ) ^ P) := by ring
    _ ≤ M ^ n * max CD 1 * (4 * (n : ℝ)) ^ (P + Q) := by gcongr
    _ ≤ M ^ n * max CD 1 * ((4 * (n : ℝ)) ^ n * (4 * (n : ℝ)) ^ (∑ i, |a i|)) := by gcongr
    _ = A * (4 * (n : ℝ)) ^ (∑ i, |a i|) := by simp [A]; ring

end BalancedProduct

/-! ### Formal Power Series for Reciprocal Gamma and Gamma -/

section FormalPowerSeries

private lemma taylorSeries_eq_mk_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    TauCeti.taylorSeries f 0 =
      PowerSeries.mk fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  ext k
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_mk]

private lemma analyticAt_inv_Gamma_add (a : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (Gamma (a + z))⁻¹) 0 :=
  (differentiable_one_div_Gamma.comp (differentiable_const a |>.add differentiable_id)).analyticAt 0

private lemma analyticAt_Gamma_add {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    AnalyticAt ℂ (fun z : ℂ ↦ Gamma (a + z)) 0 := by
  have h1 : AnalyticAt ℂ Gamma (a + 0) := by rw [add_zero]; exact analyticAt_Gamma ha
  exact h1.comp ((analyticAt_const (v := a)).add analyticAt_id)

private lemma analyticAt_exp_mul (c : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (c * z)) 0 :=
  (Complex.differentiable_exp.comp (differentiable_const c |>.mul differentiable_id)).analyticAt 0

private lemma analyticAt_comp_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ f (c * z)) 0 :=
  hf.comp_of_eq ((analyticAt_const (v := c)).mul analyticAt_id) (mul_zero c)

private lemma iterate_dslope_comp_mul (c : ℂ) :
    ∀ (n : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
      (Function.swap dslope 0)^[n] (fun z : ℂ ↦ f (c * z)) =
        fun z ↦ c ^ n * (Function.swap dslope 0)^[n] f (c * z) := by
  intro n
  induction n with
  | zero => intro f _; ext z; simp
  | succ n ih =>
    intro f hf
    have hstep : dslope (fun z : ℂ ↦ f (c * z)) 0 = fun z ↦ c * dslope f 0 (c * z) := by
      ext z
      by_cases hz : z = 0
      · subst hz
        rw [dslope_same, mul_zero, dslope_same]
        have h0 : HasDerivAt f (deriv f (c * 0)) (c * 0) := by
          rw [mul_zero]; exact hf.differentiableAt.hasDerivAt
        have hcomp : HasDerivAt (fun w : ℂ ↦ f (c * w)) (deriv f (c * 0) * c) 0 := by
          simpa [Function.comp_def] using h0.comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul c)
        rw [hcomp.deriv, mul_zero, mul_comm]
      · by_cases hc : c = 0
        · subst hc; simp [dslope_of_ne _ hz, slope_def_field]
        · rw [dslope_of_ne _ hz, dslope_of_ne _ (mul_ne_zero hc hz),
            slope_def_field, slope_def_field, mul_zero, sub_zero, sub_zero]
          field_simp [hc, hz]
    have hconst : ∀ (g : ℂ → ℂ) (k : ℕ),
        (Function.swap dslope 0)^[k] (fun z ↦ c * g z) =
          fun z ↦ c * (Function.swap dslope 0)^[k] g z := by
      intro g k
      induction k generalizing g with
      | zero => simp
      | succ k ihk =>
        have hd_mul : dslope (fun z : ℂ ↦ c * g z) 0 = fun z ↦ c * dslope g 0 z := by
          ext z
          by_cases hz : z = 0
          · subst hz; rw [dslope_same, dslope_same, deriv_const_mul_field']
          · rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_field, slope_def_field]; ring
        rw [Function.iterate_succ_apply, show Function.swap dslope 0 (fun z ↦ c * g z) =
          fun z ↦ c * dslope g 0 z from hd_mul, ihk (dslope g 0), Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply, show Function.swap dslope 0 (fun z ↦ f (c * z)) =
      fun z ↦ c * dslope f 0 (c * z) from hstep, hconst (fun z ↦ dslope f 0 (c * z)) n,
      ih (dslope f 0) (hf.dslope 0)]
    ext z
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]

private lemma rescale_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    PowerSeries.rescale c (TauCeti.taylorSeries f 0) =
      TauCeti.taylorSeries (fun z : ℂ ↦ f (c * z)) 0 := by
  ext n
  rw [PowerSeries.coeff_rescale, TauCeti.coeff_taylorSeries, TauCeti.coeff_taylorSeries,
    iterate_dslope_comp_mul c n f hf]
  simp

private lemma taylorSeries_exp_mul (c : ℂ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ Complex.exp (c * z)) 0 =
      PowerSeries.rescale c (PowerSeries.exp ℂ) := by
  rw [taylorSeries_eq_mk_iteratedDeriv (analyticAt_exp_mul c)]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    iteratedDeriv_comp_const_mul Complex.contDiff_exp c, iteratedDeriv_eq_iterate,
    Complex.iter_deriv_exp]
  simp [div_eq_mul_inv]

private lemma taylorSeries_one_sub_const_mul_exp (a c : ℂ) :
    1 - PowerSeries.C a * PowerSeries.rescale c (PowerSeries.exp ℂ) =
      TauCeti.taylorSeries (fun z : ℂ ↦ 1 - a * Complex.exp (c * z)) 0 := by
  have he : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (c * z)) 0 := analyticAt_exp_mul c
  have h1 : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
  have ha : AnalyticAt ℂ (fun _ : ℂ ↦ -a) 0 := analyticAt_const
  have heq : (fun z : ℂ ↦ 1 - a * Complex.exp (c * z)) =
      (fun _ : ℂ ↦ (1 : ℂ)) + (fun _ : ℂ ↦ -a) * (fun z : ℂ ↦ Complex.exp (c * z)) := by
    ext z; simp [sub_eq_add_neg]
  rw [heq, TauCeti.taylorSeries_add h1 (ha.mul he), TauCeti.taylorSeries_mul ha he,
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, taylorSeries_exp_mul c, map_one,
    map_neg, neg_mul, sub_eq_add_neg]

/-- The formal Taylor power series of `z ↦ (Complex.Gamma (a + z))⁻¹` at `0`. -/
noncomputable def invGammaPowerSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦
    iteratedDeriv k (fun z : ℂ ↦ (Complex.Gamma (a + z))⁻¹) 0 / (k.factorial : ℂ)

/-- Definitional expansion of `Complex.invGammaPowerSeries`. -/
theorem invGammaPowerSeries_def (a : ℂ) :
    invGammaPowerSeries a =
      PowerSeries.mk fun k ↦
        iteratedDeriv k (fun z : ℂ ↦ (Complex.Gamma (a + z))⁻¹) 0 / (k.factorial : ℂ) := by
  rfl

@[simp]
theorem coeff_invGammaPowerSeries (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (invGammaPowerSeries a) =
      iteratedDeriv k (fun z : ℂ ↦ (Complex.Gamma (a + z))⁻¹) 0 / (k.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_invGammaPowerSeries (a : ℂ) :
    PowerSeries.constantCoeff (invGammaPowerSeries a) = (Complex.Gamma a)⁻¹ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invGammaPowerSeries]
  simp

private lemma invGammaPowerSeries_eq_taylorSeries (a : ℂ) :
    invGammaPowerSeries a = TauCeti.taylorSeries (fun z : ℂ ↦ (Complex.Gamma (a + z))⁻¹) 0 := by
  rw [invGammaPowerSeries_def, taylorSeries_eq_mk_iteratedDeriv (analyticAt_inv_Gamma_add a)]

/-- The entire function `z ↦ (Complex.Gamma (a + z))⁻¹` has formal power series
`invGammaPowerSeries a` at `0`. -/
theorem hasFPowerSeriesAt_inv_Gamma (a : ℂ) :
    HasFPowerSeriesAt (fun z : ℂ ↦ (Complex.Gamma (a + z))⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ PowerSeries.coeff k (invGammaPowerSeries a))) 0 := by
  simpa only [coeff_invGammaPowerSeries] using (analyticAt_inv_Gamma_add a).hasFPowerSeriesAt

/-- Formal power series functional equation for `1 / Γ`:
`(a + X) * invGammaPowerSeries (a + 1) = invGammaPowerSeries a` for every `a : ℂ`. -/
theorem mul_invGammaPowerSeries_add_one (a : ℂ) :
    (PowerSeries.C a + PowerSeries.X) * invGammaPowerSeries (a + 1) = invGammaPowerSeries a := by
  rw [invGammaPowerSeries_eq_taylorSeries, invGammaPowerSeries_eq_taylorSeries]
  have hlin : TauCeti.taylorSeries (fun z : ℂ ↦ a + z) 0 = PowerSeries.C a + PowerSeries.X := by
    have heq : (fun z : ℂ ↦ a + z) = (fun _ : ℂ ↦ a) + (fun z : ℂ ↦ z - 0) := by ext z; simp
    rw [heq, TauCeti.taylorSeries_add analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ a + z) 0 := (analyticAt_const (v := a)).add analyticAt_id
  rw [← hlin, ← TauCeti.taylorSeries_mul hana (analyticAt_inv_Gamma_add (a + 1))]
  refine TauCeti.taylorSeries_congr (Eventually.of_forall fun z ↦ ?_)
  change (a + z) * (Gamma (a + 1 + z))⁻¹ = (Gamma (a + z))⁻¹
  rw [show a + 1 + z = (a + z) + 1 by ring, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]

/-- The shifted formal power series obtained by dividing `invGammaPowerSeries m` by `X`,
removing the simple zero of `(Complex.Gamma (m + z))⁻¹` at nonpositive integers `m ≤ 0`. -/
noncomputable def invGammaDivXPowerSeries (m : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (invGammaPowerSeries (m : ℂ))

/-- Definitional expansion of `Complex.invGammaDivXPowerSeries`. -/
theorem invGammaDivXPowerSeries_def (m : ℤ) :
    invGammaDivXPowerSeries m =
      PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (invGammaPowerSeries (m : ℂ)) := by
  rfl

@[simp]
theorem coeff_invGammaDivXPowerSeries (m : ℤ) (k : ℕ) :
    PowerSeries.coeff k (invGammaDivXPowerSeries m) =
      PowerSeries.coeff (k + 1) (invGammaPowerSeries (m : ℂ)) :=
  PowerSeries.coeff_mk _ _

/-- For every nonpositive integer `m ≤ 0`,
`X * invGammaDivXPowerSeries m = invGammaPowerSeries m`. -/
theorem X_mul_invGammaDivXPowerSeries {m : ℤ} (hm : m ≤ 0) :
    PowerSeries.X * invGammaDivXPowerSeries m = invGammaPowerSeries (m : ℂ) := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_invGammaPowerSeries]
    set n : ℕ := (-m).toNat
    have hmn : (m : ℂ) = -(n : ℂ) := by
      have h1 : (n : ℤ) = -m := Int.toNat_of_nonneg (neg_nonneg.mpr hm)
      have h2 : (m : ℤ) = -(n : ℤ) := by omega
      exact_mod_cast h2
    rw [hmn, Gamma_neg_nat_eq_zero, inv_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_invGammaDivXPowerSeries]

/-- At `m = 0`, removing the factor `X` from `invGammaPowerSeries 0` recovers
`invGammaPowerSeries 1`. -/
theorem invGammaDivXPowerSeries_zero :
    invGammaDivXPowerSeries 0 = invGammaPowerSeries 1 := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ))
  have h1 := X_mul_invGammaDivXPowerSeries (le_refl 0)
  have h2 := mul_invGammaPowerSeries_add_one 0
  simp only [Int.cast_zero, map_zero, zero_add] at h1 h2
  rw [h1, h2]

/-- Functional recurrence for `invGammaDivXPowerSeries` on negative integers:
for `m < 0`, `(m + X) * invGammaDivXPowerSeries (m + 1) = invGammaDivXPowerSeries m`. -/
theorem mul_invGammaDivXPowerSeries_add_one {m : ℤ} (hm : m < 0) :
    (PowerSeries.C (m : ℂ) + PowerSeries.X) * invGammaDivXPowerSeries (m + 1) =
      invGammaDivXPowerSeries m := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ))
  calc PowerSeries.X *
        ((PowerSeries.C (m : ℂ) + PowerSeries.X) * invGammaDivXPowerSeries (m + 1))
      = (PowerSeries.C (m : ℂ) + PowerSeries.X) *
          (PowerSeries.X * invGammaDivXPowerSeries (m + 1)) := by ring
    _ = (PowerSeries.C (m : ℂ) + PowerSeries.X) *
          invGammaPowerSeries (((m + 1 : ℤ) : ℂ)) := by
        rw [X_mul_invGammaDivXPowerSeries (Int.add_one_le_iff.mpr hm)]
    _ = (PowerSeries.C (m : ℂ) + PowerSeries.X) * invGammaPowerSeries ((m : ℂ) + 1) := by
        push_cast; rfl
    _ = invGammaPowerSeries (m : ℂ) := mul_invGammaPowerSeries_add_one (m : ℂ)
    _ = PowerSeries.X * invGammaDivXPowerSeries m :=
        (X_mul_invGammaDivXPowerSeries hm.le).symm

/-- At a nonpositive integer `-n`, the constant coefficient of `invGammaDivXPowerSeries (-n)` is
`(-1)^n * n!`. -/
@[simp]
theorem constantCoeff_invGammaDivXPowerSeries_neg_nat (n : ℕ) :
    PowerSeries.constantCoeff (invGammaDivXPowerSeries (-(n : ℤ))) =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invGammaDivXPowerSeries,
    coeff_invGammaPowerSeries, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one]
  have hcomp : HasDerivAt (fun z : ℂ ↦ (Gamma (-(n : ℂ) + z))⁻¹)
      ((-1 : ℂ) ^ n * (n.factorial : ℂ)) 0 := by
    have h0 : HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) ((-1 : ℂ) ^ n * (n.factorial : ℂ))
        (-(n : ℂ) + id (0 : ℂ)) := by simpa using hasDerivAt_inv_Gamma_neg_nat n
    simpa [Function.comp_def] using h0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add (-(n : ℂ)))
  simpa using hcomp.deriv

/-- The formal Taylor power series of `z ↦ Complex.Gamma (a + z)` at `0`. -/
noncomputable def gammaPowerSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦
    iteratedDeriv k (fun z : ℂ ↦ Complex.Gamma (a + z)) 0 / (k.factorial : ℂ)

/-- Definitional expansion of `Complex.gammaPowerSeries`. -/
theorem gammaPowerSeries_def (a : ℂ) :
    gammaPowerSeries a =
      PowerSeries.mk fun k ↦
        iteratedDeriv k (fun z : ℂ ↦ Complex.Gamma (a + z)) 0 / (k.factorial : ℂ) := by
  rfl

@[simp]
theorem coeff_gammaPowerSeries (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (gammaPowerSeries a) =
      iteratedDeriv k (fun z : ℂ ↦ Complex.Gamma (a + z)) 0 / (k.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_gammaPowerSeries (a : ℂ) :
    PowerSeries.constantCoeff (gammaPowerSeries a) = Complex.Gamma a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gammaPowerSeries]
  simp

private lemma gammaPowerSeries_eq_taylorSeries {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    gammaPowerSeries a = TauCeti.taylorSeries (fun z : ℂ ↦ Complex.Gamma (a + z)) 0 := by
  rw [gammaPowerSeries_def, taylorSeries_eq_mk_iteratedDeriv (analyticAt_Gamma_add ha)]

/-- Away from the poles `-ℕ`, `gammaPowerSeries a` is a left inverse of `invGammaPowerSeries a`. -/
theorem gammaPowerSeries_mul_invGammaPowerSeries {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    gammaPowerSeries a * invGammaPowerSeries a = 1 := by
  rw [gammaPowerSeries_eq_taylorSeries ha, invGammaPowerSeries_eq_taylorSeries,
    ← TauCeti.taylorSeries_mul (analyticAt_Gamma_add ha) (analyticAt_inv_Gamma_add a)]
  have hne : ∀ᶠ z : ℂ in 𝓝 0, Gamma (a + z) ≠ 0 :=
    (analyticAt_Gamma_add ha).continuousAt.eventually_ne (by simpa using Gamma_ne_zero ha)
  have hcongr : (fun z : ℂ ↦ Gamma (a + z)) * (fun z : ℂ ↦ (Gamma (a + z))⁻¹) =ᶠ[𝓝 0]
      fun _ : ℂ ↦ (1 : ℂ) := by
    filter_upwards [hne] with z hz; simp [mul_inv_cancel₀ hz]
  rw [TauCeti.taylorSeries_congr hcongr, TauCeti.taylorSeries_const, map_one]

/-- Away from the poles `-ℕ`, `invGammaPowerSeries a` is a left inverse of `gammaPowerSeries a`. -/
theorem invGammaPowerSeries_mul_gammaPowerSeries {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    invGammaPowerSeries a * gammaPowerSeries a = 1 := by
  rw [mul_comm, gammaPowerSeries_mul_invGammaPowerSeries ha]

/-- Away from the poles `-ℕ`, `gammaPowerSeries a` is a unit in `PowerSeries ℂ`. -/
theorem isUnit_gammaPowerSeries {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    IsUnit (gammaPowerSeries a) :=
  isUnit_iff_exists_inv.mpr ⟨invGammaPowerSeries a, gammaPowerSeries_mul_invGammaPowerSeries ha⟩

/-- Away from the poles `-ℕ`, `invGammaPowerSeries a` is a unit in `PowerSeries ℂ`. -/
theorem isUnit_invGammaPowerSeries {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    IsUnit (invGammaPowerSeries a) :=
  isUnit_iff_exists_inv.mpr ⟨gammaPowerSeries a, invGammaPowerSeries_mul_gammaPowerSeries ha⟩

end FormalPowerSeries

/-! ### Exact Formal Power Series Euler Reflection and Todd Identities -/

section ReflectionAndTodd

private lemma real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [ofReal_re, neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma sin_pi_sub_factor (γ z : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (γ + -((2 * (Real.pi : ℂ) * I)⁻¹) * z)) =
      Complex.exp (-(↑Real.pi * I * γ)) * Complex.exp ((1 / 2 : ℂ) * z) *
        (1 - Complex.exp (2 * ↑Real.pi * I * γ) * Complex.exp ((-1 : ℂ) * z)) * I / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpos : Complex.exp ((Real.pi : ℂ) * (γ + -((2 * (Real.pi : ℂ) * I)⁻¹) * z) * I) =
      Complex.exp (↑Real.pi * I * γ) * Complex.exp (-(1 / 2 : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hpi, Complex.I_ne_zero]
  have hneg : Complex.exp (-((Real.pi : ℂ) * (γ + -((2 * (Real.pi : ℂ) * I)⁻¹) * z)) * I) =
      Complex.exp (-(↑Real.pi * I * γ)) * Complex.exp ((1 / 2 : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hpi, Complex.I_ne_zero]; ring
  have h3 : Complex.exp (-(↑Real.pi * I * γ)) * Complex.exp (2 * ↑Real.pi * I * γ) =
      Complex.exp (↑Real.pi * I * γ) := by rw [← Complex.exp_add]; congr 1; ring
  have h4 : Complex.exp ((1 / 2 : ℂ) * z) * Complex.exp ((-1 : ℂ) * z) =
      Complex.exp (-(1 / 2 : ℂ) * z) := by rw [← Complex.exp_add]; congr 1; ring
  rw [Complex.sin, hpos, hneg]
  congr 2
  rw [← h3, ← h4]
  ring

/-- **Formal power series Euler reflection formula**: for `γ ∈ (0, 1)`, rescaling
`gammaPowerSeries γ` by `-(2πi)⁻¹` and `gammaPowerSeries (1 - γ)` by `(2πi)⁻¹` gives an exact
identity in `PowerSeries ℂ` with the twisted exponential factor
`1 - exp(2πiγ) * exp(-X)`. -/
theorem gammaPowerSeries_reflection {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹)) (gammaPowerSeries (γ : ℂ)) *
      PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹) (gammaPowerSeries ((1 - γ : ℝ) : ℂ)) *
      (1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * (γ : ℂ))) *
        PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) =
      PowerSeries.C (-2 * ↑Real.pi * Complex.I * Complex.exp (↑Real.pi * Complex.I * (γ : ℂ))) *
        PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) := by
  set c : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  have hγ_np : ∀ m : ℕ, (γ : ℂ) ≠ -(m : ℂ) := real_ne_neg_nat_of_pos hγ0
  have h1γ_np : ∀ m : ℕ, ((1 - γ : ℝ) : ℂ) ≠ -(m : ℂ) :=
    real_ne_neg_nat_of_pos (sub_pos.mpr hγ1)
  have hf1 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma ((γ : ℂ) + z)) 0 := analyticAt_Gamma_add hγ_np
  have hf2 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (((1 - γ : ℝ) : ℂ) + z)) 0 :=
    analyticAt_Gamma_add h1γ_np
  have hg1 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma ((γ : ℂ) + (-c) * z)) 0 := analyticAt_comp_mul hf1 (-c)
  have hg2 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (((1 - γ : ℝ) : ℂ) + c * z)) 0 :=
    analyticAt_comp_mul hf2 c
  have htw_ana : AnalyticAt ℂ
      (fun z : ℂ ↦ 1 - Complex.exp (2 * ↑Real.pi * I * (γ : ℂ)) * Complex.exp ((-1 : ℂ) * z)) 0 :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_exp_mul (-1 : ℂ)))
  have hrhs_ser :
      PowerSeries.C (-2 * ↑Real.pi * I * Complex.exp (↑Real.pi * I * (γ : ℂ))) *
        PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) =
      TauCeti.taylorSeries
        (fun z : ℂ ↦ (-2 * ↑Real.pi * I * Complex.exp (↑Real.pi * I * (γ : ℂ))) *
          Complex.exp (-(1 / 2 : ℂ) * z)) 0 := by
    rw [← taylorSeries_exp_mul (-(1 / 2 : ℂ)), ← TauCeti.taylorSeries_const (a := (0 : ℂ))
        (-2 * ↑Real.pi * I * Complex.exp (↑Real.pi * I * (γ : ℂ))),
      ← TauCeti.taylorSeries_mul analyticAt_const (analyticAt_exp_mul (-(1 / 2 : ℂ)))]
    rfl
  rw [gammaPowerSeries_eq_taylorSeries hγ_np, gammaPowerSeries_eq_taylorSeries h1γ_np,
    rescale_taylorSeries hf1 (-c), rescale_taylorSeries hf2 c,
    taylorSeries_one_sub_const_mul_exp (Complex.exp (2 * ↑Real.pi * I * (γ : ℂ))) (-1 : ℂ),
    hrhs_ser, ← TauCeti.taylorSeries_mul hg1 hg2, ← TauCeti.taylorSeries_mul (hg1.mul hg2) htw_ana]
  have hsin0 : Complex.sin ((Real.pi : ℂ) * (γ : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hγ0) (by nlinarith [Real.pi_pos])).ne'
  have hsin_ev : ∀ᶠ z : ℂ in 𝓝 0, Complex.sin ((Real.pi : ℂ) * ((γ : ℂ) + (-c) * z)) ≠ 0 :=
    (Complex.continuous_sin.comp (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)))).continuousAt.eventually_ne
      (by simpa using hsin0)
  refine TauCeti.taylorSeries_congr ?_
  filter_upwards [hsin_ev] with z hz
  change Gamma ((γ : ℂ) + (-c) * z) * Gamma (((1 - γ : ℝ) : ℂ) + c * z) *
      (1 - Complex.exp (2 * ↑Real.pi * I * (γ : ℂ)) * Complex.exp ((-1 : ℂ) * z)) =
    (-2 * ↑Real.pi * I * Complex.exp (↑Real.pi * I * (γ : ℂ))) *
      Complex.exp (-(1 / 2 : ℂ) * z)
  rw [show ((1 - γ : ℝ) : ℂ) + c * z = 1 - ((γ : ℂ) + (-c) * z) by push_cast; ring,
    Gamma_mul_Gamma_one_sub, div_mul_eq_mul_div, div_eq_iff hz, sin_pi_sub_factor (γ : ℂ) z]
  have h1 : Complex.exp (-(↑Real.pi * I * (γ : ℂ))) * Complex.exp (↑Real.pi * I * (γ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : Complex.exp ((1 / 2 : ℂ) * z) * Complex.exp (-(1 / 2 : ℂ) * z) = 1 := by
    rw [← Complex.exp_add, show (1 / 2 : ℂ) * z + -(1 / 2 : ℂ) * z = 0 by ring, Complex.exp_zero]
  have hI2 : I * I = -1 := Complex.I_mul_I
  calc (Real.pi : ℂ) *
        (1 - Complex.exp (2 * ↑Real.pi * I * (γ : ℂ)) * Complex.exp ((-1 : ℂ) * z))
      = (Real.pi : ℂ) *
          (Complex.exp (-(↑Real.pi * I * (γ : ℂ))) * Complex.exp (↑Real.pi * I * (γ : ℂ))) *
          (Complex.exp ((1 / 2 : ℂ) * z) * Complex.exp (-(1 / 2 : ℂ) * z)) *
          (1 - Complex.exp (2 * ↑Real.pi * I * (γ : ℂ)) * Complex.exp ((-1 : ℂ) * z)) *
          (-(I * I)) := by rw [h1, h2, hI2]; ring
    _ = _ := by ring

/-- For `γ ∈ (0, 1)`, the twisted exponential factor `1 - exp(2πiγ) * exp(-X)` is a unit in
`PowerSeries ℂ`. -/
theorem isUnit_one_sub_exp_twist {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsUnit (1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * (γ : ℂ))) *
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_rescale, PowerSeries.constantCoeff_exp, mul_one]
  refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ ?_)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h.symm
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  have hγn : γ = (n : ℝ) := by
    have hEq : (γ : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI (by rw [hn, mul_comm])
    have hre := congrArg Complex.re hEq
    simpa using hre
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (hγn ▸ hγ0)
  have hn1 : n < (1 : ℤ) := by exact_mod_cast (hγn ▸ hγ1)
  omega

/-- **Gamma–Todd power series identity**: rescaling `gammaPowerSeries 1` by `-(2πi)⁻¹` and
`(2πi)⁻¹` produces `exp(-X / 2) * Td(X)`, where `Td(X) = bernoulli'PowerSeries ℂ`. -/
theorem gammaPowerSeries_one_mul_eq_todd :
    PowerSeries.rescale (-((2 * ↑Real.pi * Complex.I)⁻¹)) (gammaPowerSeries 1) *
      PowerSeries.rescale ((2 * ↑Real.pi * Complex.I)⁻¹) (gammaPowerSeries 1) =
      PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) * bernoulli'PowerSeries ℂ := by
  set c : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  have h1_np : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := real_ne_neg_nat_of_pos one_pos
  have hf1 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (1 + z)) 0 := analyticAt_Gamma_add h1_np
  have hg1 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (1 + (-c) * z)) 0 := analyticAt_comp_mul hf1 (-c)
  have hg2 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (1 + c * z)) 0 := analyticAt_comp_mul hf1 c
  have hsub_ana : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp ((-1 : ℂ) * z)) 0 :=
    analyticAt_const.sub (analyticAt_exp_mul (-1 : ℂ))
  have hsub_ser :
      1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) =
        TauCeti.taylorSeries (fun z : ℂ ↦ 1 - Complex.exp ((-1 : ℂ) * z)) 0 := by
    simpa using taylorSeries_one_sub_const_mul_exp (1 : ℂ) (-1 : ℂ)
  have hrhs_ser :
      PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) * PowerSeries.X =
        TauCeti.taylorSeries (fun z : ℂ ↦ Complex.exp (-(1 / 2 : ℂ) * z) * (z - 0)) 0 := by
    have hsub0 : AnalyticAt ℂ (fun z : ℂ ↦ z - (0 : ℂ)) 0 := analyticAt_id.sub analyticAt_const
    rw [← taylorSeries_exp_mul (-(1 / 2 : ℂ)),
      ← TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ)),
      ← TauCeti.taylorSeries_mul (analyticAt_exp_mul (-(1 / 2 : ℂ))) hsub0]
    rfl
  have hkey :
      PowerSeries.rescale (-c) (gammaPowerSeries 1) *
        PowerSeries.rescale c (gammaPowerSeries 1) *
        (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) =
      PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) * PowerSeries.X := by
    rw [gammaPowerSeries_eq_taylorSeries h1_np, rescale_taylorSeries hf1 (-c),
      rescale_taylorSeries hf1 c, hsub_ser, hrhs_ser,
      ← TauCeti.taylorSeries_mul hg1 hg2, ← TauCeti.taylorSeries_mul (hg1.mul hg2) hsub_ana]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc_ne : c ≠ 0 := inv_ne_zero (by simp [hpi, Complex.I_ne_zero])
    have hball : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < Real.pi := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
      simpa [Metric.mem_ball] using hz
    refine TauCeti.taylorSeries_congr ?_
    filter_upwards [hball] with z hz
    change Gamma (1 + (-c) * z) * Gamma (1 + c * z) * (1 - Complex.exp ((-1 : ℂ) * z)) =
      Complex.exp (-(1 / 2 : ℂ) * z) * (z - 0)
    rw [sub_zero]
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hcz : c * z ≠ 0 := mul_ne_zero hc_ne hz0
      have hsin_fac :
          Complex.sin ((Real.pi : ℂ) * (c * z)) =
            -(Complex.exp ((1 / 2 : ℂ) * z) * (1 - Complex.exp ((-1 : ℂ) * z)) * I / 2) := by
        have h0 := sin_pi_sub_factor (0 : ℂ) z
        rw [zero_add, neg_mul, mul_neg, Complex.sin_neg, mul_zero, neg_zero, Complex.exp_zero,
          one_mul, mul_zero, Complex.exp_zero, one_mul] at h0
        exact neg_eq_iff_eq_neg.mp (by simpa [c] using h0)
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * (c * z)) ≠ 0 := by
        rw [hsin_fac]
        intro h0
        have h1e : 1 - Complex.exp ((-1 : ℂ) * z) = 0 := by
          have : Complex.exp ((1 / 2 : ℂ) * z) * (1 - Complex.exp ((-1 : ℂ) * z)) * I = 0 := by
            linear_combination -2 * h0
          rcases mul_eq_zero.mp this with hL | hI
          · rcases mul_eq_zero.mp hL with he | hsub
            · exact absurd he (Complex.exp_ne_zero _)
            · exact hsub
          · exact absurd hI Complex.I_ne_zero
        have hexp1 : Complex.exp (-z) = 1 := by
          have := (sub_eq_zero.mp h1e).symm
          simpa using this
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [Int.cast_zero, zero_mul, neg_eq_zero] at hk
          exact hz0 hk
        have hnorm : (2 * Real.pi : ℝ) ≤ ‖z‖ := by
          rw [← norm_neg, hk, norm_mul, Complex.norm_intCast, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            Complex.norm_I, mul_one]
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          nlinarith [Real.pi_pos]
        linarith [Real.pi_pos]
      rw [show 1 + c * z = c * z + 1 by ring, Gamma_add_one (c * z) hcz,
        show 1 + (-c) * z = 1 - c * z by ring,
        show Gamma (1 - c * z) * (c * z * Gamma (c * z)) =
          c * z * (Gamma (c * z) * Gamma (1 - c * z)) by ring,
        Gamma_mul_Gamma_one_sub,
        show c * z * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (c * z))) *
          (1 - Complex.exp ((-1 : ℂ) * z)) =
          (c * (Real.pi : ℂ)) * z * (1 - Complex.exp ((-1 : ℂ) * z)) /
            Complex.sin ((Real.pi : ℂ) * (c * z)) by ring,
        div_eq_iff hsin_ne, hsin_fac]
      have hcpi : c * (Real.pi : ℂ) = (2 * I)⁻¹ := by
        dsimp [c]; field_simp [hpi, Complex.I_ne_zero]
      have hprod_exp :
          Complex.exp ((1 / 2 : ℂ) * z) * Complex.exp (-(1 / 2 : ℂ) * z) = 1 := by
        rw [← Complex.exp_add, show (1 / 2 : ℂ) * z + -(1 / 2 : ℂ) * z = 0 by ring,
          Complex.exp_zero]
      have hI2 : I * I = -1 := Complex.I_mul_I
      have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [hcpi]
      apply mul_left_cancel₀ h2I
      calc 2 * I * ((2 * I)⁻¹ * z * (1 - Complex.exp ((-1 : ℂ) * z)))
          = z * (1 - Complex.exp ((-1 : ℂ) * z)) := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2I, one_mul]
        _ = (Complex.exp ((1 / 2 : ℂ) * z) * Complex.exp (-(1 / 2 : ℂ) * z)) *
              z * (1 - Complex.exp ((-1 : ℂ) * z)) * (-(I * I)) := by rw [hprod_exp, hI2]; ring
        _ = 2 * I * (Complex.exp (-(1 / 2 : ℂ) * z) * z *
              -(Complex.exp ((1 / 2 : ℂ) * z) * (1 - Complex.exp ((-1 : ℂ) * z)) * I / 2)) := by
            ring
  have hexp_inv := PowerSeries.rescale_exp_mul_rescale_neg_exp (1 / 2 : ℂ)
  have htd :
      PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
        (PowerSeries.rescale (-c) (gammaPowerSeries 1) *
          PowerSeries.rescale c (gammaPowerSeries 1)) =
      bernoulli'PowerSeries ℂ := by
    rw [TauCeti.eq_bernoulli'PowerSeries_iff]
    calc PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
          (PowerSeries.rescale (-c) (gammaPowerSeries 1) *
            PowerSeries.rescale c (gammaPowerSeries 1)) *
          (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))
        = PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
            (PowerSeries.rescale (-c) (gammaPowerSeries 1) *
              PowerSeries.rescale c (gammaPowerSeries 1) *
              (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) := by ring
      _ = (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
            PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ)) * PowerSeries.X := by
          rw [hkey]; ring
      _ = PowerSeries.X := by rw [hexp_inv, one_mul]
  calc PowerSeries.rescale (-c) (gammaPowerSeries 1) * PowerSeries.rescale c (gammaPowerSeries 1)
      = PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) *
          (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
            (PowerSeries.rescale (-c) (gammaPowerSeries 1) *
              PowerSeries.rescale c (gammaPowerSeries 1))) := by
        rw [← mul_assoc, mul_comm (PowerSeries.rescale (-(1 / 2 : ℂ)) _), hexp_inv, one_mul]
    _ = PowerSeries.rescale (-(1 / 2 : ℂ)) (PowerSeries.exp ℂ) * bernoulli'PowerSeries ℂ := by
        rw [htd]

end ReflectionAndTodd

/-! ### Cauchy Taylor Coefficient Bounds -/

section CauchyBounds

private lemma exists_sphere_maximizer_inv_Gamma (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ z ∈ Metric.sphere (0 : ℂ) R, ∀ k : ℕ,
      ‖PowerSeries.coeff k (invGammaPowerSeries a)‖ ≤
        ‖(Gamma (a + z))⁻¹‖ / R ^ k := by
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere 0 R
  have hne : (Metric.sphere (0 : ℂ) R).Nonempty :=
    ⟨(R : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hR.le]⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖(Gamma (a + z))⁻¹‖) (Metric.sphere (0 : ℂ) R) :=
    (differentiable_one_div_Gamma.comp (differentiable_const a |>.add differentiable_id))
      |>.continuous.norm.continuousOn
  obtain ⟨z, hz, hzmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨z, hz, fun k ↦ ?_⟩
  have hdiff : DiffContOnCl ℂ (fun w : ℂ ↦ (Gamma (a + w))⁻¹) (Metric.ball 0 R) :=
    (differentiable_one_div_Gamma.comp (differentiable_const a |>.add differentiable_id))
      |>.diffContOnCl
  have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdiff
    (fun w hw ↦ hzmax hw)
  rw [coeff_invGammaPowerSeries, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc ‖iteratedDeriv k (fun w : ℂ ↦ (Gamma (a + w))⁻¹) 0‖
      ≤ (k.factorial : ℝ) * ‖(Gamma (a + z))⁻¹‖ / R ^ k := hcauchy
    _ = ‖(Gamma (a + z))⁻¹‖ / R ^ k * (k.factorial : ℝ) := by ring

/-- **Radius-`R` Cauchy bound for products of reciprocal Gamma Taylor coefficients**:
for any finite nonempty index type `ι`, balance bound `δ > 0`, and Cauchy radius `R > 0`,
there exist `A₁, A₂ > 0` such that for every `l : ι → ℝ` with `|∑ i, l i| ≤ δ` and every
multi-index `α : ι → ℕ`,
`∏ i, ‖coeff (α i) (invGammaPowerSeries (1 + l i))‖ ≤ A₁ * (R ^ (∑ i, α i))⁻¹ * A₂ ^ (∑ i, |l i|)`.
-/
theorem exists_prod_norm_coeff_invGammaPowerSeries_le_of_pos
    {ι : Type*} [Fintype ι] [Nonempty ι] {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ A₁ > 0, ∃ A₂ > 0, ∀ (l : ι → ℝ), |∑ i, l i| ≤ δ → ∀ (α : ι → ℕ),
      ∏ i, ‖PowerSeries.coeff (α i) (invGammaPowerSeries (1 + (l i : ℂ)))‖ ≤
        A₁ * (R ^ (∑ i, α i))⁻¹ * A₂ ^ (∑ i, |l i|) := by
  set n : ℕ := Fintype.card ι
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  set δ' : ℝ := δ + (n : ℝ) * (1 + R)
  obtain ⟨A, hA, hbal⟩ := norm_prod_inv_Gamma_le (ι := ι) (show 0 < δ' by positivity)
  let A₂ : ℝ := 4 * (n : ℝ)
  have hA₂_ge : (1 : ℝ) ≤ A₂ := by dsimp [A₂]; linarith
  have hA₂_pos : 0 < A₂ := by positivity
  let A₁ : ℝ := A * A₂ ^ ((n : ℝ) * (1 + R))
  refine ⟨A₁, by positivity, A₂, hA₂_pos, fun l hl α ↦ ?_⟩
  choose z hz hzbound using fun i : ι ↦ exists_sphere_maximizer_inv_Gamma (1 + (l i : ℂ)) hR
  let a : ι → ℝ := fun i ↦ 1 + l i + (z i).re
  let b : ι → ℝ := fun i ↦ (z i).im
  have hz_norm : ∀ i : ι, ‖z i‖ = R := fun i ↦ by simpa [Metric.mem_sphere] using hz i
  have ha_sum : |∑ i, a i| ≤ δ' := by
    have hsplit : ∑ i, a i = (n : ℝ) + (∑ i, l i) + ∑ i, (z i).re := by
      simp [a, Finset.sum_add_distrib, n]
    have hzre : |∑ i, (z i).re| ≤ (n : ℝ) * R :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ (Complex.abs_re_le_norm (z i)).trans (hz_norm i).le).trans_eq
          (by simp [n])
    rw [hsplit]
    calc |(n : ℝ) + ∑ i, l i + ∑ i, (z i).re|
        ≤ |(n : ℝ) + ∑ i, l i| + |∑ i, (z i).re| := abs_add_le _ _
      _ ≤ |(n : ℝ)| + |∑ i, l i| + |∑ i, (z i).re| := by gcongr; exact abs_add_le _ _
      _ ≤ (n : ℝ) + δ + (n : ℝ) * R := by rw [abs_of_nonneg (Nat.cast_nonneg n)]; gcongr
      _ = δ' := by dsimp [δ']; ring
  have hb_sum : ∑ i, |b i| ≤ δ' :=
    (Finset.sum_le_sum fun i _ ↦ (Complex.abs_im_le_norm (z i)).trans (hz_norm i).le).trans
      (by simp; dsimp [δ']; nlinarith)
  have ha_abs_sum : ∑ i, |a i| ≤ (∑ i, |l i|) + (n : ℝ) * (1 + R) := by
    calc ∑ i, |a i|
        ≤ ∑ i, (|l i| + (1 + R)) := Finset.sum_le_sum fun i _ ↦ by
          calc |1 + l i + (z i).re|
              ≤ |1 + l i| + |(z i).re| := abs_add_le _ _
            _ ≤ |1| + |l i| + |(z i).re| := by gcongr; exact abs_add_le _ _
            _ ≤ |l i| + (1 + R) := by
                rw [abs_one]; linarith [(Complex.abs_re_le_norm (z i)).trans (hz_norm i).le]
      _ = (∑ i, |l i|) + (n : ℝ) * (1 + R) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have harg_eq : ∀ i : ι, (1 + (l i : ℂ)) + z i = (a i : ℂ) + (b i : ℂ) * I := fun i ↦ by
    apply Complex.ext <;> simp [a, b]
  have hprod_gamma :
      ∏ i, ‖(Gamma ((1 + (l i : ℂ)) + z i))⁻¹‖ ≤ A * A₂ ^ (∑ i, |a i|) := by
    have h := hbal a b ha_sum hb_sum
    rw [norm_prod] at h
    simpa only [harg_eq] using h
  calc ∏ i, ‖PowerSeries.coeff (α i) (invGammaPowerSeries (1 + (l i : ℂ)))‖
      ≤ ∏ i, (‖(Gamma ((1 + (l i : ℂ)) + z i))⁻¹‖ / R ^ (α i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hzbound i (α i)
    _ = (∏ i, ‖(Gamma ((1 + (l i : ℂ)) + z i))⁻¹‖) * (R ^ (∑ i, α i))⁻¹ := by
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, div_eq_mul_inv]
    _ ≤ (A * A₂ ^ (∑ i, |a i|)) * (R ^ (∑ i, α i))⁻¹ := by gcongr
    _ ≤ (A * A₂ ^ ((∑ i, |l i|) + (n : ℝ) * (1 + R))) * (R ^ (∑ i, α i))⁻¹ := by
        gcongr
    _ = A₁ * (R ^ (∑ i, α i))⁻¹ * A₂ ^ (∑ i, |l i|) := by
        rw [Real.rpow_add hA₂_pos]; dsimp [A₁]; ring

/-- **Cauchy Taylor coefficient bound for balanced reciprocal Gamma products**:
for any finite nonempty index type `ι`, `δ > 0`, and degree bound `d : ℕ`, there exist
`A₁, A₂ > 0` such that for every `l : ι → ℝ` with `|∑ i, l i| ≤ δ` and every multi-index
`α : ι → ℕ` with `∑ i, α i ≤ d`,
`∏ i, ‖coeff (α i) (invGammaPowerSeries (1 + l i))‖ ≤ A₁ * A₂ ^ (∑ i, |l i|)`. -/
theorem exists_prod_norm_coeff_invGammaPowerSeries_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∃ A₁ > 0, ∃ A₂ > 0, ∀ (l : ι → ℝ), |∑ i, l i| ≤ δ → ∀ (α : ι → ℕ), ∑ i, α i ≤ d →
      ∏ i, ‖PowerSeries.coeff (α i) (invGammaPowerSeries (1 + (l i : ℂ)))‖ ≤
        A₁ * A₂ ^ (∑ i, |l i|) := by
  obtain ⟨B₁, hB₁, A₂, hA₂, hbound⟩ :=
    exists_prod_norm_coeff_invGammaPowerSeries_le_of_pos (ι := ι) hδ (R := 1 / 2) (by norm_num)
  refine ⟨B₁ * (2 : ℝ) ^ d, by positivity, A₂, hA₂, fun l hl α hα ↦ ?_⟩
  have hinv : ((1 / 2 : ℝ) ^ (∑ i, α i))⁻¹ = (2 : ℝ) ^ (∑ i, α i) := by
    rw [one_div, inv_pow, inv_inv]
  have hpow : (2 : ℝ) ^ (∑ i, α i) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hα
  calc ∏ i, ‖PowerSeries.coeff (α i) (invGammaPowerSeries (1 + (l i : ℂ)))‖
      ≤ B₁ * ((1 / 2 : ℝ) ^ (∑ i, α i))⁻¹ * A₂ ^ (∑ i, |l i|) := hbound l hl α
    _ = B₁ * (2 : ℝ) ^ (∑ i, α i) * A₂ ^ (∑ i, |l i|) := by rw [hinv]
    _ ≤ (B₁ * (2 : ℝ) ^ d) * A₂ ^ (∑ i, |l i|) := by
        have : 0 ≤ A₂ ^ (∑ i, |l i|) := Real.rpow_nonneg hA₂.le _
        gcongr

/-- **Shifted Cauchy Taylor coefficient bound allowing `invGammaDivXPowerSeries` substitutions**:
for any finite nonempty index type `ι`, `δ > 0`, and degree bound `d : ℕ`, there exist
`A₁, A₂ > 0` such that for every balanced `l : ι → ℝ` with `|∑ i, l i| ≤ δ`, every subset
`s : Finset ι` and integer tuple `m : ι → ℤ` agreeing with `l` on `s` (in particular when
`l i = m i < 0` so `1 + m i ≤ 0`), and every `α : ι → ℕ` with `∑ i, α i ≤ d`,
the product with `invGammaDivXPowerSeries (1 + m i)` on `s` and `invGammaPowerSeries (1 + l i)`
outside `s` is bounded by `A₁ * A₂ ^ (∑ i, |l i|)`. -/
theorem exists_prod_norm_coeff_invGamma_or_divX_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∃ A₁ > 0, ∃ A₂ > 0, ∀ (l : ι → ℝ), |∑ i, l i| ≤ δ →
      ∀ (s : Finset ι) (m : ι → ℤ), (∀ i ∈ s, l i = (m i : ℝ)) →
      ∀ (α : ι → ℕ), ∑ i, α i ≤ d →
        ∏ i, ‖PowerSeries.coeff (α i)
          (if i ∈ s then invGammaDivXPowerSeries (1 + m i)
            else invGammaPowerSeries (1 + (l i : ℂ)))‖ ≤
          A₁ * A₂ ^ (∑ i, |l i|) := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hbound⟩ :=
    exists_prod_norm_coeff_invGammaPowerSeries_le (ι := ι) hδ (d + Fintype.card ι)
  refine ⟨A₁, hA₁, A₂, hA₂, fun l hl s m hlm α hα ↦ ?_⟩
  let β : ι → ℕ := fun i ↦ if i ∈ s then α i + 1 else α i
  have hβ_sum : ∑ i, β i ≤ d + Fintype.card ι := by
    have hsplit : ∑ i, β i = (∑ i, α i) + s.card := by
      have hite : ∀ i : ι, β i = α i + if i ∈ s then 1 else 0 := fun i ↦ by
        dsimp [β]; split_ifs <;> omega
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      congr 1; simp
    rw [hsplit]
    exact Nat.add_le_add hα (Finset.card_le_univ s)
  have hprod_eq :
      ∏ i, ‖PowerSeries.coeff (α i)
          (if i ∈ s then invGammaDivXPowerSeries (1 + m i)
            else invGammaPowerSeries (1 + (l i : ℂ)))‖ =
      ∏ i, ‖PowerSeries.coeff (β i) (invGammaPowerSeries (1 + (l i : ℂ)))‖ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [β]
    split_ifs with his
    · rw [coeff_invGammaDivXPowerSeries, hlm i his]; push_cast; rfl
    · rfl
  rw [hprod_eq]
  exact hbound l hl β hβ_sum

end CauchyBounds

/-! ### Non-vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness: `invGammaPowerSeries 1` has constant coefficient `1` and is a
unit in `PowerSeries ℂ`. -/
theorem isUnit_invGammaPowerSeries_one :
    IsUnit (invGammaPowerSeries 1) ∧ PowerSeries.constantCoeff (invGammaPowerSeries 1) = 1 := by
  refine ⟨isUnit_invGammaPowerSeries (real_ne_neg_nat_of_pos one_pos), ?_⟩
  rw [constantCoeff_invGammaPowerSeries, Gamma_one, inv_one]

/-- Concrete negative witness: `invGammaPowerSeries 0` has constant coefficient `0` and is not a
unit in `PowerSeries ℂ`. -/
theorem not_isUnit_invGammaPowerSeries_zero :
    ¬ IsUnit (invGammaPowerSeries 0) ∧ PowerSeries.constantCoeff (invGammaPowerSeries 0) = 0 := by
  have h0 : PowerSeries.constantCoeff (invGammaPowerSeries 0) = 0 := by
    rw [constantCoeff_invGammaPowerSeries, Gamma_zero, inv_zero]
  refine ⟨fun hu ↦ ?_, h0⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, h0] at hu
  exact not_isUnit_zero hu

/-- Concrete witness at `γ = 1 / 2`: the twisted exponential factor in
`gammaPowerSeries_reflection` is a unit. -/
theorem isUnit_one_sub_exp_twist_half :
    IsUnit (1 - PowerSeries.C (Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ))) *
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) :=
  isUnit_one_sub_exp_twist (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness on `ι = Fin 2` for the hypotheses and conclusion of
`norm_prod_inv_Gamma_le`. -/
theorem norm_prod_inv_Gamma_fin_two_witness :
    ∃ A > 0,
      (|∑ i : Fin 2, (![(1 : ℝ), -1] i)| ≤ 1 ∧ ∑ i : Fin 2, |(![(0 : ℝ), 0] i)| ≤ 1) ∧
      ‖∏ i : Fin 2, (Complex.Gamma ((![(1 : ℝ), -1] i : ℂ) +
        (![(0 : ℝ), 0] i : ℂ) * Complex.I))⁻¹‖ ≤
        A * (4 * (Fintype.card (Fin 2) : ℝ)) ^ (∑ i : Fin 2, |![(1 : ℝ), -1] i|) := by
  obtain ⟨A, hA, hbound⟩ := norm_prod_inv_Gamma_le (ι := Fin 2) one_pos
  have ha : |∑ i : Fin 2, (![(1 : ℝ), -1] i)| ≤ 1 := by simp [Fin.sum_univ_two]
  have hb : ∑ i : Fin 2, |(![(0 : ℝ), 0] i)| ≤ 1 := by simp [Fin.sum_univ_two]
  exact ⟨A, hA, ⟨ha, hb⟩, hbound _ _ ha hb⟩

end Witnesses

end Complex
