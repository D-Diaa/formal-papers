/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SzegoCurve
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Szegő Asymptotics for Rescaled Exponential Partial Sums

This module develops the rescaled exponential Taylor section polynomials
$p_r(r z) = \sum_{k=0}^r \frac{(r z)^k}{k!}$ and establishes Szegő's (1924) uniform asymptotics on
compact subsets of the interior $D_{\mathrm{Sz}}$ (`Complex.szegoInterior`) and exterior
$\Omega_{\mathrm{Sz}}$ (`Complex.szegoExterior`) of the Szegő curve $\Gamma_{\mathrm{Sz}}$.

## Main declarations

* `Complex.expSectionPoly`: the rescaled section polynomial $z \mapsto p_r(r z)$, together with
  coefficient, evaluation, degree, leading-coefficient, nonvanishing, and derivative identities.
* `Complex.tendstoUniformlyOn_expPartialSum_mul_exp_neg_szegoInterior`: uniform convergence
  $e^{-r z} p_r(r z) \to 1$ on compact subsets of `Complex.szegoInterior`, yielding eventual
  zero-freeness on every compact subset of `Complex.szegoInterior`.
* `Complex.scaledExpSectionPoly`, `Complex.tendsto_scaled_expSectionPoly_on_compact_szegoExterior`:
  uniform convergence $\frac{r!}{(r z)^r} p_r(r z) \to \frac{z}{z - 1}$ on compact subsets of
  `Complex.szegoExterior` via unimodal Abel summation by parts, yielding eventual zero-freeness
  on every compact subset of `Complex.szegoExterior`.
-/

public section

namespace Complex

open Filter Metric Polynomial Set Topology
open scoped Polynomial

/-! ### 1. Rescaled exponential section polynomials -/

/-- The `r`-th rescaled exponential partial sum polynomial
`∑ k ∈ Finset.range (r + 1), C (((r : ℂ) ^ k) / (k ! : ℂ)) * X ^ k`,
whose value at `z : ℂ` is `Complex.expPartialSum r ((r : ℂ) * z)`. -/
noncomputable def expSectionPoly (r : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (r + 1), C (((r : ℂ) ^ k) / (Nat.factorial k : ℂ)) * X ^ k

/-- Definitional unfolding of `Complex.expSectionPoly`. -/
theorem expSectionPoly_def (r : ℕ) :
    expSectionPoly r =
      ∑ k ∈ Finset.range (r + 1), C (((r : ℂ) ^ k) / (Nat.factorial k : ℂ)) * X ^ k := by
  rfl

/-- Coefficient formula for `Complex.expSectionPoly`. -/
@[simp, grind =]
theorem coeff_expSectionPoly (r k : ℕ) :
    (expSectionPoly r).coeff k =
      if k ≤ r then ((r : ℂ) ^ k) / (Nat.factorial k : ℂ) else 0 := by
  rw [expSectionPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

/-- The degree-`0` rescaled exponential section polynomial is `1`. -/
@[simp, grind =]
theorem expSectionPoly_zero : expSectionPoly 0 = 1 := by
  rw [expSectionPoly_def, Finset.range_one, Finset.sum_singleton]
  simp

/-- The degree-`1` rescaled exponential section polynomial is `X + 1`. -/
@[simp, grind =]
theorem expSectionPoly_one : expSectionPoly 1 = X + 1 := by
  rw [expSectionPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- Evaluation identity: `(expSectionPoly r).eval z = expPartialSum r ((r : ℂ) * z)`. -/
@[simp, grind =]
theorem eval_expSectionPoly (r : ℕ) (z : ℂ) :
    (expSectionPoly r).eval z = expPartialSum r ((r : ℂ) * z) := by
  rw [expSectionPoly_def, eval_finsetSum, expPartialSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  ring

/-- Constant-term evaluation: `(expSectionPoly r).eval 0 = 1`. -/
theorem eval_zero_expSectionPoly (r : ℕ) : (expSectionPoly r).eval 0 = 1 := by
  simp [eval_expSectionPoly]

/-- The degree of `Complex.expSectionPoly r` in `WithBot ℕ` is `r`. -/
@[simp]
theorem degree_expSectionPoly (r : ℕ) : (expSectionPoly r).degree = r := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    rw [coeff_expSectionPoly]
    simp only [not_le.mpr hk, ↓reduceIte]
  · rw [coeff_expSectionPoly]
    simp only [le_rfl, ↓reduceIte]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne'))
        (Nat.cast_ne_zero.mpr r.factorial_ne_zero)

/-- The natural degree of `Complex.expSectionPoly r` is `r`. -/
@[simp]
theorem natDegree_expSectionPoly (r : ℕ) : (expSectionPoly r).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_expSectionPoly r)

/-- The leading coefficient of `Complex.expSectionPoly r` is `(r : ℂ) ^ r / r!`. -/
@[simp]
theorem leadingCoeff_expSectionPoly (r : ℕ) :
    (expSectionPoly r).leadingCoeff = (r : ℂ) ^ r / (Nat.factorial r : ℂ) := by
  rw [leadingCoeff, natDegree_expSectionPoly, coeff_expSectionPoly]
  simp only [le_rfl, ↓reduceIte]

/-- Every `Complex.expSectionPoly r` is nonzero. -/
theorem expSectionPoly_ne_zero (r : ℕ) : expSectionPoly r ≠ 0 :=
  (expSectionPoly r).degree_ne_bot.mp (by simp)

/-- Derivative evaluation identity: for `1 ≤ r`,
`(expSectionPoly r).derivative.eval z = (r : ℂ) * expPartialSum (r - 1) ((r : ℂ) * z)`. -/
theorem derivative_expSectionPoly_eval {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    (expSectionPoly r).derivative.eval z =
      (r : ℂ) * expPartialSum (r - 1) ((r : ℂ) * z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h1 : HasDerivAt (fun w : ℂ ↦ (expSectionPoly (m + 1)).eval w)
      ((expSectionPoly (m + 1)).derivative.eval z) z :=
    (expSectionPoly (m + 1)).hasDerivAt z
  have h2 : HasDerivAt (fun w : ℂ ↦ expPartialSum (m + 1) (((m + 1 : ℕ) : ℂ) * w))
      (expPartialSum m (((m + 1 : ℕ) : ℂ) * z) * ((m + 1 : ℕ) : ℂ)) z := by
    have hmul : HasDerivAt (fun w : ℂ ↦ ((m + 1 : ℕ) : ℂ) * w) ((m + 1 : ℕ) : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (((m + 1 : ℕ) : ℂ))
    exact (hasDerivAt_expPartialSum_succ m (((m + 1 : ℕ) : ℂ) * z)).comp z hmul
  have heq : (fun w : ℂ ↦ (expSectionPoly (m + 1)).eval w) =
      fun w : ℂ ↦ expPartialSum (m + 1) (((m + 1 : ℕ) : ℂ) * w) :=
    funext (eval_expSectionPoly (m + 1))
  rw [heq] at h1
  simpa [mul_comm] using h1.unique h2

/-! ### 2. Uniform Szegő asymptotics on `szegoInterior` -/

private lemma pow_div_factorial_le_self (r : ℕ) :
    ∀ j : ℕ, (r : ℝ) ^ (r + j) / ((r + j).factorial : ℝ) ≤ (r : ℝ) ^ r / (r.factorial : ℝ)
  | 0 => le_rfl
  | j + 1 => by
    refine le_trans ?_ (pow_div_factorial_le_self r j)
    rw [show r + (j + 1) = (r + j) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      mul_comm (((r + j + 1 : ℕ) : ℝ)), mul_div_mul_comm]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by exact_mod_cast Nat.succ_pos (r + j))]
    exact_mod_cast (by omega : r ≤ r + j + 1)

private lemma factorial_mul_exp_inv_le_one {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ r / ((r.factorial : ℝ) * Real.exp r) ≤ 1 := by
  have hst := Stirling.le_factorial_stirling r
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * r) := by
    refine Real.one_le_sqrt.mpr ?_
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hexp : (r / Real.exp 1) ^ r = (r : ℝ) ^ r / Real.exp r := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
  rw [hexp] at hst
  have hle : (r : ℝ) ^ r / Real.exp r ≤ (r.factorial : ℝ) :=
    (one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans hst)
  rw [mul_comm (r.factorial : ℝ), ← div_div]
  exact (div_le_one (Nat.cast_pos.mpr r.factorial_pos)).mpr hle

private lemma factorial_mul_exp_div_pow_le {r : ℕ} (hr : 1 ≤ r) :
    (r.factorial : ℝ) * Real.exp r / (r : ℝ) ^ r ≤ (r : ℝ) * Real.exp 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hexp_eq : (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) =
      ((k : ℝ) + 1) ^ (k + 1) / Real.exp ((k : ℝ) + 1) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]; push_cast; rfl
  have hden_pos : 0 < Real.sqrt (2 * ((k : ℝ) + 1)) *
      (((k : ℝ) + 1) ^ (k + 1) / Real.exp ((k : ℝ) + 1)) := by positivity
  push_cast at hanti
  rw [hexp_eq, div_le_iff₀ hden_pos] at hanti
  have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    have h1 : 1 ≤ Real.sqrt ((k : ℝ) + 1) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
    nlinarith [Real.mul_self_sqrt hk_pos.le]
  have hbound : (((k + 1).factorial : ℝ)) * Real.exp ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ (k + 1) ≤
      Real.sqrt ((k : ℝ) + 1) * Real.exp 1 := by
    rw [div_le_iff₀ (by positivity)]
    calc (((k + 1).factorial : ℝ)) * Real.exp ((k : ℝ) + 1)
        ≤ (Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * ((k : ℝ) + 1)) *
            (((k : ℝ) + 1) ^ (k + 1) / Real.exp ((k : ℝ) + 1)))) *
            Real.exp ((k : ℝ) + 1) := by gcongr
      _ = Real.sqrt ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) + 1) ^ (k + 1) := by
          rw [Real.sqrt_mul zero_le_two]
          have hne1 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
          have hne2 : Real.exp ((k : ℝ) + 1) ≠ 0 := Real.exp_ne_zero _
          field_simp [hne1, hne2]
  push_cast
  exact hbound.trans (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos 1).le)

private lemma exp_sub_expPartialSum_eq_tsum (r : ℕ) (w : ℂ) :
    Complex.exp w - expPartialSum r w =
      ∑' m : ℕ, w ^ (m + (r + 1)) / (Nat.factorial (m + (r + 1)) : ℂ) := by
  let f : ℕ → ℂ := fun k ↦ w ^ k / (Nat.factorial k : ℂ)
  have hf_norm : Summable (fun k ↦ ‖f k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial ‖w‖)
    simp [f, norm_pow]
  have hf : Summable f := hf_norm.of_norm
  have hexp : Complex.exp w = ∑' k, f k := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← hf.sum_add_tsum_nat_add (r + 1)]
  simp [f, expPartialSum_def]

private lemma norm_one_sub_exp_neg_mul_expPartialSum_le {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    {θ₁ θ₂ : ℝ} (hθ₁ : ‖z‖ ≤ θ₁) (hθ₁_lt : θ₁ < 1) (hθ₂ : ‖szegoMap z‖ ≤ θ₂) :
    ‖1 - Complex.exp (-((r : ℂ) * z)) * expPartialSum r ((r : ℂ) * z)‖ ≤
      θ₂ ^ r / (1 - θ₁) := by
  have hθ₁_nn : 0 ≤ θ₁ := (norm_nonneg z).trans hθ₁
  have h1mθ₁_pos : 0 < 1 - θ₁ := sub_pos.mpr hθ₁_lt
  have htail_eq :
      1 - Complex.exp (-((r : ℂ) * z)) * expPartialSum r ((r : ℂ) * z) =
        Complex.exp (-((r : ℂ) * z)) *
          (Complex.exp ((r : ℂ) * z) - expPartialSum r ((r : ℂ) * z)) := by
    rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [htail_eq, norm_mul, exp_sub_expPartialSum_eq_tsum]
  let g : ℕ → ℝ := fun m ↦ ((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r * θ₁ ^ (m + 1)
  have hg_sum : Summable g :=
    ((summable_geometric_of_lt_one hθ₁_nn hθ₁_lt).mul_left _).comp_injective
      (fun a b hab ↦ by omega)
  let f : ℕ → ℂ := fun m ↦
    ((r : ℂ) * z) ^ (m + (r + 1)) / (Nat.factorial (m + (r + 1)) : ℂ)
  have hf_le : ∀ m : ℕ, ‖f m‖ ≤ g m := fun m ↦ by
    simp only [f, g, norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    rw [show m + (r + 1) = r + (m + 1) by omega, mul_pow]
    have hcoeff := pow_div_factorial_le_self r (m + 1)
    have hpow : ‖z‖ ^ (m + 1) ≤ θ₁ ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg z) hθ₁ (m + 1)
    calc (r : ℝ) ^ (r + (m + 1)) * ‖z‖ ^ (r + (m + 1)) / ((r + (m + 1)).factorial : ℝ)
        = ((r : ℝ) ^ (r + (m + 1)) / ((r + (m + 1)).factorial : ℝ)) *
            (‖z‖ ^ r * ‖z‖ ^ (m + 1)) := by rw [pow_add]; ring
      _ ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) * (‖z‖ ^ r * θ₁ ^ (m + 1)) :=
          mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hpow (by positivity))
            (by positivity) (by positivity)
      _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r * θ₁ ^ (m + 1) := by ring
  have hf_norm : Summable (fun m ↦ ‖f m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_le hg_sum
  have htsum_le :
      ‖∑' m : ℕ, f m‖ ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r / (1 - θ₁) := by
    calc ‖∑' m : ℕ, f m‖ ≤ ∑' m : ℕ, ‖f m‖ := norm_tsum_le_tsum_norm hf_norm
      _ ≤ ∑' m : ℕ, g m := hf_norm.tsum_le_tsum hf_le hg_sum
      _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r * (∑' m : ℕ, θ₁ ^ (m + 1)) := by
          simp only [g, mul_assoc]; rw [tsum_mul_left, tsum_mul_left]
      _ ≤ ((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r * (1 - θ₁)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow1 : ∑' m : ℕ, θ₁ ^ (m + 1) = θ₁ * (1 - θ₁)⁻¹ := by
            simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hθ₁_nn hθ₁_lt]
          rw [hpow1]
          exact mul_le_of_le_one_left (inv_nonneg.mpr h1mθ₁_pos.le) hθ₁_lt.le
      _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r / (1 - θ₁) := by
          simp only [div_eq_mul_inv]
  have hexp_norm : ‖Complex.exp (-((r : ℂ) * z))‖ = Real.exp (-(r : ℝ) * z.re) := by
    rw [Complex.norm_exp]; simp
  rw [hexp_norm]
  calc Real.exp (-(r : ℝ) * z.re) * ‖∑' m : ℕ, f m‖
      ≤ Real.exp (-(r : ℝ) * z.re) *
          (((r : ℝ) ^ r / (r.factorial : ℝ)) * ‖z‖ ^ r / (1 - θ₁)) :=
        mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos _).le
    _ = ((r : ℝ) ^ r / ((r.factorial : ℝ) * Real.exp r)) *
          (‖z‖ * Real.exp (1 - z.re)) ^ r / (1 - θ₁) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have hre : Real.exp (-(r : ℝ) * z.re) =
            Real.exp (-r) * Real.exp ((r : ℝ) * (1 - z.re)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hre, Real.exp_neg]
        field_simp [Real.exp_ne_zero]
    _ ≤ 1 * θ₂ ^ r / (1 - θ₁) := by
        refine div_le_div_of_nonneg_right ?_ h1mθ₁_pos.le
        refine mul_le_mul (factorial_mul_exp_inv_le_one hr) ?_ (by positivity) zero_le_one
        rw [← norm_szegoMap]
        exact pow_le_pow_left₀ (norm_nonneg _) hθ₂ r
    _ = θ₂ ^ r / (1 - θ₁) := by rw [one_mul]

/-- Uniform exponential asymptotics on compact subsets of `Complex.szegoInterior`:
for every compact `K ⊆ szegoInterior`,
`exp (-(r : ℂ) * z) * expPartialSum r ((r : ℂ) * z) → 1` uniformly on `K`. -/
theorem tendstoUniformlyOn_expPartialSum_mul_exp_neg_szegoInterior {K : Set ℂ}
    (hK : IsCompact K) (hK_sub : K ⊆ szegoInterior) :
    TendstoUniformlyOn
      (fun r : ℕ ↦ fun z : ℂ ↦ Complex.exp (-((r : ℂ) * z)) * expPartialSum r ((r : ℂ) * z))
      (fun _ : ℂ ↦ 1) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  let φ : ℂ → ℝ := fun z ↦ ‖szegoMap z‖
  have hφ_cont : Continuous φ := by simp only [φ, szegoMap_def]; fun_prop
  obtain ⟨z₁, hz₁, hz₁_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  obtain ⟨z₂, hz₂, hz₂_max⟩ := hK.exists_isMaxOn hKne hφ_cont.continuousOn
  set θ₁ := ‖z₁‖
  set θ₂ := φ z₂
  have hθ₁_lt : θ₁ < 1 := norm_lt_one_of_mem_szegoInterior (hK_sub hz₁)
  have hθ₂_lt : θ₂ < 1 := by
    simpa [θ₂, φ, szegoMap_def] using (mem_szegoInterior_iff.mp (hK_sub hz₂)).2
  have hθ₂_nn : 0 ≤ θ₂ := norm_nonneg _
  have hlim : Tendsto (fun r : ℕ ↦ θ₂ ^ r / (1 - θ₁)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₂_nn hθ₂_lt).div_const (1 - θ₁)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with r hr hbound z hz
  rw [dist_eq_norm]
  exact (norm_one_sub_exp_neg_mul_expPartialSum_le hr (hz₁_max hz) hθ₁_lt (hz₂_max hz)).trans_lt
    hbound

/-- Pointwise convergence on `Complex.szegoInterior`:
`exp (-(r : ℂ) * z) * expPartialSum r ((r : ℂ) * z) → 1`. -/
theorem tendsto_expPartialSum_mul_exp_neg_of_mem_szegoInterior {z : ℂ} (hz : z ∈ szegoInterior) :
    Tendsto (fun r : ℕ ↦ Complex.exp (-((r : ℂ) * z)) * expPartialSum r ((r : ℂ) * z))
      atTop (𝓝 1) :=
  (tendstoUniformlyOn_expPartialSum_mul_exp_neg_szegoInterior isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)).tendsto_at (Set.mem_singleton z)

/-- On every compact subset `K ⊆ Complex.szegoInterior`, eventually `expPartialSum r (r * z) ≠ 0`
for all `z ∈ K`. -/
theorem eventually_expPartialSum_mul_ne_zero_on_compact_szegoInterior {K : Set ℂ}
    (hK : IsCompact K) (hK_sub : K ⊆ szegoInterior) :
    ∀ᶠ r : ℕ in atTop, ∀ z ∈ K, expPartialSum r ((r : ℂ) * z) ≠ 0 := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_expPartialSum_mul_exp_neg_szegoInterior hK hK_sub) (1 / 2) (by norm_num)
  filter_upwards [hunif] with r hr z hz hev
  have hdist := hr z hz
  simp only [hev, mul_zero, dist_zero_right, norm_one] at hdist
  linarith

/-- On every compact subset `K ⊆ Complex.szegoInterior`, eventually
`(expSectionPoly r).eval z ≠ 0` for all `z ∈ K`. -/
theorem eventually_eval_expSectionPoly_ne_zero_on_compact_szegoInterior {K : Set ℂ}
    (hK : IsCompact K) (hK_sub : K ⊆ szegoInterior) :
    ∀ᶠ r : ℕ in atTop, ∀ z ∈ K, (expSectionPoly r).eval z ≠ 0 := by
  filter_upwards [eventually_expPartialSum_mul_ne_zero_on_compact_szegoInterior hK hK_sub]
    with r hr z hz
  rw [eval_expSectionPoly]
  exact hr z hz

/-! ### 3. Uniform Szegő asymptotics on `szegoExterior` -/

/-- The rescaled polynomial `g_r(z) = (r! / (r z)^r) * expPartialSum r (r * z)`. -/
noncomputable def scaledExpSectionPoly (r : ℕ) (z : ℂ) : ℂ :=
  ((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) * expPartialSum r ((r : ℂ) * z)

/-- Definitional unfolding of `Complex.scaledExpSectionPoly`. -/
theorem scaledExpSectionPoly_def (r : ℕ) (z : ℂ) :
    scaledExpSectionPoly r z =
      ((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) * expPartialSum r ((r : ℂ) * z) := by
  rfl

/-- Applied formula for `Complex.scaledExpSectionPoly`. -/
@[simp, grind =]
theorem scaledExpSectionPoly_apply (r : ℕ) (z : ℂ) :
    scaledExpSectionPoly r z =
      ((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) * (expSectionPoly r).eval z := by
  rw [scaledExpSectionPoly_def, eval_expSectionPoly]

private lemma abel_sum_by_parts_finite (u : ℕ → ℂ) (p N : ℕ) (z : ℂ) :
    (1 - z) * (∑ m ∈ Finset.range N, u m * z ^ (m + p)) =
      u 0 * z ^ p - (∑ m ∈ Finset.range N, (u m - u (m + 1)) * z ^ (m + p + 1)) -
        u N * z ^ (N + p) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

private lemma total_variation_unimodal_eq {u : ℕ → ℝ}
    {M N : ℕ} (hMN : M ≤ N) (hup : ∀ j < M, u j ≤ u (j + 1))
    (hdn : ∀ j, M ≤ j → j < N → u (j + 1) ≤ u j) :
    u 0 + (∑ j ∈ Finset.range N, |u j - u (j + 1)|) + u N = 2 * u M := by
  have hsplit : ∑ j ∈ Finset.range N, |u j - u (j + 1)| =
      (∑ j ∈ Finset.range M, |u j - u (j + 1)|) +
        ∑ j ∈ Finset.Ico M N, |u j - u (j + 1)| := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le M) hMN,
      Nat.Ico_zero_eq_range]
  have h1 : ∑ j ∈ Finset.range M, |u j - u (j + 1)| = u M - u 0 := by
    have hcongr : ∑ j ∈ Finset.range M, |u j - u (j + 1)| =
        ∑ j ∈ Finset.range M, (u (j + 1) - u j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hup j (Finset.mem_range.mp hj)))]
    rw [hcongr, Finset.sum_range_sub u M]
  have h2_sum : ∀ {k : ℕ}, M ≤ k → (∀ j, M ≤ j → j < k → u (j + 1) ≤ u j) →
      ∑ j ∈ Finset.Ico M k, |u j - u (j + 1)| = u M - u k := by
    intro k hk hdn_k
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih fun j hj1 hj2 ↦ hdn_k j hj1 (Nat.lt_succ_of_lt hj2),
        abs_of_nonneg (sub_nonneg.mpr (hdn_k m hm (Nat.lt_succ_self m)))]
      ring
  rw [hsplit, h1, h2_sum hMN hdn]
  ring

private lemma abel_sum_tail_bound {u : ℕ → ℝ} (hu_nn : ∀ j, 0 ≤ u j) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (p N : ℕ) :
    ‖(1 - z) * ∑ m ∈ Finset.range N, (u m : ℂ) * z ^ (m + p)‖ ≤
      u 0 + (∑ m ∈ Finset.range N, |u m - u (m + 1)|) + u N := by
  rw [abel_sum_by_parts_finite (fun m ↦ (u m : ℂ)) p N z]
  have hzpow : ∀ k : ℕ, ‖z ^ k‖ ≤ 1 := fun k ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
  have h0 : ‖(u 0 : ℂ) * z ^ p‖ ≤ u 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu_nn 0)]
    exact mul_le_of_le_one_right (hu_nn 0) (hzpow p)
  have hN : ‖(u N : ℂ) * z ^ (N + p)‖ ≤ u N := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu_nn N)]
    exact mul_le_of_le_one_right (hu_nn N) (hzpow (N + p))
  have hs : ‖∑ m ∈ Finset.range N, ((u m : ℂ) - (u (m + 1) : ℂ)) * z ^ (m + p + 1)‖ ≤
      ∑ m ∈ Finset.range N, |u m - u (m + 1)| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hzpow (m + p + 1))
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h0 hs)) hN)

private lemma unimodal_switch_index {r s : ℕ} (hr : 1 ≤ r) (hs : s ≤ 2) :
    ∃ M : ℕ, r ≤ (M + s) * (M + s + 1) ∧
      (∀ j < M, (j + s) * (j + s + 1) < r) ∧
      (∀ j, M ≤ j → r ≤ (j + s) * (j + s + 1)) ∧
      (M : ℝ) + s ≤ Real.sqrt r + 1 := by
  have hex : ∃ M : ℕ, r ≤ (M + s) * (M + s + 1) := ⟨r, by nlinarith⟩
  let M : ℕ := Nat.find hex
  refine ⟨M, Nat.find_spec hex, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · by_contra! hle
    exact Nat.find_min hex hj hle
  · exact (Nat.find_spec hex).trans (Nat.mul_le_mul (by omega) (by omega))
  · rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · have h1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      have hs' : (s : ℝ) ≤ 2 := by exact_mod_cast hs
      rw [hM0, Nat.cast_zero, zero_add]
      linarith
    · have hmin : (M - 1 + s) * (M + s) < r := by
        by_contra! hle
        have hle' : r ≤ ((M - 1) + s) * ((M - 1) + s + 1) := by
          rwa [show (M - 1) + s + 1 = M + s by omega]
        exact Nat.find_min hex (Nat.sub_lt hMpos zero_lt_one) hle'
      have hsq : ((M : ℝ) - 1 + (s : ℝ)) ^ 2 ≤ (r : ℝ) := by
        have h1 : (M - 1 + s) * (M - 1 + s) ≤ (M - 1 + s) * (M + s) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : ((M - 1 + s : ℕ) : ℝ) = (M : ℝ) - 1 + (s : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hMpos, Nat.cast_one]
        have h3 : (((M - 1 + s) * (M - 1 + s) : ℕ) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (h1.trans_lt hmin).le
        push_cast [h2] at h3
        nlinarith
      linarith [Real.le_sqrt_of_sq_le hsq]

private lemma unimodal_abel_sum_norm_le {r p N : ℕ} {u : ℕ → ℝ}
    (hu_nn : ∀ j, 0 ≤ u j) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {M : ℕ} (hMN : M ≤ N)
    (hup : ∀ j < M, u j ≤ u (j + 1)) (hdn : ∀ j, M ≤ j → j < N → u (j + 1) ≤ u j)
    (huM : u M ≤ 2 / Real.sqrt r) :
    ‖(1 - w) * ∑ m ∈ Finset.range N, (u m : ℂ) * w ^ (m + p)‖ ≤ 4 / Real.sqrt r := by
  calc ‖(1 - w) * ∑ m ∈ Finset.range N, (u m : ℂ) * w ^ (m + p)‖
      ≤ u 0 + (∑ j ∈ Finset.range N, |u j - u (j + 1)|) + u N :=
        abel_sum_tail_bound hu_nn hw p N
    _ = 2 * u M := total_variation_unimodal_eq hMN hup hdn
    _ ≤ 2 * (2 / Real.sqrt r) := mul_le_mul_of_nonneg_left huM zero_le_two
    _ = 4 / Real.sqrt r := by ring

private lemma factorial_div_pow_le_inv {r : ℕ} (hr : 1 ≤ r) :
    (r.factorial : ℝ) / (r : ℝ) ^ r ≤ (r : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have hbase := ih (Nat.succ_pos m)
    have hpow : ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) ^ (m + 1) ≤
        (m + 1 : ℝ) / ((m + 1 : ℝ) + 1) := by
      have h0 : 0 ≤ (m + 1 : ℝ) / ((m + 1 : ℝ) + 1) := by positivity
      have h1 : (m + 1 : ℝ) / ((m + 1 : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      exact pow_le_of_le_one h0 h1 (by omega)
    have hsplit : ((m + 2).factorial : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2) =
        (((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
          ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) ^ (m + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', div_pow]
      push_cast
      have hne : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
      have hne2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [hsplit]
    calc (((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
          ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) ^ (m + 1)
        ≤ (((m + 1 : ℕ) : ℝ)⁻¹) * ((m + 1 : ℝ) / ((m + 1 : ℝ) + 1)) :=
          mul_le_mul hbase hpow (by positivity) (by positivity)
      _ = ((m + 2 : ℕ) : ℝ)⁻¹ := by
          push_cast
          have hne2 : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp; ring

private lemma scaledExpSectionPoly_eq_sum_inv {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    scaledExpSectionPoly r z =
      ∑ j ∈ Finset.range (r + 1),
        (((r.factorial : ℝ) / (((r - j).factorial : ℝ) * (r : ℝ) ^ j) : ℝ) : ℂ) *
          (z⁻¹) ^ j := by
  rw [scaledExpSectionPoly_def, expPartialSum_def, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦
    ((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) *
      (((r : ℂ) * z) ^ k / (Nat.factorial k : ℂ))) (r + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.add_sub_cancel r 1, mul_pow, mul_pow]
  have hzpow : z ^ (r - j) * (z ^ r)⁻¹ = (z⁻¹) ^ j := by
    rw [inv_pow]
    calc z ^ (r - j) * (z ^ r)⁻¹ = z ^ (r - j) * (z ^ (r - j) * z ^ j)⁻¹ := by
          congr 2; rw [← pow_add, Nat.sub_add_cancel hjr]
      _ = (z ^ (r - j) * (z ^ (r - j))⁻¹) * (z ^ j)⁻¹ := by rw [mul_inv]; ring
      _ = (z ^ j)⁻¹ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul]
  have hrpow : (r : ℂ) ^ (r - j) * ((r : ℂ) ^ r)⁻¹ = ((r : ℂ) ^ j)⁻¹ := by
    calc (r : ℂ) ^ (r - j) * ((r : ℂ) ^ r)⁻¹ =
          (r : ℂ) ^ (r - j) * ((r : ℂ) ^ (r - j) * (r : ℂ) ^ j)⁻¹ := by
          congr 2; rw [← pow_add, Nat.sub_add_cancel hjr]
      _ = ((r : ℂ) ^ (r - j) * ((r : ℂ) ^ (r - j))⁻¹) * ((r : ℂ) ^ j)⁻¹ := by rw [mul_inv]; ring
      _ = ((r : ℂ) ^ j)⁻¹ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hr_ne), one_mul]
  push_cast
  calc ((r.factorial : ℂ) / ((r : ℂ) ^ r * z ^ r)) *
        ((r : ℂ) ^ (r - j) * z ^ (r - j) / ((r - j).factorial : ℂ))
      = ((r.factorial : ℂ) / ((r - j).factorial : ℂ)) *
          ((r : ℂ) ^ (r - j) * ((r : ℂ) ^ r)⁻¹) * (z ^ (r - j) * (z ^ r)⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    _ = ((r.factorial : ℂ) / ((r - j).factorial : ℂ)) * ((r : ℂ) ^ j)⁻¹ * (z⁻¹) ^ j := by
        rw [hrpow, hzpow]
    _ = ((r.factorial : ℂ) / (((r - j).factorial : ℂ) * (r : ℂ) ^ j)) * (z⁻¹) ^ j := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma inv_sum_coeff_step (r j : ℕ) (hj : j < r) :
    (r.factorial : ℝ) / (((r - (j + 1)).factorial : ℝ) * (r : ℝ) ^ (j + 1)) =
      ((r.factorial : ℝ) / (((r - j).factorial : ℝ) * (r : ℝ) ^ j)) *
        (((r - j : ℕ) : ℝ) / (r : ℝ)) := by
  have hsub : r - j = (r - (j + 1)) + 1 := by omega
  conv_lhs => rw [pow_succ, mul_comm ((r : ℝ) ^ j) (r : ℝ)]
  conv_rhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]
  have hfac : (((r - (j + 1)).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (r - (j + 1)).factorial_ne_zero
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hpow_ne : (r : ℝ) ^ j ≠ 0 := pow_ne_zero _ hr_ne
  have hsub_ne : ((r - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : r - j ≠ 0)
  field_simp

private lemma norm_scaledExpSectionPoly_sub_of_one_le_norm {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz_norm : 1 ≤ ‖z‖) (hz1 : z ≠ 1) :
    ‖scaledExpSectionPoly r z - z / (z - 1)‖ ≤
      (‖z‖ / ‖z - 1‖) * ((‖z‖ / ‖z - 1‖) * (4 / Real.sqrt r) + (r : ℝ)⁻¹) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz_norm)
  set w : ℂ := z⁻¹
  have hw_norm : ‖w‖ ≤ 1 := by simpa [w] using inv_le_one_of_one_le₀ hz_norm
  have h1w_ne : 1 - w ≠ 0 := by
    rw [show 1 - w = (z - 1) / z by dsimp [w]; field_simp [hz0]]
    exact div_ne_zero (sub_ne_zero.mpr hz1) hz0
  have h1w_norm : ‖1 - w‖ = ‖z - 1‖ / ‖z‖ := by
    rw [show 1 - w = (z - 1) / z by dsimp [w]; field_simp [hz0], norm_div]
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w_ne
  have hratio_eq : z / (z - 1) = (1 - w)⁻¹ := by
    dsimp [w]; field_simp [hz0, sub_ne_zero.mpr hz1]
  let c : ℕ → ℝ := fun j ↦
    if j ≤ r then (r.factorial : ℝ) / (((r - j).factorial : ℝ) * (r : ℝ) ^ j) else 0
  have hc0 : c 0 = 1 := by simp [c, Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by dsimp only [c]; split_ifs <;> positivity
  have hc_le1 : ∀ j, c j ≤ 1 := by
    intro j
    induction j with
    | zero => rw [hc0]
    | succ j ih =>
      by_cases hj : j + 1 ≤ r
      · have hjle : j ≤ r := by omega
        have hstep : c (j + 1) = c j * (((r - j : ℕ) : ℝ) / (r : ℝ)) := by
          simp only [c, hjle, hj, ↓reduceIte]; exact inv_sum_coeff_step r j hj
        rw [hstep]
        have hdiv_le : ((r - j : ℕ) : ℝ) / (r : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hr)).mpr (by exact_mod_cast Nat.sub_le r j)
        exact (mul_le_mul ih hdiv_le (by positivity) zero_le_one).trans_eq (one_mul 1)
      · simp only [c, hj, ↓reduceIte, zero_le_one]
  let d : ℕ → ℝ := fun j ↦ if j < r then c j - c (j + 1) else 0
  have hd_eq : ∀ {j}, j < r → d j = c j * (j : ℝ) / (r : ℝ) := fun {j} hj ↦ by
    have hstep : c (j + 1) = c j * (((r - j : ℕ) : ℝ) / (r : ℝ)) := by
      simp only [c, hj.le, show j + 1 ≤ r from hj, ↓reduceIte]; exact inv_sum_coeff_step r j hj
    simp only [d, hj, ↓reduceIte, hstep]
    rw [Nat.cast_sub hj.le]
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    field_simp; ring
  have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ by
    by_cases hj : j < r
    · rw [hd_eq hj]; positivity
    · simp [d, hj]
  have hd_le : ∀ {j}, j < r → d j ≤ (j : ℝ) / (r : ℝ) := fun {j} hj ↦ by
    rw [hd_eq hj]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Nat.cast_nonneg j) (hc_le1 j)) (by positivity)
  have hsum_eq : scaledExpSectionPoly r z = ∑ j ∈ Finset.range (r + 1), (c j : ℂ) * w ^ j := by
    rw [scaledExpSectionPoly_eq_sum_inv hr hz0]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [c, hjr, w]
  have h1 := abel_sum_by_parts_finite (fun j ↦ (c j : ℂ)) 0 (r + 1) w
  simp only [add_zero, pow_zero, mul_one, hc0, Complex.ofReal_one,
    show c (r + 1) = 0 from by simp [c], Complex.ofReal_zero, zero_mul, sub_zero] at h1
  have hdiff_split : ∑ j ∈ Finset.range (r + 1), ((c j : ℂ) - (c (j + 1) : ℂ)) * w ^ (j + 1) =
      (∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)) + (c r : ℂ) * w ^ (r + 1) := by
    rw [Finset.sum_range_succ, show c (r + 1) = 0 by simp [c], Complex.ofReal_zero, sub_zero]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [d, Finset.mem_range.mp hj]
  rw [← hsum_eq, hdiff_split] at h1
  have hmain_id : (1 - w) * (scaledExpSectionPoly r z - z / (z - 1)) =
      -(∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)) - (c r : ℂ) * w ^ (r + 1) := by
    rw [hratio_eq, mul_sub, mul_inv_cancel₀ h1w_ne, h1]
    ring
  have hsum_d_bound : ‖∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)‖ ≤
      (‖z‖ / ‖z - 1‖) * (4 / Real.sqrt r) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have hd0 : d 0 = 0 := by rw [hd_eq zero_lt_one, Nat.cast_zero, mul_zero, zero_div]
      rw [Finset.range_one, Finset.sum_singleton, hd0, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    obtain ⟨M, _, hM_lt, hM_ge, hM_bound⟩ := unimodal_switch_index hr (s := 0) (by decide)
    have hM_lt_r : M < r := by
      by_contra! hrM
      have hge : r ≤ (r - 1) * ((r - 1) + 1) := by
        cases r with
        | zero => omega
        | succ r' => cases r' with | zero => omega | succ k => simp
      exact (hM_lt (r - 1) (by omega)).not_ge (by simpa using hge)
    have hd_diff_sign : ∀ {j}, j + 1 < r →
        d (j + 1) - d j = c j * (((r : ℝ) - (j : ℝ) * ((j : ℝ) + 1)) / (r : ℝ) ^ 2) := by
      intro j hj
      rw [hd_eq (by omega : j < r), hd_eq hj]
      have hstep : c (j + 1) = c j * (((r - j : ℕ) : ℝ) / (r : ℝ)) := by
        simp only [c, show j ≤ r by omega, show j + 1 ≤ r by omega, ↓reduceIte]
        exact inv_sum_coeff_step r j (by omega)
      rw [hstep, Nat.cast_sub (by omega : j ≤ r), Nat.cast_add, Nat.cast_one]
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      field_simp; ring
    have hup : ∀ j < M, d j ≤ d (j + 1) := fun j hj ↦ by
      rw [← sub_nonneg, hd_diff_sign (by omega)]
      have hlt' : (j : ℝ) * ((j : ℝ) + 1) < (r : ℝ) := by exact_mod_cast (hM_lt j hj)
      exact mul_nonneg (hc_nn j) (div_nonneg (by linarith) (by positivity))
    have hdn : ∀ j, M ≤ j → j < r → d (j + 1) ≤ d j := fun j hjM _ ↦ by
      by_cases hj1 : j + 1 < r
      · rw [← sub_nonpos, hd_diff_sign hj1]
        have hge' : (r : ℝ) ≤ (j : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast (hM_ge j hjM)
        exact mul_nonpos_of_nonneg_of_nonpos (hc_nn j)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      · have hj_eq : j + 1 = r := by omega
        rw [show d (j + 1) = 0 by simp [d, hj_eq]]
        exact hd_nn j
    have hdM_le : d M ≤ 2 / Real.sqrt r := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have h1_le_sqrt : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      calc d M ≤ (M : ℝ) / (r : ℝ) := hd_le hM_lt_r
        _ ≤ (Real.sqrt r + 1) / (r : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            simpa using hM_bound
        _ ≤ (2 * Real.sqrt r) / (r : ℝ) := div_le_div_of_nonneg_right (by linarith) hr_pos.le
        _ = (2 * Real.sqrt r) / (Real.sqrt r * Real.sqrt r) := by rw [Real.mul_self_sqrt hr_pos.le]
        _ = 2 / Real.sqrt r := by field_simp [hsqrt_pos.ne']
    have hsum_norm := unimodal_abel_sum_norm_le hd_nn hw_norm hM_lt_r.le hup hdn hdM_le (p := 1)
    rw [norm_mul, h1w_norm] at hsum_norm
    have hdiv : 0 < ‖z - 1‖ / ‖z‖ := by rwa [← h1w_norm]
    calc ‖∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)‖
        ≤ (4 / Real.sqrt r) / (‖z - 1‖ / ‖z‖) := (le_div_iff₀' hdiv).mpr hsum_norm
      _ = (‖z‖ / ‖z - 1‖) * (4 / Real.sqrt r) := by
          rw [div_div_eq_mul_div, mul_comm (4 / Real.sqrt r), div_mul_eq_mul_div]
  have hcr_bound : ‖(c r : ℂ) * w ^ (r + 1)‖ ≤ (r : ℝ)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn r), norm_pow]
    refine (mul_le_of_le_one_right (hc_nn r) (pow_le_one₀ (norm_nonneg w) hw_norm)).trans ?_
    rw [show c r = (r.factorial : ℝ) / (r : ℝ) ^ r by simp [c]]
    exact factorial_div_pow_le_inv hr
  have hnorm_main : ‖1 - w‖ * ‖scaledExpSectionPoly r z - z / (z - 1)‖ ≤
      (‖z‖ / ‖z - 1‖) * (4 / Real.sqrt r) + (r : ℝ)⁻¹ := by
    rw [← norm_mul, hmain_id]
    have hneg : ‖-(∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)) - (c r : ℂ) * w ^ (r + 1)‖ ≤
        ‖∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)‖ + ‖(c r : ℂ) * w ^ (r + 1)‖ := by
      simpa [norm_neg] using norm_sub_le (-(∑ j ∈ Finset.range r, (d j : ℂ) * w ^ (j + 1)))
        ((c r : ℂ) * w ^ (r + 1))
    exact hneg.trans (add_le_add hsum_d_bound hcr_bound)
  rw [h1w_norm] at hnorm_main
  have hdiv : 0 < ‖z - 1‖ / ‖z‖ := by rwa [← h1w_norm]
  calc ‖scaledExpSectionPoly r z - z / (z - 1)‖
      ≤ ((‖z‖ / ‖z - 1‖) * (4 / Real.sqrt r) + (r : ℝ)⁻¹) / (‖z - 1‖ / ‖z‖) :=
        (le_div_iff₀' hdiv).mpr hnorm_main
    _ = (‖z‖ / ‖z - 1‖) * ((‖z‖ / ‖z - 1‖) * (4 / Real.sqrt r) + (r : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, inv_div]; ring

private noncomputable def tailRatioCoeff (r k : ℕ) : ℝ :=
  (r.factorial : ℝ) * (r : ℝ) ^ k / ((r + k).factorial : ℝ)

private lemma tailRatioCoeff_step (r k : ℕ) :
    tailRatioCoeff r (k + 1) = tailRatioCoeff r k * ((r : ℝ) / ((r + k + 1 : ℕ) : ℝ)) := by
  dsimp only [tailRatioCoeff]
  rw [show r + (k + 1) = (r + k) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (((r + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h2 : (((r + k).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (r + k).factorial_ne_zero
  field_simp

private lemma tailRatioCoeff_nonneg (r k : ℕ) : 0 ≤ tailRatioCoeff r k := by
  dsimp only [tailRatioCoeff]; positivity

private lemma tailRatioCoeff_le_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    tailRatioCoeff r k ≤ ((r : ℝ) / ((r : ℝ) + 1)) ^ k := by
  induction k with
  | zero => simp [tailRatioCoeff, Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  | succ k ih =>
    rw [tailRatioCoeff_step, pow_succ]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast (by omega : r + 1 ≤ r + k + 1))

private lemma summable_tailRatioCoeff {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun k : ℕ ↦ tailRatioCoeff r (k + 1)) := by
  have hq0 : 0 ≤ (r : ℝ) / ((r : ℝ) + 1) := by positivity
  have hq1 : (r : ℝ) / ((r : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ ((r : ℝ) / ((r : ℝ) + 1)) ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective (fun a b hab ↦ by omega)
  exact Summable.of_nonneg_of_le (fun k ↦ tailRatioCoeff_nonneg r (k + 1))
    (fun k ↦ tailRatioCoeff_le_pow hr (k + 1)) hgeom

private lemma norm_scaledExpSectionPoly_sub_of_norm_le_one {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz_norm : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (hz_map : 1 < ‖szegoMap z‖) :
    ‖scaledExpSectionPoly r z - z / (z - 1)‖ ≤
      (r : ℝ) * Real.exp 1 * (‖szegoMap z‖⁻¹) ^ r +
        ‖1 - z‖⁻¹ * (((r : ℝ) + 1)⁻¹ + ‖1 - z‖⁻¹ * (4 / Real.sqrt r)) := by
  have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz_map; linarith
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
  let a : ℕ → ℝ := tailRatioCoeff r
  have ha_sum : Summable (fun m : ℕ ↦ (a (m + 1) : ℂ) * z ^ (m + 1)) := by
    refine Summable.of_norm_bounded (summable_tailRatioCoeff hr) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (tailRatioCoeff_nonneg r (m + 1)), norm_pow]
    exact mul_le_of_le_one_right (tailRatioCoeff_nonneg r (m + 1))
      (pow_le_one₀ (norm_nonneg z) hz_norm)
  have htail_eq :
      ((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) *
          (Complex.exp ((r : ℂ) * z) - expPartialSum r ((r : ℂ) * z)) =
        ∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1) := by
    rw [exp_sub_expPartialSum_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((r : ℂ) * z) ^ r ≠ 0 := pow_ne_zero _ (mul_ne_zero hr_ne hz0)
    rw [show m + (r + 1) = r + (m + 1) by omega, pow_add, mul_pow]
    dsimp only [a, tailRatioCoeff]
    push_cast
    field_simp
    rw [show r + (m + 1) = m + 1 + r by omega]
    ring
  have hdecomp : scaledExpSectionPoly r z - z / (z - 1) =
      ((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) * Complex.exp ((r : ℂ) * z) -
        ((∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1)) - z / (1 - z)) := by
    rw [← htail_eq, scaledExpSectionPoly_def]
    have hz_id : z / (z - 1) = -(z / (1 - z)) := by
      field_simp [h1z_ne, sub_ne_zero.mpr hz1]; ring
    rw [hz_id]
    ring
  have hexp_bound :
      ‖((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) * Complex.exp ((r : ℂ) * z)‖ ≤
        (r : ℝ) * Real.exp 1 * (‖szegoMap z‖⁻¹) ^ r := by
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_natCast,
      Complex.norm_exp, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    have hnorm_eq :
        (r.factorial : ℝ) / ((r : ℝ) * ‖z‖) ^ r * Real.exp ((r : ℝ) * z.re) =
          ((r.factorial : ℝ) * Real.exp r / (r : ℝ) ^ r) * (‖szegoMap z‖⁻¹) ^ r := by
      rw [norm_szegoMap, inv_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      have hre : Real.exp ((r : ℝ) * z.re) =
          Real.exp r * (Real.exp ((r : ℝ) * (1 - z.re)))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hre]
      field_simp [Real.exp_ne_zero, (norm_pos_iff.mpr hz0).ne']
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_right (factorial_mul_exp_div_pow_le hr) (by positivity)
  let b : ℕ → ℝ := fun m ↦ a (m + 1) - a (m + 2)
  have hb_eq : ∀ m : ℕ, b m = a (m + 1) * ((m + 2 : ℝ) / ((r + m + 2 : ℕ) : ℝ)) := fun m ↦ by
    dsimp only [b, a]
    rw [tailRatioCoeff_step r (m + 1)]
    have hne : ((r + (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show r + (m + 1) + 1 = r + m + 2 by omega]
    push_cast; field_simp; ring
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by
    rw [hb_eq]; exact mul_nonneg (tailRatioCoeff_nonneg r (m + 1)) (by positivity)
  have hb_diff_sign : ∀ m : ℕ, b (m + 1) - b m = a (m + 1) *
      (((r : ℝ) - ((m : ℝ) + 2) * ((m : ℝ) + 3)) /
        (((r + m + 2 : ℕ) : ℝ) * ((r + m + 3 : ℕ) : ℝ))) := fun m ↦ by
    rw [hb_eq (m + 1), hb_eq m]
    dsimp only [a]
    rw [tailRatioCoeff_step r (m + 1), show r + (m + 1) + 1 = r + m + 2 by omega,
      show r + (m + 1) + 2 = r + m + 3 by omega]
    have hne1 : ((r + m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((r + m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hb_sum : Summable (fun m : ℕ ↦ (b m : ℂ) * z ^ (m + 2)) := by
    refine Summable.of_norm_bounded (summable_tailRatioCoeff hr) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn m), norm_pow]
    have hb_le_a : b m ≤ tailRatioCoeff r (m + 1) := by
      dsimp only [b, a]; linarith [tailRatioCoeff_nonneg r (m + 2)]
    exact (mul_le_of_le_one_right (hb_nn m) (pow_le_one₀ (norm_nonneg z) hz_norm)).trans hb_le_a
  have ha_lim0 : Tendsto (fun N : ℕ ↦ (a (N + 1) : ℂ) * z ^ (N + 1)) atTop (𝓝 0) :=
    ha_sum.tendsto_atTop_zero
  have hb_lim0 : Tendsto (fun N : ℕ ↦ b N) atTop (𝓝 0) := by
    have ha_real0 : Tendsto (fun N : ℕ ↦ a (N + 1)) atTop (𝓝 0) :=
      (summable_tailRatioCoeff hr).tendsto_atTop_zero
    simpa [b] using ha_real0.sub (ha_real0.comp (tendsto_add_atTop_nat 1))
  have hid1 : (1 - z) * (∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1)) =
      (a 1 : ℂ) * z - ∑' m : ℕ, (b m : ℂ) * z ^ (m + 2) := by
    have hfin : ∀ N : ℕ,
        (1 - z) * (∑ m ∈ Finset.range N, (a (m + 1) : ℂ) * z ^ (m + 1)) =
          (a 1 : ℂ) * z - (∑ m ∈ Finset.range N, (b m : ℂ) * z ^ (m + 2)) -
            (a (N + 1) : ℂ) * z ^ (N + 1) := fun N ↦ by
      simpa [b, add_assoc] using abel_sum_by_parts_finite (fun m ↦ (a (m + 1) : ℂ)) 1 N z
    have hLHS :
        Tendsto (fun N : ℕ ↦ (1 - z) * ∑ m ∈ Finset.range N, (a (m + 1) : ℂ) * z ^ (m + 1))
          atTop (𝓝 ((1 - z) * ∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1))) :=
      tendsto_const_nhds.mul ha_sum.hasSum.tendsto_sum_nat
    have hRHS : Tendsto (fun N : ℕ ↦
        (a 1 : ℂ) * z - (∑ m ∈ Finset.range N, (b m : ℂ) * z ^ (m + 2)) -
          (a (N + 1) : ℂ) * z ^ (N + 1))
        atTop (𝓝 ((a 1 : ℂ) * z - (∑' m : ℕ, (b m : ℂ) * z ^ (m + 2)) - 0)) :=
      (tendsto_const_nhds.sub hb_sum.hasSum.tendsto_sum_nat).sub ha_lim0
    simpa using tendsto_nhds_unique (hLHS.congr fun N ↦ hfin N) hRHS
  have hsum_b_bound : ‖(1 - z) * ∑' m : ℕ, (b m : ℂ) * z ^ (m + 2)‖ ≤ 4 / Real.sqrt r := by
    obtain ⟨M, _, hM_lt, hM_ge, hM_bound⟩ := unimodal_switch_index hr (s := 2) le_rfl
    have hup : ∀ m < M, b m ≤ b (m + 1) := fun m hm ↦ by
      rw [← sub_nonneg, hb_diff_sign m]
      have hlt' : ((m : ℝ) + 2) * ((m : ℝ) + 3) < (r : ℝ) := by exact_mod_cast (hM_lt m hm)
      exact mul_nonneg (tailRatioCoeff_nonneg r (m + 1))
        (div_nonneg (by linarith) (by positivity))
    have hdn : ∀ m, M ≤ m → b (m + 1) ≤ b m := fun m hm ↦ by
      rw [← sub_nonpos, hb_diff_sign m]
      have hge' : (r : ℝ) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) := by exact_mod_cast (hM_ge m hm)
      exact mul_nonpos_of_nonneg_of_nonpos (tailRatioCoeff_nonneg r (m + 1))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hbM_le : b M ≤ 2 / Real.sqrt r := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have h1_le_sqrt : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      calc b M = a (M + 1) * ((M + 2 : ℝ) / ((r + M + 2 : ℕ) : ℝ)) := hb_eq M
        _ ≤ 1 * ((M + 2 : ℝ) / ((r + M + 2 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (tailRatioCoeff_le_pow hr (M + 1)).trans
              (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
        _ ≤ (Real.sqrt r + 1) / (r : ℝ) := by
            rw [one_mul]
            refine div_le_div₀ (by positivity) ?_ hr_pos
              (by exact_mod_cast (by omega : r ≤ r + M + 2))
            simpa [Nat.cast_ofNat] using hM_bound
        _ ≤ (2 * Real.sqrt r) / (r : ℝ) := div_le_div_of_nonneg_right (by linarith) hr_pos.le
        _ = (2 * Real.sqrt r) / (Real.sqrt r * Real.sqrt r) := by rw [Real.mul_self_sqrt hr_pos.le]
        _ = 2 / Real.sqrt r := by field_simp [hsqrt_pos.ne']
    have hLHS : Tendsto (fun N : ℕ ↦ ‖(1 - z) * ∑ m ∈ Finset.range N, (b m : ℂ) * z ^ (m + 2)‖)
        atTop (𝓝 ‖(1 - z) * ∑' m : ℕ, (b m : ℂ) * z ^ (m + 2)‖) :=
      (tendsto_const_nhds.mul hb_sum.hasSum.tendsto_sum_nat).norm
    have hRHS : Tendsto (fun N : ℕ ↦ 4 / Real.sqrt r + b N) atTop (𝓝 (4 / Real.sqrt r)) := by
      simpa using tendsto_const_nhds.add hb_lim0
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact (unimodal_abel_sum_norm_le hb_nn hz_norm hMN hup (fun j hj _ ↦ hdn j hj) hbM_le
      (p := 2)).trans (le_add_of_nonneg_right (hb_nn N))
  have ha1_sub : |(a 1 : ℝ) - 1| = ((r : ℝ) + 1)⁻¹ := by
    have ha1_eq : a 1 = (r : ℝ) / ((r : ℝ) + 1) := by
      dsimp only [a, tailRatioCoeff]
      rw [pow_one, Nat.factorial_succ, Nat.cast_mul]
      have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      push_cast; field_simp
    rw [ha1_eq, show (r : ℝ) / ((r : ℝ) + 1) - 1 = -((r : ℝ) + 1)⁻¹ by
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring, abs_neg, abs_of_pos (by positivity)]
  have htail_diff :
      ‖(∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1)) - z / (1 - z)‖ ≤
        ‖1 - z‖⁻¹ * (((r : ℝ) + 1)⁻¹ + ‖1 - z‖⁻¹ * (4 / Real.sqrt r)) := by
    have hmul_id :
        (1 - z) * ((∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1)) - z / (1 - z)) =
          ((a 1 : ℂ) - 1) * z - ∑' m : ℕ, (b m : ℂ) * z ^ (m + 2) := by
      rw [mul_sub, mul_div_cancel₀ _ h1z_ne, hid1]
      ring
    have hnorm_sum_b :
        ‖∑' m : ℕ, (b m : ℂ) * z ^ (m + 2)‖ ≤ ‖1 - z‖⁻¹ * (4 / Real.sqrt r) := by
      rw [norm_mul] at hsum_b_bound
      exact (le_inv_mul_iff₀ h1z_pos).mpr hsum_b_bound
    have hnorm_mul : ‖1 - z‖ * ‖(∑' m : ℕ, (a (m + 1) : ℂ) * z ^ (m + 1)) - z / (1 - z)‖ ≤
        ((r : ℝ) + 1)⁻¹ + ‖1 - z‖⁻¹ * (4 / Real.sqrt r) := by
      rw [← norm_mul, hmul_id]
      have h1 : ‖((a 1 : ℂ) - 1) * z‖ ≤ ((r : ℝ) + 1)⁻¹ := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ha1_sub]
        exact mul_le_of_le_one_right (by positivity) hz_norm
      exact (norm_sub_le _ _).trans (add_le_add h1 hnorm_sum_b)
    exact (le_inv_mul_iff₀ h1z_pos).mpr hnorm_mul
  rw [hdecomp]
  exact (norm_sub_le _ _).trans (add_le_add hexp_bound htail_diff)

private lemma tendsto_natCast_mul_pow_atTop_nhds_zero {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) * η ^ r) atTop (𝓝 0) := by
  rcases hη0.eq_or_lt with rfl | hηpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    simp [zero_pow (by omega : r ≠ 0)]
  · have hlog : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hηpos hη1)
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log η) hlog).comp
      tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    simp only [Function.comp_apply, Real.rpow_one, neg_neg]
    rw [Real.exp_mul, Real.exp_log hηpos, Real.rpow_natCast]

/-- **Uniform exterior Szegő asymptotics**: for every compact subset `K ⊆ Complex.szegoExterior`,
`scaledExpSectionPoly r z → z / (z - 1)` uniformly on `K`. -/
theorem tendsto_scaled_expSectionPoly_on_compact_szegoExterior {K : Set ℂ}
    (hK : IsCompact K) (hK_sub : K ⊆ szegoExterior) :
    TendstoUniformlyOn (fun r : ℕ ↦ scaledExpSectionPoly r)
      (fun z : ℂ ↦ z / (z - 1)) atTop K := by
  let K₁ : Set ℂ := K ∩ {z : ℂ | 1 ≤ ‖z‖}
  let K₂ : Set ℂ := K ∩ Metric.closedBall 0 1
  have hK_eq : K = K₁ ∪ K₂ := by
    ext z
    simp only [K₁, K₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ (le_total 1 ‖z‖).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hK₁_comp : IsCompact K₁ := hK.inter_right (isClosed_le continuous_const continuous_norm)
  have hK₂_comp : IsCompact K₂ := hK.inter_right isClosed_closedBall
  have hK_ne_one : ∀ z ∈ K, z ≠ 1 := fun z hz heq ↦
    Set.disjoint_left.mp disjoint_szegoCurve_szegoExterior (heq ▸ one_mem_szegoCurve) (hK_sub hz)
  have hU₁ : TendstoUniformlyOn (fun r : ℕ ↦ scaledExpSectionPoly r)
      (fun z : ℂ ↦ z / (z - 1)) atTop K₁ := by
    rcases K₁.eq_empty_or_nonempty with hK₁_empty | hKne
    · rw [hK₁_empty]; simp [TendstoUniformlyOn]
    let ψ : ℂ → ℝ := fun z ↦ ‖z‖ / ‖z - 1‖
    have hψ_cont : ContinuousOn ψ K₁ :=
      continuous_norm.continuousOn.div (continuous_id.sub continuous_const).norm.continuousOn
        fun z hz ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hK_ne_one z hz.1))
    obtain ⟨z₀, hz₀, hz₀_max⟩ := hK₁_comp.exists_isMaxOn hKne hψ_cont
    set C₁ : ℝ := ψ z₀
    have hC₁_nn : 0 ≤ C₁ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsqrt_lim : Tendsto (fun r : ℕ ↦ (4 : ℝ) / Real.sqrt r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv_lim : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun r : ℕ ↦ C₁ * (C₁ * (4 / Real.sqrt r) + (r : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hsqrt_lim).add hinv_lim)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with r hr hbound z hz
    rw [dist_comm, dist_eq_norm]
    have h1 := norm_scaledExpSectionPoly_sub_of_one_le_norm hr hz.2 (hK_ne_one z hz.1)
    have hψ_le : ψ z ≤ C₁ := hz₀_max hz
    have h2 : ψ z * (ψ z * (4 / Real.sqrt r) + (r : ℝ)⁻¹) ≤
        C₁ * (C₁ * (4 / Real.sqrt r) + (r : ℝ)⁻¹) :=
      mul_le_mul hψ_le (add_le_add (mul_le_mul_of_nonneg_right hψ_le (by positivity)) le_rfl)
        (by positivity) hC₁_nn
    exact (h1.trans h2).trans_lt hbound
  have hU₂ : TendstoUniformlyOn (fun r : ℕ ↦ scaledExpSectionPoly r)
      (fun z : ℂ ↦ z / (z - 1)) atTop K₂ := by
    rcases K₂.eq_empty_or_nonempty with hK₂_empty | hKne
    · rw [hK₂_empty]; simp [TendstoUniformlyOn]
    have hmap_of_mem : ∀ z ∈ K₂, 1 < ‖szegoMap z‖ := fun z hz ↦ by
      rcases mem_szegoExterior_iff.mp (hK_sub hz.1) with hgt | hmap
      · have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
        exact absurd hgt (not_lt_of_ge hle)
      · simpa [szegoMap_def] using hmap
    let φ₁ : ℂ → ℝ := fun z ↦ ‖szegoMap z‖⁻¹
    let φ₂ : ℂ → ℝ := fun z ↦ ‖1 - z‖⁻¹
    have hmap_cont : Continuous szegoMap := by
      rw [show szegoMap = fun z : ℂ ↦ z * Complex.exp (1 - z) from funext szegoMap_def]
      fun_prop
    have hφ₁_cont : ContinuousOn φ₁ K₂ :=
      (continuous_norm.comp hmap_cont).continuousOn.inv₀ fun z hz ↦
        (zero_lt_one.trans (hmap_of_mem z hz)).ne'
    have hφ₂_cont : ContinuousOn φ₂ K₂ :=
      (continuous_const.sub continuous_id).norm.continuousOn.inv₀ fun z hz ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hK_ne_one z hz.1).symm)
    obtain ⟨w₁, hw₁, hw₁_max⟩ := hK₂_comp.exists_isMaxOn hKne hφ₁_cont
    obtain ⟨w₂, hw₂, hw₂_max⟩ := hK₂_comp.exists_isMaxOn hKne hφ₂_cont
    set η : ℝ := φ₁ w₁
    set C₂ : ℝ := φ₂ w₂
    have hη_nn : 0 ≤ η := inv_nonneg.mpr (norm_nonneg _)
    have hη_lt : η < 1 := inv_lt_one_of_one_lt₀ (hmap_of_mem w₁ hw₁)
    have hC₂_nn : 0 ≤ C₂ := inv_nonneg.mpr (norm_nonneg _)
    have hlim_exp : Tendsto (fun r : ℕ ↦ (r : ℝ) * Real.exp 1 * η ^ r) atTop (𝓝 0) := by
      have h1 := tendsto_natCast_mul_pow_atTop_nhds_zero hη_nn hη_lt
      simpa [mul_assoc, mul_comm (Real.exp 1)] using h1.const_mul (Real.exp 1)
    have hsqrt_lim : Tendsto (fun r : ℕ ↦ (4 : ℝ) / Real.sqrt r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv_lim : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun r : ℕ ↦
        (r : ℝ) * Real.exp 1 * η ^ r + C₂ * (((r : ℝ) + 1)⁻¹ + C₂ * (4 / Real.sqrt r)))
        atTop (𝓝 0) := by
      have htail := hinv_lim.add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C₂) atTop (𝓝 C₂)).mul hsqrt_lim)
      simpa using hlim_exp.add (tendsto_const_nhds.mul htail)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with r hr hbound z hz
    rw [dist_comm, dist_eq_norm]
    have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    have h1 := norm_scaledExpSectionPoly_sub_of_norm_le_one hr hle
      (hK_ne_one z hz.1) (hmap_of_mem z hz)
    have hpow_le : (‖szegoMap z‖⁻¹) ^ r ≤ η ^ r :=
      pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (hw₁_max hz) r
    have hφ₂_le : φ₂ z ≤ C₂ := hw₂_max hz
    have h2 : (r : ℝ) * Real.exp 1 * (‖szegoMap z‖⁻¹) ^ r +
          φ₂ z * (((r : ℝ) + 1)⁻¹ + φ₂ z * (4 / Real.sqrt r)) ≤
        (r : ℝ) * Real.exp 1 * η ^ r + C₂ * (((r : ℝ) + 1)⁻¹ + C₂ * (4 / Real.sqrt r)) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        (mul_le_mul hφ₂_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hφ₂_le (by positivity)))
          (by positivity) hC₂_nn)
    exact (h1.trans h2).trans_lt hbound
  rw [hK_eq, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU₁ ε hε,
    Metric.tendstoUniformlyOn_iff.mp hU₂ ε hε] with r hr₁ hr₂ z hz
  exact hz.elim (hr₁ z) (hr₂ z)

/-- Pointwise convergence on `Complex.szegoExterior`:
`scaledExpSectionPoly r z → z / (z - 1)`. -/
theorem tendsto_scaledExpSectionPoly_of_mem_szegoExterior {z : ℂ} (hz : z ∈ szegoExterior) :
    Tendsto (fun r : ℕ ↦ scaledExpSectionPoly r z) atTop (𝓝 (z / (z - 1))) :=
  (tendsto_scaled_expSectionPoly_on_compact_szegoExterior isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)).tendsto_at (Set.mem_singleton z)

/-- On every compact subset `K ⊆ Complex.szegoExterior`, eventually `expPartialSum r (r * z) ≠ 0`
for all `z ∈ K`. -/
theorem eventually_expPartialSum_mul_ne_zero_on_compact_szegoExterior {K : Set ℂ}
    (hK : IsCompact K) (hK_sub : K ⊆ szegoExterior) :
    ∀ᶠ r : ℕ in atTop, ∀ z ∈ K, expPartialSum r ((r : ℂ) * z) ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let ψ : ℂ → ℝ := fun z ↦ ‖z / (z - 1)‖
  have hψ_cont : ContinuousOn ψ K :=
    continuous_id.continuousOn.div (continuous_id.sub continuous_const).continuousOn
      (fun z hz heq ↦ Set.disjoint_left.mp disjoint_szegoCurve_szegoExterior
        ((show z = 1 from sub_eq_zero.mp heq) ▸ one_mem_szegoCurve) (hK_sub hz))
    |>.norm
  obtain ⟨z₀, hz₀, hz₀_min⟩ := hK.exists_isMinOn hKne hψ_cont
  have hz₀_ne0 : z₀ ≠ 0 := fun h0 ↦
    Set.disjoint_left.mp disjoint_szegoInterior_szegoExterior
      (h0 ▸ zero_mem_szegoInterior) (hK_sub hz₀)
  have hz₀_ne1 : z₀ ≠ 1 := fun h1 ↦
    Set.disjoint_left.mp disjoint_szegoCurve_szegoExterior
      (h1 ▸ one_mem_szegoCurve) (hK_sub hz₀)
  set δ : ℝ := ψ z₀ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (div_ne_zero hz₀_ne0 (sub_ne_zero.mpr hz₀_ne1)))
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendsto_scaled_expSectionPoly_on_compact_szegoExterior hK hK_sub) δ hδ
  filter_upwards [hunif] with r hr z hz hev
  have hdist := hr z hz
  have hsc0 : scaledExpSectionPoly r z = 0 := by simp [hev]
  rw [hsc0, dist_zero_right] at hdist
  have hmin : 2 * δ ≤ ‖z / (z - 1)‖ := by
    have hle : ψ z₀ ≤ ψ z := hz₀_min hz
    dsimp [δ, ψ] at hle ⊢
    linarith
  dsimp [δ] at hdist hmin hδ
  linarith

/-- On every compact subset `K ⊆ Complex.szegoExterior`, eventually
`(expSectionPoly r).eval z ≠ 0` for all `z ∈ K`. -/
theorem eventually_eval_expSectionPoly_ne_zero_on_compact_szegoExterior {K : Set ℂ}
    (hK : IsCompact K) (hK_sub : K ⊆ szegoExterior) :
    ∀ᶠ r : ℕ in atTop, ∀ z ∈ K, (expSectionPoly r).eval z ≠ 0 := by
  filter_upwards [eventually_expPartialSum_mul_ne_zero_on_compact_szegoExterior hK hK_sub]
    with r hr z hz
  rw [eval_expSectionPoly]
  exact hr z hz

end Complex
