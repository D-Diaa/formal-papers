module

public import PaperLib.NumberTheory.ClassFieldHecke.VariableZeroDensity

import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Short Euler Products and Upper Bounds Near `s = 1` Under Variable Zero-Free Boxes

This module establishes (under standard Lean axioms) short Euler product approximations on the
interval `(1, 2]` for
arbitrary nonprincipal Dirichlet characters modulo `q` satisfying a zero-free rectangle
`HasNoZeroInBox χ (1 - η) H`, and derives the variable-width zero-free-box specialization and upper
bounds for `L(1 + 1 / log q, χ)` used in large-order character-sum estimates.

## Main declarations

- `DirichletCharacter.exists_shortEuler_of_hasNoZeroInBox_gt_one`: general complex `Complex.exp`
  short Euler product approximation on `1 < s₁ ≤ 2` for any nonprincipal character modulo `q ≥ 2`
  satisfying `HasNoZeroInBox χ (1 - η) H` (`0 < η ≤ 1 / 4`, `8 ≤ H`, `2 ≤ X`).
- `DirichletCharacter.exists_abs_log_norm_LFunction_sub_shortEuler_le_gt_one`: real-part
  logarithmic-modulus corollary of `exists_shortEuler_of_hasNoZeroInBox_gt_one`.
- `DirichletCharacter.exists_shortEuler_variable_box_one_add_inv_log`: variable zero-free box
  specialization at `s₁ = 1 + 1 / log q`, `η = (log q)^{-(1 - θ)}`, `H = (log q)^3`, and
  `X = exp (10 * (log q)^(1 - θ) * log (log q))`, yielding both `O(1)` complex remainder and the
  explicit upper bound `(1 - θ) * log (log q) + log (log (log q)) + C₁`.
- `DirichletCharacter.exists_log_norm_LFunction_le_of_variable_box`: asymptotic logarithmic upper
  bound `Real.log ‖χ.LFunction (1 + 1 / log q)‖ ≤ (1 - θ + ε) * Real.log (Real.log q)` for
  `q ≥ Q₀`.
- `DirichletCharacter.exists_norm_LFunction_le_of_variable_box`: direct modulus upper bound
  `‖χ.LFunction (1 + 1 / log q)‖ ≤ (Real.log q) ^ (1 - θ + ε)` for `q ≥ Q₀`.
-/

public noncomputable section

open Complex Real Filter MeasureTheory Finset
open scoped Topology ArithmeticFunction DirichletCharacter

namespace DirichletCharacter

open PaperLib.DirichletCharacter

/-! ### 1. Elementary Telescoping, Finite Euler Factors, and Integral Bridges on `[s₁, 2]` -/

/-- Telescoping bound `∑_{n ∈ S} 1 / (n * (n - 1)) ≤ 1` for any finite subset `S ⊆ [2, ∞)`. -/
private lemma sum_inv_mul_sub_one_le_one {S : Finset ℕ} (hS : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
  set N : ℕ := max 2 (S.sup id)
  have hsub : S ⊆ Finset.Icc 2 N := fun n hn ↦
    Finset.mem_Icc.mpr ⟨hS n hn, (Finset.le_sup (f := id) hn).trans (le_max_right 2 _)⟩
  have htel : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) = 1 - 1 / (M : ℝ) := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      rw [Finset.sum_Icc_succ_top (by omega), ihm, Nat.add_sub_cancel]
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      field_simp [hm0.ne', hm1.ne']; linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((htel N (le_max_left 2 _)).le.trans (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]))

/-- Exact integral identity relating `L(s₁, χ)` and `L(2, χ)` on `1 ≤ s₁ ≤ 2`. -/
private lemma LFunction_eq_LFunction_two_mul_exp_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s₁ : ℝ} (hs₁1 : 1 ≤ s₁) (hs₁2 : s₁ ≤ 2) :
    χ.LFunction (s₁ : ℂ) =
      χ.LFunction 2 * Complex.exp (∫ t in s₁..2, -logDeriv χ.LFunction (t : ℂ)) := by
  obtain ⟨Ω, hΩ, hcover, F, hFd, hFexp, _⟩ :=
    DirichletCharacter.exists_differentiableOn_exp_eq_LFunction χ hχ
  have hderiv_F : ∀ t ∈ Set.uIcc s₁ 2,
      HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) (logDeriv χ.LFunction (t : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hs₁2] at ht
    have htΩ : (t : ℂ) ∈ Ω := hcover (by simpa using hs₁1.trans ht.1)
    have hFt : DifferentiableAt ℂ F (t : ℂ) := hFd.differentiableAt (hΩ.mem_nhds htΩ)
    have hder_eq : deriv F (t : ℂ) = logDeriv χ.LFunction (t : ℂ) :=
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hΩ hFd (fun z hz ↦ hFexp z hz) htΩ
    simpa [hder_eq] using hFt.hasDerivAt.comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ ↦ logDeriv χ.LFunction (t : ℂ)) (Set.Icc s₁ 2) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (by simpa using hs₁1.trans ht.1)
    · exact ((DirichletCharacter.differentiable_LFunction hχ).contDiff.continuous_deriv
        le_rfl).comp Complex.continuous_ofReal |>.continuousOn
    · exact ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        Complex.continuous_ofReal).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F
    (hcont.intervalIntegrable_of_Icc hs₁2)
  have hneg : ∫ t in s₁..2, -logDeriv χ.LFunction (t : ℂ) = F (s₁ : ℂ) - F 2 := by
    rw [intervalIntegral.integral_neg, hftc]; norm_num
  rw [hneg, Complex.exp_sub, hFexp (s₁ : ℂ) (hcover (by simpa using hs₁1)),
    hFexp 2 (hcover (by simp)),
    mul_div_cancel₀ _ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp))]

/-- Uniform bound on `L(2, χ)`: `∃ w : ℂ, ‖w‖ ≤ 2 ∧ χ.LFunction 2 = Complex.exp w`. -/
private lemma exists_exp_eq_LFunction_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ w : ℂ, ‖w‖ ≤ 2 ∧ χ.LFunction 2 = Complex.exp w := by
  refine ⟨LSeries χ.eulerLogCoeff 2, ?_, (χ.exp_LSeries_eulerLogCoeff (by simp)).symm⟩
  have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by simp [one_div]
  have hdom : Summable fun n : ℕ ↦
      if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0 :=
    (h1.mul_left 2).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ by
      split_ifs with hn
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
        calc 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) * ((n : ℝ) / 2)) :=
              one_div_le_one_div_of_le (by positivity) (by gcongr)
          _ = 2 * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
      · positivity
  have hpt : ∀ n : ℕ, ‖LSeries.term χ.eulerLogCoeff 2 n‖ ≤
      if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0 := fun n ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [LSeries.term]
    · have hn0 : n ≠ 0 := by omega
      have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      rw [ite_eq_left hn, LSeries.norm_term_eq, ite_eq_right hn0,
        show (2 : ℂ).re = (2 : ℝ) by simp, Real.rpow_two]
      exact (div_le_div_of_nonneg_right (χ.norm_eulerLogCoeff_le_one n) (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hsum : Summable fun n : ℕ ↦ ‖LSeries.term χ.eulerLogCoeff 2 n‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  have htel : ∑' n : ℕ, (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) ≤ 1 :=
    hdom.tsum_le_of_sum_range_le fun N ↦ by
      rw [← Finset.sum_filter]
      exact sum_inv_mul_sub_one_le_one fun _ hn ↦ (Finset.mem_filter.mp hn).2
  exact ((norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hpt hdom).trans htel)).trans
    (by norm_num)

/-- Exponential representation of any finite prime Euler product on `Re s ≥ 1`. -/
private lemma prod_primes_one_sub_cpow_eq_exp {q : ℕ} (χ : DirichletCharacter ℂ q)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (hs : 1 ≤ s.re) :
    ∃ w : ℂ, ‖w‖ ≤ 2 ∧
      ∏ p ∈ S, (1 - χ p * (p : ℂ) ^ (-s)) =
        Complex.exp (-(∑ p ∈ S, χ p * (p : ℂ) ^ (-s)) + w) := by
  let z : ℕ → ℂ := fun p ↦ χ p * (p : ℂ) ^ (-s)
  have hz_half : ∀ p ∈ S, ‖z p‖ ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 / 2 := fun p hp ↦ by
    have hpr : p.Prime := hS p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    refine ⟨?_, one_div_le_one_div_of_le two_pos (by exact_mod_cast hpr.two_le)⟩
    dsimp only [z]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact (mul_le_mul (χ.norm_le_one p)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le)
        (show -s.re ≤ -1 by linarith))
      (by positivity) zero_le_one).trans_eq (by rw [one_mul, Real.rpow_neg_one, one_div])
  have hne0 : ∀ p ∈ S, 1 - z p ≠ 0 := fun p hp h0 ↦ by
    have h1 : ‖z p‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith [(hz_half p hp).1, (hz_half p hp).2]
  set w : ℂ := ∑ p ∈ S, (Complex.log (1 - z p) + z p)
  refine ⟨w, ?_, ?_⟩
  · have hpt : ∀ p ∈ S, ‖Complex.log (1 - z p) + z p‖ ≤
        1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := fun p hp ↦ by
      have hpr := hS p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr (by have := hpr.two_le; omega)
      have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
      obtain ⟨h1, h2⟩ := hz_half p hp
      rw [show ‖Complex.log (1 - z p) + z p‖ = ‖-Complex.log (1 - z p) - z p‖ by
        rw [← norm_neg]; congr 1; ring]
      exact (Complex.norm_neg_log_one_sub_sub_le (h1.trans h2)).trans
        ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((one_div_pow (p : ℝ) 2).le.trans
          (one_div_le_one_div_of_le (mul_pos hp_pos hp1_pos) (by nlinarith))))
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt)).trans
      ((sum_inv_mul_sub_one_le_one fun p hp ↦ (hS p hp).two_le).trans (by norm_num))
  · rw [show ∏ p ∈ S, (1 - z p) = Complex.exp (∑ p ∈ S, Complex.log (1 - z p)) by
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun p hp ↦ (Complex.exp_log (hne0 p hp)).symm]
    congr 1; dsimp only [w]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Summability of `n ↦ (n : ℝ) * exp (-n / X)` for `X > 0`. -/
private lemma summable_nat_mul_exp_neg_div {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
  set r : ℝ := Real.exp (-1 / (2 * X))
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr
    (by rw [neg_div]; linarith [div_pos one_pos (by linarith : 0 < 2 * X)])
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left (2 * X)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have h1 : (n : ℝ) ≤ 2 * X * Real.exp ((n : ℝ) / (2 * X)) :=
    ((div_le_iff₀ (by positivity)).mp
      (by linarith [Real.add_one_le_exp ((n : ℝ) / (2 * X))])).trans_eq (mul_comm _ _)
  have hrn : r ^ n = Real.exp (-(n : ℝ) / (2 * X)) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsp : Real.exp (-(n : ℝ) / X) =
      Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hX.ne']; ring
  rw [hrn, hsp]
  calc (n : ℝ) * (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)))
      ≤ (2 * X * Real.exp ((n : ℝ) / (2 * X))) *
          (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) := by gcongr
    _ = 2 * X * (Real.exp ((n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) *
          Real.exp (-(n : ℝ) / (2 * X)) := by ring
    _ = 2 * X * Real.exp (-(n : ℝ) / (2 * X)) := by
        rw [← Real.exp_add, show (n : ℝ) / (2 * X) + -(n : ℝ) / (2 * X) = 0 by ring,
          Real.exp_zero, mul_one]

/-- Pointwise bound on smoothed von Mangoldt terms for `σ ≥ 1`. -/
private lemma norm_vonMangoldt_smooth_term_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X σ : ℝ}
    (hσ : 1 ≤ σ) (n : ℕ) :
    ‖χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)‖ ≤
      (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re, ofReal_re]
    have hΛ : Λ n ≤ (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans (by
      linarith [Real.log_le_sub_one_of_pos hn_pos])
    have hpow : (n : ℝ) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by linarith)
    calc ‖χ n‖ * Λ n * (n : ℝ) ^ (-σ) * Real.exp (-(n : ℝ) / X)
        ≤ 1 * (n : ℝ) * 1 * Real.exp (-(n : ℝ) / X) := by gcongr; exact χ.norm_le_one n
      _ = (n : ℝ) * Real.exp (-(n : ℝ) / X) := by ring

/-- Continuity of the smoothed von Mangoldt series on `[s₁, 2]` (`1 ≤ s₁`). -/
private lemma continuousOn_tsum_vonMangoldt_smooth {q : ℕ} (χ : DirichletCharacter ℂ q) {X s₁ : ℝ}
    (hX : 0 < X) (hs₁ : 1 ≤ s₁) :
    ContinuousOn (fun σ : ℝ ↦
      ∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ))
      (Set.Icc s₁ 2) := by
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_tsum (u := fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / X)) ?_
      (summable_nat_mul_exp_neg_div hX) fun n σ ↦
        norm_vonMangoldt_smooth_term_le χ (hs₁.trans σ.2.1) n)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  · refine (((continuous_const.mul continuous_const).mul ?_).mul continuous_const)
    exact Continuous.cpow continuous_const
      (Complex.continuous_ofReal.comp continuous_subtype_val).neg
      (fun _ ↦ Or.inl (by simp [Nat.pos_of_ne_zero hn]))

/-- Termwise integration and interchange for the smoothed von Mangoldt series on `[s₁, 2]`. -/
private lemma integral_vonMangoldt_smooth_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) {X s₁ : ℝ}
    (hX : 0 < X) (hs₁1 : 1 ≤ s₁) (hs₁2 : s₁ ≤ 2) :
    Summable (fun n : ℕ ↦ χ.eulerLogCoeff n * (((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Real.exp (-(n : ℝ) / X) : ℂ)) ∧
      (∫ σ in s₁..2,
          ∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) =
        ∑' n : ℕ, χ.eulerLogCoeff n * (((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.exp (-(n : ℝ) / X) : ℂ) := by
  have hterm_int : ∀ n : ℕ,
      (∫ σ in s₁..2,
          χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) =
        χ.eulerLogCoeff n * (((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.exp (-(n : ℝ) / X) : ℂ) := fun n ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hpull : (∫ σ in s₁..2,
          χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) =
          χ n * (Λ n : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ) *
            ∫ σ in s₁..2, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun σ _ ↦ ?_
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          Complex.ofReal_cpow hn_pos.le]; ring
      have hreal_int : (∫ σ in s₁..2, ((n : ℝ) ^ (-σ) : ℝ)) =
          ((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹) / Real.log (n : ℝ) := by
        have hderiv : ∀ σ ∈ Set.uIcc s₁ 2,
            HasDerivAt (fun t : ℝ ↦ -((n : ℝ) ^ (-t)) / Real.log (n : ℝ)) ((n : ℝ) ^ (-σ)) σ := by
          intro σ _
          have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) ^ (-t))
              (-(n : ℝ) ^ (-σ) * Real.log (n : ℝ)) σ := by
            have heq : (fun t : ℝ ↦ (n : ℝ) ^ (-t)) =
                fun t : ℝ ↦ Real.exp (-t * Real.log (n : ℝ)) := by
              ext t; rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
            rw [heq]
            have hd := ((hasDerivAt_neg σ).mul_const (Real.log (n : ℝ))).exp
            have hval : Real.exp (-σ * Real.log (n : ℝ)) * (-1 * Real.log (n : ℝ)) =
                -(n : ℝ) ^ (-σ) * Real.log (n : ℝ) := by
              rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-σ)]; ring
            rwa [hval] at hd
          convert h1.neg.div_const (Real.log (n : ℝ)) using 1; field_simp [hlog_pos.ne']
        have hcont : Continuous fun t : ℝ ↦ (n : ℝ) ^ (-t) :=
          continuous_const.rpow continuous_neg (fun _ ↦ Or.inl hn_pos.ne')
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable s₁ 2),
          Real.rpow_neg hn_pos.le, Real.rpow_two]; ring
      rw [hpull, intervalIntegral.integral_ofReal, hreal_int, χ.eulerLogCoeff_apply,
        Complex.ofReal_div]; ring
  have hF_int : ∀ n : ℕ, IntegrableOn
      (fun σ : ℝ ↦ χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ))
      (Set.Ioc s₁ 2) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hcont : Continuous fun σ : ℝ ↦
        χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ) := by
      refine ((continuous_const.mul continuous_const).mul ?_).mul continuous_const
      exact Continuous.cpow continuous_const Complex.continuous_ofReal.neg
        (fun _ ↦ Or.inl (by simp [Nat.pos_of_ne_zero hn]))
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsum_norm_int : Summable fun n : ℕ ↦
      ∫ σ in Set.Ioc s₁ 2,
        ‖χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)‖ := by
    refine (summable_nat_mul_exp_neg_div hX).of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle := setIntegral_mono_on (hF_int n).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun σ hσ ↦ norm_vonMangoldt_smooth_term_le χ (hs₁1.trans hσ.1.le) n
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle
    exact hle.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  refine ⟨(hasSum_integral_of_summable_integral_norm hF_int hsum_norm_int).summable.congr
      fun n ↦ by rw [← intervalIntegral.integral_of_le hs₁2, hterm_int n], ?_⟩
  rw [intervalIntegral.integral_of_le hs₁2,
    ← integral_tsum_of_summable_integral_norm hF_int hsum_norm_int]
  refine tsum_congr fun n ↦ by rw [← intervalIntegral.integral_of_le hs₁2, hterm_int n]

/-- Head error bound on primes `p ≤ ⌊X⌋₊` between the integrated smoothed Euler-log sum and
`∑_{p ≤ ⌊X⌋₊} χ(p) p^{-s₁}`. -/
private lemma norm_head_eulerLogCoeff_smooth_sub_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X s₁ : ℝ} (hX : 2 ≤ X) (hs₁1 : 1 ≤ s₁) :
    ‖∑ p ∈ Nat.primesLE ⌊X⌋₊,
      (χ.eulerLogCoeff p * (((p : ℝ) ^ (-s₁) - ((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.exp (-(p : ℝ) / X) : ℂ) -
        χ p * (p : ℂ) ^ (-(s₁ : ℂ)))‖ ≤ 2 := by
  have hX_pos : 0 < X := by linarith
  have hpt : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
      ‖χ.eulerLogCoeff p * (((p : ℝ) ^ (-s₁) - ((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (Real.exp (-(p : ℝ) / X) : ℂ) - χ p * (p : ℂ) ^ (-(s₁ : ℂ))‖ ≤
        1 / X + 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
    intro p hp
    obtain ⟨_, hpr⟩ := Nat.mem_primesLE.mp hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr (by have := hpr.two_le; omega)
    have hdiff_eq : χ.eulerLogCoeff p * (((p : ℝ) ^ (-s₁) - ((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Real.exp (-(p : ℝ) / X) : ℂ) - χ p * (p : ℂ) ^ (-(s₁ : ℂ)) =
        χ p * ((((p : ℝ) ^ (-s₁) * (Real.exp (-(p : ℝ) / X) - 1) : ℝ) : ℂ) -
          (((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) : ℝ)) := by
      rw [χ.eulerLogCoeff_prime hpr, show (p : ℂ) ^ (-(s₁ : ℂ)) = (((p : ℝ) ^ (-s₁) : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]]
      push_cast; ring
    rw [hdiff_eq, norm_mul]
    have hneg_div : -(p : ℝ) / X ≤ 0 := by rw [neg_div]; linarith [div_pos hp_pos hX_pos]
    have h1 : |Real.exp (-(p : ℝ) / X) - 1| ≤ (p : ℝ) / X := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg_div)), neg_sub, neg_div]
      linarith [Real.add_one_le_exp (-((p : ℝ) / X))]
    have hp_rpow_le : (p : ℝ) ^ (-s₁) ≤ (p : ℝ)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) (by linarith)).trans_eq
        (Real.rpow_neg_one _)
    have h2 : |(p : ℝ) ^ (-s₁) * (Real.exp (-(p : ℝ) / X) - 1)| ≤ 1 / X := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
      exact (mul_le_mul hp_rpow_le h1 (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hp_pos.ne'])
    have h3 : ((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) ≤
        1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      exact ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hneg_div) (by positivity)).trans_eq
        (by rw [mul_one, one_div])).trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    calc ‖χ p‖ * ‖((((p : ℝ) ^ (-s₁) * (Real.exp (-(p : ℝ) / X) - 1) : ℝ) : ℂ) -
            (((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) : ℝ))‖
        ≤ 1 * (‖(((p : ℝ) ^ (-s₁) * (Real.exp (-(p : ℝ) / X) - 1) : ℝ) : ℂ)‖ +
            ‖((((p : ℝ) ^ 2)⁻¹ * Real.exp (-(p : ℝ) / X) : ℝ) : ℂ)‖) := by
          gcongr; exacts [χ.norm_le_one p, norm_sub_le _ _]
      _ ≤ 1 / X + 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          rw [one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (by positivity)]; linarith
  have hcard_le : ((Nat.primesLE ⌊X⌋₊).card : ℝ) ≤ X :=
    ((Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩)).trans
      (by simp)).trans (Nat.floor_le hX_pos.le)
  have hsum_inv : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 1 :=
    sum_inv_mul_sub_one_le_one fun p hp ↦ (Nat.mem_primesLE.mp hp).2.two_le
  exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans_eq
    (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]))).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hcard_le (by positivity)) hsum_inv).trans_eq
      (by field_simp [hX_pos.ne']; ring))

/-- Complement tail bound on `n ∉ Nat.primesLE ⌊X⌋₊` for the integrated smoothed Euler-log sum. -/
private lemma norm_compl_eulerLogCoeff_smooth_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X s₁ : ℝ} (hX : 2 ≤ X) (hs₁1 : 1 ≤ s₁) (hs₁2 : s₁ ≤ 2) :
    ‖∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ),
      χ.eulerLogCoeff n.1 * (((n.1 : ℝ) ^ (-s₁) - ((n.1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        (Real.exp (-(n.1 : ℝ) / X) : ℂ)‖ ≤
      (2 * ∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ)) + 8 := by
  have hX_pos : 0 < X := by linarith
  set T : ℕ → ℂ := fun n ↦
    χ.eulerLogCoeff n * (((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)
  let f_np : ℕ → ℝ := fun n ↦ 2 * ((if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ))
  let f_gm : ℕ → ℝ := fun n ↦ (1 / X) * Real.exp (-(n : ℝ) / X)
  have hpt_T : ∀ n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), ‖T n.1‖ ≤ f_np n.1 + f_gm n.1 := by
    intro ⟨n, hn⟩
    have hn_not : n ∉ Nat.primesLE ⌊X⌋₊ := by simpa using hn
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simp only [T, DirichletCharacter.eulerLogCoeff_zero, zero_mul, norm_zero, f_np, f_gm]
        split_ifs <;> positivity
      · simp only [T, DirichletCharacter.eulerLogCoeff_one, zero_mul, norm_zero, f_np, f_gm]
        split_ifs <;> positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hdiff_nn : 0 ≤ (n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ := by
        refine sub_nonneg.mpr ?_
        rw [← Real.rpow_two, ← Real.rpow_neg hn_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hdiff_le : (n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ :=
        (sub_le_self _ (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans_eq (Real.rpow_neg_one _))
      have hneg_div : -(n : ℝ) / X ≤ 0 := by rw [neg_div]; linarith [div_pos hn_pos hX_pos]
      dsimp only [T]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (Real.exp_pos _).le]
      by_cases hpr : n.Prime
      · have hgt : ⌊X⌋₊ < n := by
          by_contra hle; push Not at hle; exact hn_not (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
        have hn_gtX : X < (n : ℝ) := (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast hgt)
        have hinv_le : (n : ℝ)⁻¹ ≤ 1 / X := by rw [one_div]; exact inv_anti₀ hX_pos hn_gtX.le
        simp only [f_np, hpr, ↓reduceIte, zero_div, mul_zero, zero_add, f_gm]
        calc ‖χ.eulerLogCoeff n‖ * ((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹) *
                Real.exp (-(n : ℝ) / X)
            ≤ 1 * (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / X) := by
              gcongr; exact χ.norm_eulerLogCoeff_le_one n
          _ ≤ 1 * (1 / X) * Real.exp (-(n : ℝ) / X) := by gcongr
          _ = (1 / X) * Real.exp (-(n : ℝ) / X) := by ring
      · have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
          (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
            (Real.log_le_log two_pos (by exact_mod_cast hn2))
        have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
        have heul : ‖χ.eulerLogCoeff n‖ ≤ 2 * Λ n := by
          rw [χ.eulerLogCoeff_apply, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Real.norm_of_nonneg hlog_pos.le, div_le_iff₀ hlog_pos]
          have h1 : ‖χ n‖ * Λ n ≤ Λ n :=
            (mul_le_mul_of_nonneg_right (χ.norm_le_one n)
              ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
          nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
        simp only [f_np, hpr, ↓reduceIte]
        calc ‖χ.eulerLogCoeff n‖ * ((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹) *
                Real.exp (-(n : ℝ) / X)
            ≤ (2 * Λ n) * (n : ℝ)⁻¹ * 1 := by gcongr; exact Real.exp_le_one_iff.mpr hneg_div
          _ = 2 * (Λ n / (n : ℝ)) := by rw [mul_one, div_eq_mul_inv, mul_assoc]
          _ ≤ 2 * (Λ n / (n : ℝ)) + f_gm n := le_add_of_nonneg_right (by dsimp [f_gm]; positivity)
  set r : ℝ := Real.exp (-1 / X)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [div_pos one_pos hX_pos])
  have hsum_geom : Summable f_gm :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 / X)).congr fun n ↦ by
      dsimp [r, f_gm]; rw [← Real.exp_nat_mul]; congr 2; ring
  have hsum_np : Summable f_np := ArithmeticFunction.vonMangoldt.summable_nonprime_div.mul_left 2
  have hsum_dom : Summable fun n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ) ↦ f_np n.1 + f_gm n.1 :=
    (hsum_np.comp_injective Subtype.val_injective).add
      (hsum_geom.comp_injective Subtype.val_injective)
  have hsum_Tn : Summable fun n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ) ↦ ‖T n.1‖ :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_T
  have hgeom_le : ∑' n : ℕ, f_gm n ≤ 8 := by
    rw [show f_gm = fun n : ℕ ↦ (1 / X) * r ^ n by
      ext n; dsimp [r, f_gm]; rw [← Real.exp_nat_mul]; congr 2; ring,
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have h1_sub : 1 / (2 * X) ≤ 1 - r := by
      have hle : r ≤ (1 + 1 / X)⁻¹ :=
        (show r = (Real.exp (1 / X))⁻¹ by dsimp [r]; rw [← Real.exp_neg]; congr 1; ring) ▸
          inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / X)])
      have h2 : 1 - (1 + 1 / X)⁻¹ = 1 / (X + 1) := by
        have : (X + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hX_pos.ne', this]; ring
      linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < X + 1)
        (by linarith : X + 1 ≤ 2 * X)]
    have hinv_le : (1 - r)⁻¹ ≤ 2 * X := by
      simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * X)) h1_sub
    calc (1 / X) * (1 - r)⁻¹ ≤ (1 / X) * (2 * X) := by gcongr
      _ = 2 := by field_simp [hX_pos.ne']
      _ ≤ 8 := by norm_num
  calc ‖∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), T n.1‖
      ≤ ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), ‖T n.1‖ := norm_tsum_le_tsum_norm hsum_Tn
    _ ≤ ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), (f_np n.1 + f_gm n.1) :=
          hsum_Tn.tsum_le_tsum hpt_T hsum_dom
    _ = (∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), f_np n.1) +
          ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), f_gm n.1 :=
          (hsum_np.comp_injective Subtype.val_injective).tsum_add
            (hsum_geom.comp_injective Subtype.val_injective)
    _ ≤ (2 * ∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ)) + ∑' n : ℕ, f_gm n := by
          gcongr
          · rw [show (2 * ∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ)) =
                ∑' n : ℕ, f_np n by dsimp [f_np]; rw [tsum_mul_left]]
            exact (hsum_np.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj
              Subtype.val Subtype.val_injective
              (fun _ _ ↦ by dsimp [f_np]; split_ifs <;> positivity) (fun _ ↦ le_rfl) hsum_np
          · exact (hsum_geom.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj
              Subtype.val Subtype.val_injective (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_geom
    _ ≤ (2 * ∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ)) + 8 := by linarith

/-- Comparison between the integrated smoothed von Mangoldt sum on `[s₁, 2]` (`1 ≤ s₁ ≤ 2`) and the
truncated prime Dirichlet polynomial `∑_{p ≤ ⌊X⌋₊} χ(p) p^{-s₁}`, with an absolute constant error
independent of `q`, `χ`, `X ≥ 2`, and `s₁ ∈ [1, 2]`. -/
private lemma exists_norm_integral_vonMangoldt_smooth_sub_primesLE_le :
    ∃ C_int : ℝ, 0 < C_int ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {X s₁ : ℝ},
      2 ≤ X → 1 ≤ s₁ → s₁ ≤ 2 →
      ‖(∫ σ in s₁..2,
          ∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)) -
          ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(s₁ : ℂ))‖ ≤ C_int := by
  set C_np : ℝ := 2 * ∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ)
  have hC_np_nn : 0 ≤ C_np :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
  refine ⟨C_np + 10, by linarith, fun {q} χ {X s₁} hX hs₁1 hs₁2 ↦ ?_⟩
  obtain ⟨hT_sum, hinterchange⟩ :=
    integral_vonMangoldt_smooth_eq_tsum χ (X := X) (by linarith) hs₁1 hs₁2
  set T : ℕ → ℂ := fun n ↦
    χ.eulerLogCoeff n * (((n : ℝ) ^ (-s₁) - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)
  rw [hinterchange, show (∑' n : ℕ, T n) - ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(s₁ : ℂ)) =
      (∑ p ∈ Nat.primesLE ⌊X⌋₊, (T p - χ p * (p : ℂ) ^ (-(s₁ : ℂ)))) +
        ∑' n : ↑((Nat.primesLE ⌊X⌋₊ : Set ℕ)ᶜ), T n.1 by
      rw [← hT_sum.sum_add_tsum_compl (s := Nat.primesLE ⌊X⌋₊), Finset.sum_sub_distrib]; ring]
  exact ((norm_add_le _ _).trans (add_le_add (norm_head_eulerLogCoeff_smooth_sub_le χ hX hs₁1)
    (norm_compl_eulerLogCoeff_smooth_le χ hX hs₁1 hs₁2))).trans_eq (by ring)

/-- Number of distinct prime divisors bound `(q.primeFactors.card : ℝ) ≤ 2 * Real.log q` for
`q ≥ 1`. -/
private lemma card_primeFactors_le_two_mul_log {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have hpow : (2 : ℕ) ^ q.primeFactors.card ≤ q := by
    calc (2 : ℕ) ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) (by exact_mod_cast hpow :
      ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ))
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) q.primeFactors.card]

/-- Rewriting the difference between the primitive character prime sum and the Euler-factor prime
sum over `q.primeFactors` as the imprimitive prime sum minus the prime-divisor tail `p > X`. -/
private lemma sum_primesLE_primitive_sub_primeFactors_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X s₁ : ℝ} (hX : 2 ≤ X) (hs₁1 : 1 ≤ s₁) :
    let χ₀ := χ.primitiveCharacter
    let tail : ℂ := ∑ p ∈ q.primeFactors \ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))
    (∑ p ∈ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))) -
        (∑ p ∈ q.primeFactors, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))) =
      (∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(s₁ : ℂ))) - tail ∧
    ‖tail‖ ≤ 2 * (Real.log (q : ℝ) / X) := by
  classical
  set χ₀ := χ.primitiveCharacter
  set P_tail : Finset ℕ := q.primeFactors \ Nat.primesLE ⌊X⌋₊
  have hX_pos : 0 < X := by linarith
  have hq_pos : 0 < q := NeZero.pos q
  refine ⟨?_, ?_⟩
  · have hsplit_q : ∑ p ∈ q.primeFactors, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ)) =
        (∑ p ∈ q.primeFactors ∩ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))) +
        ∑ p ∈ P_tail, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ)) := by
      rw [← Finset.sum_union disjoint_inf_sdiff]; congr 1; ext p; simp [P_tail]
    have hsplit_X : ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ)) =
        (∑ p ∈ Nat.primesLE ⌊X⌋₊ \ q.primeFactors, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))) +
        ∑ p ∈ q.primeFactors ∩ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ)) := by
      rw [Finset.inter_comm,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter (Nat.primesLE ⌊X⌋₊) q.primeFactors),
        Finset.sdiff_union_inter]
    have hsplit_χ : ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(s₁ : ℂ)) =
        ∑ p ∈ Nat.primesLE ⌊X⌋₊ \ q.primeFactors, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ)) := by
      conv_lhs =>
        rw [← Finset.sdiff_union_inter (Nat.primesLE ⌊X⌋₊) q.primeFactors,
          Finset.sum_union (Finset.disjoint_sdiff_inter (Nat.primesLE ⌊X⌋₊) q.primeFactors)]
      have hzero : ∑ p ∈ Nat.primesLE ⌊X⌋₊ ∩ q.primeFactors, χ p * (p : ℂ) ^ (-(s₁ : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        obtain ⟨hpr_mem, hpf_mem⟩ := Finset.mem_inter.mp hp
        have hpr : p.Prime := (Nat.mem_primesLE.mp hpr_mem).2
        have hnu : ¬ IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]; intro hcop
          exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
            Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hpf_mem)))
        rw [MulChar.map_nonunit χ hnu, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hpr_mem, hnot_pf⟩ := Finset.mem_sdiff.mp hp
      have hpr : p.Prime := (Nat.mem_primesLE.mp hpr_mem).2
      have hcop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr
        (hpr.coprime_iff_not_dvd.mpr fun hd ↦
          hnot_pf (Nat.mem_primeFactors.mpr ⟨hpr, hd, hq_pos.ne'⟩))
      have heq_p : χ p = χ₀ p := by
        conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ χ.conductor_dvd_level hcop
      rw [heq_p]
    rw [hsplit_q, hsplit_X, hsplit_χ]; ring
  · have hpt : ∀ p ∈ P_tail, ‖χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))‖ ≤ 1 / X := fun p hp ↦ by
      obtain ⟨hpf, hnotX⟩ := Finset.mem_sdiff.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hgt : ⌊X⌋₊ < p := by
        by_contra hle; push Not at hle; exact hnotX (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
      have hp_gtX : X < (p : ℝ) := (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast hgt)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
        ofReal_re]
      calc ‖χ₀ p‖ * (p : ℝ) ^ (-s₁)
          ≤ 1 * (p : ℝ)⁻¹ :=
            mul_le_mul (χ₀.norm_le_one p)
              ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le)
                (by linarith)).trans_eq (Real.rpow_neg_one _))
              (Real.rpow_nonneg hp_pos.le _) zero_le_one
        _ ≤ 1 / X := by rw [one_mul, one_div]; exact inv_anti₀ hX_pos hp_gtX.le
    have hcard : (P_tail.card : ℝ) ≤ 2 * Real.log (q : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans
        (card_primeFactors_le_two_mul_log hq_pos)
    calc ‖∑ p ∈ P_tail, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))‖
        ≤ ∑ p ∈ P_tail, ‖χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_tail, (1 / X) := Finset.sum_le_sum hpt
      _ = (P_tail.card : ℝ) * (1 / X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (q : ℝ)) * (1 / X) := by gcongr
      _ = 2 * (Real.log (q : ℝ) / X) := by ring

/-! ### 2. General Short Euler Product Approximation on `(1, 2]` -/

/-- **General short Euler product approximation on `(1, 2]` under a zero-free rectangle**:
there exists an absolute constant `C > 0` such that for every modulus `q ≥ 2`, every nonprincipal
Dirichlet character `χ` modulo `q`, and all parameters `0 < η ≤ 1 / 4`, `8 ≤ H`, `2 ≤ X`,
`1 < s₁ ≤ 2`, if `HasNoZeroInBox χ (1 - η) H`, then
`χ.LFunction (s₁ : ℂ) = exp ((∑_{p ≤ ⌊X⌋₊} χ(p) p^{-s₁}) + z)` with
`‖z‖ ≤ C * (1 + log q / X + η^{-3} * (log q + log (H + 4)) *`
`(X^{-η / 2} + X^2 * exp (-(H - 2) / 2)))`. -/
theorem exists_shortEuler_of_hasNoZeroInBox_gt_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      2 ≤ q → χ ≠ 1 → ∀ {η H X s₁ : ℝ},
        0 < η → η ≤ 1 / 4 → 8 ≤ H → 2 ≤ X → 1 < s₁ → s₁ ≤ 2 →
        HasNoZeroInBox χ (1 - η) H →
        ∃ z : ℂ,
          ‖z‖ ≤ C * (1 + Real.log (q : ℝ) / X +
            (1 / η ^ 3) * (Real.log (q : ℝ) + Real.log (H + 4)) *
              (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2))) ∧
          χ.LFunction (s₁ : ℂ) =
            Complex.exp ((∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(s₁ : ℂ))) + z) := by
  obtain ⟨C_sm, hC_sm, hsm⟩ := exists_norm_tsum_vonMangoldt_smooth_add_logDeriv_le
  obtain ⟨C_int, hC_int, hint⟩ := exists_norm_integral_vonMangoldt_smooth_sub_primesLE_le
  set C : ℝ := max (4 + C_int) (max 2 C_sm)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {q} _ {χ} hq hχ {η H X s₁} hη0 hη1 hH hX hs₁1 hs₁2 hZF ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  set q₀ : ℕ := χ.conductor
  have _ : NeZero q₀ := ⟨χ.conductor_ne_zero⟩
  have hq₀_ne1 : q₀ ≠ 1 := fun h1 ↦ hχ (eq_one_iff_conductor_eq_one.mpr h1)
  have hq₀_ge2 : 2 ≤ q₀ := by have := χ.conductor_ne_zero; omega
  have hq₀_le : q₀ ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  set χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀_ne1 : χ₀ ≠ 1 := fun h1 ↦ hχ (by
    rw [← χ.changeLevel_primitiveCharacter]; dsimp [χ₀] at h1; rw [h1, changeLevel_one])
  have hZF₀ : HasNoZeroInBox χ₀ (1 - η) H :=
    (hasNoZeroInBox_primitiveCharacter_iff hχ (by linarith) H).mpr hZF
  let S_sm : ℝ → ℂ := fun σ ↦
    ∑' n : ℕ, χ₀ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (Real.exp (-(n : ℝ) / X) : ℂ)
  have hS_cont : ContinuousOn S_sm (Set.Icc s₁ 2) :=
    continuousOn_tsum_vonMangoldt_smooth χ₀ hX_pos hs₁1.le
  have hld_cont : ContinuousOn (fun σ : ℝ ↦ logDeriv χ₀.LFunction (σ : ℂ)) (Set.Icc s₁ 2) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₀ (Or.inl hχ₀_ne1)
        (by simpa using hs₁1.le.trans ht.1)
    · exact ((DirichletCharacter.differentiable_LFunction hχ₀_ne1).contDiff.continuous_deriv
        le_rfl).comp Complex.continuous_ofReal |>.continuousOn
    · exact ((DirichletCharacter.differentiable_LFunction hχ₀_ne1).continuous.comp
        Complex.continuous_ofReal).continuousOn
  set E_sm : ℝ := (1 / η ^ 3) * (Real.log (q : ℝ) + Real.log (H + 4)) *
    (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2))
  have hE_sm_nn : 0 ≤ E_sm := by
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hlogH : 0 ≤ Real.log (H + 4) := Real.log_nonneg (by linarith)
    dsimp [E_sm]; positivity
  have hint_diff : ‖(∫ σ in s₁..2, -logDeriv χ₀.LFunction (σ : ℂ)) -
      ∫ σ in s₁..2, S_sm σ‖ ≤ C_sm * E_sm := by
    have heq : (∫ σ in s₁..2, -logDeriv χ₀.LFunction (σ : ℂ)) - (∫ σ in s₁..2, S_sm σ) =
        -(∫ σ in s₁..2, (S_sm σ + logDeriv χ₀.LFunction (σ : ℂ))) := by
      have hsub_int := intervalIntegral.integral_sub (μ := volume)
        (f := fun σ : ℝ ↦ -logDeriv χ₀.LFunction (σ : ℂ)) (g := S_sm)
        (hld_cont.neg.intervalIntegrable_of_Icc hs₁2) (hS_cont.intervalIntegrable_of_Icc hs₁2)
      rw [← intervalIntegral.integral_neg, ← hsub_int]
      exact intervalIntegral.integral_congr fun σ _ ↦ by ring
    rw [heq, norm_neg]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_sm * E_sm)
      (a := s₁) (b := 2) fun σ hσ ↦ by
        rw [Set.uIoc_of_le hs₁2] at hσ
        have h1 := hsm hq₀_ge2 hχ₀_prim hη0 hη1 hH hX (hs₁1.le.trans hσ.1.le) hσ.2 hZF₀
        have hlog_le : Real.log (q₀ : ℝ) ≤ Real.log (q : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < q₀)) (by exact_mod_cast hq₀_le)
        refine h1.trans ?_; dsimp only [E_sm]; rw [← mul_assoc, ← mul_assoc]; gcongr
    have habs : |2 - s₁| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact hbd_int.trans (mul_le_of_le_one_right (by positivity) habs)
  obtain ⟨w₂, hw₂_bd, hw₂_exp⟩ := exists_exp_eq_LFunction_two χ₀
  have hL₀ := LFunction_eq_LFunction_two_mul_exp_integral hχ₀_ne1 hs₁1.le hs₁2
  have hsm_int := hint χ₀ hX hs₁1.le hs₁2
  obtain ⟨w_fac, hw_fac_bd, hfac_exp⟩ := prod_primes_one_sub_cpow_eq_exp χ₀
    (S := q.primeFactors) (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    (s := (s₁ : ℂ)) (by simpa using hs₁1.le)
  have hL_fac : χ.LFunction (s₁ : ℂ) = χ₀.LFunction (s₁ : ℂ) *
      ∏ p ∈ q.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))) := by
    have h := LFunction_changeLevel χ.conductor_dvd_level χ₀ (Or.inl hχ₀_ne1) (s := (s₁ : ℂ))
    rwa [χ.changeLevel_primitiveCharacter] at h
  obtain ⟨hsum_id, htail_bd⟩ := sum_primesLE_primitive_sub_primeFactors_eq χ hX hs₁1.le
  set tail : ℂ := ∑ p ∈ q.primeFactors \ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))
  set z : ℂ := w₂ + ((∫ σ in s₁..2, -logDeriv χ₀.LFunction (σ : ℂ)) - ∫ σ in s₁..2, S_sm σ) +
      ((∫ σ in s₁..2, S_sm σ) - ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))) +
      w_fac - tail
  refine ⟨z, ?_, ?_⟩
  · have hlogq_nn : 0 ≤ Real.log (q : ℝ) / X :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) hX_pos.le
    have hC1 : 4 + C_int ≤ C := le_max_left _ _
    have hC2 : (2 : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC3 : C_sm ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hnorm_z : ‖z‖ ≤ ‖w₂‖ +
        ‖(∫ σ in s₁..2, -logDeriv χ₀.LFunction (σ : ℂ)) - ∫ σ in s₁..2, S_sm σ‖ +
        ‖(∫ σ in s₁..2, S_sm σ) - ∑ p ∈ Nat.primesLE ⌊X⌋₊, χ₀ p * (p : ℂ) ^ (-(s₁ : ℂ))‖ +
        ‖w_fac‖ + ‖tail‖ := by
      dsimp only [z]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    have hbound : ‖z‖ ≤ (4 + C_int) + 2 * (Real.log (q : ℝ) / X) + C_sm * E_sm := by linarith
    calc ‖z‖ ≤ (4 + C_int) + 2 * (Real.log (q : ℝ) / X) + C_sm * E_sm := hbound
      _ ≤ C * 1 + C * (Real.log (q : ℝ) / X) + C * E_sm := by nlinarith
      _ = C * (1 + Real.log (q : ℝ) / X + E_sm) := by ring
  · rw [hL_fac, hL₀, hw₂_exp, hfac_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [z, tail]; linear_combination hsum_id

/-- **Real-part logarithmic-modulus corollary on `(1, 2]`**:
there exists an absolute constant `C > 0` such that for every modulus `q ≥ 2`, every nonprincipal
Dirichlet character `χ` modulo `q`, and all parameters `0 < η ≤ 1 / 4`, `8 ≤ H`, `2 ≤ X`,
`1 < s₁ ≤ 2`, if `HasNoZeroInBox χ (1 - η) H`, then
`|Real.log ‖χ.LFunction (s₁ : ℂ)‖ - ∑_{p ≤ ⌊X⌋₊} (χ p).re * p^{-s₁}|` is bounded by
`C * (1 + log q / X + η^{-3} * (log q + log (H + 4)) *`
`(X^{-η / 2} + X^2 * exp (-(H - 2) / 2)))`. -/
theorem exists_abs_log_norm_LFunction_sub_shortEuler_le_gt_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      2 ≤ q → χ ≠ 1 → ∀ {η H X s₁ : ℝ},
        0 < η → η ≤ 1 / 4 → 8 ≤ H → 2 ≤ X → 1 < s₁ → s₁ ≤ 2 →
        HasNoZeroInBox χ (1 - η) H →
        |Real.log ‖χ.LFunction (s₁ : ℂ)‖ -
            ∑ p ∈ Nat.primesLE ⌊X⌋₊, (χ p).re * (p : ℝ) ^ (-s₁)| ≤
          C * (1 + Real.log (q : ℝ) / X +
            (1 / η ^ 3) * (Real.log (q : ℝ) + Real.log (H + 4)) *
              (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2))) := by
  obtain ⟨C, hC, hmain⟩ := exists_shortEuler_of_hasNoZeroInBox_gt_one
  refine ⟨C, hC, fun {q} _ {χ} hq hχ {η H X s₁} hη0 hη1 hH hX hs₁1 hs₁2 hZF ↦ ?_⟩
  obtain ⟨z, hz, hL⟩ := hmain hq hχ hη0 hη1 hH hX hs₁1 hs₁2 hZF
  rw [hL, Complex.norm_exp, Real.log_exp, add_re]
  have hre : (∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(s₁ : ℂ))).re =
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (χ p).re * (p : ℝ) ^ (-s₁) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp_pos.le]
    simp [Complex.mul_re]
  rw [hre, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm z).trans hz

/-! ### 3. Variable Zero-Free Box Specialization and Upper Bounds at `s = 1 + 1 / log q` -/

/-- Explicit Mertens second upper bound `∑_{p ≤ ⌊X⌋₊} 1 / p ≤ Real.log (Real.log X) + 46` for
`X ≥ 2`. -/
private lemma sum_primesLE_one_div_le_log_log_add {X : ℝ} (hX : 2 ≤ X) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log X) + 46 := by
  have h2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (le_rfl : (2 : ℝ) ≤ 2)
  rw [EulerProduct.mertensSecondSum_two] at h2
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hll2_gt : -1 < Real.log (Real.log 2) := by
    rw [Real.lt_log_iff_exp_lt hlog2_pos, Real.exp_neg]
    linarith [inv_strictAnti₀ two_pos (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1),
      Real.log_two_gt_d9]
  have hdiv2 : 15 / Real.log 2 ≤ 22 := by
    rw [div_le_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
  have hdivX : 15 / Real.log X ≤ 22 :=
    (div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log two_pos hX)).trans hdiv2
  have hX_bd := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hX
  rw [EulerProduct.mertensSecondSum_eq] at hX_bd
  rw [abs_le] at h2 hX_bd; linarith

/-- Analytic error-term bound for the variable zero-free box parameters
`η = L^{-(1 - θ)}`, `H = L^3`, `X = exp (10 * L^{1 - θ} * log L)` when
`L ≥ max 80 (4 ^ (1 / (1 - θ)))`. -/
private lemma variable_box_error_le_four {θ L : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hL_ge : max 80 ((4 : ℝ) ^ (1 / (1 - θ))) ≤ L) :
    let η : ℝ := L ^ (-(1 - θ))
    let H : ℝ := L ^ (3 : ℕ)
    let X : ℝ := Real.exp (10 * L ^ (1 - θ) * Real.log L)
    (0 < η ∧ η ≤ 1 / 4 ∧ 8 ≤ H ∧ 2 ≤ X) ∧
      1 + L / X + (1 / η ^ 3) * (L + Real.log (H + 4)) *
        (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) ≤ 4 := by
  have hL80 : 80 ≤ L := (le_max_left _ _).trans hL_ge
  have hL4 : (4 : ℝ) ^ (1 / (1 - θ)) ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  set η : ℝ := L ^ (-(1 - θ))
  set H : ℝ := L ^ (3 : ℕ)
  set X : ℝ := Real.exp (10 * L ^ (1 - θ) * Real.log L)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hL_pos _
  have hL_pow_ge4 : 4 ≤ L ^ (1 - θ) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / (1 - θ))) ^ (1 - θ) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1θ_pos.ne', Real.rpow_one]
      _ ≤ L ^ (1 - θ) := Real.rpow_le_rpow (by positivity) hL4 h1θ_pos.le
  have hη_le : η ≤ 1 / 4 := by
    rw [show η = (L ^ (1 - θ))⁻¹ from Real.rpow_neg hL_pos.le (1 - θ), one_div]
    exact inv_anti₀ (by norm_num) hL_pow_ge4
  have hH_ge8 : 8 ≤ H := by dsimp [H]; nlinarith [sq_nonneg L]
  have hlogL_ge1 : 1 ≤ Real.log L :=
    (Real.le_log_iff_exp_le hL_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogL_pos : 0 < Real.log L := by linarith
  have hX_ge2 : 2 ≤ X :=
    (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  refine ⟨⟨hη_pos, hη_le, hH_ge8, hX_ge2⟩, ?_⟩
  have hL_div_X : L / X ≤ 1 :=
    (div_le_one (by linarith)).mpr
      ((Real.exp_log hL_pos).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith)))
  have hL_pow_le : L ^ (1 - θ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one L)
  have hη_cube : 1 / η ^ 3 ≤ L ^ 3 := by
    rw [show 1 / η ^ 3 = (L ^ (1 - θ)) ^ 3 by
      rw [show η = (L ^ (1 - θ))⁻¹ from Real.rpow_neg hL_pos.le (1 - θ), one_div, inv_pow,
        inv_inv]]
    exact pow_le_pow_left₀ (by positivity) hL_pow_le 3
  have hlogH_le : Real.log (H + 4) ≤ L := by
    have h4 := Real.pow_div_factorial_le_exp L hL_pos.le 4
    norm_num [Nat.factorial] at h4
    have hL3 : 0 ≤ L ^ 3 := by positivity
    have hexpL : H + 4 ≤ Real.exp L := by
      dsimp [H]; nlinarith [sq_nonneg L, show L ^ 4 = L * L ^ 3 by ring]
    simpa using Real.log_le_log (by dsimp [H]; positivity) hexpL
  have hX_neg : X ^ (-(η / 2)) = (L ^ 5)⁻¹ := by
    dsimp only [X]; rw [← Real.exp_mul]
    have hprod : L ^ (1 - θ) * η = 1 := by
      dsimp [η]; rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
    rw [show 10 * L ^ (1 - θ) * Real.log L * -(η / 2) = (-5 : ℝ) * Real.log L by
      linear_combination (-5 * Real.log L) * hprod, mul_comm,
      ← Real.rpow_def_of_pos hL_pos, Real.rpow_neg hL_pos.le]; norm_cast
  have hX_tail : X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2) ≤ 6 / L ^ 6 := by
    have h1 : L ^ (1 - θ) * Real.log L ≤ L * L :=
      mul_le_mul hL_pow_le (by linarith [Real.log_le_sub_one_of_pos hL_pos]) hlogL_pos.le hL_pos.le
    have h2 : 42 * L ^ 2 + 2 ≤ L ^ 3 := by
      nlinarith [sq_nonneg L, show L ^ 3 = L * L ^ 2 by ring]
    have hprod_exp : X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2) ≤ Real.exp (-(L ^ 2)) := by
      rw [show X ^ (2 : ℝ) = Real.exp (20 * L ^ (1 - θ) * Real.log L) by
        dsimp only [X]; rw [← Real.exp_mul]; congr 1; ring, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [H]; linarith)
    have hfact := Real.pow_div_factorial_le_exp (L ^ 2) (sq_nonneg L) 3
    norm_num [Nat.factorial] at hfact; rw [show (L ^ 2) ^ 3 = L ^ 6 by ring] at hfact
    exact hprod_exp.trans (by
      rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]; linarith)
  have hfac1 : (1 / η ^ 3) * (L + Real.log (H + 4)) ≤ 2 * L ^ 4 :=
    (mul_le_mul hη_cube (show L + Real.log (H + 4) ≤ 2 * L by linarith)
      (by linarith [Real.log_nonneg (show 1 ≤ H + 4 by linarith)]) (by positivity)).trans_eq
      (by ring)
  have hterm_sm : (1 / η ^ 3) * (L + Real.log (H + 4)) *
      (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) ≤ 2 := by
    have h1 : 2 * L ^ 4 * ((L ^ 5)⁻¹ + 6 / L ^ 6) = 2 / L + 12 / L ^ 2 := by
      field_simp [hL_pos.ne']; ring
    have h2 : 2 / L ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
    have h3 : 12 / L ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have hmul := mul_le_mul hfac1 (add_le_add hX_neg.le hX_tail) (by positivity) (by positivity)
    linarith [hmul.trans_eq h1]
  linarith

/-- **Variable zero-free box specialization at `s = 1 + 1 / log q`**:
there exists an absolute constant `C₁ > 0` such that for every `θ ∈ (0, 1)`, every modulus `q ≥ 3`
with `log q ≥ max 80 (4 ^ (1 / (1 - θ)))`, and every nonprincipal character `χ` modulo `q` with
`HasNoZeroInBox χ (1 - (log q)^{-(1 - θ)}) ((log q)^3)`, setting
`X := exp (10 * (log q)^{1 - θ} * log (log q))`, we have both
`χ.LFunction (1 + 1 / log q) = exp ((∑_{p ≤ ⌊X⌋₊} χ(p) p^{-(1 + 1 / log q)}) + z)` with `‖z‖ ≤ C₁`
and `Real.log ‖χ.LFunction (1 + 1 / log q)‖ ≤ (1 - θ) * log (log q) + log (log (log q)) + C₁`. -/
theorem exists_shortEuler_variable_box_one_add_inv_log :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {θ : ℝ}, 0 < θ → θ < 1 →
      ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
        3 ≤ q → max 80 ((4 : ℝ) ^ (1 / (1 - θ))) ≤ Real.log (q : ℝ) →
        χ ≠ 1 →
        HasNoZeroInBox χ (1 - (Real.log (q : ℝ)) ^ (-(1 - θ))) ((Real.log (q : ℝ)) ^ (3 : ℕ)) →
        let X : ℝ := Real.exp (10 * (Real.log (q : ℝ)) ^ (1 - θ) * Real.log (Real.log (q : ℝ)))
        (∃ z : ℂ, ‖z‖ ≤ C₁ ∧
          χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ)) =
            Complex.exp
              ((∑ p ∈ Nat.primesLE ⌊X⌋₊,
                  χ p * (p : ℂ) ^ (-(1 + 1 / (Real.log (q : ℝ) : ℂ)))) + z)) ∧
        Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ ≤
          (1 - θ) * Real.log (Real.log (q : ℝ)) +
            Real.log (Real.log (Real.log (q : ℝ))) + C₁ := by
  obtain ⟨C, hC_pos, hgen⟩ := exists_shortEuler_of_hasNoZeroInBox_gt_one
  set C₁ : ℝ := 4 * C + Real.log 10 + 46
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨C₁, by linarith, fun {θ} hθ0 hθ1 {q} _ {χ} hq hL_ge hχ hZF ↦ ?_⟩
  set L : ℝ := Real.log (q : ℝ)
  have hL80 : 80 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set s₁ : ℝ := 1 + 1 / L
  set X : ℝ := Real.exp (10 * L ^ (1 - θ) * Real.log L)
  obtain ⟨⟨hη_pos, hη_le, hH_ge8, hX_ge2⟩, herr⟩ := variable_box_error_le_four hθ0 hθ1 hL_ge
  have hs₁_gt1 : 1 < s₁ := lt_add_of_pos_right 1 (div_pos one_pos hL_pos)
  have hs₁_le2 : s₁ ≤ 2 := by linarith [(div_le_one hL_pos).mpr (by linarith : 1 ≤ L)]
  obtain ⟨z, hz_bd, hL_exp⟩ := hgen (by omega) hχ hη_pos hη_le hH_ge8 hX_ge2 hs₁_gt1 hs₁_le2 hZF
  have hs₁_cast : (s₁ : ℂ) = 1 + 1 / (L : ℂ) := by dsimp [s₁]; push_cast; rfl
  rw [hs₁_cast] at hL_exp
  have hz_4C : ‖z‖ ≤ 4 * C := hz_bd.trans (by nlinarith)
  refine ⟨⟨z, by linarith, hL_exp⟩, ?_⟩
  rw [hL_exp, Complex.norm_exp, Real.log_exp, add_re]
  have hsum_re : (∑ p ∈ Nat.primesLE ⌊X⌋₊, χ p * (p : ℂ) ^ (-(1 + 1 / (L : ℂ)))).re ≤
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (1 : ℝ) / (p : ℝ) := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun p hp ↦ (Complex.re_le_norm _).trans ?_
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    rw [← hs₁_cast, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re, ofReal_re]
    exact (mul_le_mul (χ.norm_le_one p)
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le)
        (by linarith)).trans_eq (Real.rpow_neg_one _))
      (Real.rpow_nonneg hp_pos.le _) zero_le_one).trans_eq (by rw [one_mul, one_div])
  have hmert := sum_primesLE_one_div_le_log_log_add hX_ge2
  have hloglogX : Real.log (Real.log X) =
      Real.log 10 + (1 - θ) * Real.log L + Real.log (Real.log L) := by
    dsimp only [X]
    rw [Real.log_exp, Real.log_mul (by positivity) hlogL_pos.ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_rpow hL_pos]
  have hz_re : z.re ≤ 4 * C := (Complex.re_le_norm z).trans hz_4C
  dsimp only [C₁, L] at *; linarith

/-- **Asymptotic logarithmic upper bound at `s = 1 + 1 / log q` under a variable zero-free box**:
for every `θ ∈ (0, 1)` and every `ε > 0`, there exists `Q₀ ≥ 3` such that for every modulus
`q ≥ Q₀` (`[NeZero q]`) and every nonprincipal Dirichlet character `χ` modulo `q` satisfying
`HasNoZeroInBox χ (1 - (log q)^{-(1 - θ)}) ((log q)^3)`,
`Real.log ‖χ.LFunction (1 + 1 / log q)‖ ≤ (1 - θ + ε) * Real.log (Real.log q)`. -/
theorem exists_log_norm_LFunction_le_of_variable_box {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      Q₀ ≤ q → χ ≠ 1 →
      HasNoZeroInBox χ (1 - (Real.log (q : ℝ)) ^ (-(1 - θ))) ((Real.log (q : ℝ)) ^ (3 : ℕ)) →
      Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ ≤
        (1 - θ + ε) * Real.log (Real.log (q : ℝ)) := by
  obtain ⟨C₁, _, hspec⟩ := exists_shortEuler_variable_box_one_add_inv_log
  set U₀ : ℝ := max 1 ((2 / ε) * (|Real.log (ε / 2)| + C₁ + 1))
  set L₀ : ℝ := max (max 80 ((4 : ℝ) ^ (1 / (1 - θ)))) (Real.exp U₀)
  set Q₀ : ℕ := max 3 (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨Q₀, le_max_left 3 _, fun {q} _ {χ} hq hχ hZF ↦ ?_⟩
  have hL_ge : L₀ ≤ Real.log (q : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ q)))
  have hbd := (hspec hθ0 hθ1 ((le_max_left 3 _).trans hq) ((le_max_left _ _).trans hL_ge) hχ hZF).2
  set u : ℝ := Real.log (Real.log (q : ℝ))
  have hu_ge : U₀ ≤ u := by
    simpa [Real.log_exp, u] using Real.log_le_log (Real.exp_pos U₀) ((le_max_right _ _).trans hL_ge)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hu_ge)
  have hlog_u : Real.log u ≤ (ε / 2) * u + |Real.log (ε / 2)| := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (ε / 2) * u by positivity)
    rw [Real.log_mul (by positivity) hu_pos.ne'] at h1
    linarith [neg_le_abs (Real.log (ε / 2))]
  have hhalf : |Real.log (ε / 2)| + C₁ ≤ (ε / 2) * u := by
    have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hu_ge)
      (show 0 ≤ ε / 2 by positivity)
    rw [show (ε / 2) * ((2 / ε) * (|Real.log (ε / 2)| + C₁ + 1)) =
      |Real.log (ε / 2)| + C₁ + 1 by field_simp [hε.ne']] at hmul
    linarith
  dsimp only [u] at hlog_u hhalf; linarith

/-- **Direct modulus upper bound at `s = 1 + 1 / log q` under a variable zero-free box**:
for every `θ ∈ (0, 1)` and every `ε > 0`, there exists `Q₀ ≥ 3` such that for every modulus
`q ≥ Q₀` (`[NeZero q]`) and every nonprincipal Dirichlet character `χ` modulo `q` satisfying
`HasNoZeroInBox χ (1 - (log q)^{-(1 - θ)}) ((log q)^3)`,
`‖χ.LFunction (1 + 1 / log q)‖ ≤ (Real.log q) ^ (1 - θ + ε)`. -/
theorem exists_norm_LFunction_le_of_variable_box {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      Q₀ ≤ q → χ ≠ 1 →
      HasNoZeroInBox χ (1 - (Real.log (q : ℝ)) ^ (-(1 - θ))) ((Real.log (q : ℝ)) ^ (3 : ℕ)) →
      ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ ≤
        (Real.log (q : ℝ)) ^ (1 - θ + ε) := by
  obtain ⟨Q₀, hQ₀, hlog⟩ := exists_log_norm_LFunction_le_of_variable_box hθ0 hθ1 hε
  refine ⟨Q₀, hQ₀, fun {q} _ {χ} hq hχ hZF ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQ₀.trans hq
  have hL_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hs₁_gt1 : 1 < (1 + 1 / (Real.log (q : ℝ) : ℂ)).re := by
    rw [show (1 + 1 / (Real.log (q : ℝ) : ℂ)) = ((1 + 1 / Real.log (q : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_re]
    exact lt_add_of_pos_right 1 (div_pos one_pos hL_pos)
  have hpos : 0 < ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ :=
    norm_pos_iff.mpr (LFunction_ne_zero_of_one_lt_re χ hs₁_gt1)
  calc ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖
      = Real.exp (Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp ((1 - θ + ε) * Real.log (Real.log (q : ℝ))) :=
        Real.exp_le_exp.mpr (hlog hq hχ hZF)
    _ = (Real.log (q : ℝ)) ^ (1 - θ + ε) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]

end DirichletCharacter
