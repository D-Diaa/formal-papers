module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

public section

namespace PaperLib.NumberTheory.PrimeCounting.Explicit.ExplicitTheta

/-!
# Explicit Conversion Between Chebyshev Psi and Theta Functions

This module formalizes explicit upper and lower bounds for the difference
`Chebyshev.psi x - Chebyshev.theta x` and the resulting explicit conversion theorems
from bounds on `Chebyshev.psi x - x` to bounds on `Chebyshev.theta x - x`, including:

1. Exact prime-power decomposition of `ψ(x) - θ(x)` and sharp explicit upper and lower
   bounds in terms of `√x`, `x^(1/3)`, and `x^(1/5)` for `x ≥ x₀`.
2. Sharp explicit bounds on `|θ(x) - x|` of the form `ε' * x / (log x)^k` derived from
   linear, log-power, and exponential bounds on `|ψ(x) - x|`.
3. Explicit upper bounds of the form `θ(x) < x + c * √x` and `θ(x) ≤ x + c * √x`
   exploiting the positive lower bound on `ψ(x) - θ(x)`.
-/

/-! ### Section 1: Exact Decomposition and Basic Inequalities for `ψ(x) - θ(x)` -/

/-- The difference `ψ(x) - θ(x)` is nonnegative for every real `x`. -/
lemma psi_sub_theta_nonneg (x : ℝ) : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
  sub_nonneg.mpr (Chebyshev.theta_le_psi x)

/-- Exact prime-power decomposition of `ψ(x) - θ(x)` for `x ≥ 1`:
`ψ(x) - θ(x) = ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, θ(x^(1/n))`. -/
theorem psi_sub_theta_eq_sum_theta (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
  rw [Chebyshev.psi_eq_sum_theta (by linarith : (0 : ℝ) ≤ x)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hx2 : x < 2
  · have hlog : Real.log x < Real.log 2 := Real.log_lt_log (by linarith) hx2
    have hdiv : Real.log x / Real.log 2 < 1 := (div_lt_one hlog2).mpr hlog
    have hN : ⌊Real.log x / Real.log 2⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv
    have hpsi : Chebyshev.psi x = 0 := by
      rw [Chebyshev.psi_eq_sum_theta (by linarith : (0 : ℝ) ≤ x), hN]
      simp
    have htheta : Chebyshev.theta x = 0 :=
      le_antisymm (hpsi ▸ Chebyshev.theta_le_psi x) (Chebyshev.theta_nonneg x)
    rw [hN, htheta]
    simp
  · push Not at hx2
    have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    have hdiv : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlog
    have hN : 1 ≤ ⌊Real.log x / Real.log 2⌋₊ := Nat.le_floor (by simpa using hdiv)
    have hIcc : Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊ =
        insert 1 (Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : (1 : ℕ) ∉ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊ := by simp
    rw [hIcc, Finset.sum_insert h1]
    simp

/-- Elementary lower bound `ψ(√x) ≤ ψ(x) - θ(x)` for `x ≥ 0`. -/
lemma psi_sqrt_le_psi_sub_theta (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi (Real.sqrt x) ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have htheta : Chebyshev.theta x =
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    rw [Chebyshev.theta]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, htheta,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime
        ArithmeticFunction.vonMangoldt]
    ring
  have hsub : (Finset.Ioc 0 ⌊Real.sqrt x⌋₊).image (· ^ 2) ⊆
      (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨pow_pos hm.1 2, ?_⟩, ?_⟩
    · have hm_le : (m : ℝ) ≤ Real.sqrt x := (Nat.le_floor_iff (Real.sqrt_nonneg x)).mp hm.2
      have hsq : ((m ^ 2 : ℕ) : ℝ) ≤ x := by
        push_cast
        calc (m : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by gcongr
          _ = x := Real.sq_sqrt hx
      exact Nat.le_floor hsq
    · intro hp
      rcases hp.eq_one_or_self_of_dvd m (dvd_pow_self m two_ne_zero) with rfl | h
      · exact Nat.not_prime_one (by simpa using hp)
      · nlinarith [hp.two_le]
  rw [hdiff, Chebyshev.psi]
  calc ∑ m ∈ Finset.Ioc 0 ⌊Real.sqrt x⌋₊, ArithmeticFunction.vonMangoldt m
      = ∑ m ∈ Finset.Ioc 0 ⌊Real.sqrt x⌋₊, ArithmeticFunction.vonMangoldt (m ^ 2) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero]
    _ = ∑ n ∈ (Finset.Ioc 0 ⌊Real.sqrt x⌋₊).image (· ^ 2),
          ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective two_ne_zero h)]
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          ArithmeticFunction.vonMangoldt_nonneg

/-- Two-term lower bound `ψ(√x) + ψ(x^(1/3)) ≤ ψ(x) - θ(x)` for `x ≥ 0`. -/
lemma psi_sqrt_add_cbrt_le_psi_sub_theta (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi (Real.sqrt x) + Chebyshev.psi (x ^ ((1 : ℝ) / 3)) ≤
      Chebyshev.psi x - Chebyshev.theta x := by
  have h1 := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx
  have h2 := Chebyshev.psi_nonneg (x ^ (7 : ℝ)⁻¹)
  simp only [Real.sqrt_eq_rpow, one_div]
  linarith

/-- Three-term upper bound `ψ(x) - θ(x) ≤ ψ(√x) + ψ(x^(1/3)) + ψ(x^(1/5))` for `x ≥ 0`. -/
lemma psi_sub_theta_le_psi_sqrt_add_cbrt_add_fifth (x : ℝ) (_hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      Chebyshev.psi (Real.sqrt x) + Chebyshev.psi (x ^ ((1 : ℝ) / 3)) +
        Chebyshev.psi (x ^ ((1 : ℝ) / 5)) := by
  simp only [Real.sqrt_eq_rpow, one_div]
  exact Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x

/-! ### Section 2: Fractional Power Comparison Helpers -/

/-- For `k ≥ 2` and `1 ≤ x₀ ≤ x`, `x^(1/k) ≤ x₀^(1/k - 1/2) * √x`. -/
lemma rpow_one_div_le_sqrt_mul (x x₀ : ℝ) (k : ℕ) (hk : 2 ≤ k) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) :
    x ^ ((1 : ℝ) / k) ≤ x₀ ^ ((1 : ℝ) / k - 1 / 2) * Real.sqrt x := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have h_exp : (1 : ℝ) / k - 1 / 2 ≤ 0 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : (1 : ℝ) / k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk'
    linarith
  rw [Real.sqrt_eq_rpow]
  have h_split : x ^ ((1 : ℝ) / k) = x ^ ((1 : ℝ) / k - 1 / 2) * x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hx_pos]
    ring_nf
  rw [h_split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx₀_pos hx h_exp) (by positivity)

/-- For `1 ≤ x₀ ≤ x`, `x^(1/5) ≤ x₀^(-2/15) * x^(1/3)`. -/
lemma rpow_fifth_le_cbrt_mul (x x₀ : ℝ) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) :
    x ^ ((1 : ℝ) / 5) ≤ x₀ ^ (-(2 : ℝ) / 15) * x ^ ((1 : ℝ) / 3) := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have h_eq : ((1 : ℝ) / 5) = -(2 : ℝ) / 15 + (1 : ℝ) / 3 := by norm_num
  rw [h_eq, Real.rpow_add hx_pos]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hx₀_pos hx (by norm_num))
    (Real.rpow_nonneg hx_pos.le _)

/-! ### Section 3: Explicit Upper and Lower Bounds on `ψ(x) - θ(x)` -/

/-- Explicit leading constant `B * (1 + x₀^(-1/6) + x₀^(-3/10))` for bounding
`ψ(x) - θ(x) ≤ C * √x` on `[x₀, ∞)` given `ψ(y) ≤ B * y`. -/
@[expose] noncomputable def explicitPsiSubThetaConst (B x₀ : ℝ) : ℝ :=
  B * (1 + x₀ ^ (-(1 : ℝ) / 6) + x₀ ^ (-(3 : ℝ) / 10))

/-- Nonnegativity of `explicitPsiSubThetaConst`. -/
lemma explicitPsiSubThetaConst_nonneg (B x₀ : ℝ) (hB : 0 ≤ B) (hx₀ : 0 ≤ x₀) :
    0 ≤ explicitPsiSubThetaConst B x₀ := by
  unfold explicitPsiSubThetaConst
  positivity

/-- Three-term explicit upper bound on `ψ(x) - θ(x)` from a linear upper bound `ψ(y) ≤ B * y`. -/
theorem psi_sub_theta_le_of_psi_upper (x B : ℝ) (hx : 0 ≤ x)
    (hB : ∀ y : ℝ, 0 ≤ y → Chebyshev.psi y ≤ B * y) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      B * (Real.sqrt x + x ^ ((1 : ℝ) / 3) + x ^ ((1 : ℝ) / 5)) := by
  have h0 := psi_sub_theta_le_psi_sqrt_add_cbrt_add_fifth x hx
  have h1 := hB (Real.sqrt x) (Real.sqrt_nonneg x)
  have h2 := hB (x ^ ((1 : ℝ) / 3)) (Real.rpow_nonneg hx _)
  have h3 := hB (x ^ ((1 : ℝ) / 5)) (Real.rpow_nonneg hx _)
  linarith

/-- Single-term explicit upper bound `ψ(x) - θ(x) ≤ explicitPsiSubThetaConst B x₀ * √x`
for `x ≥ x₀ ≥ 1` given `ψ(y) ≤ B * y` for all `y ≥ 0`. -/
theorem psi_sub_theta_le_explicitConst_mul_sqrt (x x₀ B : ℝ) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x)
    (hB0 : 0 ≤ B) (hB : ∀ y : ℝ, 0 ≤ y → Chebyshev.psi y ≤ B * y) :
    Chebyshev.psi x - Chebyshev.theta x ≤ explicitPsiSubThetaConst B x₀ * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have h3 : x ^ ((1 : ℝ) / 3) ≤ x₀ ^ (-(1 : ℝ) / 6) * Real.sqrt x := by
    have h := rpow_one_div_le_sqrt_mul x x₀ 3 (by omega) hx₀ hx
    norm_num at h ⊢
    exact h
  have h5 : x ^ ((1 : ℝ) / 5) ≤ x₀ ^ (-(3 : ℝ) / 10) * Real.sqrt x := by
    have h := rpow_one_div_le_sqrt_mul x x₀ 5 (by omega) hx₀ hx
    norm_num at h ⊢
    exact h
  calc
    Chebyshev.psi x - Chebyshev.theta x
        ≤ B * (Real.sqrt x + x ^ ((1 : ℝ) / 3) + x ^ ((1 : ℝ) / 5)) :=
      psi_sub_theta_le_of_psi_upper x B hx0 hB
    _ ≤ B * (Real.sqrt x + x₀ ^ (-(1 : ℝ) / 6) * Real.sqrt x +
          x₀ ^ (-(3 : ℝ) / 10) * Real.sqrt x) := by
      gcongr
    _ = explicitPsiSubThetaConst B x₀ * Real.sqrt x := by
      unfold explicitPsiSubThetaConst
      ring

/-- Two-term explicit upper bound `ψ(x) - θ(x) ≤ B₂ * √x + B * (1 + x₀^(-2/15)) * x^(1/3)`
for `x ≥ x₀ ≥ 1`, using a sharper bound `ψ(y) ≤ B₂ * y` for `y ≥ √x₀` and a global bound
`ψ(y) ≤ B * y`. -/
theorem psi_sub_theta_le_two_term_of_psi_upper (x x₀ B₂ B : ℝ) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x)
    (hB0 : 0 ≤ B) (hB₂ : ∀ y : ℝ, Real.sqrt x₀ ≤ y → Chebyshev.psi y ≤ B₂ * y)
    (hB : ∀ y : ℝ, 0 ≤ y → Chebyshev.psi y ≤ B * y) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      B₂ * Real.sqrt x + B * (1 + x₀ ^ (-(2 : ℝ) / 15)) * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := psi_sub_theta_le_psi_sqrt_add_cbrt_add_fifth x hx0
  have h2 : Chebyshev.psi (Real.sqrt x) ≤ B₂ * Real.sqrt x :=
    hB₂ (Real.sqrt x) (Real.sqrt_le_sqrt hx)
  have h3 : Chebyshev.psi (x ^ ((1 : ℝ) / 3)) ≤ B * x ^ ((1 : ℝ) / 3) :=
    hB _ (Real.rpow_nonneg hx0 _)
  have h4 : Chebyshev.psi (x ^ ((1 : ℝ) / 5)) ≤ B * x ^ ((1 : ℝ) / 5) :=
    hB _ (Real.rpow_nonneg hx0 _)
  have h5 : B * x ^ ((1 : ℝ) / 5) ≤ B * (x₀ ^ (-(2 : ℝ) / 15) * x ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_left (rpow_fifth_le_cbrt_mul x x₀ hx₀ hx) hB0
  have h6 : B * x ^ ((1 : ℝ) / 3) + B * (x₀ ^ (-(2 : ℝ) / 15) * x ^ ((1 : ℝ) / 3)) =
      B * (1 + x₀ ^ (-(2 : ℝ) / 15)) * x ^ ((1 : ℝ) / 3) := by ring
  linarith

/-- Unconditional three-term upper bound on `ψ(x) - θ(x)` for `x ≥ 0`. -/
theorem psi_sub_theta_le_unconditional (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      (Real.log 4 + 4) * (Real.sqrt x + x ^ ((1 : ℝ) / 3) + x ^ ((1 : ℝ) / 5)) :=
  psi_sub_theta_le_of_psi_upper x (Real.log 4 + 4) hx
    (fun _ hy => Chebyshev.psi_le_const_mul_self hy)

/-- Unconditional explicit single-term upper bound `ψ(x) - θ(x) ≤ 18 * √x` for `x ≥ 1`. -/
theorem psi_sub_theta_le_explicit_mul_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 18 * Real.sqrt x := by
  have hB0 : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have h1 := psi_sub_theta_le_explicitConst_mul_sqrt x 1 (Real.log 4 + 4) le_rfl hx hB0
    (fun y hy => Chebyshev.psi_le_const_mul_self hy)
  have hconst : explicitPsiSubThetaConst (Real.log 4 + 4) 1 ≤ 18 := by
    unfold explicitPsiSubThetaConst
    simp only [Real.one_rpow]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr he2
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg x))

/-- Single-term explicit lower bound `A * √x ≤ ψ(x) - θ(x)` for `x ≥ x₀ ≥ 1`
from a linear lower bound `A * y ≤ ψ(y)` on `[√x₀, ∞)`. -/
theorem psi_sub_theta_ge_sqrt_of_psi_lower (x x₀ A : ℝ) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x)
    (hA : ∀ y : ℝ, Real.sqrt x₀ ≤ y → A * y ≤ Chebyshev.psi y) :
    A * Real.sqrt x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  exact (hA (Real.sqrt x) (Real.sqrt_le_sqrt hx)).trans
    (psi_sqrt_le_psi_sub_theta x (by linarith))

/-- Two-term explicit lower bound `A₂ * √x + A₃ * x^(1/3) ≤ ψ(x) - θ(x)` for `x ≥ x₀ ≥ 1`
from linear lower bounds on `ψ(y)` for `y ≥ √x₀` and `y ≥ x₀^(1/3)`. -/
theorem psi_sub_theta_ge_two_term_of_psi_lower (x x₀ A₂ A₃ : ℝ) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x)
    (hA₂ : ∀ y : ℝ, Real.sqrt x₀ ≤ y → A₂ * y ≤ Chebyshev.psi y)
    (hA₃ : ∀ y : ℝ, x₀ ^ ((1 : ℝ) / 3) ≤ y → A₃ * y ≤ Chebyshev.psi y) :
    A₂ * Real.sqrt x + A₃ * x ^ ((1 : ℝ) / 3) ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : A₂ * Real.sqrt x ≤ Chebyshev.psi (Real.sqrt x) :=
    hA₂ (Real.sqrt x) (Real.sqrt_le_sqrt hx)
  have h2 : A₃ * x ^ ((1 : ℝ) / 3) ≤ Chebyshev.psi (x ^ ((1 : ℝ) / 3)) :=
    hA₃ (x ^ ((1 : ℝ) / 3)) (Real.rpow_le_rpow (by linarith) hx (by positivity))
  have h3 := psi_sqrt_add_cbrt_le_psi_sub_theta x hx0
  linarith

/-- Unconditional explicit lower bound on `ψ(x) - θ(x)` for `x ≥ 1`. -/
theorem psi_sub_theta_ge_unconditional (x : ℝ) (hx : 1 ≤ x) :
    (Real.sqrt x - 1) * Real.log 2 - Real.log (Real.sqrt x + 2) -
        2 * x ^ ((1 : ℝ) / 4) * Real.log (Real.sqrt x) ≤
      Chebyshev.psi x - Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have hsqrt_sqrt : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
    norm_num
  have h1 : (Real.sqrt x - 1) * Real.log 2 - Real.log (Real.sqrt x + 2) -
      2 * Real.sqrt (Real.sqrt x) * Real.log (Real.sqrt x) ≤ Chebyshev.theta (Real.sqrt x) := by
    apply Chebyshev.theta_ge'
    exact hsqrt1
  rw [hsqrt_sqrt] at h1
  have h2 := Chebyshev.theta_le_psi (Real.sqrt x)
  have h3 := psi_sqrt_le_psi_sub_theta x hx0
  linarith

/-! ### Section 4: Explicit `|θ(x) - x| ≤ ε' * x / (log x)^k` Conversion Bounds -/

/-- The function `u ↦ u^k * exp(-u / 2)` is antitone on `[2k, ∞)`. -/
lemma pow_mul_exp_neg_half_antitone (k : ℕ) :
    AntitoneOn (fun u : ℝ => u ^ k * Real.exp (-(u / 2))) (Set.Ici (2 * (k : ℝ))) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (2 * (k : ℝ)))
  · exact Continuous.continuousOn (by fun_prop)
  · exact Differentiable.differentiableOn (by fun_prop)
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hpow : ∀ n : ℕ, HasDerivAt (fun u : ℝ => u ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
      intro n
      induction n with
      | zero =>
        simpa using hasDerivAt_const x (1 : ℝ)
      | succ m ih =>
        have h := ih.mul (hasDerivAt_id x)
        convert h using 1
        · funext u
          simp [pow_succ]
        · cases m with
          | zero => simp
          | succ j =>
            simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
    have hderiv :
        HasDerivAt (fun u : ℝ => u ^ k * Real.exp (-(u / 2)))
          ((k : ℝ) * x ^ (k - 1) * Real.exp (-(x / 2)) +
            x ^ k * (Real.exp (-(x / 2)) * -(1 / 2))) x :=
      (hpow k).mul (((hasDerivAt_id x).div_const 2).neg.exp)
    rw [hderiv.deriv]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
      linarith [Real.exp_pos (-(x / 2))]
    | succ m =>
      have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      have hfactor :
          ((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1) * Real.exp (-(x / 2)) +
            x ^ (m + 1) * (Real.exp (-(x / 2)) * -(1 / 2)) =
          x ^ m * Real.exp (-(x / 2)) * (((m + 1 : ℕ) : ℝ) - x / 2) := by
        simp only [Nat.add_sub_cancel]
        ring
      rw [hfactor]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The function `x ↦ (log x)^k / √x` is antitone on `[exp(2k), ∞)`. -/
lemma log_pow_div_sqrt_antitone (k : ℕ) :
    AntitoneOn (fun x : ℝ => (Real.log x) ^ k / Real.sqrt x)
      (Set.Ici (Real.exp (2 * (k : ℝ)))) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hEq : ∀ z : ℝ, 0 < z →
      (Real.log z) ^ k / Real.sqrt z = (Real.log z) ^ k * Real.exp (-(Real.log z / 2)) := by
    intro z hz
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz, mul_one_div, div_eq_mul_inv, ← Real.exp_neg]
  dsimp only
  rw [hEq x hx_pos, hEq y hy_pos]
  have hx' : 2 * (k : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hy' : 2 * (k : ℝ) ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  exact pow_mul_exp_neg_half_antitone k hx' hy' (Real.log_le_log hx_pos hxy)

/-- For `exp(2k) ≤ x₀ ≤ x`, `√x ≤ ((log x₀)^k / √x₀) * (x / (log x)^k)`. -/
lemma sqrt_le_mul_div_log_pow (x x₀ : ℝ) (k : ℕ) (hx₀ : Real.exp (2 * (k : ℝ)) ≤ x₀)
    (hx : x₀ ≤ x) :
    Real.sqrt x ≤ ((Real.log x₀) ^ k / Real.sqrt x₀) * (x / (Real.log x) ^ k) := by
  have hx_mem : x ∈ Set.Ici (Real.exp (2 * (k : ℝ))) := le_trans hx₀ hx
  have hanti : (Real.log x) ^ k / Real.sqrt x ≤ (Real.log x₀) ^ k / Real.sqrt x₀ :=
    log_pow_div_sqrt_antitone k hx₀ hx_mem hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_mem
  have hlog_pow_pos : 0 < (Real.log x) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h2k : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr h2k) hx_mem
      exact pow_pos (Real.log_pos hx1) k
  have hfac_nonneg : 0 ≤ x / (Real.log x) ^ k := div_nonneg hx_pos.le hlog_pow_pos.le
  have hmul := mul_le_mul_of_nonneg_right hanti hfac_nonneg
  have hEq : (Real.log x) ^ k / Real.sqrt x * (x / (Real.log x) ^ k) = Real.sqrt x := by
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hlog_ne : (Real.log x) ^ k ≠ 0 := hlog_pow_pos.ne'
    calc
      (Real.log x) ^ k / Real.sqrt x * (x / (Real.log x) ^ k)
          = x / Real.sqrt x := by field_simp
      _ = Real.sqrt x := by rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt hx_pos.le]
  rwa [hEq] at hmul

/-- Combined error constant for converting `|ψ(x) - x| ≤ ε * x / (log x)^k` and
`ψ(x) - θ(x) ≤ C * √x` into `|θ(x) - x| ≤ thetaLogPowEps ε C x₀ k * x / (log x)^k`. -/
@[expose] noncomputable def thetaLogPowEps (ε C x₀ : ℝ) (k : ℕ) : ℝ :=
  ε + C * ((Real.log x₀) ^ k / Real.sqrt x₀)

/-- General triangle-inequality conversion from `|ψ(x) - x| ≤ E` and `ψ(x) - θ(x) ≤ D`
to `|θ(x) - x| ≤ E + D`. -/
lemma abs_theta_sub_self_le_of_psi_and_diff_bound (x E D : ℝ)
    (hpsi : |Chebyshev.psi x - x| ≤ E)
    (hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ D) :
    |Chebyshev.theta x - x| ≤ E + D := by
  have h0 := psi_sub_theta_nonneg x
  rcases abs_le.mp hpsi with ⟨hpsi_lo, hpsi_hi⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharp explicit conversion from `|ψ(x) - x| ≤ ε * x / (log x)^k` and
`ψ(x) - θ(x) ≤ C * √x` to `|θ(x) - x| ≤ thetaLogPowEps ε C x₀ k * x / (log x)^k`
for `exp(2k) ≤ x₀ ≤ x`. -/
theorem abs_theta_sub_self_le_div_log_pow_of_psi_and_diff (x x₀ ε C : ℝ) (k : ℕ)
    (hx₀ : Real.exp (2 * (k : ℝ)) ≤ x₀) (hx : x₀ ≤ x) (hC : 0 ≤ C)
    (hpsi : |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k)
    (hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x) :
    |Chebyshev.theta x - x| ≤ thetaLogPowEps ε C x₀ k * x / (Real.log x) ^ k := by
  have hsqrt := sqrt_le_mul_div_log_pow x x₀ k hx₀ hx
  calc
    |Chebyshev.theta x - x|
      ≤ ε * x / (Real.log x) ^ k + C * Real.sqrt x :=
        abs_theta_sub_self_le_of_psi_and_diff_bound x _ _ hpsi hdiff
    _ ≤ ε * x / (Real.log x) ^ k +
          C * (((Real.log x₀) ^ k / Real.sqrt x₀) * (x / (Real.log x) ^ k)) := by
        gcongr
    _ = thetaLogPowEps ε C x₀ k * x / (Real.log x) ^ k := by
        unfold thetaLogPowEps
        ring

/-- Sharp explicit conversion combining a global linear bound `ψ(y) ≤ B * y` with
`|ψ(x) - x| ≤ ε * x / (log x)^k` on `[x₀, ∞)` for `exp(2k) ≤ x₀`. -/
theorem abs_theta_sub_self_le_div_log_pow_of_psi_upper_and_bound (x x₀ ε B : ℝ) (k : ℕ)
    (hx₀ : Real.exp (2 * (k : ℝ)) ≤ x₀) (hx : x₀ ≤ x) (hB0 : 0 ≤ B)
    (hB : ∀ y : ℝ, 0 ≤ y → Chebyshev.psi y ≤ B * y)
    (hpsi : |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k) :
    |Chebyshev.theta x - x| ≤
      thetaLogPowEps ε (explicitPsiSubThetaConst B x₀) x₀ k * x / (Real.log x) ^ k := by
  have hx₀1 : 1 ≤ x₀ := le_trans (Real.one_le_exp (by positivity)) hx₀
  exact abs_theta_sub_self_le_div_log_pow_of_psi_and_diff x x₀ ε
    (explicitPsiSubThetaConst B x₀) k hx₀ hx
    (explicitPsiSubThetaConst_nonneg B x₀ hB0 (by linarith)) hpsi
    (psi_sub_theta_le_explicitConst_mul_sqrt x x₀ B hx₀1 hx hB0 hB)

/-- Explicit conversion from `|ψ(x) - x| ≤ ε * x / (log x)^k` to
`|θ(x) - x| ≤ thetaLogPowEps ε 18 x₀ k * x / (log x)^k` for `exp(2k) ≤ x₀ ≤ x`,
using the unconditional bound `ψ(x) - θ(x) ≤ 18 * √x`. -/
theorem abs_theta_sub_self_le_div_log_pow_of_psi_bound (x x₀ ε : ℝ) (k : ℕ)
    (hx₀ : Real.exp (2 * (k : ℝ)) ≤ x₀) (hx : x₀ ≤ x)
    (hpsi : |Chebyshev.psi x - x| ≤ ε * x / (Real.log x) ^ k) :
    |Chebyshev.theta x - x| ≤ thetaLogPowEps ε 18 x₀ k * x / (Real.log x) ^ k := by
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * (k : ℝ)) := Real.one_le_exp (by positivity)
    linarith
  exact abs_theta_sub_self_le_div_log_pow_of_psi_and_diff x x₀ ε 18 k hx₀ hx (by norm_num) hpsi
    (psi_sub_theta_le_explicit_mul_sqrt x hx1)

/-- Monotonicity of `|θ(x) - x| ≤ ε * x / (log x)^k` in the logarithmic exponent `j ≤ k`. -/
theorem abs_theta_sub_self_le_div_log_pow_of_le (x x₀ ε : ℝ) (j k : ℕ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hε : 0 ≤ ε) (hjk : j ≤ k)
    (hbound : |Chebyshev.theta x - x| ≤ ε * x / (Real.log x) ^ k) :
    |Chebyshev.theta x - x| ≤ (ε / (Real.log x₀) ^ (k - j)) * x / (Real.log x) ^ j := by
  have hx0_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog0_pos : 0 < Real.log x₀ := Real.log_pos hx₀
  have hlog_le : Real.log x₀ ≤ Real.log x := Real.log_le_log hx0_pos hx
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le hlog0_pos hlog_le
  refine hbound.trans ?_
  have hpow : Real.log x₀ ^ (k - j) * Real.log x ^ j ≤ Real.log x ^ k := by
    calc Real.log x₀ ^ (k - j) * Real.log x ^ j
        ≤ Real.log x ^ (k - j) * Real.log x ^ j := by gcongr
      _ = Real.log x ^ (k - j + j) := (pow_add _ _ _).symm
      _ = Real.log x ^ k := by rw [Nat.sub_add_cancel hjk]
  rw [div_mul_eq_mul_div, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-- Explicit threshold above which `A * x * exp(-c * √(log x)) ≤ ε * x / (log x)^k`. -/
@[expose] noncomputable def expToLogPowThreshold (A c ε : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((A * ((2 * k + 1).factorial : ℝ) / (ε * c ^ (2 * k + 1))) ^ 2)

/-- Above `expToLogPowThreshold A c ε k`, the exponential error term
`A * x * exp(-c * √(log x))` is bounded by `ε * x / (log x)^k`. -/
lemma exp_error_le_div_log_pow (x A c ε : ℝ) (k : ℕ) (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε)
    (hx : expToLogPowThreshold A c ε k ≤ x) :
    A * x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε * x / (Real.log x) ^ k := by
  set M : ℝ := A * ((2 * k + 1).factorial : ℝ) / (ε * c ^ (2 * k + 1))
  have hM_pos : 0 < M := by positivity
  change Real.exp (M ^ 2) ≤ x at hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog_ge : M ^ 2 ≤ Real.log x := by
    rw [← Real.log_exp (M ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (sq_pos_of_pos hM_pos) hlog_ge
  set s : ℝ := Real.sqrt (Real.log x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlog_pos
  have hM_le_s : M ≤ s := Real.le_sqrt_of_sq_le hlog_ge
  have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt hlog_pos.le
  set u : ℝ := c * s
  have hu_pos : 0 < u := mul_pos hc hs_pos
  have hexp_bound : u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le (2 * k + 1)
  have hu_pow : u ^ (2 * k + 1) = c ^ (2 * k + 1) * (Real.log x) ^ k * s := by
    simp only [u, mul_pow, pow_add, pow_one, pow_mul, hs_sq]
    ring
  have h1 : A * ((2 * k + 1).factorial : ℝ) ≤ s * (ε * c ^ (2 * k + 1)) :=
    (div_le_iff₀ (by positivity)).mp hM_le_s
  have h2 : A * (Real.log x) ^ k ≤ ε * (u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    rw [hu_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc
      A * (Real.log x) ^ k * ((2 * k + 1).factorial : ℝ)
          = A * ((2 * k + 1).factorial : ℝ) * (Real.log x) ^ k := by ring
      _ ≤ s * (ε * c ^ (2 * k + 1)) * (Real.log x) ^ k := by gcongr
      _ = ε * (c ^ (2 * k + 1) * (Real.log x) ^ k * s) := by ring
  have h_key : A * (Real.log x) ^ k ≤ ε * Real.exp u :=
    h2.trans (mul_le_mul_of_nonneg_left hexp_bound hε.le)
  rw [show -c * Real.sqrt (Real.log x) = -u by ring, Real.exp_neg,
    le_div_iff₀ (pow_pos hlog_pos k)]
  calc
    A * x * (Real.exp u)⁻¹ * (Real.log x) ^ k
        = (A * (Real.log x) ^ k) * (x * (Real.exp u)⁻¹) := by ring
    _ ≤ (ε * Real.exp u) * (x * (Real.exp u)⁻¹) := by gcongr
    _ = ε * x * (Real.exp u * (Real.exp u)⁻¹) := by ring
    _ = ε * x := by rw [mul_inv_cancel₀ (Real.exp_ne_zero u), mul_one]

/-- Explicit `|θ(x) - x| ≤ thetaLogPowEps ε C x₀ k * x / (log x)^k` bound from an
exponential error bound `|ψ(x) - x| ≤ A * x * exp(-c * √(log x))` and a difference bound
`ψ(x) - θ(x) ≤ C * √x`. -/
theorem abs_theta_sub_self_le_div_log_pow_of_exp_bound_and_diff (x x₀ A c ε C : ℝ) (k : ℕ)
    (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) (hC : 0 ≤ C)
    (hx₀_exp : Real.exp (2 * (k : ℝ)) ≤ x₀)
    (hx₀_thresh : expToLogPowThreshold A c ε k ≤ x₀)
    (hx : x₀ ≤ x)
    (hexp : |Chebyshev.psi x - x| ≤ A * x * Real.exp (-c * Real.sqrt (Real.log x)))
    (hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x) :
    |Chebyshev.theta x - x| ≤ thetaLogPowEps ε C x₀ k * x / (Real.log x) ^ k :=
  abs_theta_sub_self_le_div_log_pow_of_psi_and_diff x x₀ ε C k hx₀_exp hx hC
    (hexp.trans (exp_error_le_div_log_pow x A c ε k hA hc hε (hx₀_thresh.trans hx))) hdiff

/-- Explicit `|θ(x) - x| ≤ thetaLogPowEps ε 18 x₀ k * x / (log x)^k` bound from an
exponential error bound `|ψ(x) - x| ≤ A * x * exp(-c * √(log x))`. -/
theorem abs_theta_sub_self_le_div_log_pow_of_exp_bound (x x₀ A c ε : ℝ) (k : ℕ)
    (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε)
    (hx₀_exp : Real.exp (2 * (k : ℝ)) ≤ x₀)
    (hx₀_thresh : expToLogPowThreshold A c ε k ≤ x₀)
    (hx : x₀ ≤ x)
    (hexp : |Chebyshev.psi x - x| ≤ A * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    |Chebyshev.theta x - x| ≤ thetaLogPowEps ε 18 x₀ k * x / (Real.log x) ^ k :=
  abs_theta_sub_self_le_div_log_pow_of_psi_bound x x₀ ε k hx₀_exp hx
    (hexp.trans (exp_error_le_div_log_pow x A c ε k hA hc hε (hx₀_thresh.trans hx)))

/-! ### Section 5: Explicit `θ(x) < x + c * √x` Style Upper Bounds -/

/-- Upper bound `θ(x) - x ≤ (ψ(x) - x) - ψ(√x)` for `x ≥ 0`. -/
lemma theta_sub_self_le_psi_sub_self_sub_psi_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.theta x - x ≤ (Chebyshev.psi x - x) - Chebyshev.psi (Real.sqrt x) := by
  have h := psi_sqrt_le_psi_sub_theta x hx
  linarith

/-- Two-term upper bound `θ(x) - x ≤ (ψ(x) - x) - ψ(√x) - ψ(x^(1/3))` for `x ≥ 0`. -/
lemma theta_sub_self_le_psi_sub_self_sub_psi_sqrt_sub_cbrt (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.theta x - x ≤
      (Chebyshev.psi x - x) - Chebyshev.psi (Real.sqrt x) - Chebyshev.psi (x ^ ((1 : ℝ) / 3)) := by
  have h := psi_sqrt_add_cbrt_le_psi_sub_theta x hx
  linarith

/-- If `ψ(x) - x < ψ(√x)` for `x ≥ 0`, then `θ(x) < x`. -/
theorem theta_lt_self_of_psi_sub_self_lt_psi_sqrt (x : ℝ) (hx : 0 ≤ x)
    (h : Chebyshev.psi x - x < Chebyshev.psi (Real.sqrt x)) :
    Chebyshev.theta x < x := by
  have h1 := theta_sub_self_le_psi_sub_self_sub_psi_sqrt x hx
  linarith

/-- Explicit upper bound `θ(x) ≤ x + (α - β) * √x` from `ψ(x) - x ≤ α * √x` and
`β * √x ≤ ψ(√x)`. -/
theorem theta_le_add_sqrt_of_psi_bounds (x α β : ℝ) (hx : 0 ≤ x)
    (hupper : Chebyshev.psi x - x ≤ α * Real.sqrt x)
    (hlower : β * Real.sqrt x ≤ Chebyshev.psi (Real.sqrt x)) :
    Chebyshev.theta x ≤ x + (α - β) * Real.sqrt x := by
  have h := theta_sub_self_le_psi_sub_self_sub_psi_sqrt x hx
  linarith

/-- Explicit strict upper bound `θ(x) < x + c * √x` for `x > 0` from
`ψ(x) - x ≤ α * √x` and `β * √x ≤ ψ(√x)` whenever `α - β < c`. -/
theorem theta_lt_add_sqrt_of_psi_bounds (x α β c : ℝ) (hx : 0 < x)
    (hupper : Chebyshev.psi x - x ≤ α * Real.sqrt x)
    (hlower : β * Real.sqrt x ≤ Chebyshev.psi (Real.sqrt x))
    (hcoeff : α - β < c) :
    Chebyshev.theta x < x + c * Real.sqrt x := by
  have h1 := theta_le_add_sqrt_of_psi_bounds x α β hx.le hupper hlower
  have h2 : (α - β) * Real.sqrt x < c * Real.sqrt x :=
    mul_lt_mul_of_pos_right hcoeff (Real.sqrt_pos.mpr hx)
  linarith

/-- Explicit strict upper bound `θ(x) < x + c * √x` for `x > 0` at the boundary
`α - β ≤ c`, using an additional positive lower bound `γ * x^(1/3) ≤ ψ(x^(1/3))`. -/
theorem theta_lt_add_sqrt_of_psi_bounds_cbrt (x α β γ c : ℝ) (hx : 0 < x)
    (hupper : Chebyshev.psi x - x ≤ α * Real.sqrt x)
    (hlower₂ : β * Real.sqrt x ≤ Chebyshev.psi (Real.sqrt x))
    (hlower₃ : γ * x ^ ((1 : ℝ) / 3) ≤ Chebyshev.psi (x ^ ((1 : ℝ) / 3)))
    (hγ : 0 < γ) (hcoeff : α - β ≤ c) :
    Chebyshev.theta x < x + c * Real.sqrt x := by
  have h1 := theta_sub_self_le_psi_sub_self_sub_psi_sqrt_sub_cbrt x hx.le
  have h2 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h3 : (α - β) * Real.sqrt x ≤ c * Real.sqrt x := mul_le_mul_of_nonneg_right hcoeff h2
  have h4 : 0 < γ * x ^ ((1 : ℝ) / 3) := by positivity
  linarith

/-- Explicit strict upper bound `θ(x) < x + (2/3) * √x` for `x > 0` from
`ψ(x) - x ≤ α * √x` and `β * √x ≤ ψ(√x)` whenever `α - β < 2/3`. -/
theorem theta_lt_add_two_thirds_sqrt_of_psi_bounds (x α β : ℝ) (hx : 0 < x)
    (hupper : Chebyshev.psi x - x ≤ α * Real.sqrt x)
    (hlower : β * Real.sqrt x ≤ Chebyshev.psi (Real.sqrt x))
    (hcoeff : α - β < 2 / 3) :
    Chebyshev.theta x < x + (2 / 3) * Real.sqrt x :=
  theta_lt_add_sqrt_of_psi_bounds x α β (2 / 3) hx hupper hlower hcoeff

/-- Explicit strict upper bound `θ(x) < x + (2/3) * √x` for `x > 0` at the boundary
`α - β ≤ 2/3`, using an additional positive lower bound `γ * x^(1/3) ≤ ψ(x^(1/3))`. -/
theorem theta_lt_add_two_thirds_sqrt_of_psi_bounds_cbrt (x α β γ : ℝ) (hx : 0 < x)
    (hupper : Chebyshev.psi x - x ≤ α * Real.sqrt x)
    (hlower₂ : β * Real.sqrt x ≤ Chebyshev.psi (Real.sqrt x))
    (hlower₃ : γ * x ^ ((1 : ℝ) / 3) ≤ Chebyshev.psi (x ^ ((1 : ℝ) / 3)))
    (hγ : 0 < γ) (hcoeff : α - β ≤ 2 / 3) :
    Chebyshev.theta x < x + (2 / 3) * Real.sqrt x :=
  theta_lt_add_sqrt_of_psi_bounds_cbrt x α β γ (2 / 3) hx hupper hlower₂ hlower₃ hγ hcoeff

/-- Explicit upper bound on `θ(x) - x` from `ψ(x) - x ≤ α * √x` alone, using the
unconditional lower bound on `ψ(x) - θ(x)` to gain `-(log 2) * √x`. -/
theorem theta_le_add_sqrt_of_psi_upper_unconditional (x α : ℝ) (hx : 1 ≤ x)
    (hupper : Chebyshev.psi x - x ≤ α * Real.sqrt x) :
    Chebyshev.theta x ≤
      x + (α - Real.log 2) * Real.sqrt x + Real.log 2 + Real.log (Real.sqrt x + 2) +
        2 * x ^ ((1 : ℝ) / 4) * Real.log (Real.sqrt x) := by
  have h := psi_sub_theta_ge_unconditional x hx
  linarith

end PaperLib.NumberTheory.PrimeCounting.Explicit.ExplicitTheta
