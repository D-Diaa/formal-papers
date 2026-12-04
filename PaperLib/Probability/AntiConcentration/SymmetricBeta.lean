module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Probability.Distributions.SymmetricBetaTruncation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Symmetric Beta Tail Anti-Concentration and Spherical Projections

This module establishes explicit dimension-free anti-concentration bounds for symmetric Beta
distributions $\mathrm{Beta}\!\left(\frac{d-1}{2}, \frac{d-1}{2}\right)$ and their induced
one-dimensional linear projections on Euclidean unit spheres $\mathbb{S}^{d-1}$ for all $d \ge 2$:

1. **Midpoint symmetry**: `ProbabilityTheory.regularizedIncompleteBeta_symm_half` proves
   $I_{1/2}(a, a) = 1/2$ for every $a > 0$ from the reflection identity
   $I_x(a, b) = 1 - I_{1-x}(b, a)$.
2. **Stirling lower bound for the central Beta function**:
   `ProbabilityTheory.le_beta_self_of_one_le` combines continuous Stirling bounds
   (`PaperLib.Analysis.SpecialFunctions.StirlingGamma`) to bound
   $B(a, a) = \Gamma(a)^2 / \Gamma(2a)$ from below for $a \ge 1$.
3. **Symmetric Beta tail anti-concentration**:
   `ProbabilityTheory.betaSymmHalfAntiConcentration` proves that for every $d \ge 2$,
   $$
     \mathbb{P}_{X \sim \mathrm{Beta}((d-1)/2, (d-1)/2)}
       \!\left(X > \frac{1}{2} + \frac{1}{2\sqrt{d}}\right)
     \ge \frac{1}{2} - \frac{e^{1/12}}{\sqrt{2\pi}} > 0.
   $$
4. **Spherical projection corollary**:
   `ProbabilityTheory.uniformSphereMeasure_inner_antiConcentration` deduces
   $\mathbb{P}_{u \sim \mathcal{U}(\mathbb{S}^{d-1})}(\langle v, u\rangle \ge 1/\sqrt{d})
   \ge 1/2 - e^{1/12}/\sqrt{2\pi}$ for every unit vector $v$ in a real inner product space of
   dimension $d \ge 2$.

## Main declarations

- `ProbabilityTheory.regularizedIncompleteBeta_symm_half`
- `ProbabilityTheory.le_beta_self_of_one_le`
- `ProbabilityTheory.regularizedIncompleteBeta_half_add_inv_two_sqrt_le`
- `ProbabilityTheory.betaSymmHalfAntiConcentration`
- `ProbabilityTheory.half_sub_exp_one_div_twelve_div_sqrt_two_pi_pos`
- `ProbabilityTheory.uniformSphereMeasure_inner_antiConcentration`
- `ProbabilityTheory.betaSymmHalfAntiConcentration_dim_two_witness`
- `ProbabilityTheory.betaSymmHalfAntiConcentration_above_one_sharp`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Midpoint symmetry and Stirling lower bound for `B(a, a)` -/

/-- At $x = 1/2$, the symmetric regularized incomplete Beta function $I_{1/2}(a, a)$ equals $1/2$
for every $a > 0$. -/
theorem regularizedIncompleteBeta_symm_half {a : ℝ} (ha : 0 < a) :
    TauCeti.regularizedIncompleteBeta a a (1 / 2) = 1 / 2 := by
  have hsymm := TauCeti.regularizedIncompleteBeta_symm ha ha (x := (1 / 2 : ℝ))
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hsymm
  linarith

/-- Continuous Stirling lower bound for the central Euler Beta function: for every $a \ge 1$,
$$
  B(a, a) \ge \sqrt{2\pi}\,(1/2)^{2a - 1/2}\,a^{-1/2}\,e^{-1/(24a)}.
$$ -/
theorem le_beta_self_of_one_le {a : ℝ} (ha : 1 ≤ a) :
    Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (2 * a - 1 / 2) * a ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (24 * a))) ≤ beta a a := by
  have ha0 : 0 < a := by linarith
  have h2a0 : 0 < 2 * a := by linarith
  have hbeta_eq : beta a a = Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a) := by
    rw [beta, ← two_mul]
  rw [hbeta_eq]
  have hlow := Real.sqrt_two_pi_mul_rpow_le_Gamma ha0
  have hhigh := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp h2a0
  have hnum : (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) ^ 2 ≤
      Real.Gamma a * Real.Gamma a := by
    rw [sq]
    exact mul_self_le_mul_self (by positivity) hlow
  have hquot : (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) ^ 2 /
      (Real.sqrt (2 * Real.pi) * (2 * a) ^ (2 * a - 1 / 2) *
        Real.exp (-(2 * a)) * Real.exp (1 / (12 * (2 * a)))) ≤
      Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a) :=
    div_le_div₀ (by positivity) hnum (Real.Gamma_pos_of_pos h2a0) hhigh.le
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h2a_rpow : (2 * a) ^ (2 * a - 1 / 2) =
      (2 : ℝ) ^ (2 * a - 1 / 2) * a ^ (2 * a - 1 / 2) :=
    Real.mul_rpow zero_le_two ha0.le
  have ha_sq : (a ^ (a - 1 / 2)) ^ 2 = a ^ (2 * a - 1) := by
    rw [← Real.rpow_natCast (a ^ (a - 1 / 2)) 2, ← Real.rpow_mul ha0.le]
    congr 1
    push_cast
    ring
  have ha_div : a ^ (2 * a - 1) / a ^ (2 * a - 1 / 2) = a ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_sub ha0]
    congr 1
    ring
  have h2_inv : ((2 : ℝ) ^ (2 * a - 1 / 2))⁻¹ = (1 / 2 : ℝ) ^ (2 * a - 1 / 2) := by
    rw [one_div, Real.inv_rpow zero_le_two]
  have hexp_sq : (Real.exp (-a)) ^ 2 = Real.exp (-(2 * a)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp_inv : (Real.exp (1 / (12 * (2 * a))))⁻¹ = Real.exp (-(1 / (24 * a))) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  refine le_trans (calc
    Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (2 * a - 1 / 2) * a ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / (24 * a)))
      = Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ (2 * a - 1 / 2))⁻¹ *
          (a ^ (2 * a - 1) / a ^ (2 * a - 1 / 2)) * (Real.exp (1 / (12 * (2 * a))))⁻¹ := by
        rw [h2_inv, ha_div, hexp_inv]
    _ = ((Real.sqrt (2 * Real.pi)) ^ 2 * (a ^ (a - 1 / 2)) ^ 2 * (Real.exp (-a)) ^ 2) /
          (Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ (2 * a - 1 / 2) * a ^ (2 * a - 1 / 2)) *
            Real.exp (-(2 * a)) * Real.exp (1 / (12 * (2 * a)))) := by
        rw [ha_sq, hexp_sq]
        have hexp_ne : Real.exp (-(2 * a)) ≠ 0 := Real.exp_ne_zero _
        have h2p_ne : (2 : ℝ) ^ (2 * a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        have hap_ne : a ^ (2 * a - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
        field_simp [hpi_ne, hexp_ne, h2p_ne, hap_ne]
    _ = (Real.sqrt (2 * Real.pi) * a ^ (a - 1 / 2) * Real.exp (-a)) ^ 2 /
          (Real.sqrt (2 * Real.pi) * (2 * a) ^ (2 * a - 1 / 2) *
            Real.exp (-(2 * a)) * Real.exp (1 / (12 * (2 * a)))) := by
        rw [← h2a_rpow]
        ring).le hquot

/-! ### 2. Symmetric Beta anti-concentration at `1 / 2 + 1 / (2 √d)` -/

/-- Strict positivity of the universal anti-concentration constant
$1/2 - e^{1/12}/\sqrt{2\pi}$. -/
theorem half_sub_exp_one_div_twelve_div_sqrt_two_pi_pos :
    0 < 1 / 2 - Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
  have hexp : Real.exp (1 / 12) < 11 / 10 := by
    have h12 : Real.exp (1 / 12) ^ 12 < (11 / 10 : ℝ) ^ 12 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 12 ≠ 0)).mp h12
  have hpi : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    have hsq : (5 / 2 : ℝ) ^ 2 < 2 * Real.pi := by
      have := Real.pi_gt_d2
      linarith
    nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  have hdiv : Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) < (11 / 10) / (5 / 2) :=
    div_lt_div₀ hexp hpi.le (by positivity) (by norm_num)
  linarith

private lemma half_add_inv_two_sqrt_mem_Icc {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 + 1 / (2 * Real.sqrt d) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
  have hpos : (0 : ℝ) ≤ 1 / 2 + 1 / (2 * Real.sqrt d) := by positivity
  refine ⟨hpos, ?_⟩
  have hle : 1 / (2 * Real.sqrt d) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  linarith

private lemma incompleteBeta_increment_dim_two_le :
    (∫ t in (1 / 2 : ℝ)..(1 / 2 + 1 / (2 * Real.sqrt 2)),
        t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) / beta (1 / 2) (1 / 2) ≤
      Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
  have hb_eq : beta (1 / 2) (1 / 2) = Real.pi := by
    rw [beta, Real.Gamma_one_half_eq]
    norm_num
    rw [← sq, Real.sq_sqrt Real.pi_pos.le]
  let b : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 2)
  have hb_le_one : b < 1 := by
    have hs : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    dsimp [b]
    have : 1 / (2 * Real.sqrt 2) < 1 / 2 :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
    linarith
  have hsub_le : (1 / 2 : ℝ) ≤ b := le_add_of_nonneg_right (by positivity)
  have hint_le : ∫ t in (1 / 2 : ℝ)..b,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤
      ∫ _ in (1 / 2 : ℝ)..b, 2 * Real.sqrt 2 := by
    refine intervalIntegral.integral_mono_on hsub_le ?_ intervalIntegrable_const fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      have hpos1 : ∀ x ∈ uIcc (1 / 2 : ℝ) b, x ≠ 0 := fun x hx ↦ by
        rw [uIcc_of_le hsub_le] at hx; linarith [hx.1]
      have hpos2 : ∀ x ∈ uIcc (1 / 2 : ℝ) b, 1 - x ≠ 0 := fun x hx ↦ by
        rw [uIcc_of_le hsub_le] at hx; linarith [hx.2, hb_le_one]
      exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos1 x hx)).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦ Or.inl (hpos2 x hx))
    · have ht0 : 0 < t := by linarith [ht.1]
      have h1t : 0 < 1 - t := by linarith [ht.2, hb_le_one]
      have hprod : (1 / 8 : ℝ) ≤ t * (1 - t) := by
        have hdiff : t - 1 / 2 ≤ 1 / (2 * Real.sqrt 2) := by dsimp [b] at ht; linarith [ht.2]
        have hsq : (t - 1 / 2) ^ 2 ≤ (1 / (2 * Real.sqrt 2)) ^ 2 := by
          nlinarith [ht.1]
        have hval : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 = 1 / 8 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]
          norm_num
        nlinarith
      have hrpow_eq : t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) =
          (t * (1 - t)) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow ht0.le h1t.le]
        ring_nf
      rw [hrpow_eq, show (-(1 / 2 : ℝ)) = -((1 / 2 : ℝ)) by norm_num,
        Real.rpow_neg (mul_pos ht0 h1t).le, ← Real.sqrt_eq_rpow]
      have hsqrt_ge : 1 / (2 * Real.sqrt 2) ≤ Real.sqrt (t * (1 - t)) := by
        have h1 : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 ≤ Real.sqrt (t * (1 - t)) ^ 2 := by
          rw [Real.sq_sqrt (mul_pos ht0 h1t).le, div_pow, one_pow, mul_pow,
            Real.sq_sqrt zero_le_two]
          linarith
        nlinarith [Real.sqrt_nonneg (t * (1 - t))]
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (mul_pos ht0 h1t)) (by positivity)]
      calc
        (2 * Real.sqrt 2)⁻¹ = 1 / (2 * Real.sqrt 2) := by rw [one_div]
        _ ≤ Real.sqrt (t * (1 - t)) := hsqrt_ge
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hlen : b - 1 / 2 = 1 / (2 * Real.sqrt 2) := by dsimp [b]; ring
  rw [hlen] at hint_le
  have hmul : (1 / (2 * Real.sqrt 2)) * (2 * Real.sqrt 2) = 1 := by
    field_simp
  rw [hmul] at hint_le
  rw [hb_eq]
  have hpi_inv : 1 / Real.pi ≤ Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
    have hexp_ge : 1 ≤ Real.exp (1 / 12) := Real.one_le_exp (by norm_num)
    have hsqrt_le_pi : Real.sqrt (2 * Real.pi) ≤ Real.pi := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    exact div_le_div₀ (by positivity) hexp_ge (by positivity) hsqrt_le_pi
  exact (div_le_div_of_nonneg_right hint_le Real.pi_pos.le).trans hpi_inv

private lemma incompleteBeta_increment_dim_ge_three_le {d : ℕ} (hd : 3 ≤ d) :
    let a : ℝ := ((d : ℝ) - 1) / 2
    (∫ t in (1 / 2 : ℝ)..(1 / 2 + 1 / (2 * Real.sqrt d)),
        t ^ (a - 1) * (1 - t) ^ (a - 1)) / beta a a ≤
      Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
  intro a
  have ha : 1 ≤ a := by
    dsimp [a]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha0 : 0 < a := by linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let b : ℝ := 1 / 2 + 1 / (2 * Real.sqrt d)
  have hb_mem := half_add_inv_two_sqrt_mem_Icc (by omega : 2 ≤ d)
  have hb1 : b ≤ 1 := hb_mem.2
  have hsub_le : (1 / 2 : ℝ) ≤ b := le_add_of_nonneg_right (by positivity)
  have hint_le : ∫ t in (1 / 2 : ℝ)..b, t ^ (a - 1) * (1 - t) ^ (a - 1) ≤
      ∫ _ in (1 / 2 : ℝ)..b, (1 / 4 : ℝ) ^ (a - 1) := by
    refine intervalIntegral.integral_mono_on hsub_le ?_ intervalIntegrable_const fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr ha)).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr ha))
    · have ht0 : 0 ≤ t := by linarith [ht.1]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2, hb1]
      have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      rw [← Real.mul_rpow ht0 h1t]
      exact Real.rpow_le_rpow (mul_nonneg ht0 h1t) hprod (sub_nonneg.mpr ha)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hlen : b - 1 / 2 = 1 / (2 * Real.sqrt d) := by dsimp [b]; ring
  rw [hlen] at hint_le
  have hnum_eq : (1 / (2 * Real.sqrt d)) * (1 / 4 : ℝ) ^ (a - 1) =
      (1 / 2 : ℝ) ^ (2 * a - 1) / Real.sqrt d := by
    have h4 : (1 / 4 : ℝ) ^ (a - 1) = (1 / 2 : ℝ) ^ (2 * a - 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [h4, show (2 * a - 1 : ℝ) = 1 + (2 * a - 2) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
    ring
  rw [hnum_eq] at hint_le
  have hbeta_low := le_beta_self_of_one_le ha
  have hquot : ((1 / 2 : ℝ) ^ (2 * a - 1) / Real.sqrt d) /
      (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (2 * a - 1 / 2) *
        a ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (24 * a)))) ≤
      Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
    have hpow_half : (1 / 2 : ℝ) ^ (2 * a - 1) / (1 / 2 : ℝ) ^ (2 * a - 1 / 2) =
        Real.sqrt 2 := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2),
        show (2 * a - 1) - (2 * a - 1 / 2) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    have ha_rpow : (a ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt a := by
      rw [Real.rpow_neg ha0.le, inv_inv, Real.sqrt_eq_rpow]
    have hexp_rpow : (Real.exp (-(1 / (24 * a))))⁻¹ = Real.exp (1 / (24 * a)) := by
      rw [Real.exp_neg, inv_inv]
    have hsimp : ((1 / 2 : ℝ) ^ (2 * a - 1) / Real.sqrt d) /
        (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (2 * a - 1 / 2) *
          a ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (24 * a)))) =
        (Real.sqrt (2 * a / d) * Real.exp (1 / (24 * a))) / Real.sqrt (2 * Real.pi) := by
      calc
        ((1 / 2 : ℝ) ^ (2 * a - 1) / Real.sqrt d) /
            (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (2 * a - 1 / 2) *
              a ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (24 * a))))
          = (((1 / 2 : ℝ) ^ (2 * a - 1) / (1 / 2 : ℝ) ^ (2 * a - 1 / 2)) *
              (a ^ (-(1 / 2 : ℝ)))⁻¹ / Real.sqrt d * (Real.exp (-(1 / (24 * a))))⁻¹) /
              Real.sqrt (2 * Real.pi) := by ring
        _ = (Real.sqrt 2 * Real.sqrt a / Real.sqrt d * Real.exp (1 / (24 * a))) /
              Real.sqrt (2 * Real.pi) := by rw [hpow_half, ha_rpow, hexp_rpow]
        _ = (Real.sqrt (2 * a / d) * Real.exp (1 / (24 * a))) / Real.sqrt (2 * Real.pi) := by
              rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_div (by positivity)]
    rw [hsimp]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h2ad : Real.sqrt (2 * a / d) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hd_pos]
      dsimp [a]
      linarith
    have hexp_le : Real.exp (1 / (24 * a)) ≤ Real.exp (1 / 12) := by
      refine Real.exp_le_exp.mpr ?_
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    nlinarith [Real.sqrt_nonneg (2 * a / d), Real.exp_pos (1 / (24 * a))]
  exact (div_le_div₀ (by positivity) hint_le (by positivity) hbeta_low).trans hquot

/-- Upper bound on the symmetric regularized incomplete Beta function at $1/2 + 1/(2\sqrt{d})$:
for every integer $d \ge 2$,
$$
  I_{1/2 + 1/(2\sqrt{d})}\!\left(\frac{d-1}{2}, \frac{d-1}{2}\right)
  \le \frac{1}{2} + \frac{e^{1/12}}{\sqrt{2\pi}}.
$$ -/
theorem regularizedIncompleteBeta_half_add_inv_two_sqrt_le {d : ℕ} (hd : 2 ≤ d) :
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)
        (1 / 2 + 1 / (2 * Real.sqrt d)) ≤
      1 / 2 + Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha0 : 0 < a := by
    dsimp [a]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let b : ℝ := 1 / 2 + 1 / (2 * Real.sqrt d)
  have hb_mem := half_add_inv_two_sqrt_mem_Icc hd
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsplit : TauCeti.regularizedIncompleteBeta a a b =
      TauCeti.regularizedIncompleteBeta a a (1 / 2) +
        (∫ t in (1 / 2 : ℝ)..b, t ^ (a - 1) * (1 - t) ^ (a - 1)) / beta a a := by
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha0 ha0 hb_mem,
      TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha0 ha0 hhalf_mem]
    have hint_half :
        IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (a - 1)) volume 0 (1 / 2) :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha0 ha0
        ⟨le_rfl, zero_le_one⟩ hhalf_mem
    have hint_b :
        IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (a - 1)) volume (1 / 2) b :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha0 ha0 hhalf_mem hb_mem
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_half hint_b, add_div]
  rw [hsplit, regularizedIncompleteBeta_symm_half ha0]
  have hinc : (∫ t in (1 / 2 : ℝ)..b, t ^ (a - 1) * (1 - t) ^ (a - 1)) / beta a a ≤
      Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have ha_eq : a = 1 / 2 := by dsimp [a]; norm_num
      have hb_eq : b = 1 / 2 + 1 / (2 * Real.sqrt 2) := by dsimp [b]
      rw [ha_eq, hb_eq]
      exact incompleteBeta_increment_dim_two_le
    · exact incompleteBeta_increment_dim_ge_three_le hd3
  linarith

/-- **Symmetric Beta anti-concentration**: for every integer $d \ge 2$,
$$
  \mathbb{P}_{X \sim \mathrm{Beta}((d-1)/2, (d-1)/2)}
    \!\left(X > \frac{1}{2} + \frac{1}{2\sqrt{d}}\right)
  \ge \frac{1}{2} - \frac{e^{1/12}}{\sqrt{2\pi}}.
$$ -/
theorem betaSymmHalfAntiConcentration {d : ℕ} (hd : 2 ≤ d) :
    1 / 2 - Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) ≤
      (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).real
        (Ioi (1 / 2 + 1 / (2 * Real.sqrt d))) := by
  have ha0 : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [TauCeti.Probability.measureReal_Ioi_betaMeasure ha0 ha0]
  linarith [regularizedIncompleteBeta_half_add_inv_two_sqrt_le hd]

/-! ### 3. Spherical linear projection corollary and non-vacuity / sharpness witnesses -/

/-- **Spherical projection anti-concentration**: if $E$ is a finite-dimensional real inner product
space with $\dim E = d \ge 2$ and $v \in E$ has $\|v\| = 1$, then for $u$ uniformly distributed on
the unit sphere $\mathbb{S}(E)$,
$$
  \mathbb{P}\!\left(\langle v, u\rangle \ge \frac{1}{\sqrt{d}}\right)
  \ge \frac{1}{2} - \frac{e^{1/12}}{\sqrt{2\pi}}.
$$ -/
theorem uniformSphereMeasure_inner_antiConcentration {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1) :
    1 / 2 - Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) ≤
      (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | 1 / Real.sqrt (Module.finrank ℝ E) ≤ ⟪v, (u : E)⟫} := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have ha0 : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlaw : HasLaw (fun u : Metric.sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫)
      ((betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x))
      (uniformSphereMeasure E) := by
    refine ⟨(continuous_const.inner continuous_subtype_val).aemeasurable, ?_⟩
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd v, hv]
    simp [d]
  have hpre : ((fun x : ℝ ↦ -1 + 2 * x) ⁻¹' Ici (1 / Real.sqrt d)) =
      Ici (1 / 2 + 1 / (2 * Real.sqrt d)) := by
    have h2s : 1 / Real.sqrt d = 2 * (1 / (2 * Real.sqrt d)) := by ring
    ext x
    simp only [Set.mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  have hmeas_aff : Measurable (fun x : ℝ ↦ -1 + 2 * x) :=
    (measurable_const.mul measurable_id).const_add (-1)
  let μβ := betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)
  have hset1 : {x : ℝ | 1 / Real.sqrt d ≤ x} = Ici (1 / Real.sqrt d) := rfl
  have hmeas_eq : (uniformSphereMeasure E).real
      {u : Metric.sphere (0 : E) 1 | 1 / Real.sqrt d ≤ ⟪v, (u : E)⟫} =
      μβ.real (Ici (1 / 2 + 1 / (2 * Real.sqrt d))) := by
    rw [hlaw.measureReal_eq measurableSet_Ici, hset1,
      map_measureReal_apply hmeas_aff measurableSet_Ici, hpre]
  rw [hmeas_eq]
  have hne_top : μβ (Ici (1 / 2 + 1 / (2 * Real.sqrt d))) ≠ ⊤ := by
    have hp : IsProbabilityMeasure μβ := isProbabilityMeasureBeta ha0 ha0
    exact measure_ne_top μβ _
  exact (betaSymmHalfAntiConcentration hd).trans (measureReal_mono Ioi_subset_Ici_self hne_top)

/-- Concrete $d = 2$ non-vacuity witness showing that the anti-concentration lower bound holds
with strict positivity for $\mathrm{Beta}(1/2, 1/2)$. -/
theorem betaSymmHalfAntiConcentration_dim_two_witness :
    0 < 1 / 2 - Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) ∧
      1 / 2 - Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) ≤
        (betaMeasure (1 / 2) (1 / 2)).real (Ioi (1 / 2 + 1 / (2 * Real.sqrt 2))) := by
  refine ⟨half_sub_exp_one_div_twelve_div_sqrt_two_pi_pos, ?_⟩
  have h2 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  convert betaSymmHalfAntiConcentration (d := 2) le_rfl using 2
  rw [h2]

/-- Sharpness witness: once the threshold exceeds the right support endpoint $1$ (such as
$1 / 2 + 1 / (2 \sqrt{1}) = 1$ at $d = 1$), the upper-tail probability vanishes identically. -/
theorem betaSymmHalfAntiConcentration_above_one_sharp :
    (betaMeasure (1 / 2) (1 / 2)).real (Ioi 1) = 0 ∧
      0 < 1 / 2 - Real.exp (1 / 12) / Real.sqrt (2 * Real.pi) := by
  have h1 : (betaMeasure (1 / 2) (1 / 2)).real (Ioi 1) = 0 := by
    rw [TauCeti.Probability.measureReal_Ioi_betaMeasure (by norm_num) (by norm_num),
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by norm_num) (by norm_num) le_rfl,
      sub_self]
  exact ⟨h1, half_sub_exp_one_div_twelve_div_sqrt_two_pi_pos⟩

end ProbabilityTheory
