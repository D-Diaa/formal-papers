module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Beta Integrals, Negative Binomial Series, Gauss Summation, and Alternating Chu–Vandermonde

This module develops a cohesive, (under standard Lean axioms) toolkit of real and complex
special-function identities
centered on Euler's Beta integral, negative binomial power series, Gauss's hypergeometric summation
theorem at unit argument, and the alternating binomial and factorial Chu–Vandermonde identities:

- Real Bochner and Lebesgue (`lintegral`) forms of Euler's Beta integral on $(0, 1)$, deduced from
  `TauCeti`'s interval-integral formulation.
- Rising-factorial ratios $\Gamma(a + m) / \Gamma(a) = \prod_{i=0}^{m-1} (a + i)$ and positivity
  properties for $a > 0$.
- Real and complex negative binomial expansions
  $\sum_{m=0}^{\infty} \frac{\Gamma(a + m)}{\Gamma(a)\,m!} z^m = (1 - z)^{-a}$ on the open unit
  disk, together with the conjugate-product factorization
  $|1 - z|^{-2a} = (1 - z)^{-a}(1 - \bar{z})^{-a}$ and radial boundary domination
  $|1 - w| \le 2 |1 - r w|$ for $r \in [0, 1]$ and $|w| \le 1$.
- **Gauss's ${}_2F_1(a, b; c; 1)$ summation theorem** for positive parameters $a, b > 0$ with
  $a + b < c$, proved via Tonelli's theorem (`lintegral_tsum`), the negative binomial expansion,
  and Euler's Beta integral:
  $$\sum_{m=0}^{\infty} \frac{\Gamma(a + m)\,\Gamma(b + m)}{m!\,\Gamma(c + m)}
    = \frac{\Gamma(a)\,\Gamma(b)\,\Gamma(c - a - b)}{\Gamma(c - a)\,\Gamma(c - b)}.$$
- **Alternating Chu–Vandermonde identities** in both binomial and factorial forms over $\mathbb{R}$
  and $\mathbb{C}$, proved by Pascal's-rule induction.
- Concrete evaluation at $(a, b, c) = (1, 1, 3)$ and boundary divergence witness at $(1, 1, 2)$
  showing sharpness of $a + b < c$.

## Main declarations

* `Real.betaIntegral_eq_gamma_div`, `Real.lintegral_beta_eq_gamma_div`: Bochner and `lintegral`
  forms of Euler's Beta integral on `(0, 1)`.
* `Real.Gamma_add_nat_div`, `Real.Gamma_add_nat_div_pos`, `Real.Gamma_add_nat_div_nonneg`:
  rising-factorial formula and positivity for $\Gamma(a + m) / \Gamma(a)$.
* `Real.hasSum_negBinom_of_abs_lt_one`, `Real.hasSum_negBinom`, `Complex.hasSum_negBinom`: real
  and complex negative binomial series with Gamma-ratio coefficients.
* `Complex.norm_one_sub_rpow_neg_two_mul`, `Complex.norm_one_sub_le_two_mul_norm_one_sub_mul`:
  conjugate-product factorization of $|1 - z|^{-2a}$ on the open unit disk and radial boundary
  domination $|1 - w| \le 2 |1 - r w|$.
* `Real.hasSum_gaussHypergeom_one`, `Real.summable_gaussHypergeom_one`,
  `Real.tsum_gaussHypergeom_one`: Gauss's ${}_2F_1(a, b; c; 1)$ summation theorem.
* `Real.sum_alternating_choose_chuVandermonde`, `Real.sum_alternating_factorial_chuVandermonde`,
  `Complex.sum_alternating_factorial_chuVandermonde`: alternating binomial and factorial
  Chu–Vandermonde identities.
* `Real.tsum_gaussHypergeom_one_one_one_three`,
  `Real.not_summable_gaussHypergeom_one_one_one_two`: concrete evaluation at $(1, 1, 3)$ and
  harmonic-series sharpness witness at $(1, 1, 2)$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Nat Topology

/-! ### Real Beta integrals -/

namespace Real

/-- **Euler's real Beta integral on `(0, 1)`**: for positive parameters `a, b > 0`,
`∫ t in (0, 1), t ^ (a - 1) * (1 - t) ^ (b - 1) = Γ(a) * Γ(b) / Γ(a + b)`. -/
theorem betaIntegral_eq_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  exact h

/-- **Lebesgue (`lintegral`) form of Euler's real Beta integral on `(0, 1)`**: for `a, b > 0`,
`∫⁻ t in (0, 1), ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
  ENNReal.ofReal (Γ(a) * Γ(b) / Γ(a + b))`. -/
theorem lintegral_beta_eq_gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    exact mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, betaIntegral_eq_gamma_div ha hb]

/-! ### Rising-factorial Gamma ratios -/

/-- **Rising-factorial Gamma ratio**: for `a > 0` and `m : ℕ`,
`Γ(a + m) / Γ(a) = ∏ i ∈ range m, (a + i)`. -/
theorem Gamma_add_nat_div {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) / Real.Gamma a = ∏ i ∈ Finset.range m, (a + i) :=
  (div_eq_iff (Real.Gamma_pos_of_pos ha).ne').mpr (Real.prod_range_add_mul_Gamma ha m).symm

/-- Strict positivity of the rising-factorial Gamma ratio `Γ(a + m) / Γ(a)` for `a > 0`. -/
theorem Gamma_add_nat_div_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < Real.Gamma (a + m) / Real.Gamma a :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos ha)

/-- Nonnegativity of the rising-factorial Gamma ratio `Γ(a + m) / Γ(a)` for `a > 0`. -/
theorem Gamma_add_nat_div_nonneg {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 ≤ Real.Gamma (a + m) / Real.Gamma a :=
  (Gamma_add_nat_div_pos ha m).le

/-- Bridge between the rising-factorial Gamma coefficient and `Ring.multichoose`. -/
private lemma gamma_div_mul_factorial_eq_multichoose {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ)) = Ring.multichoose a m := by
  have hne : ∀ k : ℕ, a ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := m) a hne
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, ← hpoch] at hmc
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  calc
    Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ))
        = (Real.Gamma (a + m) / Real.Gamma a) / (m ! : ℝ) := by ring
    _ = ((m ! : ℝ) * Ring.multichoose a m) / (m ! : ℝ) := by rw [← hmc]
    _ = Ring.multichoose a m := mul_div_cancel_left₀ _ hm_ne

/-! ### Negative binomial power series -/

/-- **Real negative binomial series on `(-1, 1)`**: for `a > 0` and `|t| < 1`,
`∑' m, (Γ(a + m) / (Γ(a) * m!)) * t ^ m = (1 - t) ^ (-a)`. -/
theorem hasSum_negBinom_of_abs_lt_one {a t : ℝ} (ha : 0 < a) (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ (Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ))) * t ^ m)
      ((1 - t) ^ (-a)) := by
  have h1t : 0 ≤ 1 - t := by linarith [(abs_lt.mp ht).2]
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a) ht
  rw [one_div, ← Real.rpow_neg h1t] at hs
  refine hs.congr_fun fun m ↦ ?_
  rw [gamma_div_mul_factorial_eq_multichoose ha m]

/-- **Real negative binomial series on `[0, 1)`**: for `a > 0` and `0 ≤ t < 1`,
`∑' m, (Γ(a + m) / (Γ(a) * m!)) * t ^ m = (1 - t) ^ (-a)`. -/
theorem hasSum_negBinom {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun m : ℕ ↦ (Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ))) * t ^ m)
      ((1 - t) ^ (-a)) :=
  hasSum_negBinom_of_abs_lt_one ha (by rw [abs_of_nonneg ht0]; exact ht1)

end Real

namespace Complex

/-- **Complex negative binomial series on the open unit disk**: for `a > 0` and `‖z‖ < 1`,
`∑' m, ((Γ(a + m) / (Γ(a) * m!) : ℝ) : ℂ) * z ^ m = (1 - z) ^ (-(a : ℂ))`. -/
theorem hasSum_negBinom {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun m : ℕ ↦ ((Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ)) : ℝ) : ℂ) * z ^ m)
      ((1 - z) ^ (-(a : ℂ))) := by
  have hs := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := (a : ℂ)) hz
  rw [one_div, ← Complex.cpow_neg] at hs
  refine hs.congr_fun fun m ↦ ?_
  have hmc : ((Ring.multichoose a m : ℝ) : ℂ) = Ring.multichoose (a : ℂ) m :=
    Ring.map_multichoose (algebraMap ℝ ℂ) a m
  rw [Real.gamma_div_mul_factorial_eq_multichoose ha m, hmc]

/-- **Conjugate-product factorization on the open unit disk**: for any real `a` and `‖z‖ < 1`,
`((‖1 - z‖ ^ (-2 * a) : ℝ) : ℂ) = (1 - z) ^ (-(a : ℂ)) * (1 - star z) ^ (-(a : ℂ))`. -/
theorem norm_one_sub_rpow_neg_two_mul {a : ℝ} {z : ℂ} (hz : ‖z‖ < 1) :
    ((‖1 - z‖ ^ (-2 * a) : ℝ) : ℂ) =
      (1 - z) ^ (-(a : ℂ)) * (1 - star z) ^ (-(a : ℂ)) := by
  have hre : 0 < (1 - z).re := by
    have hzr : z.re < 1 := lt_of_le_of_lt (Complex.re_le_norm z) hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hw_ne : (1 - z : ℂ) ≠ 0 := fun h ↦ by simp [h] at hre
  have hstar_eq : (1 - star z : ℂ) = (starRingEnd ℂ) (1 - z) := by simp
  have hstar_ne : (1 - star z : ℂ) ≠ 0 := by
    rw [hstar_eq]
    exact (map_ne_zero _).mpr hw_ne
  have harg_ne : (1 - z).arg ≠ Real.pi := by
    intro hpi
    have hle : (1 - z).re ≤ 0 := by
      have := Complex.arg_eq_pi_iff.mp hpi
      linarith [this.1]
    linarith
  have hlog_sum : Complex.log (1 - z) + Complex.log (1 - star z) =
      ((2 * Real.log ‖1 - z‖ : ℝ) : ℂ) := by
    rw [hstar_eq, Complex.log, Complex.log, Complex.norm_conj,
      Complex.arg_conj, ite_eq_right harg_ne]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.cpow_def_of_ne_zero hstar_ne,
    ← Complex.exp_add, ← add_mul, hlog_sum]
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **Radial boundary domination on the closed unit disk**: for `r ∈ [0, 1]` and `‖w‖ ≤ 1`,
`‖1 - w‖ ≤ 2 * ‖1 - (r : ℂ) * w‖`. -/
theorem norm_one_sub_le_two_mul_norm_one_sub_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - (r : ℂ) * w‖ := by
  have h1r : 1 - r ≤ ‖1 - (r : ℂ) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * w)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at hrev
    have hrw : r * ‖w‖ ≤ r := mul_le_of_le_one_right hr0 hw
    linarith
  have hsplit : (1 : ℂ) - w = (1 - (r : ℂ) * w) - ((1 - r : ℝ) : ℂ) * w := by
    push_cast; ring
  calc
    ‖1 - w‖ = ‖(1 - (r : ℂ) * w) - ((1 - r : ℝ) : ℂ) * w‖ := by rw [hsplit]
    _ ≤ ‖1 - (r : ℂ) * w‖ + ‖((1 - r : ℝ) : ℂ) * w‖ := norm_sub_le _ _
    _ = ‖1 - (r : ℂ) * w‖ + (1 - r) * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
    _ ≤ ‖1 - (r : ℂ) * w‖ + (1 - r) := by
      gcongr
      exact mul_le_of_le_one_right (sub_nonneg.mpr hr1) hw
    _ ≤ 2 * ‖1 - (r : ℂ) * w‖ := by linarith

end Complex

/-! ### Gauss's `${}_2F_1(a, b; c; 1)` summation theorem -/

namespace Real

/-- **Gauss's `${}_2F_1(a, b; c; 1)` summation theorem (`HasSum` form)**: for positive `a, b > 0`
with `a + b < c`,
`∑' m, Γ(a + m) * Γ(b + m) / (m! * Γ(c + m)) =
  Γ(a) * Γ(b) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))`. -/
theorem hasSum_gaussHypergeom_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (habc : a + b < c) :
    HasSum
      (fun m : ℕ ↦
        (Real.Gamma (a + m) * Real.Gamma (b + m)) / ((m ! : ℝ) * Real.Gamma (c + m)))
      (Real.Gamma a * Real.Gamma b * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have hcb : 0 < c - b := by linarith
  have hcab : 0 < c - a - b := by linarith
  have hca : 0 < c - a := by linarith
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGcb : 0 < Real.Gamma (c - b) := Real.Gamma_pos_of_pos hcb
  let f : ℕ → ℝ := fun m ↦
    (Real.Gamma (a + m) * Real.Gamma (b + m)) / ((m ! : ℝ) * Real.Gamma (c + m))
  let S : ℝ :=
    Real.Gamma a * Real.Gamma b * Real.Gamma (c - a - b) /
      (Real.Gamma (c - a) * Real.Gamma (c - b))
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by
    dsimp only [f]
    exact div_nonneg
      (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le)
      (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hGa.le (Real.Gamma_pos_of_pos hb).le)
        (Real.Gamma_pos_of_pos hcab).le)
      (mul_nonneg (Real.Gamma_pos_of_pos hca).le hGcb.le)
  have hterm : ∀ m : ℕ, ENNReal.ofReal (f m) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Real.Gamma (a + m) / ((m ! : ℝ) * Real.Gamma (c - b))) *
          (t ^ (b + m - 1) * (1 - t) ^ (c - b - 1))) := by
    intro m
    have hbm : 0 < b + m := by positivity
    have hcoeff_nn : 0 ≤ Real.Gamma (a + m) / ((m ! : ℝ) * Real.Gamma (c - b)) :=
      div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (mul_nonneg (Nat.cast_nonneg _) hGcb.le)
    have hbeta := lintegral_beta_eq_gamma_div hbm hcb
    have harg : (b + (m : ℝ)) + (c - b) = c + m := by ring
    rw [harg] at hbeta
    have hmul : f m = (Real.Gamma (a + m) / ((m ! : ℝ) * Real.Gamma (c - b))) *
        (Real.Gamma (b + m) * Real.Gamma (c - b) / Real.Gamma (c + m)) := by
      dsimp only [f]
      field_simp [hGcb.ne']
    rw [hmul, ENNReal.ofReal_mul hcoeff_nn, ← hbeta, ← lintegral_const_mul]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [ENNReal.ofReal_mul hcoeff_nn]
    · fun_prop
  have htsum_eq : ∑' m : ℕ, ENNReal.ofReal (f m) = ENNReal.ofReal S := by
    calc
      ∑' m : ℕ, ENNReal.ofReal (f m)
          = ∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((Real.Gamma (a + m) / ((m ! : ℝ) * Real.Gamma (c - b))) *
                (t ^ (b + m - 1) * (1 - t) ^ (c - b - 1))) := by
            congr 1; ext m; exact hterm m
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∑' m : ℕ,
              ENNReal.ofReal ((Real.Gamma (a + m) / ((m ! : ℝ) * Real.Gamma (c - b))) *
                (t ^ (b + m - 1) * (1 - t) ^ (c - b - 1))) := by
            rw [← lintegral_tsum fun m ↦ (by fun_prop : Measurable _).aemeasurable]
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (Real.Gamma a / Real.Gamma (c - b)) *
                ENNReal.ofReal (t ^ (b - 1) * (1 - t) ^ (c - a - b - 1)) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            have ht0 : 0 < t := ht.1
            have h1t : 0 < 1 - t := sub_pos.mpr ht.2
            have hbase_nn : 0 ≤ (Real.Gamma a / Real.Gamma (c - b)) *
                (t ^ (b - 1) * (1 - t) ^ (c - b - 1)) :=
              mul_nonneg (div_nonneg hGa.le hGcb.le)
                (mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg h1t.le _))
            have hsplit : ∀ m : ℕ,
                ENNReal.ofReal ((Real.Gamma (a + m) / ((m ! : ℝ) * Real.Gamma (c - b))) *
                  (t ^ (b + m - 1) * (1 - t) ^ (c - b - 1))) =
                ENNReal.ofReal ((Real.Gamma a / Real.Gamma (c - b)) *
                  (t ^ (b - 1) * (1 - t) ^ (c - b - 1))) *
                ENNReal.ofReal ((Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ))) * t ^ m) := by
              intro m
              rw [← ENNReal.ofReal_mul hbase_nn]
              congr 1
              have htpow : t ^ (b + (m : ℝ) - 1) = t ^ (b - 1) * t ^ m := by
                rw [show b + (m : ℝ) - 1 = (b - 1) + (m : ℝ) by ring,
                  Real.rpow_add ht0, Real.rpow_natCast]
              rw [htpow]
              field_simp [hGa.ne', hGcb.ne']
            simp_rw [hsplit, ENNReal.tsum_mul_left]
            have hnb := hasSum_negBinom ha ht0.le ht.2
            have hnb_nn : ∀ m : ℕ,
                0 ≤ (Real.Gamma (a + m) / (Real.Gamma a * (m ! : ℝ))) * t ^ m := fun m ↦
              mul_nonneg
                (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
                  (mul_nonneg hGa.le (Nat.cast_nonneg _)))
                (pow_nonneg ht0.le m)
            rw [← ENNReal.ofReal_tsum_of_nonneg hnb_nn hnb.summable, hnb.tsum_eq,
              ← ENNReal.ofReal_mul hbase_nn,
              ← ENNReal.ofReal_mul (div_nonneg hGa.le hGcb.le)]
            congr 1
            have h1tpow : (1 - t) ^ (c - b - 1) * (1 - t) ^ (-a) = (1 - t) ^ (c - a - b - 1) := by
              rw [← Real.rpow_add h1t]
              congr 1; ring
            rw [← h1tpow]
            ring
      _ = ENNReal.ofReal (Real.Gamma a / Real.Gamma (c - b)) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (t ^ (b - 1) * (1 - t) ^ (c - a - b - 1)) := by
            rw [lintegral_const_mul]
            fun_prop
      _ = ENNReal.ofReal S := by
            rw [lintegral_beta_eq_gamma_div hb hcab,
              ← ENNReal.ofReal_mul (div_nonneg hGa.le hGcb.le)]
            congr 1
            have harg : b + (c - a - b) = c - a := by ring
            rw [harg]
            dsimp only [S]
            ring
  have hsummable : Summable f := by
    refine summable_of_sum_le (c := S) (fun m ↦ hf_nn m) fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hS_nn,
      ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hf_nn m, ← htsum_eq]
    exact sum_le_tsum s
  have htsum : ∑' m : ℕ, f m = S := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nn) hS_nn,
      ENNReal.ofReal_tsum_of_nonneg hf_nn hsummable]
    exact htsum_eq
  have hres : HasSum f S := htsum ▸ hsummable.hasSum
  exact hres

/-- Summability of the Gauss `${}_2F_1(a, b; c; 1)` Gamma-ratio series for `a, b > 0` and
`a + b < c`. -/
theorem summable_gaussHypergeom_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (habc : a + b < c) :
    Summable
      (fun m : ℕ ↦
        (Real.Gamma (a + m) * Real.Gamma (b + m)) / ((m ! : ℝ) * Real.Gamma (c + m))) :=
  (hasSum_gaussHypergeom_one ha hb habc).summable

/-- **Gauss's `${}_2F_1(a, b; c; 1)` summation theorem (`tsum` form)** for `a, b > 0` and
`a + b < c`. -/
theorem tsum_gaussHypergeom_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (habc : a + b < c) :
    ∑' m : ℕ, (Real.Gamma (a + m) * Real.Gamma (b + m)) / ((m ! : ℝ) * Real.Gamma (c + m)) =
      Real.Gamma a * Real.Gamma b * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b)) :=
  (hasSum_gaussHypergeom_one ha hb habc).tsum_eq

/-! ### Alternating Chu–Vandermonde identities -/

/-- **Alternating binomial Chu–Vandermonde identity**: for all `j, k, m : ℕ`,
`∑ s ∈ range (min j k + 1), (-1)^s * C(j, s) * C(j + k + m - s, k - s) = C(k + m, k)`. -/
theorem sum_alternating_choose_chuVandermonde (j k m : ℕ) :
    ∑ s ∈ Finset.range (min j k + 1),
        (-1 : ℝ) ^ s * (j.choose s : ℝ) * ((j + k + m - s).choose (k - s) : ℝ) =
      ((k + m).choose k : ℝ) := by
  induction j generalizing k m with
  | zero =>
    simp
  | succ j ih =>
    cases k with
    | zero =>
      simp
    | succ k =>
      have hmin : min (j + 1) (k + 1) = min j k + 1 := by omega
      rw [hmin, Finset.sum_range_succ']
      have h0 : (-1 : ℝ) ^ 0 * ((j + 1).choose 0 : ℝ) *
          (((j + 1) + (k + 1) + m - 0).choose ((k + 1) - 0) : ℝ) =
          (((j + (k + 1) + (m + 1)).choose (k + 1)) : ℝ) := by
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
        congr 2; omega
      rw [h0]
      have hsplit : ∀ r ∈ Finset.range (min j k + 1),
          (-1 : ℝ) ^ (r + 1) * ((j + 1).choose (r + 1) : ℝ) *
            (((j + 1) + (k + 1) + m - (r + 1)).choose ((k + 1) - (r + 1)) : ℝ) =
          (-1 : ℝ) ^ (r + 1) * (j.choose (r + 1) : ℝ) *
              ((j + (k + 1) + (m + 1) - (r + 1)).choose ((k + 1) - (r + 1)) : ℝ) -
            (-1 : ℝ) ^ r * (j.choose r : ℝ) *
              ((j + k + (m + 1) - r).choose (k - r) : ℝ) := by
        intro r _
        have hpasc : ((j + 1).choose (r + 1) : ℝ) =
            (j.choose r : ℝ) + (j.choose (r + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ j r
        have h1 : (j + 1) + (k + 1) + m - (r + 1) = j + k + (m + 1) - r := by omega
        have h2 : j + (k + 1) + (m + 1) - (r + 1) = j + k + (m + 1) - r := by omega
        have h3 : (k + 1) - (r + 1) = k - r := by omega
        rw [hpasc, h1, h2, h3, pow_succ]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ih k (m + 1)]
      have hB : ∑ r ∈ Finset.range (min j k + 1),
            (-1 : ℝ) ^ (r + 1) * (j.choose (r + 1) : ℝ) *
              ((j + (k + 1) + (m + 1) - (r + 1)).choose ((k + 1) - (r + 1)) : ℝ) +
          ((j + (k + 1) + (m + 1)).choose (k + 1) : ℝ) =
          (((k + 1) + (m + 1)).choose (k + 1) : ℝ) := by
        have hcomb : ∑ r ∈ Finset.range (min j k + 1),
              (-1 : ℝ) ^ (r + 1) * (j.choose (r + 1) : ℝ) *
                ((j + (k + 1) + (m + 1) - (r + 1)).choose ((k + 1) - (r + 1)) : ℝ) +
            ((j + (k + 1) + (m + 1)).choose (k + 1) : ℝ) =
            ∑ s ∈ Finset.range (min j k + 1 + 1),
              (-1 : ℝ) ^ s * (j.choose s : ℝ) *
                ((j + (k + 1) + (m + 1) - s).choose ((k + 1) - s) : ℝ) := by
          symm
          rw [Finset.sum_range_succ']
          simp
        rw [hcomb]
        by_cases hjk : j ≤ k
        · have hm1 : min j k = j := Nat.min_eq_left hjk
          have hm2 : min j (k + 1) = j := Nat.min_eq_left (by omega)
          rw [hm1, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          simpa [hm2] using ih (k + 1) (m + 1)
        · have hm : min j k + 1 = min j (k + 1) := by omega
          rw [hm]
          exact ih (k + 1) (m + 1)
      have hpasc_nat : ((k + 1) + (m + 1)).choose (k + 1) =
          (k + (m + 1)).choose k + ((k + 1) + m).choose (k + 1) := by
        have h := Nat.choose_succ_succ (k + m + 1) k
        have h1 : k + m + 1 + 1 = (k + 1) + (m + 1) := by omega
        have h2 : k + m + 1 = k + (m + 1) := by omega
        have h3 : k + m + 1 = (k + 1) + m := by omega
        rw [← h1, ← h2, ← h3]
        exact h
      have hpasc_rhs : (((k + 1) + (m + 1)).choose (k + 1) : ℝ) =
          ((k + (m + 1)).choose k : ℝ) + (((k + 1) + m).choose (k + 1) : ℝ) := by
        exact_mod_cast hpasc_nat
      linarith

/-- **Alternating factorial Chu–Vandermonde identity (real form)**: for all `j, k, m : ℕ`,
`∑ s ∈ range (min j k + 1), (-1)^s * (j! * k! * (j + k + m - s)! / (s! * (j - s)! * (k - s)!)) =
  (j + m)! * (k + m)! / m!`. -/
theorem sum_alternating_factorial_chuVandermonde (j k m : ℕ) :
    ∑ s ∈ Finset.range (min j k + 1),
        (-1 : ℝ) ^ s *
          ((j ! * k ! * (j + k + m - s)! : ℝ) / (s ! * (j - s)! * (k - s)!)) =
      ((j + m)! * (k + m)! : ℝ) / (m ! : ℝ) := by
  have hchoose := sum_alternating_choose_chuVandermonde j k m
  have hscale := congrArg (fun x : ℝ ↦ x * ((k ! : ℝ) * ((j + m)! : ℝ))) hchoose
  rw [Finset.sum_mul] at hscale
  have hLHS : ∑ s ∈ Finset.range (min j k + 1),
        (-1 : ℝ) ^ s * (j.choose s : ℝ) * ((j + k + m - s).choose (k - s) : ℝ) *
          ((k ! : ℝ) * ((j + m)! : ℝ)) =
      ∑ s ∈ Finset.range (min j k + 1),
        (-1 : ℝ) ^ s *
          ((j ! * k ! * (j + k + m - s)! : ℝ) / (s ! * (j - s)! * (k - s)!)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsj : s ≤ j := le_trans hs' (Nat.min_le_left j k)
    have hsk : s ≤ k := le_trans hs' (Nat.min_le_right j k)
    have h1 : (j.choose s : ℝ) * (s ! : ℝ) * ((j - s)! : ℝ) = (j ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsj
    have h2 : ((j + k + m - s).choose (k - s) : ℝ) * ((k - s)! : ℝ) * ((j + m)! : ℝ) =
        ((j + k + m - s)! : ℝ) := by
      have hsub : (j + k + m - s) - (k - s) = j + m := by omega
      have hle : k - s ≤ j + k + m - s := by omega
      have := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at this
      exact_mod_cast this
    have hs_ne : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hjs_ne : ((j - s)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j - s).factorial_ne_zero
    have hks_ne : ((k - s)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - s).factorial_ne_zero
    have hjm_ne : ((j + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero
    have hc1 : (j.choose s : ℝ) = (j ! : ℝ) / ((s ! : ℝ) * ((j - s)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hs_ne hjs_ne)]; linarith
    have hc2 : ((j + k + m - s).choose (k - s) : ℝ) =
        ((j + k + m - s)! : ℝ) / (((k - s)! : ℝ) * ((j + m)! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hks_ne hjm_ne)]; linarith
    rw [hc1, hc2]
    field_simp [hs_ne, hjs_ne, hks_ne, hjm_ne]
  have hRHS : ((k + m).choose k : ℝ) * ((k ! : ℝ) * ((j + m)! : ℝ)) =
      ((j + m)! * (k + m)! : ℝ) / (m ! : ℝ) := by
    have h3 : ((k + m).choose k : ℝ) * (k ! : ℝ) * (m ! : ℝ) = ((k + m)! : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hc3 : ((k + m).choose k : ℝ) = ((k + m)! : ℝ) / ((k ! : ℝ) * (m ! : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hk_ne hm_ne)]; linarith
    rw [hc3]
    field_simp [hk_ne, hm_ne]
  rw [← hLHS, hscale, hRHS]

end Real

namespace Complex

/-- **Alternating factorial Chu–Vandermonde identity (complex form)**: for all `j, k, m : ℕ`,
`∑ s ∈ range (min j k + 1), (-1)^s * (j! * k! * (j + k + m - s)! / (s! * (j - s)! * (k - s)!)) =
  (j + m)! * (k + m)! / m!`. -/
theorem sum_alternating_factorial_chuVandermonde (j k m : ℕ) :
    ∑ s ∈ Finset.range (min j k + 1),
        (-1 : ℂ) ^ s *
          ((j ! * k ! * (j + k + m - s)! : ℂ) / (s ! * (j - s)! * (k - s)!)) =
      ((j + m)! * (k + m)! : ℂ) / (m ! : ℂ) := by
  have h := congrArg (Complex.ofReal) (Real.sum_alternating_factorial_chuVandermonde j k m)
  push_cast at h
  exact h

end Complex

/-! ### Concrete evaluation and sharpness witnesses -/

namespace Real

/-- Concrete evaluation of Gauss's summation theorem at `(a, b, c) = (1, 1, 3)`, recovering the
telescoping sum `∑' m, 1 / ((m + 1) * (m + 2)) = 1`. -/
theorem tsum_gaussHypergeom_one_one_one_three :
    ∑' m : ℕ,
      (Real.Gamma (1 + m) * Real.Gamma (1 + m)) / ((m ! : ℝ) * Real.Gamma (3 + m)) = 1 := by
  rw [tsum_gaussHypergeom_one (a := 1) (b := 1) (c := 3) zero_lt_one zero_lt_one (by norm_num)]
  norm_num [Real.Gamma_one, Real.Gamma_two]

/-- Sharpness witness for the convergence condition `a + b < c` in Gauss's summation theorem:
at the boundary `(a, b, c) = (1, 1, 2)` (where `a + b = c`), the series reduces to the divergent
harmonic series `∑ 1 / (m + 1)`. -/
theorem not_summable_gaussHypergeom_one_one_one_two :
    ¬ Summable (fun m : ℕ ↦
      (Real.Gamma (1 + m) * Real.Gamma (1 + m)) / ((m ! : ℝ) * Real.Gamma (2 + m))) := by
  have heq : (fun m : ℕ ↦
      (Real.Gamma (1 + m) * Real.Gamma (1 + m)) / ((m ! : ℝ) * Real.Gamma (2 + m))) =
      fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) := by
    ext m
    have h1 : Real.Gamma (1 + (m : ℝ)) = (m ! : ℝ) := by
      rw [add_comm, Real.Gamma_nat_eq_factorial]
    have h2 : Real.Gamma (2 + (m : ℝ)) = ((m + 1)! : ℝ) := by
      rw [show (2 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hm_ne, hm1_ne]
  rw [heq]
  intro hs
  have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hshift)

end Real

end
