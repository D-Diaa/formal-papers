module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Probability.Moments.Hamburger
import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Polynomial Marcinkiewicz Lemma and Janson's Higher-Order Cumulant Criterion

This module formalizes Marcinkiewicz-type polynomial cumulant reduction and Janson's higher-order
cumulant criterion (Janson, *Ann. Probab.* **16** (1988), Theorem 1):

1. **Polynomial Marcinkiewicz lemma** (`Polynomial.natDegree_le_two_of_re_eval_le`): if a real
   polynomial $P \in \mathbb{R}[X]$ satisfies $\mathrm{Re}\,P(z) \le P(\mathrm{Re}\,z)$ for all
   $z \in \mathbb{C}$, then $\deg P \le 2$.
2. **Janson's higher-order cumulant criterion**: along a countably generated filter, if a sequence
   of real random variables has finite moments eventually of every order, mean converging to $0$,
   second moment converging to $v \ge 0$, and diagonal cumulants $\kappa_r(X_i) \to 0$ for all
   $r \ge m_0$, then $\kappa_r(X_i) \to 0$ for every $r \ge 3$, yielding convergence of all raw
   moments and convergence in distribution to $\mathcal{N}(0, v)$.
3. **Witnesses**: tightness of degree $\le 2$ in the polynomial Marcinkiewicz lemma (`X^2` vs.
   `X^3`), and positive vs. non-Gaussian Rademacher sharpness witnesses for Theorem 1.

## Main declarations

* `Polynomial.natDegree_le_two_of_re_eval_le`
* `ProbabilityTheory.tendsto_diagCumulant_of_eventually_zero`
* `ProbabilityTheory.tendsto_integral_pow_gaussianReal_of_diagCumulant_eventually_zero`
* `ProbabilityTheory.tendsto_probabilityMeasure_gaussianReal_of_diagCumulant_eventually_zero`
* `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_diagCumulant_eventually_zero`
* `Polynomial.exists_re_eval_le_natDegree_two`
* `Polynomial.exists_not_re_eval_le_cubic`
* `ProbabilityTheory.exists_tendsto_gaussianReal_diagCumulant_eventually_zero_witness`
* `ProbabilityTheory.exists_not_tendsto_rademacher_diagCumulant_witness`
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Polynomial Marcinkiewicz Lemma -/

namespace Polynomial

private lemma re_ofReal_mul_cexp_pow (R θ : ℝ) (k : ℕ) :
    (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re =
      R ^ k * Real.cos ((k : ℝ) * θ) := by
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

private lemma re_map_eval_polar (P : Polynomial ℝ) (R θ : ℝ) :
    ((P.map (algebraMap ℝ ℂ)).eval ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * R ^ k * Real.cos ((k : ℝ) * θ) := by
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree ≤ P.natDegree := natDegree_map_le
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_map, Complex.coe_algebraMap, Complex.re_ofReal_mul, re_ofReal_mul_cexp_pow, mul_assoc]

private lemma eval_polar_re (P : Polynomial ℝ) (R θ : ℝ) :
    P.eval (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * R ^ k * (Real.cos θ) ^ k := by
  have hzre : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = R * Real.cos θ := by
    have h1 := re_ofReal_mul_cexp_pow R θ 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    exact h1
  rw [hzre, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]; ring

private lemma tendsto_polar_ratio_lhs (P : Polynomial ℝ) (θ : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        ((P.map (algebraMap ℝ ℂ)).eval ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re /
          R ^ P.natDegree)
      atTop (𝓝 (P.coeff P.natDegree * Real.cos ((P.natDegree : ℝ) * θ))) := by
  let d := P.natDegree
  have hrew : ∀ᶠ R : ℝ in atTop,
      ((P.map (algebraMap ℝ ℂ)).eval ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re /
          R ^ d =
        (∑ k ∈ Finset.range d,
            P.coeff k * Real.cos ((k : ℝ) * θ) * R⁻¹ ^ (d - k)) +
          P.coeff d * Real.cos ((d : ℝ) * θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [re_map_eval_polar, Finset.sum_range_succ, add_div, Finset.sum_div]
    have hlast : P.coeff d * R ^ d * Real.cos ((d : ℝ) * θ) / R ^ d =
        P.coeff d * Real.cos ((d : ℝ) * θ) := by
      have hRd : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
      field_simp [hRd]
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k < d := Finset.mem_range.mp hk
    have hRpow : R ^ d = R ^ k * R ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkd.le]
    have hRk : R ^ k ≠ 0 := pow_ne_zero k hR.ne'
    have hRdk : R ^ (d - k) ≠ 0 := pow_ne_zero (d - k) hR.ne'
    rw [hRpow, inv_pow]
    field_simp [hRk, hRdk]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsum : Tendsto
      (fun R : ℝ ↦
        ∑ k ∈ Finset.range d, P.coeff k * Real.cos ((k : ℝ) * θ) * R⁻¹ ^ (d - k))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _k ∈ Finset.range d, 0 := by simp
    rw [hzero]
    refine tendsto_finsetSum (Finset.range d) fun k hk ↦ ?_
    have hpos : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
    have hpow : Tendsto (fun R : ℝ ↦ R⁻¹ ^ (d - k)) atTop (𝓝 ((0 : ℝ) ^ (d - k))) :=
      tendsto_inv_atTop_zero.pow (d - k)
    rw [zero_pow hpos.ne'] at hpow
    have hmul := hpow.const_mul (P.coeff k * Real.cos ((k : ℝ) * θ))
    rwa [mul_zero] at hmul
  have hadd := hsum.add_const (P.coeff d * Real.cos ((d : ℝ) * θ))
  rwa [zero_add] at hadd

private lemma tendsto_polar_ratio_rhs (P : Polynomial ℝ) (θ : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        P.eval (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re) / R ^ P.natDegree)
      atTop (𝓝 (P.coeff P.natDegree * (Real.cos θ) ^ P.natDegree)) := by
  let d := P.natDegree
  have hrew : ∀ᶠ R : ℝ in atTop,
      P.eval (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re) / R ^ d =
        (∑ k ∈ Finset.range d, P.coeff k * (Real.cos θ) ^ k * R⁻¹ ^ (d - k)) +
          P.coeff d * (Real.cos θ) ^ d := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [eval_polar_re, Finset.sum_range_succ, add_div, Finset.sum_div]
    have hlast : P.coeff d * R ^ d * (Real.cos θ) ^ d / R ^ d =
        P.coeff d * (Real.cos θ) ^ d := by
      have hRd : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
      field_simp [hRd]
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k < d := Finset.mem_range.mp hk
    have hRpow : R ^ d = R ^ k * R ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkd.le]
    have hRk : R ^ k ≠ 0 := pow_ne_zero k hR.ne'
    have hRdk : R ^ (d - k) ≠ 0 := pow_ne_zero (d - k) hR.ne'
    rw [hRpow, inv_pow]
    field_simp [hRk, hRdk]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsum : Tendsto
      (fun R : ℝ ↦
        ∑ k ∈ Finset.range d, P.coeff k * (Real.cos θ) ^ k * R⁻¹ ^ (d - k))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _k ∈ Finset.range d, 0 := by simp
    rw [hzero]
    refine tendsto_finsetSum (Finset.range d) fun k hk ↦ ?_
    have hpos : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
    have hpow : Tendsto (fun R : ℝ ↦ R⁻¹ ^ (d - k)) atTop (𝓝 ((0 : ℝ) ^ (d - k))) :=
      tendsto_inv_atTop_zero.pow (d - k)
    rw [zero_pow hpos.ne'] at hpow
    have hmul := hpow.const_mul (P.coeff k * (Real.cos θ) ^ k)
    rwa [mul_zero] at hmul
  have hadd := hsum.add_const (P.coeff d * (Real.cos θ) ^ d)
  rwa [zero_add] at hadd

/-- **Polynomial Marcinkiewicz lemma**: if a real polynomial `P : Polynomial ℝ` satisfies
`((P.map (algebraMap ℝ ℂ)).eval z).re ≤ P.eval z.re` for all `z : ℂ`, then `P.natDegree ≤ 2`. -/
theorem natDegree_le_two_of_re_eval_le (P : Polynomial ℝ)
    (h : ∀ z : ℂ, ((P.map (algebraMap ℝ ℂ)).eval z).re ≤ P.eval z.re) :
    P.natDegree ≤ 2 := by
  by_contra! hgt
  let d : ℕ := P.natDegree
  have hd3 : 3 ≤ d := hgt
  have hP0 : P ≠ 0 := by
    intro h0
    simp [d, h0] at hd3
  have hcd_ne : P.coeff d ≠ 0 := P.leadingCoeff_ne_zero.mpr hP0
  have hbound : ∀ θ : ℝ, P.coeff d * Real.cos ((d : ℝ) * θ) ≤ P.coeff d * (Real.cos θ) ^ d := by
    intro θ
    refine le_of_tendsto_of_tendsto (tendsto_polar_ratio_lhs P θ) (tendsto_polar_ratio_rhs P θ) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right (h _) (pow_nonneg hR.le d)
  rcases lt_or_gt_of_ne hcd_ne with hneg | hpos
  · let θ : ℝ := Real.pi / (d : ℝ)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hθ0 : 0 < θ := div_pos Real.pi_pos hd_pos
    have hθ_half : θ < Real.pi / 2 := by
      dsimp only [θ]
      rw [div_lt_div_iff₀ hd_pos zero_lt_two]
      have hd2 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos θ := by
      have h1 := Real.strictAntiOn_cos ⟨hθ0.le, hθ_half.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_half
      simpa [Real.cos_pi_div_two] using h1
    have hmul_cos : Real.cos ((d : ℝ) * θ) = -1 := by
      have harg : (d : ℝ) * θ = Real.pi := by dsimp only [θ]; field_simp [hd_pos.ne']
      rw [harg, Real.cos_pi]
    have hb := hbound θ
    rw [hmul_cos] at hb
    have hpow_pos : 0 < (Real.cos θ) ^ d := pow_pos hcos_pos d
    nlinarith
  · let θ : ℝ := 2 * Real.pi / (d : ℝ)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hθ0 : 0 < θ := div_pos (mul_pos zero_lt_two Real.pi_pos) hd_pos
    have hθ_pi : θ < Real.pi := by
      dsimp only [θ]
      rw [div_lt_iff₀ hd_pos]
      have hd2 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos θ < 1 := by
      have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθ_pi.le⟩ hθ0
      simpa [Real.cos_zero] using h1
    have hcos_gt : -1 < Real.cos θ := by
      have h1 := Real.strictAntiOn_cos ⟨hθ0.le, hθ_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_pi
      simpa [Real.cos_pi] using h1
    have habs_lt : |Real.cos θ| < 1 := abs_lt.mpr ⟨hcos_gt, hcos_lt⟩
    have hpow_lt : (Real.cos θ) ^ d < 1 := by
      have hpow_abs : |(Real.cos θ) ^ d| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) habs_lt (by omega)
      exact (abs_lt.mp hpow_abs).2
    have hmul_cos : Real.cos ((d : ℝ) * θ) = 1 := by
      have harg : (d : ℝ) * θ = 2 * Real.pi := by dsimp only [θ]; field_simp [hd_pos.ne']
      rw [harg, Real.cos_two_pi]
    have hb := hbound θ
    rw [hmul_cos] at hb
    nlinarith

end Polynomial

/-! ### 2. Janson's Higher-Order Cumulant Criterion (Theorem 1) -/

namespace ProbabilityTheory

section JansonTheoremOne

private def momentSeqOfCumulants (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * momentSeqOfCumulants c (n - k) * c (k + 1)

private lemma tendsto_momentSeqOfCumulants {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → ℝ} {c : ℕ → ℝ}
    (hc : ∀ r : ℕ, 1 ≤ r → Tendsto (fun n ↦ diagCumulant r (W n) (P n)) atTop (𝓝 (c r))) :
    ∀ d : ℕ, Tendsto (fun n ↦ ∫ ω, W n ω ^ d ∂(P n)) atTop (𝓝 (momentSeqOfCumulants c d)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
        momentSeqOfCumulants]
      exact tendsto_const_nhds
    | succ m =>
      have heq : (fun n ↦ ∫ ω, W n ω ^ (m + 1) ∂(P n)) = fun n ↦
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * (∫ ω, W n ω ^ (m - k) ∂(P n)) *
              diagCumulant (k + 1) (W n) (P n) := by
        ext n
        simpa [moment_def, Pi.pow_def] using integral_pow_succ_eq_sum_diagCumulant (W n) m
      rw [heq, momentSeqOfCumulants]
      refine tendsto_finsetSum (Finset.range (m + 1)) fun k hk ↦ ?_
      have hkm : m - k < m + 1 := by omega
      exact ((ih (m - k) hkm).const_mul (m.choose k : ℝ)).mul (hc (k + 1) (by omega))

private lemma abs_momentSeqOfCumulants_le {c : ℕ → ℝ} {m₀ : ℕ}
    (hc_zero : ∀ r : ℕ, m₀ ≤ r → c r = 0) {T : ℝ} (hT : 1 ≤ T) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ,
      |momentSeqOfCumulants c d| ≤ B * (d.factorial : ℝ) * T⁻¹ ^ d := by
  let R : ℕ → ℝ := fun d ↦ |momentSeqOfCumulants c d| * T ^ d / (d.factorial : ℝ)
  let C : ℝ := ∑ k ∈ Finset.range (m₀ - 1), |c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ)
  let N₀ : ℕ := Nat.ceil C
  let B : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩ R
  have hR0 : R 0 = 1 := by simp [R, momentSeqOfCumulants]
  have hB1 : 1 ≤ B := by
    rw [← hR0]
    exact Finset.le_sup' R (Finset.mem_range.mpr (Nat.succ_pos N₀))
  have hR_le : ∀ d : ℕ, R d ≤ B := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d ≤ N₀
      · exact Finset.le_sup' R (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        have hT0 : 0 < T := by linarith
        have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hfac_m1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hsum_bd : |momentSeqOfCumulants c (m + 1)| ≤
            ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℝ) * |momentSeqOfCumulants c (m - k)| * |c (k + 1)| := by
          rw [momentSeqOfCumulants]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hterm_eq : ∀ k ∈ Finset.range (m + 1),
            ((m.choose k : ℝ) * |momentSeqOfCumulants c (m - k)| * |c (k + 1)|) *
                T ^ (m + 1) / ((m + 1).factorial : ℝ) =
              (1 / ((m + 1 : ℕ) : ℝ)) *
                (R (m - k) * (|c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ))) := by
          intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hchoose : (m.choose k : ℝ) * ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) =
              (m.factorial : ℝ) := by
            rw [← mul_assoc]
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
          have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hmkfac : ((m - k).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
          have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hTpow : T ^ (m + 1) = T ^ (m - k) * T ^ (k + 1) := by
            rw [← pow_add, show (m - k) + (k + 1) = m + 1 by omega]
          dsimp only [R]
          rw [hTpow, hfac_m1]
          have hchoose' : (m.choose k : ℝ) =
              (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
            rw [eq_div_iff (mul_ne_zero hkfac hmkfac)]; exact hchoose
          rw [hchoose']
          field_simp [hm1.ne', hkfac, hmkfac, hmfac]
        have hR_step : R (m + 1) ≤ (1 / ((m + 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.range (m + 1),
              B * (|c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ)) := by
          dsimp only [R]
          calc |momentSeqOfCumulants c (m + 1)| * T ^ (m + 1) / ((m + 1).factorial : ℝ)
              ≤ (∑ k ∈ Finset.range (m + 1),
                    (m.choose k : ℝ) * |momentSeqOfCumulants c (m - k)| * |c (k + 1)|) *
                  T ^ (m + 1) / ((m + 1).factorial : ℝ) := by
                gcongr
            _ = ∑ k ∈ Finset.range (m + 1),
                  ((m.choose k : ℝ) * |momentSeqOfCumulants c (m - k)| * |c (k + 1)|) *
                    T ^ (m + 1) / ((m + 1).factorial : ℝ) := by
                rw [Finset.sum_mul, Finset.sum_div]
            _ = (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1),
                  R (m - k) * (|c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ)) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl hterm_eq
            _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1),
                  B * (|c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
                have hmk_lt : m - k < m + 1 := by omega
                exact mul_le_mul_of_nonneg_right (ih (m - k) hmk_lt) (by positivity)
        have hsum_le_C : (∑ k ∈ Finset.range (m + 1),
            |c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ)) ≤ C := by
          let g : ℕ → ℝ := fun k ↦ |c (k + 1)| * T ^ (k + 1) / (k.factorial : ℝ)
          have hg0 : ∀ k, m₀ - 1 ≤ k → g k = 0 := by
            intro k hk
            simp only [g, hc_zero (k + 1) (by omega), abs_zero, zero_mul, zero_div]
          by_cases hm_le : m + 1 ≤ m₀ - 1
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le)
              (fun _ _ _ ↦ by positivity)
          · have hm_gt : m₀ - 1 ≤ m + 1 := by omega
            have heq_sub : ∑ k ∈ Finset.range (m + 1), g k = C := by
              rw [← Finset.sum_subset (Finset.range_mono hm_gt) fun k _ hk ↦
                hg0 k (by simpa [Finset.mem_range] using hk)]
            exact heq_sub.le
        have hC_le : C ≤ ((m + 1 : ℕ) : ℝ) := by
          have h1 : C ≤ (N₀ : ℝ) := Nat.le_ceil C
          have h2 : (N₀ : ℝ) < ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N₀ < m + 1)
          linarith
        calc R (m + 1) ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (B * C) := by
              rw [← Finset.mul_sum] at hR_step
              exact hR_step.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le_C (by linarith)) (by positivity))
          _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (B * ((m + 1 : ℕ) : ℝ)) := by
              gcongr
          _ = B := by field_simp [hm1.ne']
  refine ⟨B, by linarith, fun d ↦ ?_⟩
  have hT0 : 0 < T := by linarith
  have hTd : T ^ d ≠ 0 := pow_ne_zero d hT0.ne'
  have hdfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hbd := hR_le d
  dsimp only [R] at hbd
  calc |momentSeqOfCumulants c d|
      = R d * (d.factorial : ℝ) * T⁻¹ ^ d := by
        dsimp only [R]; rw [inv_pow]; field_simp [hTd, hdfac]
    _ ≤ B * (d.factorial : ℝ) * T⁻¹ ^ d := by gcongr

private lemma iteratedDeriv_cexp_map_poly_eval_zero (P : Polynomial ℝ) (c : ℕ → ℝ)
    (hP0 : P.coeff 0 = 0)
    (hc : ∀ k : ℕ, 1 ≤ k → P.coeff k = c k / (k.factorial : ℝ)) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ Complex.exp ((P.map (algebraMap ℝ ℂ)).eval z)) 0 =
      (momentSeqOfCumulants c n : ℂ) := by
  let PC : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (PC.eval z)
  have hderiv : deriv g = fun z ↦ PC.derivative.eval z * g z := by
    ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ PC.eval w) (PC.derivative.eval z) z := PC.hasDerivAt z
    exact (h1.cexp).deriv.trans (mul_comm _ _)
  have hg_cd : ∀ m : ℕ, ContDiff ℂ m g := fun m ↦
    (Complex.differentiable_exp.comp PC.differentiable).contDiff.of_le le_top
  have hP'_cd : ∀ m : ℕ, ContDiff ℂ m (fun z : ℂ ↦ PC.derivative.eval z) := fun m ↦
    PC.derivative.differentiable.contDiff.of_le le_top
  have hP'_deriv : ∀ k : ℕ,
      iteratedDeriv k (fun z : ℂ ↦ PC.derivative.eval z) 0 = (c (k + 1) : ℂ) := by
    intro k
    have hsum : (fun z : ℂ ↦ PC.derivative.eval z) =
        fun z : ℂ ↦ ∑ j ∈ Finset.range (PC.derivative.natDegree + 1),
          PC.derivative.coeff j * z ^ j := by
      ext z; exact PC.derivative.eval_eq_sum_range z
    rw [hsum, iteratedDeriv_fun_sum fun j _ ↦ (by fun_prop)]
    have hterm : ∀ j ∈ Finset.range (PC.derivative.natDegree + 1),
        iteratedDeriv k (fun z : ℂ ↦ PC.derivative.coeff j * z ^ j) 0 =
          if k = j then ((j + 1).factorial : ℂ) * PC.coeff (j + 1) else 0 := by
      intro j _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with hkj
      · subst hkj
        rw [Polynomial.coeff_derivative, Nat.factorial_succ]
        push_cast; ring
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k < PC.derivative.natDegree + 1
    · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)]
      change ((k + 1).factorial : ℂ) * ((P.map (algebraMap ℝ ℂ)).coeff (k + 1)) = (c (k + 1) : ℂ)
      rw [Polynomial.coeff_map, Complex.coe_algebraMap, hc (k + 1) (Nat.succ_pos k)]
      have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast; field_simp [hfac]
    · have hk_ge : PC.derivative.natDegree < k := by omega
      have h0 : PC.derivative.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk_ge
      rw [Polynomial.coeff_derivative] at h0
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hPC0 : PC.coeff (k + 1) = 0 := (mul_eq_zero.mp h0).resolve_right hk1
      have hP_zero : P.coeff (k + 1) = 0 := by
        simpa [PC] using hPC0
      rw [hc (k + 1) (Nat.succ_pos k)] at hP_zero
      have hfacR : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hc0 : c (k + 1) = 0 := (div_eq_zero_iff.mp hP_zero).resolve_right hfacR
      rw [Finset.sum_eq_zero fun j hj ↦
        ite_eq_right (by have := Finset.mem_range.mp hj; omega)]
      simp [hc0]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, momentSeqOfCumulants, Complex.ofReal_one]
      have h0 : (P.map (algebraMap ℝ ℂ)).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hP0, map_zero]
      change Complex.exp ((P.map (algebraMap ℝ ℂ)).eval 0) = 1
      rw [h0, Complex.exp_zero]
    | succ m =>
      rw [iteratedDeriv_succ', hderiv]
      change iteratedDeriv m ((fun z : ℂ ↦ PC.derivative.eval z) * g) 0 = _
      rw [iteratedDeriv_mul (hP'_cd m).contDiffAt (hg_cd m).contDiffAt, momentSeqOfCumulants]
      push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : m - k < m + 1 := by omega
      rw [hP'_deriv k, ih (m - k) hkm]
      ring

private lemma isHankelPosSemidef_of_tendsto_integrable_moments {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Z : (n : ℕ) → Ω n → ℝ} {m : ℕ → ℝ}
    (hZ_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Z n ω ^ k) (P n))
    (hm : ∀ d : ℕ, Tendsto (fun n ↦ ∫ ω, Z n ω ^ d ∂(P n)) atTop (𝓝 (m d))) :
    m 0 = 1 ∧ IsHankelPosSemidef m := by
  have hm0 : m 0 = 1 := by
    have ht0 := hm 0
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  refine ⟨hm0, fun N c ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, ∀ d ≤ 2 * N, Integrable (fun ω ↦ Z n ω ^ d) (P n) :=
    ((Filter.eventually_all_finset (Finset.range (2 * N + 1))).mpr fun d _ ↦ hZ_int d).mono
      fun _ hn d hd ↦ hn d (Finset.mem_range.mpr (by omega))
  have hnonneg : ∀ᶠ n in atTop,
      0 ≤ ∑ j : Fin N, ∑ k : Fin N, (∫ ω, Z n ω ^ (j.1 + k.1) ∂(P n)) * c j * c k := by
    filter_upwards [hev] with n hn
    have hint_jk : ∀ j k : Fin N, Integrable (fun ω ↦ c j * c k * Z n ω ^ (j.1 + k.1)) (P n) :=
      fun j k ↦ (hn (j.1 + k.1) (by omega)).const_mul _
    have hint_sq : (∑ j : Fin N, ∑ k : Fin N, (∫ ω, Z n ω ^ (j.1 + k.1) ∂(P n)) * c j * c k) =
        ∫ ω, (∑ j : Fin N, c j * Z n ω ^ j.1) ^ 2 ∂(P n) := by
      have hrew : (fun ω ↦ (∑ j : Fin N, c j * Z n ω ^ j.1) ^ 2) =
          fun ω ↦ ∑ j : Fin N, ∑ k : Fin N, c j * c k * Z n ω ^ (j.1 + k.1) := by
        ext ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add]; ring
      rw [hrew, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]; ring
    rw [hint_sq]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have htend_quad : Tendsto
      (fun n ↦ ∑ j : Fin N, ∑ k : Fin N, (∫ ω, Z n ω ^ (j.1 + k.1) ∂(P n)) * c j * c k)
      atTop (𝓝 (∑ j : Fin N, ∑ k : Fin N, m (j.1 + k.1) * c j * c k)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
      ((hm (j.1 + k.1)).mul_const (c j)).mul_const (c k)
  exact ge_of_tendsto htend_quad hnonneg

private lemma tendsto_diagCumulant_atTop_of_eventually_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ}
    (v : ℝ≥0) (m₀ : ℕ)
    (hX_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ X n ω ^ k) (P n))
    (hmean : Tendsto (fun n ↦ ∫ ω, X n ω ∂(P n)) atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ ∫ ω, X n ω ^ 2 ∂(P n)) atTop (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ m₀, Tendsto (fun n ↦ diagCumulant r (X n) (P n)) atTop (𝓝 0))
    {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n ↦ diagCumulant r (X n) (P n)) atTop (𝓝 0) := by
  by_cases hm0_le : m₀ ≤ r
  · exact hcum r hm0_le
  have hm_ge4 : 4 ≤ m₀ := by omega
  let m : ℕ := m₀ - 1
  have hm3 : 3 ≤ m := by omega
  have hr_le_m : r ≤ m := by omega
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ |diagCumulant r (X n) (P n)| := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    exact ⟨n, hnN, by simpa [Real.dist_eq] using hdist⟩
  obtain ⟨sub₀, hsub₀_mono, hsub₀_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  let W : (n : ℕ) → Ω (sub₀ n) → ℝ := fun n ↦ X (sub₀ n)
  let Q : (n : ℕ) → Measure (Ω (sub₀ n)) := fun n ↦ P (sub₀ n)
  have hW_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ W n ω ^ k) (Q n) := fun k ↦
    hsub₀_mono.tendsto_atTop.eventually (hX_int k)
  have hW_mean : Tendsto (fun n ↦ ∫ ω, W n ω ∂(Q n)) atTop (𝓝 0) :=
    hmean.comp hsub₀_mono.tendsto_atTop
  have hW_var : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂(Q n)) atTop (𝓝 (v : ℝ)) :=
    hvar.comp hsub₀_mono.tendsto_atTop
  have hW_cum2 : Tendsto (fun n ↦ diagCumulant 2 (W n) (Q n)) atTop (𝓝 (v : ℝ)) := by
    simp_rw [diagCumulant_two]
    simpa only [sq, zero_pow two_ne_zero, sub_zero] using hW_var.sub (hW_mean.pow 2)
  have hW_cum : ∀ s ≥ m₀, Tendsto (fun n ↦ diagCumulant s (W n) (Q n)) atTop (𝓝 0) :=
    fun s hs ↦ (hcum s hs).comp hsub₀_mono.tendsto_atTop
  let I : Finset ℕ := Finset.Icc 3 m
  have hI_ne : I.Nonempty := ⟨r, Finset.mem_Icc.mpr ⟨hr, hr_le_m⟩⟩
  let g : ℕ → ℕ → ℝ := fun n s ↦ |diagCumulant s (W n) (Q n)| ^ (1 / (s : ℝ))
  let M : ℕ → ℝ := fun n ↦ I.sup' hI_ne (g n)
  let δ : ℝ := ε ^ (1 / (r : ℝ))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hε _
  have hM_ge : ∀ n : ℕ, δ ≤ M n := fun n ↦ by
    have h1 : δ ≤ g n r := Real.rpow_le_rpow hε.le (hsub₀_ge n) (by positivity)
    exact h1.trans (Finset.le_sup' (g n) (Finset.mem_Icc.mpr ⟨hr, hr_le_m⟩))
  have hM_pos : ∀ n : ℕ, 0 < M n := fun n ↦ lt_of_lt_of_le hδ_pos (hM_ge n)
  have hM_achieve : ∀ n : ℕ, ∃ s ∈ I, M n = g n s := fun n ↦
    Finset.exists_mem_eq_sup' hI_ne (g n)
  let K : ℕ := m - 2
  have hK_pos : 0 < K := by omega
  let y : ℕ → Fin K → ℝ := fun n j ↦
    diagCumulant (j.1 + 3) (fun ω ↦ W n ω / M n) (Q n)
  have hy_bound : ∀ n : ℕ, ∀ j : Fin K, |y n j| ≤ 1 := by
    intro n j
    let s : ℕ := j.1 + 3
    have hsI : s ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hg_le : g n s ≤ M n := Finset.le_sup' (g n) hsI
    have hpow_le : |diagCumulant s (W n) (Q n)| ≤ (M n) ^ s := by
      have h1 : (g n s) ^ s ≤ (M n) ^ s :=
        pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hg_le s
      have h2 : (g n s) ^ s = |diagCumulant s (W n) (Q n)| := by
        dsimp only [g]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hs_pos.ne',
          Real.rpow_one]
      exact h2 ▸ h1
    have hdiv : (fun ω ↦ W n ω / M n) = fun ω ↦ (M n)⁻¹ * W n ω := by
      ext ω; rw [div_eq_inv_mul]
    dsimp only [y]
    rw [hdiv, diagCumulant_const_mul, abs_mul, abs_pow, abs_inv, abs_of_pos (hM_pos n), inv_pow]
    exact (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (pow_nonneg (hM_pos n).le s))).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero s (hM_pos n).ne'))
  have hy_mem : ∀ n : ℕ, y n ∈ Set.univ.pi (fun _ : Fin K ↦ Set.Icc (-1 : ℝ) 1) :=
    fun n j _ ↦ abs_le.mp (hy_bound n j)
  have hcomp_cube : IsCompact (Set.univ.pi (fun _ : Fin K ↦ Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨a, _, ψ, hψ_mono, hψ_lim⟩ := hcomp_cube.tendsto_subseq hy_mem
  have hy_one : ∀ n : ℕ, ∃ j : Fin K, |y n j| = 1 := by
    intro n
    obtain ⟨s, hsI, hMs⟩ := hM_achieve n
    obtain ⟨hs3, hsm⟩ := Finset.mem_Icc.mp hsI
    let j : Fin K := ⟨s - 3, by omega⟩
    have hj3 : j.1 + 3 = s := by dsimp only [j]; omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hpow_eq : (M n) ^ s = |diagCumulant s (W n) (Q n)| := by
      rw [hMs]
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hs_pos.ne',
        Real.rpow_one]
    have hdiv : (fun ω ↦ W n ω / M n) = fun ω ↦ (M n)⁻¹ * W n ω := by
      ext ω; rw [div_eq_inv_mul]
    refine ⟨j, ?_⟩
    dsimp only [y]
    rw [hj3, hdiv, diagCumulant_const_mul, abs_mul, abs_pow, abs_inv, abs_of_pos (hM_pos n),
      inv_pow, ← hpow_eq, inv_mul_cancel₀ (pow_ne_zero s (hM_pos n).ne')]
  let S_one : Set (Fin K → ℝ) := ⋃ j : Fin K, {z | |z j| = 1}
  have hS_closed : IsClosed S_one := isClosed_iUnion_of_finite fun j ↦
    isClosed_eq (continuous_abs.comp (continuous_apply j)) continuous_const
  have ha_mem_S : a ∈ S_one :=
    hS_closed.mem_of_tendsto hψ_lim (Eventually.of_forall fun n ↦
      Set.mem_iUnion.mpr (hy_one (ψ n)))
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ha_mem_S
  have haj₀_ne : a j₀ ≠ 0 := fun h0 ↦ by simp [h0] at hj₀
  let invM : ℕ → ℝ := fun n ↦ (M (ψ n))⁻¹
  have hinvM_mem : ∀ n : ℕ, invM n ∈ Set.Icc (0 : ℝ) δ⁻¹ := fun n ↦
    ⟨inv_nonneg.mpr (hM_pos _).le, inv_anti₀ hδ_pos (hM_ge _)⟩
  obtain ⟨lam₀, _, χ, hχ_mono, hχ_lim⟩ := isCompact_Icc.tendsto_subseq hinvM_mem
  let Z : (n : ℕ) → Ω (sub₀ (ψ (χ n))) → ℝ := fun n ω ↦ invM (χ n) * W (ψ (χ n)) ω
  let R_meas : (n : ℕ) → Measure (Ω (sub₀ (ψ (χ n)))) := fun n ↦ Q (ψ (χ n))
  have hsub_mono : StrictMono (fun n ↦ ψ (χ n)) := hψ_mono.comp hχ_mono
  have hfull_mono : StrictMono (fun n ↦ sub₀ (ψ (χ n))) := hsub₀_mono.comp hsub_mono
  have hZ_int : ∀ d : ℕ, ∀ᶠ n in atTop, Integrable (fun ω ↦ Z n ω ^ d) (R_meas n) := by
    intro d
    filter_upwards [hsub_mono.tendsto_atTop.eventually (hW_int d)] with n hn
    have hpow_eq : (fun ω ↦ Z n ω ^ d) = fun ω ↦ (invM (χ n)) ^ d * W (ψ (χ n)) ω ^ d := by
      ext ω; dsimp only [Z]; rw [mul_pow]
    rw [hpow_eq]
    exact hn.const_mul _
  let κ_lim : ℕ → ℝ := fun s ↦
    if s = 1 then 0
    else if s = 2 then lam₀ ^ 2 * (v : ℝ)
    else if hs : 3 ≤ s ∧ s ≤ m then a ⟨s - 3, by omega⟩
    else 0
  have hZ_cum : ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun n ↦ diagCumulant s (Z n) (R_meas n)) atTop (𝓝 (κ_lim s)) := by
    intro s hs1
    rcases eq_or_ne s 1 with rfl | hs_ne1
    · simp only [κ_lim, ↓reduceIte]
      have h1 : (fun n ↦ diagCumulant 1 (Z n) (R_meas n)) = fun n ↦
          invM (χ n) * ∫ ω, W (ψ (χ n)) ω ∂(R_meas n) := by
        ext n; simp only [diagCumulant_const_mul, pow_one, diagCumulant_one, Z]
      rw [h1]
      have hmul : Tendsto (fun n ↦ invM (χ n) * ∫ ω, W (ψ (χ n)) ω ∂(Q (ψ (χ n))))
          atTop (𝓝 (lam₀ * 0)) :=
        hχ_lim.mul (hW_mean.comp hsub_mono.tendsto_atTop)
      rw [mul_zero] at hmul
      exact hmul
    · rcases eq_or_ne s 2 with rfl | hs_ne2
      · simp only [κ_lim, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        have h2 : (fun n ↦ diagCumulant 2 (Z n) (R_meas n)) = fun n ↦
            (invM (χ n)) ^ 2 * diagCumulant 2 (W (ψ (χ n))) (R_meas n) := by
          ext n; simp only [diagCumulant_const_mul, Z]
        rw [h2]
        exact (hχ_lim.pow 2).mul (hW_cum2.comp hsub_mono.tendsto_atTop)
      · by_cases hsm : s ≤ m
        · have hs3m : 3 ≤ s ∧ s ≤ m := ⟨by omega, hsm⟩
          simp only [κ_lim, show s ≠ 1 by omega, show s ≠ 2 by omega, hs3m, ↓reduceIte]
          have hs_eq : (fun n ↦ diagCumulant s (Z n) (R_meas n)) = fun n ↦
              y (ψ (χ n)) ⟨s - 3, by omega⟩ := by
            ext n
            have hidx : (⟨s - 3, by omega⟩ : Fin K).1 + 3 = s := Nat.sub_add_cancel hs3m.1
            dsimp only [y, Z, R_meas, invM]
            rw [hidx]
            refine diagCumulant_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [div_eq_inv_mul]
          rw [hs_eq]
          exact ((continuous_apply (⟨s - 3, by omega⟩ : Fin K)).continuousAt.tendsto.comp
            hψ_lim).comp hχ_mono.tendsto_atTop
        · have hs_ge : m₀ ≤ s := by omega
          simp only [κ_lim, show s ≠ 1 by omega, show s ≠ 2 by omega, hsm, and_false, ↓reduceIte]
          have hs_eq : (fun n ↦ diagCumulant s (Z n) (R_meas n)) = fun n ↦
              (invM (χ n)) ^ s * diagCumulant s (W (ψ (χ n))) (R_meas n) := by
            ext n; simp only [diagCumulant_const_mul, Z]
          rw [hs_eq]
          have hmul := (hχ_lim.pow s).mul ((hW_cum s hs_ge).comp hsub_mono.tendsto_atTop)
          rw [mul_zero] at hmul
          exact hmul
  have hκ_zero : ∀ s : ℕ, m₀ ≤ s → κ_lim s = 0 := by
    intro s hs
    have hs1 : s ≠ 1 := by omega
    have hs2 : s ≠ 2 := by omega
    have hsm : ¬ (3 ≤ s ∧ s ≤ m) := by omega
    simp [κ_lim, hs1, hs2, hsm]
  let m_lim : ℕ → ℝ := momentSeqOfCumulants κ_lim
  have hm_tend : ∀ d : ℕ, Tendsto (fun n ↦ ∫ ω, Z n ω ^ d ∂(R_meas n)) atTop (𝓝 (m_lim d)) :=
    tendsto_momentSeqOfCumulants hZ_cum
  obtain ⟨hm0, h_hankel⟩ := isHankelPosSemidef_of_tendsto_integrable_moments hZ_int hm_tend
  obtain ⟨μ, hμ_prob, hμ_rep⟩ :=
    exists_isProbabilityMeasure_representsHamburgerMoment_iff.mpr ⟨h_hankel, hm0⟩
  have h_intExp : integrableExpSet id μ = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    rcases eq_or_ne t 0 with rfl | ht0
    · exact zero_mem_integrableExpSet
    · let T : ℝ := |t| + 1
      have hT1 : 1 ≤ T := by linarith [abs_nonneg t]
      obtain ⟨B, hB0, hBd⟩ := abs_momentSeqOfCumulants_le hκ_zero hT1
      have hR_pos : 0 < T⁻¹ := inv_pos.mpr (by linarith)
      have ht_abs : 0 < |t| := abs_pos.mpr ht0
      have ht_lt : |t| < (T⁻¹)⁻¹ := by rw [inv_inv]; dsimp only [T]; linarith
      have hint_abs := integrable_exp_mul_abs_of_even_moment_le hμ_rep hB0.le hR_pos
        (fun q ↦ (le_abs_self _).trans ((hBd (2 * q)).trans_eq (by ring))) ht_abs ht_lt
      simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
      refine hint_abs.mono'
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]))
  have h_int_univ : interior (integrableExpSet id μ) = Set.univ := by
    rw [h_intExp, interior_univ]
  let P_poly : Polynomial ℝ :=
    ∑ s ∈ Finset.Ico 1 m₀, Polynomial.C (κ_lim s / (s.factorial : ℝ)) * Polynomial.X ^ s
  have hP0 : P_poly.coeff 0 = 0 := by
    dsimp only [P_poly]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    rw [Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_right (by omega)
  have hPc : ∀ k : ℕ, 1 ≤ k → P_poly.coeff k = κ_lim k / (k.factorial : ℝ) := by
    intro k hk1
    dsimp only [P_poly]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk_lt : k < m₀
    · simp [hk1, hk_lt]
    · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right (by
        have := (Finset.mem_Ico.mp hs).2; omega), hκ_zero k (by omega), zero_div]
  let PC : Polynomial ℂ := P_poly.map (algebraMap ℝ ℂ)
  let diffFun : ℂ → ℂ := fun z ↦ complexMGF id μ z - Complex.exp (PC.eval z)
  have hdiff_analytic : ∀ z₀ : ℂ, AnalyticAt ℂ diffFun z₀ := by
    intro z₀
    have h1 : AnalyticAt ℂ (complexMGF id μ) z₀ :=
      analyticAt_complexMGF (by simp [h_int_univ])
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (PC.eval z)) z₀ :=
      ((Complex.differentiable_exp.comp PC.differentiable).differentiableOn.analyticOnNhd
        isOpen_univ) z₀ (Set.mem_univ z₀)
    exact h1.sub h2
  have hdiff_deriv : ∀ i : ℕ, iteratedDeriv i diffFun 0 = 0 := by
    intro i
    have hcd1 : ContDiffAt ℂ i (complexMGF id μ) 0 :=
      (analyticAt_complexMGF (by simp [h_int_univ])).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ i (fun z : ℂ ↦ Complex.exp (PC.eval z)) 0 :=
      (Complex.differentiable_exp.comp PC.differentiable).contDiff.contDiffAt.of_le le_top
    change iteratedDeriv i (fun z ↦ complexMGF id μ z - Complex.exp (PC.eval z)) 0 = 0
    rw [iteratedDeriv_fun_sub hcd1 hcd2]
    have hm_left : iteratedDeriv i (complexMGF id μ) 0 = (m_lim i : ℂ) := by
      have hz0 : (0 : ℂ).re ∈ interior (integrableExpSet id μ) := by simp [h_int_univ]
      rw [iteratedDeriv_complexMGF hz0 i]
      have hpow : ∀ x : ℝ, (x : ℂ) ^ i * Complex.exp (0 * (x : ℂ)) = ((x ^ i : ℝ) : ℂ) := by
        intro x; rw [zero_mul, Complex.exp_zero, mul_one]; push_cast; ring
      simp_rw [id_eq, hpow]
      rw [integral_complex_ofReal, hμ_rep.integral_pow_eq i]
    have hm_right : iteratedDeriv i (fun z : ℂ ↦ Complex.exp (PC.eval z)) 0 = (m_lim i : ℂ) :=
      iteratedDeriv_cexp_map_poly_eval_zero P_poly κ_lim hP0 hPc i
    rw [hm_left, hm_right, sub_self]
  have hord : analyticOrderAt diffFun 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun n ↦
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hdiff_analytic 0)).mpr
        fun i _ ↦ hdiff_deriv i
  have hdiff_zero : diffFun = 0 :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hdiff_analytic).mp hord
  have hmgf_eq : ∀ z : ℂ, complexMGF id μ z = Complex.exp (PC.eval z) := fun z ↦
    sub_eq_zero.mp (congrFun hdiff_zero z)
  have hre_le : ∀ z : ℂ, (PC.eval z).re ≤ P_poly.eval z.re := by
    intro z
    have hnorm : Real.exp (PC.eval z).re ≤ Real.exp (P_poly.eval z.re) := by
      calc Real.exp (PC.eval z).re
          = ‖Complex.exp (PC.eval z)‖ := (Complex.norm_exp (PC.eval z)).symm
        _ = ‖complexMGF id μ z‖ := by rw [hmgf_eq z]
        _ ≤ mgf id μ z.re := norm_complexMGF_le_mgf
        _ = (complexMGF id μ z.re).re := by rw [complexMGF_ofReal, Complex.ofReal_re]
        _ = (Complex.exp (PC.eval (z.re : ℂ))).re := by rw [hmgf_eq (z.re : ℂ)]
        _ = (Complex.exp ((P_poly.eval z.re : ℝ) : ℂ)).re := by
            congr 2
            dsimp only [PC]
            rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
            simp [Complex.coe_algebraMap]
        _ = Real.exp (P_poly.eval z.re) := by
            rw [← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mp hnorm
  have hdeg_le : P_poly.natDegree ≤ 2 :=
    Polynomial.natDegree_le_two_of_re_eval_le P_poly hre_le
  let r₁ : ℕ := j₀.1 + 3
  have hr₁_mem : 1 ≤ r₁ ∧ r₁ < m₀ := ⟨by omega, by omega⟩
  have hcoeff_ne : P_poly.coeff r₁ ≠ 0 := by
    rw [hPc r₁ hr₁_mem.1]
    have hfac_ne : (r₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r₁)
    have hκ_eq : κ_lim r₁ = a j₀ := by
      have hs1 : r₁ ≠ 1 := by omega
      have hs2 : r₁ ≠ 2 := by omega
      have hs3m : 3 ≤ r₁ ∧ r₁ ≤ m := ⟨by omega, by omega⟩
      simp only [κ_lim, hs1, hs2, hs3m, ↓reduceIte]
      exact congrArg a (Fin.ext (Nat.add_sub_cancel j₀.1 3))
    rw [hκ_eq]
    exact div_ne_zero haj₀_ne hfac_ne
  have hr₁_le : r₁ ≤ P_poly.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  omega

/-- **Janson (1988) Theorem 1 (higher-order cumulant vanishing)**: along any countably generated
filter `l`, if normalized real random variables eventually have finite moments of every order,
`∫ X_i → 0`, `∫ X_i^2 → v`, and `diagCumulant r (X i) (P i) → 0` for all `r ≥ m₀`, then
`diagCumulant r (X i) (P i) → 0` for every `r ≥ 3`. -/
theorem tendsto_diagCumulant_of_eventually_zero
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (v : ℝ≥0) (m₀ : ℕ)
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ ω, X i ω ^ 2 ∂(P i)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ m₀, Tendsto (fun i ↦ diagCumulant r (X i) (P i)) l (𝓝 0))
    {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun i ↦ diagCumulant r (X i) (P i)) l (𝓝 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  exact tendsto_diagCumulant_atTop_of_eventually_zero v m₀
    (fun k ↦ hu.eventually (hX_int k))
    (hmean.comp hu) (hvar.comp hu) (fun s hs ↦ (hcum s hs).comp hu) hr

/-- **Janson (1988) Theorem 1 (convergence of all raw moments)**: under the hypotheses of
`tendsto_diagCumulant_of_eventually_zero`, every raw moment `∫ ω, X i ω ^ n ∂(P i)` converges to
the `n`-th moment of `gaussianReal 0 v`. -/
theorem tendsto_integral_pow_gaussianReal_of_diagCumulant_eventually_zero
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (v : ℝ≥0) (m₀ : ℕ)
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ ω, X i ω ^ 2 ∂(P i)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ m₀, Tendsto (fun i ↦ diagCumulant r (X i) (P i)) l (𝓝 0))
    (n : ℕ) :
    Tendsto (fun i ↦ ∫ ω, X i ω ^ n ∂(P i)) l (𝓝 (∫ x : ℝ, x ^ n ∂gaussianReal 0 v)) :=
  tendsto_integral_pow_gaussianReal_of_cumulants v hmean hvar
    (fun _ hr ↦ tendsto_diagCumulant_of_eventually_zero v m₀ hX_int hmean hvar hcum hr) n

/-- **Janson (1988) Theorem 1 (`ProbabilityMeasure` form)**: if a sequence of Borel probability
measures on `ℝ` eventually has all finite moments, mean `→ 0`, second moment `→ v`, and
`diagCumulant r id (μs i) → 0` for all `r ≥ m₀`, then `μs → ⟨gaussianReal 0 v, inferInstance⟩`. -/
theorem tendsto_probabilityMeasure_gaussianReal_of_diagCumulant_eventually_zero
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ}
    (v : ℝ≥0) (m₀ : ℕ)
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmean : Tendsto (fun i ↦ ∫ x : ℝ, x ∂(μs i : Measure ℝ)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ m₀, Tendsto (fun i ↦ diagCumulant r id (μs i : Measure ℝ)) l (𝓝 0)) :
    Tendsto μs l (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) :=
  tendsto_probabilityMeasure_gaussianReal_of_cumulants v hμ_int hmean hvar fun _ hr ↦
    tendsto_diagCumulant_of_eventually_zero (Ω := fun _ ↦ ℝ)
      (P := fun i ↦ (μs i : Measure ℝ)) (X := fun _ ↦ id) v m₀ hμ_int hmean hvar hcum hr

/-- **Janson (1988) Theorem 1 (`TendstoInDistribution` form)**: along any countably generated
filter `l`, if `HasLaw Z (gaussianReal 0 v) P'`, all moments of `X i` eventually exist,
`∫ X_i → 0`, `∫ X_i^2 → v`, and `diagCumulant r (X i) (P i) → 0` for all `r ≥ m₀`, then
`X i → Z` in distribution along `l`. -/
theorem tendstoInDistribution_gaussianReal_of_diagCumulant_eventually_zero
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (v : ℝ≥0) (m₀ : ℕ)
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ ω, X i ω ^ 2 ∂(P i)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ m₀, Tendsto (fun i ↦ diagCumulant r (X i) (P i)) l (𝓝 0)) :
    TendstoInDistribution X l Z P P' :=
  tendstoInDistribution_gaussianReal_of_cumulants v hX hZ hX_int hmean hvar fun _ hr ↦
    tendsto_diagCumulant_of_eventually_zero v m₀ hX_int hmean hvar hcum hr

end JansonTheoremOne

end ProbabilityTheory

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

namespace Polynomial

/-- Positive quadratic witness for `Polynomial.natDegree_le_two_of_re_eval_le`: `X ^ 2` satisfies
`Re(z^2) ≤ (Re z)^2` for all `z : ℂ`. -/
theorem exists_re_eval_le_natDegree_two :
    ∃ P : Polynomial ℝ, P.natDegree = 2 ∧
      ∀ z : ℂ, ((P.map (algebraMap ℝ ℂ)).eval z).re ≤ P.eval z.re := by
  refine ⟨Polynomial.X ^ 2, Polynomial.natDegree_X_pow 2, fun z ↦ ?_⟩
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_X, sq, sq, Complex.mul_re]
  linarith [sq_nonneg z.im]

/-- Sharpness witness for `Polynomial.natDegree_le_two_of_re_eval_le`: the cubic `X ^ 3` violates
`Re(z^3) ≤ (Re z)^3` at `z = -1 + I`. -/
theorem exists_not_re_eval_le_cubic :
    ∃ P : Polynomial ℝ, P.natDegree = 3 ∧
      ∃ z : ℂ, P.eval z.re < ((P.map (algebraMap ℝ ℂ)).eval z).re := by
  refine ⟨Polynomial.X ^ 3, Polynomial.natDegree_X_pow 3, -1 + Complex.I, ?_⟩
  simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, add_zero]
  norm_num [pow_succ, Complex.I_sq]

end Polynomial

namespace ProbabilityTheory

/-- Non-degenerate positive witness for Janson's Theorem 1 with `m₀ = 4` and `v = 1`: shifting and
rescaling Gaussians `gaussianReal (1 / (n + 1)) (1 + 1 / (n + 1))` converges in distribution and all
moments to `gaussianReal 0 1`. -/
theorem exists_tendsto_gaussianReal_diagCumulant_eventually_zero_witness :
    let v_n : ℕ → ℝ≥0 := fun n ↦ ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩
    let μs : ℕ → ProbabilityMeasure ℝ :=
      fun n ↦ ⟨gaussianReal (1 / ((n : ℝ) + 1)) (v_n n), inferInstance⟩
    TendstoInDistribution (fun _ : ℕ ↦ id) atTop id (fun n ↦ (μs n : Measure ℝ))
        (gaussianReal 0 1) ∧
      ∀ k : ℕ, Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal 0 1)) := by
  let v_n : ℕ → ℝ≥0 := fun n ↦ ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩
  let μs : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ ⟨gaussianReal (1 / ((n : ℝ) + 1)) (v_n n), inferInstance⟩
  let P : ℕ → Measure ℝ := fun n ↦ (μs n : Measure ℝ)
  have (n : ℕ) : IsProbabilityMeasure (P n) := (μs n).2
  have hP_eq : ∀ n, P n = gaussianReal (1 / ((n : ℝ) + 1)) (v_n n) := fun _ ↦ rfl
  have hmean : Tendsto (fun n ↦ ∫ x : ℝ, x ∂(P n)) atTop (𝓝 0) := by
    simp_rw [hP_eq, integral_id_gaussianReal]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hvar : Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂(P n)) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have heq : (fun n ↦ ∫ x : ℝ, x ^ 2 ∂(P n)) =
        fun n ↦ (v_n n : ℝ) + (1 / ((n : ℝ) + 1)) ^ 2 := by
      ext n
      have hmem := memLp_id_gaussianReal' (μ := 1 / ((n : ℝ) + 1)) (v := v_n n) 2 (by simp)
      have hv := variance_eq_sub hmem
      rw [variance_id_gaussianReal] at hv
      simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal] at hv
      have hv' : (v_n n : ℝ) = ∫ x : ℝ, x ^ 2 ∂(P n) - (1 / ((n : ℝ) + 1)) ^ 2 := hv
      linarith
    rw [heq]
    have hv_lim : Tendsto (fun n ↦ (v_n n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have h1 : (fun n : ℕ ↦ (v_n n : ℝ)) = fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
        ext n; rfl
      rw [h1]
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at hadd
    have hm_lim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have hp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      rwa [zero_pow two_ne_zero] at hp
    have hsum := hv_lim.add hm_lim
    rwa [add_zero, ← NNReal.coe_one] at hsum
  have hint : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) (P n) := fun k ↦
    Eventually.of_forall fun n ↦ by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [hP_eq n]
        exact ((memLp_id_gaussianReal' (μ := 1 / ((n : ℝ) + 1)) (v := v_n n)
          (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)).norm_rpow (Nat.cast_ne_zero.mpr hk)
          (ENNReal.natCast_ne_top k) |>.integrable le_rfl).mono'
            (continuous_id.pow k).aestronglyMeasurable
            (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, ENNReal.toReal_natCast])
  have hcum : ∀ r ≥ 4, Tendsto (fun n ↦ diagCumulant r id (P n)) atTop (𝓝 0) := fun r hr ↦ by
    have h0 : (fun n ↦ diagCumulant r id (P n)) = fun _ ↦ 0 := by
      ext n
      rw [hP_eq n]
      exact HasGaussianLaw.diagCumulant_eq_zero
        (IsGaussian.hasGaussianLaw_id (μ := gaussianReal _ _)) (by omega)
    rw [h0]
    exact tendsto_const_nhds
  change TendstoInDistribution (fun _ : ℕ ↦ id) atTop id P (gaussianReal 0 1) ∧
    ∀ k : ℕ, Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(P n)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal 0 1))
  exact ⟨tendstoInDistribution_gaussianReal_of_diagCumulant_eventually_zero 1 4
      (fun _ ↦ aemeasurable_id) ⟨aemeasurable_id, Measure.map_id⟩ hint hmean hvar hcum,
    tendsto_integral_pow_gaussianReal_of_diagCumulant_eventually_zero 1 4 hint hmean hvar hcum⟩

/-- Sharpness witness for Janson's Theorem 1: if `diagCumulant 4` stays nonzero (e.g. constant
Rademacher sequence), convergence in distribution to `gaussianReal 0 1` fails even though all
cumulants of order `3` vanish and `∫ x = 0`, `∫ x^2 = 1`. -/
theorem exists_not_tendsto_rademacher_diagCumulant_witness :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    (∫ x : ℝ, x ∂P = 0) ∧ (∫ x : ℝ, x ^ 2 ∂P = 1) ∧
      diagCumulant 3 id P = 0 ∧ diagCumulant 4 id P ≠ 0 ∧
      ¬ TendstoInDistribution (fun _ : ℕ ↦ id) atTop id
        (fun _ ↦ P) (gaussianReal 0 1) := by
  refine ⟨TauCeti.Probability.integral_id_rademacherMeasure,
    by simp [show Even 2 by decide, TauCeti.Probability.integral_pow_rademacherMeasure],
    diagCumulant_three_id_rademacherMeasure,
    by rw [diagCumulant_four_id_rademacherMeasure]; norm_num, fun h ↦ ?_⟩
  let p₁ : ProbabilityMeasure ℝ := ⟨TauCeti.Probability.rademacherMeasure, inferInstance⟩
  let p₂ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hlim : Tendsto (fun _ : ℕ ↦ p₁) atTop (𝓝 p₂) := by
    simpa only [p₁, p₂, Measure.map_id] using h.tendsto
  have heq : p₁ = p₂ := tendsto_nhds_unique tendsto_const_nhds hlim
  have hmeas : TauCeti.Probability.rademacherMeasure = gaussianReal 0 1 :=
    congrArg ProbabilityMeasure.toMeasure heq
  have hgauss : HasGaussianLaw id TauCeti.Probability.rademacherMeasure := by
    rw [hmeas]
    exact IsGaussian.hasGaussianLaw_id
  exact not_hasGaussianLaw_rademacherMeasure hgauss

end ProbabilityTheory

end Witnesses
