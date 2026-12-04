module

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues

/-!
# Asymptotics of Euler Zigzag Numbers

This module establishes exact analytic representations and the classical asymptotic growth law for
the Euler zigzag numbers $E_n = \lvert \mathrm{UD}_n \rvert$ (Stanley, *A Survey of Alternating
Permutations*, Contemporary Mathematics 531, 2010):

1. **Odd Euler zigzag numbers (tangent numbers) via $\zeta(2j + 2)$**: combining the Bernoulli
   identity for $E_{2j+1}$ with Euler's even-zeta formula $\zeta(2j + 2) = (-1)^j
   2^{2j+1} \pi^{2j+2} B_{2j+2} / (2j + 2)!$ yields
   $$E_{2j+1} = 2 (2j + 1)! \left(\frac{2}{\pi}\right)^{2j+2}
     \bigl(1 - 2^{-(2j+2)}\bigr) \mathrm{Re}\,\zeta(2j + 2),$$
   and dominated convergence on $\zeta(2j + 2) = \sum_{n \ge 1} n^{-(2j+2)} \to 1$ implies
   $E_{2j+1} / \bigl(2 (2j + 1)! (2 / \pi)^{2j+2}\bigr) \to 1$ as $j \to \infty$.
2. **Even Euler zigzag numbers (secant numbers) via Bernoulli polynomials at $1 / 4$**: comparing
   the formal power series $\cosh(X) \sum_{j \ge 0} (-1)^j E_{2j} X^{2j} / (2j)! = 1$ with
   $\cosh(X) \mathcal{E}(X) = 1$ gives $E_{2j} = (-1)^j E_{2j}^{\mathrm{Euler}}$, whence
   $$E_{2j} = (-1)^{j+1} \frac{4^{2j+1}}{2j + 1} B_{2j+1}\!\left(\frac{1}{4}\right)
     = 2 (2j)! \left(\frac{2}{\pi}\right)^{2j+1}
       \sum_{n=1}^\infty \frac{\sin(\pi n / 2)}{n^{2j+1}}$$
   for $j \ge 1$. Dominated convergence on the Dirichlet beta series gives
   $E_{2j} / \bigl(2 (2j)! (2 / \pi)^{2j+1}\bigr) \to 1$ as $j \to \infty$.
3. **Combined asymptotic and consecutive ratios**: unifying the even and odd subsequences gives
   $E_n / \bigl(2 n! (2 / \pi)^{n+1}\bigr) \to 1$ as $n \to \infty$, and therefore
   $$\frac{E_{n+1}}{E_n \cdot \frac{2(n + 1)}{\pi}} \longrightarrow 1
     \qquad\text{and}\qquad
     \frac{E_{n+2}}{E_n \cdot \frac{4(n + 1)(n + 2)}{\pi^2}} \longrightarrow 1$$
   as $n \to \infty$.

## Main declarations

* `Nat.eulerZigzag_two_mul_add_one_eq_riemannZeta`: exact formula expressing $E_{2j+1}$ in terms of
  $(2j + 1)!$, $(2 / \pi)^{2j+2}$, $1 - 2^{-(2j+2)}$, and $\mathrm{Re}\,\zeta(2j + 2)$.
* `Complex.tendsto_riemannZeta_two_mul_re_atTop`: limit $\mathrm{Re}\,\zeta(2j + 2) \to 1$ as
  $j \to \infty$.
* `Nat.tendsto_eulerZigzag_odd_scaled`: asymptotic normalization
  $E_{2j+1} / \bigl(2 (2j + 1)! (2 / \pi)^{2j+2}\bigr) \to 1$ as $j \to \infty$.
* `Nat.eulerZigzag_two_mul_eq_eulerNumber`, `Nat.eulerZigzag_two_mul_eq_bernoulliFun`,
  `Nat.eulerZigzag_two_mul_eq_tsum_sin`: exact relation $E_{2j} = (-1)^j E_{2j}^{\mathrm{Euler}}$,
  evaluation via $B_{2j+1}(1 / 4)$, and Fourier sine series representation for $j \ge 1$.
* `Nat.tendsto_eulerZigzag_even_scaled`: asymptotic normalization
  $E_{2j} / \bigl(2 (2j)! (2 / \pi)^{2j+1}\bigr) \to 1$ as $j \to \infty$.
* `Nat.tendsto_eulerZigzag_scaled`, `Nat.tendsto_eulerZigzag_ratio`,
  `Nat.tendsto_eulerZigzag_two_step_ratio`: unified scaling $E_n / \bigl(2 n! (2 / \pi)^{n+1}\bigr)
  \to 1$, adjacent ratio $E_{n+1} / E_n \sim 2(n + 1) / \pi$, and two-step ratio
  $E_{n+2} / E_n \sim 4(n + 1)(n + 2) / \pi^2$.
-/

public section

open Filter Topology

/-! ### Odd Euler zigzag numbers via even Riemann zeta values -/

namespace Nat

section OddZeta

/-- Exact representation of odd Euler zigzag numbers $E_{2j+1}$ (tangent numbers) in terms of
even values of the Riemann zeta function:
$$E_{2j+1} = 2 (2j + 1)! \left(\frac{2}{\pi}\right)^{2j+2}
  \bigl(1 - 2^{-(2j+2)}\bigr) \mathrm{Re}\,\zeta(2j + 2).$$ -/
theorem eulerZigzag_two_mul_add_one_eq_riemannZeta (j : ℕ) :
    (eulerZigzag (2 * j + 1) : ℝ) =
      2 * ((2 * j + 1).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 2) *
        (1 - (2 : ℝ)⁻¹ ^ (2 * j + 2)) * (riemannZeta (2 * (j + 1 : ℂ))).re := by
  have hbern : (eulerZigzag (2 * j + 1) : ℝ) =
      (-1 : ℝ) ^ j *
        ((2 : ℝ) ^ (2 * j + 2) * ((2 : ℝ) ^ (2 * j + 2) - 1) / (2 * (j : ℝ) + 2)) *
        (bernoulli (2 * j + 2) : ℝ) := by
    exact_mod_cast PaperLib.Nat.eulerZigzag_two_mul_add_one_eq_bernoulli j
  have hzeta := riemannZeta_two_mul_nat (k := j + 1) (Nat.succ_ne_zero j)
  have harg : (2 * ((j + 1 : ℕ) : ℂ)) = 2 * (j + 1 : ℂ) := by push_cast; ring
  have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
  have hsub : 2 * j + 2 - 1 = 2 * j + 1 := by omega
  rw [harg, hidx, hsub] at hzeta
  have hzeta_re : (riemannZeta (2 * (j + 1 : ℂ))).re =
      (-1 : ℝ) ^ j * (2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j + 2) *
        (bernoulli (2 * j + 2) : ℝ) / (((2 * j + 2).factorial : ℕ) : ℝ) := by
    have hsign : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by
      rw [show j + 1 + 1 = j + 2 by omega, pow_add]; norm_num
    have hzeta' : riemannZeta (2 * (j + 1 : ℂ)) =
        (((-1 : ℝ) ^ j * (2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j + 2) *
          (bernoulli (2 * j + 2) : ℝ) / (((2 * j + 2).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [← hsign]; exact_mod_cast hzeta
    rw [hzeta', Complex.ofReal_re]
  have hfac : (((2 * j + 2).factorial : ℕ) : ℝ) =
      (2 * (j : ℝ) + 2) * ((2 * j + 1).factorial : ℝ) := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac_ne : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
  have hden_ne : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * j + 2) * (1 - (2 : ℝ)⁻¹ ^ (2 * j + 2)) =
      (2 : ℝ) ^ (2 * j + 2) - 1 := by
    rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hpow2' : 2 * (2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ (2 * j + 2) := by ring
  rw [hbern, hzeta_re, hfac, div_pow]
  calc
    (-1 : ℝ) ^ j * ((2 : ℝ) ^ (2 * j + 2) * ((2 : ℝ) ^ (2 * j + 2) - 1) / (2 * (j : ℝ) + 2)) *
        (bernoulli (2 * j + 2) : ℝ)
      = (-1 : ℝ) ^ j * ((2 : ℝ) ^ (2 * j + 2) - 1) * (2 : ℝ) ^ (2 * j + 2) *
          (bernoulli (2 * j + 2) : ℝ) / (2 * (j : ℝ) + 2) := by ring
    _ = 2 * ((2 * j + 1).factorial : ℝ) * ((2 : ℝ) ^ (2 * j + 2) / Real.pi ^ (2 * j + 2)) *
          (1 - (2 : ℝ)⁻¹ ^ (2 * j + 2)) *
          ((-1 : ℝ) ^ j * (2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (2 * j + 2) *
            (bernoulli (2 * j + 2) : ℝ) / ((2 * (j : ℝ) + 2) * ((2 * j + 1).factorial : ℝ))) := by
        rw [← hpow2, ← hpow2']; field_simp [hpi, hfac_ne, hden_ne]

end OddZeta

end Nat

namespace Complex

/-- The real parts $\mathrm{Re}\,\zeta(2j + 2)$ of the even-integer Riemann zeta values
converge to $1$ as $j \to \infty$. -/
theorem tendsto_riemannZeta_two_mul_re_atTop :
    Tendsto (fun j : ℕ ↦ (riemannZeta (2 * (j + 1 : ℂ))).re) atTop (𝓝 1) := by
  have hzeta_eq : ∀ j : ℕ,
      (riemannZeta (2 * (j + 1 : ℂ))).re = ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * (j + 1)) := by
    intro j
    have hk : 1 < 2 * (j + 1) := by omega
    have hnat := zeta_nat_eq_tsum_of_gt_one hk
    have harg : ((2 * (j + 1) : ℕ) : ℂ) = 2 * (j + 1 : ℂ) := by push_cast; ring
    rw [harg] at hnat
    have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ (2 * (j + 1))) :=
      .of_norm <| by
        simpa [norm_div, norm_pow, Complex.norm_natCast] using
          Real.summable_one_div_nat_pow.mpr hk
    rw [hnat, Complex.re_tsum hsum]
    refine tsum_congr fun n ↦ ?_
    rw [← Nat.cast_pow, one_div, ← ofReal_natCast, ← ofReal_inv, ofReal_re, Nat.cast_pow, one_div]
  simp_rw [hzeta_eq]
  let g : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  have hsum_bound : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hlim : ∀ n : ℕ, Tendsto (fun j : ℕ ↦ 1 / (n : ℝ) ^ (2 * (j + 1))) atTop (𝓝 (g n)) := by
    intro n
    rcases n with _ | _ | m
    · have h0 : ∀ j : ℕ, 1 / ((0 : ℕ) : ℝ) ^ (2 * (j + 1)) = g 0 := fun j ↦ by
        simp [g, zero_pow (by omega : 2 * (j + 1) ≠ 0)]
      simp_rw [h0]; exact tendsto_const_nhds
    · have h1 : ∀ j : ℕ, 1 / ((1 : ℕ) : ℝ) ^ (2 * (j + 1)) = g 1 := fun j ↦ by simp [g]
      simp_rw [h1]; exact tendsto_const_nhds
    · set x : ℝ := ((m + 2 : ℕ) : ℝ)⁻¹ ^ 2
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x < 1 := by
        have hm2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hm2) two_ne_zero
      have hterm : ∀ j : ℕ, 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * (j + 1)) = x ^ (j + 1) := fun j ↦ by
        simp only [x, one_div, inv_pow, ← pow_mul]
      have hg : g (m + 2) = 0 := by simp [g]
      simp_rw [hterm, hg]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).comp (tendsto_add_atTop_nat 1)
  have hbound : ∀ᶠ j in atTop, ∀ n : ℕ, ‖1 / (n : ℝ) ^ (2 * (j + 1))‖ ≤ 1 / (n : ℝ) ^ 2 := by
    refine Eventually.of_forall fun j n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases n with _ | k
    · simp [zero_pow (by omega : 2 * (j + 1) ≠ 0)]
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hpow : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * (j + 1)) :=
        pow_le_pow_right₀ hk1 (by omega : 2 ≤ 2 * (j + 1))
      exact one_div_le_one_div_of_le (by positivity) hpow
  have htsum_g : (∑' n : ℕ, g n) = 1 := by simp [g]
  simpa only [htsum_g] using tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound

end Complex

namespace Nat

section OddScaled

/-- Asymptotic normalization for odd Euler zigzag numbers:
$$\frac{E_{2j+1}}{2 (2j + 1)! (2 / \pi)^{2j+2}} \longrightarrow 1 \qquad (j \to \infty).$$ -/
theorem tendsto_eulerZigzag_odd_scaled :
    Tendsto
      (fun j : ℕ ↦
        (eulerZigzag (2 * j + 1) : ℝ) /
          (2 * ((2 * j + 1).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 2)))
      atTop (𝓝 1) := by
  have hrew : ∀ j : ℕ,
      (eulerZigzag (2 * j + 1) : ℝ) /
        (2 * ((2 * j + 1).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 2)) =
      (1 - (2 : ℝ)⁻¹ ^ (2 * j + 2)) * (riemannZeta (2 * (j + 1 : ℂ))).re := by
    intro j
    have hden : 2 * ((2 * j + 1).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 2) ≠ 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    rw [eulerZigzag_two_mul_add_one_eq_riemannZeta j]
    field_simp [hden]
  simp_rw [hrew]
  have hpow : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ 2) ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hfactor : Tendsto (fun j : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ (2 * j + 2)) atTop (𝓝 1) := by
    have hrew2 : ∀ j : ℕ, 1 - (2 : ℝ)⁻¹ ^ (2 * j + 2) = 1 - ((2 : ℝ)⁻¹ ^ 2) ^ (j + 1) := fun j ↦ by
      rw [← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega]
    simp_rw [hrew2]
    simpa using tendsto_const_nhds.sub hpow
  simpa using hfactor.mul Complex.tendsto_riemannZeta_two_mul_re_atTop

end OddScaled

/-! ### Even Euler zigzag numbers via Bernoulli polynomials at `1 / 4` and Dirichlet beta series -/

section EvenBeta

/-- Sign-alternating relation between even Euler zigzag numbers (secant numbers) and classical
Euler numbers: $E_{2j} = (-1)^j E_{2j}^{\mathrm{Euler}}$ in $\mathbb{Q}$. -/
theorem eulerZigzag_two_mul_eq_eulerNumber (j : ℕ) :
    (eulerZigzag (2 * j) : ℚ) = (-1 : ℚ) ^ j * eulerNumber (2 * j) := by
  let S : PowerSeries ℚ := PowerSeries.mk fun n ↦
    if Even n then (-1 : ℚ) ^ (n / 2) * (eulerZigzag n : ℚ) / (n.factorial : ℚ) else 0
  have hcosh_mul : PowerSeries.cosh ℚ * S = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m]
      have hcos := congrArg (PowerSeries.coeff (2 * m))
        (PaperLib.PowerSeries.cos_mul_eulerZigzagSeries ℚ)
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_add,
        PowerSeries.coeff_one, PowerSeries.sin, PowerSeries.coeff_mk,
        ite_eq_left (even_two_mul m), add_zero] at hcos
      have hterm : ∀ k ∈ Finset.range (2 * m + 1),
          PowerSeries.coeff k (PowerSeries.cosh ℚ) * PowerSeries.coeff (2 * m - k) S =
            (-1 : ℚ) ^ m *
              (PowerSeries.coeff k (PowerSeries.cos ℚ) *
                PowerSeries.coeff (2 * m - k) (PaperLib.PowerSeries.eulerZigzagSeries ℚ)) := by
        intro k hk
        have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | hodd
        · have h2r : r + r = 2 * r := by omega
          have hev_sub : Even (2 * m - 2 * r) := ⟨m - r, by omega⟩
          have hsign : (-1 : ℚ) ^ (m - r) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ r := by
            conv_rhs => rw [show m = (m - r) + r by omega, pow_add]
            have hsqr : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
            linear_combination -((-1 : ℚ) ^ (m - r) * hsqr)
          rw [h2r, PowerSeries.coeff_cosh_two_mul, PaperLib.PowerSeries.coeff_eulerZigzagSeries]
          simp only [S, PowerSeries.cos, PowerSeries.coeff_mk, ite_eq_left (even_two_mul r),
            ite_eq_left hev_sub, show (2 * r) / 2 = r by omega,
            show (2 * m - 2 * r) / 2 = m - r by omega, Algebra.algebraMap_self, RingHom.id_apply]
          rw [hsign]; ring
        · simp only [PowerSeries.coeff_cosh, PowerSeries.cos, PowerSeries.coeff_mk,
            ite_eq_right (Nat.not_even_iff_odd.mpr hodd), zero_mul, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcos]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp [hm0]
    · rw [ite_eq_right (by omega : 2 * m + 1 ≠ 0)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases Nat.even_or_odd k with hev | hodd
      · have hnot : ¬ Even (2 * m + 1 - k) := by
          rcases hev with ⟨r, rfl⟩
          exact Nat.not_even_iff_odd.mpr ⟨m - r, by omega⟩
        simp [S, hnot]
      · rw [PowerSeries.coeff_cosh, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), zero_mul]
  have hunit : IsUnit (PowerSeries.cosh ℚ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [PowerSeries.constantCoeff_cosh]; exact isUnit_one)
  have hS : S = PowerSeries.euler ℚ :=
    hunit.mul_left_cancel (hcosh_mul.trans (PowerSeries.cosh_mul_euler ℚ).symm)
  have hc := congrArg (PowerSeries.coeff (2 * j)) hS
  simp only [S, PowerSeries.coeff_mk, ite_eq_left (even_two_mul j), show (2 * j) / 2 = j by omega,
    PowerSeries.coeff_euler, Algebra.algebraMap_self, RingHom.id_apply] at hc
  have hfac_ne : (((2 * j).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hsq : (-1 : ℚ) ^ (j * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  have hmul := congrArg (fun r : ℚ ↦ (-1 : ℚ) ^ j * (((2 * j).factorial : ℕ) : ℚ) * r) hc
  field_simp [hfac_ne] at hmul
  linear_combination (-1 : ℚ) ^ j * hmul - (eulerZigzag (2 * j) : ℚ) * hsq

/-- Bernoulli polynomial formula for even Euler zigzag numbers $E_{2j}$ (secant numbers):
$$E_{2j} = (-1)^{j+1} \frac{4^{2j+1}}{2j + 1} B_{2j+1}\!\left(\frac{1}{4}\right).$$ -/
theorem eulerZigzag_two_mul_eq_bernoulliFun (j : ℕ) :
    (eulerZigzag (2 * j) : ℝ) =
      (-1 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) *
        bernoulliFun (2 * j + 1) (1 / 4) := by
  have heul : (eulerZigzag (2 * j) : ℝ) = (-1 : ℝ) ^ j * (eulerNumber (2 * j) : ℝ) := by
    exact_mod_cast eulerZigzag_two_mul_eq_eulerNumber j
  rw [heul, eulerNumber_cast_real (2 * j), eulerFun_eq_bernoulliFun (2 * j) (1 / 2)]
  have hhalf : bernoulliFun (2 * j + 1) (1 / 2 : ℝ) = 0 := by
    simpa [one_div] using bernoulliFun_eval_half_eq_zero j
  have hquarter : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  rw [hhalf, hquarter]
  have h4 : (2 : ℝ) ^ (2 * j) * (2 * (2 : ℝ) ^ (2 * j + 1)) = (4 : ℝ) ^ (2 * j + 1) := by
    calc
      (2 : ℝ) ^ (2 * j) * (2 * (2 : ℝ) ^ (2 * j + 1)) =
          (2 : ℝ) ^ (j * 4) * 4 := by ring
      _ = ((2 : ℝ) ^ 2) ^ (j * 2) * 4 := by rw [show j * 4 = 2 * (j * 2) by omega, pow_mul]
      _ = (4 : ℝ) ^ (2 * j + 1) := by norm_num; ring
  rw [pow_succ (-1 : ℝ) j]
  calc
    (-1 : ℝ) ^ j *
        ((2 : ℝ) ^ (2 * j) * (2 / ((2 * j : ℕ) + 1 : ℝ) *
          (0 - (2 : ℝ) ^ (2 * j + 1) * bernoulliFun (2 * j + 1) (1 / 4))))
      = -((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (2 * j) * (2 * (2 : ℝ) ^ (2 * j + 1)) / (2 * (j : ℝ) + 1)) *
          bernoulliFun (2 * j + 1) (1 / 4) := by push_cast; ring
    _ = (-1 : ℝ) ^ j * (-1) * ((4 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) *
          bernoulliFun (2 * j + 1) (1 / 4) := by rw [h4]; ring

/-- Dirichlet beta series representation for even Euler zigzag numbers $E_{2j}$ ($j \ge 1$):
$$E_{2j} = 2 (2j)! \left(\frac{2}{\pi}\right)^{2j+1}
  \sum_{n=0}^\infty \frac{\sin(2 \pi n \cdot \frac{1}{4})}{n^{2j+1}}.$$ -/
theorem eulerZigzag_two_mul_eq_tsum_sin {j : ℕ} (hj : 1 ≤ j) :
    (eulerZigzag (2 * j) : ℝ) =
      2 * ((2 * j).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 1) *
        ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * n * (1 / 4)) := by
  have hx : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum := (hasSum_one_div_nat_pow_mul_sin (Nat.one_le_iff_ne_zero.mp hj) hx).tsum_eq
  rw [hsum, eulerZigzag_two_mul_eq_bernoulliFun j]
  have hfac : (((2 * j + 1).factorial : ℕ) : ℝ) =
      (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac_ne : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have hden_ne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (2 * Real.pi) ^ (2 * j + 1) * (2 / Real.pi) ^ (2 * j + 1) = (4 : ℝ) ^ (2 * j + 1) := by
    rw [← mul_pow]; congr 1; field_simp [hpi]; norm_num
  change (-1 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) *
      bernoulliFun (2 * j + 1) (1 / 4) =
    2 * ((2 * j).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 1) *
      ((-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 /
        (((2 * j + 1).factorial : ℕ) : ℝ) * bernoulliFun (2 * j + 1) (1 / 4))
  rw [hfac]
  calc
    (-1 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) *
        bernoulliFun (2 * j + 1) (1 / 4)
      = (-1 : ℝ) ^ (j + 1) *
          ((2 * Real.pi) ^ (2 * j + 1) * (2 / Real.pi) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) *
          bernoulliFun (2 * j + 1) (1 / 4) := by rw [h4]
    _ = 2 * ((2 * j).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 1) *
          ((-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 /
            ((2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ)) *
            bernoulliFun (2 * j + 1) (1 / 4)) := by
        field_simp [hfac_ne, hden_ne]

/-- Asymptotic normalization for even Euler zigzag numbers:
$$\frac{E_{2j}}{2 (2j)! (2 / \pi)^{2j+1}} \longrightarrow 1 \qquad (j \to \infty).$$ -/
theorem tendsto_eulerZigzag_even_scaled :
    Tendsto
      (fun j : ℕ ↦
        (eulerZigzag (2 * j) : ℝ) /
          (2 * ((2 * j).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 1)))
      atTop (𝓝 1) := by
  let f : ℕ → ℕ → ℝ := fun j n ↦
    1 / (n : ℝ) ^ (2 * j + 1) * Real.sin (2 * Real.pi * n * (1 / 4))
  have hev : ∀ᶠ j in atTop,
      (eulerZigzag (2 * j) : ℝ) /
        (2 * ((2 * j).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 1)) =
      ∑' n : ℕ, f j n := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hden : 2 * ((2 * j).factorial : ℝ) * (2 / Real.pi) ^ (2 * j + 1) ≠ 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    rw [eulerZigzag_two_mul_eq_tsum_sin hj]
    field_simp [hden]
    refine tsum_congr fun n ↦ ?_
    simp [f, div_eq_mul_inv, mul_comm]
  rw [tendsto_congr' hev]
  let g : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  have hsum_bound : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hlim : ∀ n : ℕ, Tendsto (fun j : ℕ ↦ f j n) atTop (𝓝 (g n)) := by
    intro n
    rcases n with _ | _ | m
    · have h0 : ∀ j : ℕ, f j 0 = g 0 := fun j ↦ by simp [f, g]
      simp_rw [h0]; exact tendsto_const_nhds
    · have h1 : ∀ j : ℕ, f j 1 = g 1 := fun j ↦ by
        dsimp [f, g]
        have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * (1 / 4) = Real.pi / 2 := by push_cast; ring
        rw [hang, Real.sin_pi_div_two]; norm_num
      simp_rw [h1]; exact tendsto_const_nhds
    · set x : ℝ := ((m + 2 : ℕ) : ℝ)⁻¹ ^ 2
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x < 1 := by
        have hm2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hm2) two_ne_zero
      have hpow0 : Tendsto (fun j : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹ * x ^ j) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul
          (((m + 2 : ℕ) : ℝ)⁻¹)
      have hnorm0 : Tendsto (fun j : ℕ ↦ ‖f j (m + 2)‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hpow0
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hrew : 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * j + 1) = ((m + 2 : ℕ) : ℝ)⁻¹ * x ^ j := by
          dsimp [x]
          rw [one_div, show 2 * j + 1 = 1 + 2 * j by omega, pow_add, pow_one, mul_inv,
            pow_mul, inv_pow, inv_pow]
        rw [hrew]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      have hg : g (m + 2) = 0 := by simp [g]
      rw [hg]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hbound : ∀ᶠ j in atTop, ∀ n : ℕ, ‖f j n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with j hj n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    rcases n with _ | k
    · simp
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have h2le : 2 ≤ 2 * j + 1 := by omega
      have hpow : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * j + 1) :=
        pow_le_pow_right₀ hk1 h2le
      calc
        1 / ((k + 1 : ℕ) : ℝ) ^ (2 * j + 1) *
            |Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 4))|
          ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (2 * j + 1) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
            rw [mul_one]; exact one_div_le_one_div_of_le (by positivity) hpow
  have htsum_g : (∑' n : ℕ, g n) = 1 := by simp [g]
  simpa only [htsum_g] using tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound

end EvenBeta

/-! ### Unified asymptotic scaling and consecutive Euler zigzag ratios -/

section CombinedRatio

private lemma tendsto_nat_of_even_odd {α : Type*} [TopologicalSpace α] {u : ℕ → α} {l : α}
    (heven : Tendsto (fun j : ℕ ↦ u (2 * j)) atTop (𝓝 l))
    (hodd : Tendsto (fun j : ℕ ↦ u (2 * j + 1)) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 l) := by
  rw [tendsto_atTop'] at heven hodd ⊢
  intro s hs
  obtain ⟨N₁, hN₁⟩ := heven s hs
  obtain ⟨N₂, hN₂⟩ := hodd s hs
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega]; exact hN₁ j (by omega)
  · exact hN₂ j (by omega)

/-- Unified asymptotic normalization of Euler zigzag numbers for all $n \in \mathbb{N}$:
$$\frac{E_n}{2 n! (2 / \pi)^{n+1}} \longrightarrow 1 \qquad (n \to \infty).$$ -/
theorem tendsto_eulerZigzag_scaled :
    Tendsto
      (fun n : ℕ ↦
        (eulerZigzag n : ℝ) / (2 * (n.factorial : ℝ) * (2 / Real.pi) ^ (n + 1)))
      atTop (𝓝 1) :=
  tendsto_nat_of_even_odd tendsto_eulerZigzag_even_scaled tendsto_eulerZigzag_odd_scaled

/-- Classical asymptotic ratio of consecutive Euler zigzag numbers (Stanley 2010):
$$\frac{E_{n+1}}{E_n \cdot \frac{2(n + 1)}{\pi}} \longrightarrow 1 \qquad (n \to \infty).$$ -/
theorem tendsto_eulerZigzag_ratio :
    Tendsto
      (fun n : ℕ ↦
        (eulerZigzag (n + 1) : ℝ) /
          ((eulerZigzag n : ℝ) * (2 * ((n : ℝ) + 1) / Real.pi)))
      atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun n ↦
    (eulerZigzag n : ℝ) / (2 * (n.factorial : ℝ) * (2 / Real.pi) ^ (n + 1))
  have hdiv : ∀ n : ℕ,
      (eulerZigzag (n + 1) : ℝ) /
        ((eulerZigzag n : ℝ) * (2 * ((n : ℝ) + 1) / Real.pi)) =
      c (n + 1) / c n := by
    intro n
    have hez_ne : (eulerZigzag n : ℝ) ≠ 0 := by exact_mod_cast (PaperLib.Nat.eulerZigzag_pos n).ne'
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [c]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (2 / Real.pi) (n + 1)]
    push_cast
    field_simp [hez_ne, hfac_ne, hpi_ne, hn1_ne]
  simp_rw [hdiv]
  have hc1 : Tendsto (fun n : ℕ ↦ c (n + 1)) atTop (𝓝 1) :=
    tendsto_eulerZigzag_scaled.comp (tendsto_add_atTop_nat 1)
  have hq : Tendsto (fun n : ℕ ↦ c (n + 1) / c n) atTop (𝓝 (1 / 1)) :=
    hc1.div tendsto_eulerZigzag_scaled one_ne_zero
  rwa [div_one] at hq

/-- Two-step asymptotic ratio for Euler zigzag numbers:
$$\frac{E_{n+2}}{E_n \cdot \frac{4(n + 1)(n + 2)}{\pi^2}} \longrightarrow 1
  \qquad (n \to \infty).$$ -/
theorem tendsto_eulerZigzag_two_step_ratio :
    Tendsto
      (fun n : ℕ ↦
        (eulerZigzag (n + 2) : ℝ) /
          ((eulerZigzag n : ℝ) * (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / Real.pi ^ 2)))
      atTop (𝓝 1) := by
  let c : ℕ → ℝ := fun n ↦
    (eulerZigzag n : ℝ) / (2 * (n.factorial : ℝ) * (2 / Real.pi) ^ (n + 1))
  have hdiv : ∀ n : ℕ,
      (eulerZigzag (n + 2) : ℝ) /
        ((eulerZigzag n : ℝ) * (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2) / Real.pi ^ 2)) =
      c (n + 2) / c n := by
    intro n
    have hez_ne : (eulerZigzag n : ℝ) ≠ 0 := by exact_mod_cast (PaperLib.Nat.eulerZigzag_pos n).ne'
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [c]
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul,
      pow_succ (2 / Real.pi) (n + 2), pow_succ (2 / Real.pi) (n + 1)]
    push_cast
    field_simp [hez_ne, hfac_ne, hpi_ne, hn1_ne, hn2_ne]
    ring
  simp_rw [hdiv]
  have hc2 : Tendsto (fun n : ℕ ↦ c (n + 2)) atTop (𝓝 1) :=
    tendsto_eulerZigzag_scaled.comp (tendsto_add_atTop_nat 2)
  have hq : Tendsto (fun n : ℕ ↦ c (n + 2) / c n) atTop (𝓝 (1 / 1)) :=
    hc2.div tendsto_eulerZigzag_scaled one_ne_zero
  rwa [div_one] at hq

end CombinedRatio

end Nat
