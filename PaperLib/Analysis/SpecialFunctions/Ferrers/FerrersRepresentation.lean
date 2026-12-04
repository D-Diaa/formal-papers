module

public import PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersBranches

import Mathlib.Analysis.ODE.Gronwall

/-!
# Cut-Plane Hypergeometric and Trigonometric Fourier Series Representations of $\mathsf{P}_\nu^\mu$

This module establishes the cut-plane Gaussian hypergeometric representation and trigonometric
Fourier sine series expansion of the Ferrers function of the first kind $\mathsf{P}_\nu^\mu(x)$
(DLMF §14.13.1; Volkmer, 2021, Theorem 1 and Equations (1)–(2)):

$$\mathsf{P}_\nu^\mu(x) = \frac{2^\mu}{i\sqrt{\pi}}\,(1 - x^2)^{\mu / 2}\,\Gamma(\nu + \mu + 1)
  \left(
    u^{\nu + \mu + 1}\,\mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2}, \nu + \mu + 1;\,
      \nu + \frac{3}{2};\, \frac{u}{v}\right)
    - v^{\nu + \mu + 1}\,\mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2}, \nu + \mu + 1;\,
      \nu + \frac{3}{2};\, \frac{v}{u}\right)
  \right),$$

where $u = x + i(1 - x^2)^{1/2}$ and $v = x - i(1 - x^2)^{1/2} = u^{-1}$, for all
$x \in \mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$ and all $\nu, \mu \in \mathbb{C}$ with
$\nu + \mu \notin -\{1, 2, 3, \dots\}$.

## Main results

* `PaperLib.Complex.ferrersP_eq_cutHypergeometric`: cut-plane Gaussian hypergeometric
  representation of $\mathsf{P}_\nu^\mu(x)$ on `PaperLib.Complex.ferrersDomain` for
  $\nu + \mu \notin -\{1, 2, 3, \dots\}$, proved via the associated Legendre differential equation,
  Kummer's summation theorem at $z = -1$, Gauss's second summation theorem at $z = 1 / 2$, Euler's
  reflection formula, Grönwall ODE uniqueness on $[0, 1/2]$, and analytic continuation on
  `PaperLib.Complex.ferrersDomain`.
* `PaperLib.Complex.ferrersP_cos_eq_cutHypergeometric`,
  `PaperLib.Complex.ferrersP_ofReal_cos_eq_cutHypergeometric`: trigonometric specializations at
  $x = \cos\theta$ for $\mathrm{Re}(\theta) \in (0, \pi)$ and
  $\theta \in (0, \pi) \subset \mathbb{R}$.
* `PaperLib.Complex.tendsto_sum_ferrersP_cos_fourier`,
  `PaperLib.Complex.hasSum_ferrersP_cos_fourier`: conditional convergence
  ($\mathrm{Re}(\mu) < 1 / 2$) and unconditional `HasSum` convergence ($\mathrm{Re}(\mu) < 0$) of
  the Fourier sine series expansion of $\mathsf{P}_\nu^\mu(\cos\theta)$ for $\theta \in (0, \pi)$.

## References

* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.),
  *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, §14.13.1.
* H. Volkmer, "Fourier series for Ferrers functions of the first kind",
  arXiv:2109.00156v1 (2021), preprint.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Real Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### 1. Contiguous Identities at $z = -1$ and $z = 1 / 2$ and Matching at $x = 0$ -/

private lemma regularizedGaussHGFunCut_liftB_at_z (a b c z : ℂ) (hz : z ∈ cutPlane) :
    regularizedGaussHGFunCut a b c z =
      regularizedGaussHGFunCut a (b + 1) c z -
        a * z * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1) z := by
  have h1 : AnalyticOnNhd ℂ (regularizedGaussHGFunCut a b c) cutPlane :=
    analyticOnNhd_regularizedGaussHGFunCut a b c
  have h2 : AnalyticOnNhd ℂ
      (fun w ↦ regularizedGaussHGFunCut a (b + 1) c w -
        a * w * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1) w) cutPlane :=
    (analyticOnNhd_regularizedGaussHGFunCut a (b + 1) c).sub
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul
        (analyticOnNhd_regularizedGaussHGFunCut (a + 1) (b + 1) (c + 1)))
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 isConnected_cutPlane.isPreconnected
    (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hw,
    regularizedGaussHGFunCut_eq_regularizedGaussHGFun a (b + 1) c hw,
    regularizedGaussHGFunCut_eq_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hw]
  have hs0 : HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff n * w ^ n)
      (regularizedGaussHGFun a b c w) := by
    have hm : w ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
      Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c)
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    refine ((regularizedGaussHGFunSeries a b c).hasSum hm).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, mul_comm]
  have hs1 : HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries a (b + 1) c).coeff n * w ^ n)
      (regularizedGaussHGFun a (b + 1) c w) := by
    have hm : w ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a (b + 1) c).radius :=
      Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a (b + 1) c)
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    refine ((regularizedGaussHGFunSeries a (b + 1) c).hasSum hm).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, mul_comm]
  have hs2 : HasSum
      (fun n : ℕ ↦ (a * w) *
        ((regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n * w ^ n))
      (a * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w) := by
    have hm : w ∈ Metric.eball (0 : ℂ)
        (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).radius :=
      Metric.eball_subset_eball
        (radius_regularizedGaussHGFunSeries_ge_one (a + 1) (b + 1) (c + 1))
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    exact (((regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).hasSum hm).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
        smul_eq_mul, mul_comm]).mul_left (a * w)
  rw [← hasSum_nat_add_iff' 1] at hs0 hs1
  simp only [range_one, sum_singleton, pow_zero, mul_one,
    coeff_regularizedGaussHGFunSeries, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, add_zero, one_mul, one_div] at hs0 hs1
  linear_combination hs0.unique ((hs1.sub hs2).congr_fun fun k ↦ by
    simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
    have ha1 : (ascPochhammer ℂ (k + 1)).eval a = a * (ascPochhammer ℂ k).eval (a + 1) := by
      have hp : (Polynomial.X + 1 : Polynomial ℂ) =
          (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hp,
        ascPochhammer_eval_comp]; simp
    have hb1 : (ascPochhammer ℂ (k + 1)).eval b = b * (ascPochhammer ℂ k).eval (b + 1) := by
      have hp : (Polynomial.X + 1 : Polynomial ℂ) =
          (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hp,
        ascPochhammer_eval_comp]; simp
    have hf1 : (((k + 1)! : ℂ))⁻¹ * ((k + 1 : ℕ) : ℂ) = ((k ! : ℂ))⁻¹ := by
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm ((k + 1 : ℕ) : ℂ)⁻¹,
        inv_mul_cancel₀ hk1, one_mul]
    rw [ha1, hb1, ascPochhammer_succ_eval k (b + 1),
      show c + ((k + 1 : ℕ) : ℂ) = c + 1 + (k : ℂ) by push_cast; ring, pow_succ, ← hf1]
    push_cast; ring)

private lemma regularizedGaussHGFunCut_liftC_at_z (a b c z : ℂ) (hz : z ∈ cutPlane) :
    regularizedGaussHGFunCut a b c z =
      c * regularizedGaussHGFunCut a b (c + 1) z +
        a * b * z * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 2) z := by
  have h1 : AnalyticOnNhd ℂ (regularizedGaussHGFunCut a b c) cutPlane :=
    analyticOnNhd_regularizedGaussHGFunCut a b c
  have h2 : AnalyticOnNhd ℂ
      (fun w ↦ c * regularizedGaussHGFunCut a b (c + 1) w +
        a * b * w * regularizedGaussHGFunCut (a + 1) (b + 1) (c + 2) w) cutPlane :=
    (analyticOnNhd_const.mul (analyticOnNhd_regularizedGaussHGFunCut a b (c + 1))).add
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul
        (analyticOnNhd_regularizedGaussHGFunCut (a + 1) (b + 1) (c + 2)))
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 isConnected_cutPlane.isPreconnected
    (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b c hw,
    regularizedGaussHGFunCut_eq_regularizedGaussHGFun a b (c + 1) hw,
    regularizedGaussHGFunCut_eq_regularizedGaussHGFun (a + 1) (b + 1) (c + 2) hw]
  have hs0 : HasSum (fun n : ℕ ↦ (regularizedGaussHGFunSeries a b c).coeff n * w ^ n)
      (regularizedGaussHGFun a b c w) := by
    have hm : w ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
      Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c)
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    refine ((regularizedGaussHGFunSeries a b c).hasSum hm).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, mul_comm]
  have hs1 : HasSum (fun n : ℕ ↦ c * ((regularizedGaussHGFunSeries a b (c + 1)).coeff n * w ^ n))
      (c * regularizedGaussHGFun a b (c + 1) w) := by
    have hm : w ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b (c + 1)).radius :=
      Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b (c + 1))
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    exact (((regularizedGaussHGFunSeries a b (c + 1)).hasSum hm).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
        smul_eq_mul, mul_comm]).mul_left c
  have hs2 : HasSum
      (fun n : ℕ ↦ (a * b * w) *
        ((regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 2)).coeff n * w ^ n))
      (a * b * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) w) := by
    have hm : w ∈ Metric.eball (0 : ℂ)
        (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 2)).radius :=
      Metric.eball_subset_eball
        (radius_regularizedGaussHGFunSeries_ge_one (a + 1) (b + 1) (c + 2))
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    exact (((regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 2)).hasSum hm).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin,
        smul_eq_mul, mul_comm]).mul_left (a * b * w)
  rw [← hasSum_nat_add_iff' 1] at hs0 hs1
  simp only [range_one, sum_singleton, pow_zero, mul_one,
    coeff_regularizedGaussHGFunSeries, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, add_zero, one_mul, one_div] at hs0 hs1
  rw [← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one c] at hs1
  linear_combination hs0.unique ((hs1.add hs2).congr_fun fun k ↦ by
    simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
    have ha1 : (ascPochhammer ℂ (k + 1)).eval a = a * (ascPochhammer ℂ k).eval (a + 1) := by
      have hp : (Polynomial.X + 1 : Polynomial ℂ) =
          (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hp,
        ascPochhammer_eval_comp]; simp
    have hb1 : (ascPochhammer ℂ (k + 1)).eval b = b * (ascPochhammer ℂ k).eval (b + 1) := by
      have hp : (Polynomial.X + 1 : Polynomial ℂ) =
          (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hp,
        ascPochhammer_eval_comp]; simp
    have hf1 : (((k + 1)! : ℂ))⁻¹ * ((k + 1 : ℕ) : ℂ) = ((k ! : ℂ))⁻¹ := by
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm ((k + 1 : ℕ) : ℂ)⁻¹,
        inv_mul_cancel₀ hk1, one_mul]
    rw [ha1, hb1,
      one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + ((k + 1 : ℕ) : ℂ)),
      show c + ((k + 1 : ℕ) : ℂ) + 1 = c + 1 + ((k + 1 : ℕ) : ℂ) by ring,
      show c + 2 + (k : ℂ) = c + 1 + ((k + 1 : ℕ) : ℂ) by push_cast; ring, pow_succ, ← hf1]
    push_cast; ring)

private lemma two_mul_deriv_regularizedGaussHGFunCut_neg_one (a b : ℂ) :
    2 * deriv (regularizedGaussHGFunCut a b (1 + b - a)) (-1) =
      (a + (1 + b - a) - 1) * regularizedGaussHGFunCut a b (1 + b - a) (-1) -
        regularizedGaussHGFunCut a (b - 1) (1 + (b - 1) - a) (-1) := by
  set c : ℂ := 1 + b - a
  have h1 := regularizedGaussHGFunCut_liftC_at_z a b (c - 1) (-1) neg_one_mem_cutPlane
  have h2 := regularizedGaussHGFunCut_liftB_at_z a (b - 1) (c - 1) (-1) neg_one_mem_cutPlane
  have h3 := regularizedGaussHGFunCut_liftB_at_z b a c (-1) neg_one_mem_cutPlane
  rw [deriv_regularizedGaussHGFunCut a b c neg_one_mem_cutPlane,
    show c - 1 + 1 = c by ring, show c - 1 + 2 = c + 1 by ring,
    show b - 1 + 1 = b by ring,
    show 1 + (b - 1) - a = c - 1 by dsimp only [c]; ring,
    regularizedGaussHGFunCut_symm (a + 1) b c neg_one_mem_cutPlane,
    regularizedGaussHGFunCut_symm b a c neg_one_mem_cutPlane,
    regularizedGaussHGFunCut_symm (a + 1) (b + 1) (c + 1) neg_one_mem_cutPlane] at *
  linear_combination h1 + h2 - a * h3

private lemma deriv_ferrersP_at_zero (ν μ : ℂ) :
    deriv (ferrersP ν μ) 0 =
      Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ μ * (ν + μ) *
        (Gamma ((1 + ν - μ) / 2))⁻¹ * (Gamma ((2 - ν - μ) / 2))⁻¹ := by
  let P : ℂ → ℂ := fun w ↦ ((1 + w) / (1 - w)) ^ (μ / 2)
  let F : ℂ → ℂ := regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)
  have hP0 : P 0 = 1 := by simp [P]
  have hP'0 : HasDerivAt P μ 0 := by
    have hq : HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) 2 0 := by
      have hd := ((hasDerivAt_id (0 : ℂ)).const_add 1).div
        ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by norm_num)
      refine hd.congr_deriv ?_
      norm_num
    refine (hq.cpow_const (c := μ / 2) (by simp)).congr_deriv ?_
    simp only [add_zero, sub_eq_add_neg, neg_zero, div_one]
    rw [cpow_def_of_ne_zero one_ne_zero, Complex.log_one, zero_mul, Complex.exp_zero]
    norm_num
  have hF_an : HasDerivAt F
      ((ν + 1) * (-ν) * regularizedGaussHGFunCut (ν + 2) (1 - ν) (2 - μ) (1 / 2)) (1 / 2) := by
    have hd := hasDerivAt_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)
      (by rw [mem_cutPlane_iff]; norm_num : (1 / 2 : ℂ) ∈ cutPlane)
    rw [show ν + 2 = ν + 1 + 1 by ring, show 1 - ν = -ν + 1 by ring, show 2 - μ = 1 - μ + 1 by ring]
    exact hd
  have hG'0 : HasDerivAt (fun w : ℂ ↦ F ((1 - w) / 2))
      ((ν * (ν + 1) / 2) * regularizedGaussHGFunCut (ν + 2) (1 - ν) (2 - μ) (1 / 2)) 0 := by
    have hz : HasDerivAt (fun w : ℂ ↦ (1 - w) / 2) (-(1 / 2 : ℂ)) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_sub 1).div_const (2 : ℂ)).congr_deriv (by ring)
    have hF_at : HasDerivAt F
        ((ν + 1) * (-ν) * regularizedGaussHGFunCut (ν + 2) (1 - ν) (2 - μ) (1 / 2))
        ((1 - (0 : ℂ)) / 2) := by simpa only [sub_zero] using hF_an
    have hcomp := hF_at.comp (0 : ℂ) hz
    refine hcomp.congr_deriv ?_
    ring
  have hprod : HasDerivAt (ferrersP ν μ)
      (μ * F (1 / 2) + (ν * (ν + 1) / 2) *
        regularizedGaussHGFunCut (ν + 2) (1 - ν) (2 - μ) (1 / 2)) 0 := by
    have hfun : ferrersP ν μ = fun w ↦ P w * F ((1 - w) / 2) :=
      funext fun w ↦ ferrersP_def ν μ w
    rw [hfun]
    have hd := hP'0.mul hG'0
    simp only [hP0, sub_zero, one_mul] at hd
    exact hd
  rw [hprod.deriv]
  have hlift := regularizedGaussHGFunCut_liftC_at_z (ν + 1) (-ν) (-μ) (1 / 2)
    (by rw [mem_cutPlane_iff]; norm_num)
  rw [show -μ + 1 = 1 - μ by ring, show ν + 1 + 1 = ν + 2 by ring,
    show -ν + 1 = 1 - ν by ring, show -μ + 2 = 2 - μ by ring] at hlift
  have hcollapse :
      μ * F (1 / 2) + (ν * (ν + 1) / 2) *
        regularizedGaussHGFunCut (ν + 2) (1 - ν) (2 - μ) (1 / 2) =
      -regularizedGaussHGFunCut (ν + 1) (-ν) (-μ) (1 / 2) := by
    dsimp only [F]; rw [hlift]; ring
  rw [hcollapse, show -ν = 1 - (ν + 1) by ring,
    regularizedGaussHGFunCut_half_of_add_eq_one (ν + 1) (-μ)]
  have h1 : 1 - -μ = μ + 1 := by ring
  have h2 : (-μ + (ν + 1)) / 2 = (1 + ν - μ) / 2 := by ring
  have h3 : (-μ + 1 - (ν + 1)) / 2 = (-ν - μ) / 2 := by ring
  rw [h1, h2, h3, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((-ν - μ) / 2),
    show (-ν - μ) / 2 + 1 = (2 - ν - μ) / 2 by ring, cpow_add _ _ two_ne_zero, cpow_one]
  ring

private lemma ferrersRad_at_zero_cpow {σ : ℂ} (hσ : σ ^ 2 = 1) (s : ℂ) :
    (ferrersRad σ 0) ^ s = Complex.exp (σ * Complex.I * s * (Real.pi / 2)) := by
  have hcases : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hpi2 : (((Real.pi / 2 : ℝ) : ℂ)).re ∈ Set.Ioo 0 Real.pi := by
    simp; linarith [Real.pi_pos]
  rcases hcases with rfl | rfl
  · rw [ferrersRad_one, show (0 : ℂ) = Complex.cos ((Real.pi / 2 : ℝ) : ℂ) by simp,
      ferrersU_cos_cpow hpi2 s]
    congr 1; push_cast; ring
  · rw [ferrersRad_neg_one, show (0 : ℂ) = Complex.cos ((Real.pi / 2 : ℝ) : ℂ) by simp,
      ferrersV_cos_cpow hpi2 s]
    congr 1; push_cast; ring

private lemma sub_exp_I_mul_pi_div_two (b : ℂ) :
    Complex.exp (1 * Complex.I * b * (Real.pi / 2)) -
      Complex.exp (-1 * Complex.I * b * (Real.pi / 2)) =
    2 * Complex.I * Complex.sin (b * (Real.pi / 2)) := by
  have h1 : (1 : ℂ) * Complex.I * b * (Real.pi / 2) = (b * (Real.pi / 2)) * Complex.I := by ring
  have h2 : (-1 : ℂ) * Complex.I * b * (Real.pi / 2) =
      (-(b * (Real.pi / 2))) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma add_exp_I_mul_pi_div_two (b : ℂ) :
    Complex.exp (1 * Complex.I * b * (Real.pi / 2)) +
      Complex.exp (-1 * Complex.I * b * (Real.pi / 2)) =
    2 * Complex.cos (b * (Real.pi / 2)) := by
  have h1 : (1 : ℂ) * Complex.I * b * (Real.pi / 2) = (b * (Real.pi / 2)) * Complex.I := by ring
  have h2 : (-1 : ℂ) * Complex.I * b * (Real.pi / 2) =
      (-(b * (Real.pi / 2))) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma gamma_ne_zero_of_not_neg_succ {z : ℂ}
    (hz : ∀ n : ℕ, z ≠ -((n + 1 : ℕ) : ℂ)) : Gamma (z + 1) ≠ 0 := by
  refine Gamma_ne_zero fun m hm ↦ ?_
  cases m with
  | zero => exact hz 0 (by push_cast at hm ⊢; linear_combination hm)
  | succ k => exact hz (k + 1) (by push_cast at hm ⊢; linear_combination hm)

private def ferrersHypergeomRep (ν μ x : ℂ) : ℂ :=
  ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
    (1 - x ^ 2) ^ (μ / 2) * Gamma (ν + μ + 1) *
    ((ferrersU x) ^ (ν + μ + 1) *
      regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
        (ferrersU x / ferrersV x) -
     (ferrersV x) ^ (ν + μ + 1) *
      regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
        (ferrersV x / ferrersU x))

private lemma ferrersHypergeomRep_eq_sub_branch (ν μ x : ℂ) :
    ferrersHypergeomRep ν μ x =
      (((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) * Gamma (ν + μ + 1)) *
        (ferrersHypergeomBranch 1 ν μ x - ferrersHypergeomBranch (-1) ν μ x) := by
  dsimp only [ferrersHypergeomRep]
  rw [ferrersHypergeomBranch_def 1, ferrersHypergeomBranch_def (-1),
    ferrersRad_one, ferrersRad_neg_one, ← ferrersU_div_ferrersV_eq_sq,
    ← ferrersV_div_ferrersU_eq_sq]
  ring

private lemma ferrersHypergeomRep_at_zero {ν μ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) :
    ferrersHypergeomRep ν μ 0 = ferrersP ν μ 0 := by
  rw [ferrersHypergeomRep_eq_sub_branch, ferrersP_at_zero,
    ferrersHypergeomBranch_def 1, ferrersHypergeomBranch_def (-1)]
  have hrad0_sq : ∀ σ : ℂ, σ ^ 2 = 1 → (ferrersRad σ 0) ^ 2 = -1 := fun σ hσ ↦ by
    rw [ferrersRad_def]
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_cpow, mul_one, zero_add]
    calc (σ * Complex.I) ^ 2 = σ ^ 2 * Complex.I ^ 2 := by ring
      _ = 1 * (-1) := by rw [hσ, I_sq]
      _ = -1 := by norm_num
  rw [hrad0_sq 1 (by norm_num), hrad0_sq (-1) (by norm_num),
    ferrersRad_at_zero_cpow (by norm_num), ferrersRad_at_zero_cpow (by norm_num)]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_cpow, one_mul]
  rw [show Complex.exp (Complex.I * (ν + μ + 1) * (Real.pi / 2)) =
      Complex.exp (1 * Complex.I * (ν + μ + 1) * (Real.pi / 2)) by congr 1; ring,
    ← sub_mul, sub_exp_I_mul_pi_div_two]
  have hsymm :
      regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2) (-1) =
      regularizedGaussHGFunCut (ν + μ + 1) (μ + 1 / 2)
        (1 + (ν + μ + 1) - (μ + 1 / 2)) (-1) := by
    rw [regularizedGaussHGFunCut_symm (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2) neg_one_mem_cutPlane]
    congr 2; ring
  have hkummer := regularizedGaussHGFunCut_neg_one_of_sub_eq_one_mul (ν + μ + 1) (μ + 1 / 2)
  have hG32_ne : Gamma (1 + (ν + μ + 1) / 2) ≠ 0 := by
    refine Gamma_ne_zero fun m hm ↦ ?_
    have h2 : ν + μ = -((2 * m + 3 : ℕ) : ℂ) := by
      push_cast at hm ⊢; linear_combination 2 * hm
    exact hνμ (2 * m + 2) h2
  have hF_val :
      regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2) (-1) =
      Gamma ((ν + μ + 3) / 2) * (Gamma (ν + μ + 2))⁻¹ * (Gamma ((2 + ν - μ) / 2))⁻¹ := by
    have harg1 : (ν + μ + 3) / 2 = 1 + (ν + μ + 1) / 2 := by ring
    have harg2 : ν + μ + 2 = 1 + (ν + μ + 1) := by ring
    have harg3 : (2 + ν - μ) / 2 = 1 + (ν + μ + 1) / 2 - (μ + 1 / 2) := by ring
    rw [hsymm, harg1, harg2, harg3, ← mul_right_inj' (inv_ne_zero hG32_ne), hkummer]
    simp only [← mul_assoc, inv_mul_cancel₀ hG32_ne, one_mul]
  rw [hF_val]
  have hbm1 : ν + μ + 1 ≠ 0 := fun h0 ↦ hνμ 0 (by push_cast; linear_combination h0)
  have hGb_ne : Gamma (ν + μ + 1) ≠ 0 := gamma_ne_zero_of_not_neg_succ hνμ
  have hG_rec1 : Gamma (ν + μ + 2) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + μ + 2 = (ν + μ + 1) + 1 by ring, Complex.Gamma_add_one (ν + μ + 1) hbm1]
  have hG_rec2 : Gamma ((ν + μ + 3) / 2) =
      ((ν + μ + 1) / 2) * Gamma ((1 + ν + μ) / 2) := by
    have h0 : (1 + ν + μ) / 2 ≠ 0 := fun h0 ↦ hνμ 0 (by push_cast; linear_combination 2 * h0)
    rw [show (ν + μ + 3) / 2 = (1 + ν + μ) / 2 + 1 by ring,
      Complex.Gamma_add_one ((1 + ν + μ) / 2) h0]
    ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((1 + ν + μ) / 2)
  rw [show 1 - (1 + ν + μ) / 2 = (1 - ν - μ) / 2 by ring] at hrefl
  have hpi_ne : (Complex.ofReal (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsin_prod :
      Complex.sin ((ν + μ + 1) * (Real.pi / 2)) * Gamma ((1 + ν + μ) / 2) =
      (Real.pi : ℂ) * (Gamma ((1 - ν - μ) / 2))⁻¹ := by
    have harg : (ν + μ + 1) * (Real.pi / 2) = (Real.pi : ℂ) * ((1 + ν + μ) / 2) := by ring
    rw [harg]
    by_cases hs0 : Complex.sin ((Real.pi : ℂ) * ((1 + ν + μ) / 2)) = 0
    · rw [hs0, zero_mul]
      have hG0 : Gamma ((1 + ν + μ) / 2) * Gamma ((1 - ν - μ) / 2) = 0 := by
        rw [hrefl, hs0, div_zero]
      rcases mul_eq_zero.mp hG0 with h1 | h2
      · exfalso
        have h1' : Gamma ((1 + ν + μ) / 2) ≠ 0 :=
          Gamma_ne_zero fun m hm ↦
            hνμ (2 * m) (by push_cast at hm ⊢; linear_combination 2 * hm)
        exact h1' h1
      · rw [h2, inv_zero, mul_zero]
    · have hG0 : Gamma ((1 - ν - μ) / 2) ≠ 0 := by
        intro h2
        rw [h2, mul_zero] at hrefl
        exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hs0 hrefl.symm
      field_simp [hs0, hG0]
      rw [mul_assoc, hrefl, show (Real.pi : ℂ) * (1 + ν + μ) / 2 =
        (Real.pi : ℂ) * ((1 + ν + μ) / 2) by ring, mul_div_cancel₀ _ hs0]
  have hpi_sq : (Complex.ofReal (Real.sqrt Real.pi) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hcancel_b :
      Gamma (ν + μ + 1) * (((ν + μ + 1) / 2) * Gamma ((1 + ν + μ) / 2) *
        (((ν + μ + 1) * Gamma (ν + μ + 1))⁻¹ * (Gamma ((2 + ν - μ) / 2))⁻¹)) =
      (1 / 2 : ℂ) * Gamma ((1 + ν + μ) / 2) * (Gamma ((2 + ν - μ) / 2))⁻¹ := by
    rw [mul_inv]
    field_simp [hGb_ne, hbm1]
  calc
    (2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi)) * Gamma (ν + μ + 1) *
        (2 * Complex.I * Complex.sin ((ν + μ + 1) * (Real.pi / 2)) *
          (Gamma ((ν + μ + 3) / 2) * (Gamma (ν + μ + 2))⁻¹ * (Gamma ((2 + ν - μ) / 2))⁻¹))
      = (2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi)) *
          (2 * Complex.I * Complex.sin ((ν + μ + 1) * (Real.pi / 2))) *
          (Gamma (ν + μ + 1) * (((ν + μ + 1) / 2) * Gamma ((1 + ν + μ) / 2) *
            (((ν + μ + 1) * Gamma (ν + μ + 1))⁻¹ * (Gamma ((2 + ν - μ) / 2))⁻¹))) := by
        rw [hG_rec1, hG_rec2]; ring
    _ = (2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi)) *
          (2 * Complex.I * Complex.sin ((ν + μ + 1) * (Real.pi / 2))) *
          ((1 / 2 : ℂ) * Gamma ((1 + ν + μ) / 2) * (Gamma ((2 + ν - μ) / 2))⁻¹) := by
        rw [hcancel_b]
    _ = (2 : ℂ) ^ μ * (Complex.ofReal (Real.sqrt Real.pi))⁻¹ *
          (Complex.sin ((ν + μ + 1) * (Real.pi / 2)) * Gamma ((1 + ν + μ) / 2)) *
          (Gamma ((2 + ν - μ) / 2))⁻¹ := by
        field_simp [hI_ne, hpi_ne]
    _ = (2 : ℂ) ^ μ * (Complex.ofReal (Real.sqrt Real.pi))⁻¹ *
          ((Real.pi : ℂ) * (Gamma ((1 - ν - μ) / 2))⁻¹) * (Gamma ((2 + ν - μ) / 2))⁻¹ := by
        rw [hsin_prod]
    _ = Complex.ofReal (Real.sqrt Real.pi) * (2 : ℂ) ^ μ *
          (Gamma ((1 - ν - μ) / 2))⁻¹ * (Gamma ((2 + ν - μ) / 2))⁻¹ := by
        rw [← hpi_sq]; field_simp [hpi_ne]

private lemma deriv_ferrersHypergeomRep_at_zero {ν μ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) :
    deriv (ferrersHypergeomRep ν μ) 0 = deriv (ferrersP ν μ) 0 := by
  let a : ℂ := μ + 1 / 2
  let b : ℂ := ν + μ + 1
  let c : ℂ := ν + 3 / 2
  let F : ℂ → ℂ := regularizedGaussHGFunCut a b c
  have hbranch_deriv : ∀ {σ : ℂ}, σ ^ 2 = 1 →
      HasDerivAt (ferrersHypergeomBranch σ ν μ)
        ((-σ * Complex.I * b * F (-1) + 2 * σ * Complex.I * deriv F (-1)) *
          Complex.exp (σ * Complex.I * b * (Real.pi / 2))) 0 := by
    intro σ hσ
    let P : ℂ → ℂ := fun w ↦ (1 - w ^ 2) ^ (μ / 2)
    let Q : ℂ → ℂ := fun w ↦ (ferrersRad σ w) ^ b
    let H : ℂ → ℂ := fun w ↦ F ((ferrersRad σ w) ^ 2)
    have hs0 : ((1 - (0 : ℂ) ^ 2) ^ ((1 : ℂ) / 2)) = 1 := by simp
    have hr0 : ferrersRad σ 0 = σ * Complex.I := by rw [ferrersRad_def]; simp
    have hr0_sq : (ferrersRad σ 0) ^ 2 = -1 := by
      rw [hr0]; calc (σ * Complex.I) ^ 2 = σ ^ 2 * Complex.I ^ 2 := by ring
        _ = 1 * (-1) := by rw [hσ, I_sq]
        _ = -1 := by ring
    have hP0 : P 0 = 1 := by simp [P]
    have hP'0 : HasDerivAt P 0 0 := by
      have hd := (((hasDerivAt_pow 2 (0 : ℂ)).const_sub 1).cpow_const (c := μ / 2) (by simp))
      refine hd.congr_deriv ?_
      simp
    have hQ0 : Q 0 = Complex.exp (σ * Complex.I * b * (Real.pi / 2)) :=
      ferrersRad_at_zero_cpow hσ b
    have hQ'0 : HasDerivAt Q
        ((-σ * Complex.I * b) * Complex.exp (σ * Complex.I * b * (Real.pi / 2))) 0 := by
      have hd := (hasDerivAt_ferrersRad hσ zero_mem_ferrersDomain).cpow_const (c := b)
        (ferrersRad_mem_slitPlane hσ zero_mem_ferrersDomain)
      refine hd.congr_deriv ?_
      have hcp : (ferrersRad σ 0) ^ (b - 1) = Q 0 * (ferrersRad σ 0)⁻¹ := by
        dsimp only [Q]; rw [sub_eq_add_neg, cpow_add _ _ (ferrersRad_ne_zero hσ 0), cpow_neg_one]
      rw [hs0, hcp, hQ0]
      have hr0_ne := ferrersRad_ne_zero hσ 0
      field_simp [hr0_ne]
    have hz'0 : HasDerivAt (fun w : ℂ ↦ (ferrersRad σ w) ^ 2) (2 * σ * Complex.I) 0 := by
      have hd := (hasDerivAt_ferrersRad hσ zero_mem_ferrersDomain).pow 2
      refine hd.congr_deriv ?_
      rw [hs0, div_one, hr0]
      simp only [Nat.cast_ofNat]
      calc (2 : ℂ) * (σ * Complex.I) ^ (2 - 1) * (-σ * Complex.I * (σ * Complex.I))
          = -2 * (σ ^ 2 * Complex.I ^ 2) * σ * Complex.I := by ring
        _ = 2 * σ * Complex.I := by rw [hσ, I_sq]; ring
    have hH0 : H 0 = F (-1) := by dsimp only [H]; rw [hr0_sq]
    have hH'0 : HasDerivAt H (2 * σ * Complex.I * deriv F (-1)) 0 := by
      have hF : HasDerivAt F (deriv F (-1)) (-1) :=
        ((analyticOnNhd_regularizedGaussHGFunCut a b c (-1)
          neg_one_mem_cutPlane).differentiableAt).hasDerivAt
      rw [← hr0_sq] at hF
      refine (hF.comp (0 : ℂ) hz'0).congr_deriv ?_
      rw [hr0_sq]
      ring
    have hprod' := (hP'0.mul hQ'0).mul hH'0
    have hbranch_fun : ferrersHypergeomBranch σ ν μ = fun w ↦ P w * Q w * H w :=
      funext fun w ↦ ferrersHypergeomBranch_def σ ν μ w
    rw [hbranch_fun]
    refine hprod'.congr_deriv ?_
    rw [Pi.mul_apply, hP0, hQ0, hH0]
    ring
  have hdB₁ : DifferentiableAt ℂ (ferrersHypergeomBranch 1 ν μ) 0 :=
    (analyticOnNhd_ferrersHypergeomBranch (σ := 1) (by norm_num) ν μ 0
      zero_mem_ferrersDomain).differentiableAt
  have hdB₂ : DifferentiableAt ℂ (ferrersHypergeomBranch (-1) ν μ) 0 :=
    (analyticOnNhd_ferrersHypergeomBranch (σ := -1) (by norm_num) ν μ 0
      zero_mem_ferrersDomain).differentiableAt
  let C0 : ℂ := ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
    Gamma (ν + μ + 1)
  have hrep_fun : ferrersHypergeomRep ν μ =
      fun x ↦ C0 * (ferrersHypergeomBranch 1 ν μ - ferrersHypergeomBranch (-1) ν μ) x :=
    funext fun x ↦ ferrersHypergeomRep_eq_sub_branch ν μ x
  rw [hrep_fun, deriv_const_mul C0 (hdB₁.sub hdB₂), deriv_sub hdB₁ hdB₂,
    (hbranch_deriv (by norm_num)).deriv, (hbranch_deriv (by norm_num)).deriv]
  have hsub_exp :
      ((-1 * Complex.I * b * F (-1) + 2 * 1 * Complex.I * deriv F (-1)) *
          Complex.exp (1 * Complex.I * b * (Real.pi / 2))) -
        ((-(-1) * Complex.I * b * F (-1) + 2 * (-1) * Complex.I * deriv F (-1)) *
          Complex.exp (-1 * Complex.I * b * (Real.pi / 2))) =
      -Complex.I * (b * F (-1) - 2 * deriv F (-1)) *
        (Complex.exp (1 * Complex.I * b * (Real.pi / 2)) +
          Complex.exp (-1 * Complex.I * b * (Real.pi / 2))) := by ring
  rw [hsub_exp, add_exp_I_mul_pi_div_two]
  have h2derivF : 2 * deriv F (-1) =
      b * F (-1) -
        regularizedGaussHGFunCut (ν + μ) (μ + 1 / 2) (1 + (ν + μ) - (μ + 1 / 2)) (-1) := by
    have hd := two_mul_deriv_regularizedGaussHGFunCut_neg_one a b
    have hc_eq : 1 + b - a = c := by dsimp only [a, b, c]; ring
    have hac_eq : a + c - 1 = b := by dsimp only [a, b, c]; ring
    have hb1_eq : b - 1 = ν + μ := by dsimp only [b]; ring
    rw [hc_eq, hac_eq, hb1_eq,
      regularizedGaussHGFunCut_symm a (ν + μ) (1 + (ν + μ) - a) neg_one_mem_cutPlane] at hd
    dsimp only [F]
    dsimp only [a] at hd
    exact hd
  have hk1 := regularizedGaussHGFunCut_neg_one_of_sub_eq_one_mul (ν + μ) (μ + 1 / 2)
  have hG0_ne : Gamma (1 + (ν + μ) / 2) ≠ 0 := by
    refine Gamma_ne_zero fun m hm ↦ ?_
    exact hνμ (2 * m + 1) (by push_cast at hm ⊢; linear_combination 2 * hm)
  have hv1 : regularizedGaussHGFunCut (ν + μ) (μ + 1 / 2) (1 + (ν + μ) - (μ + 1 / 2)) (-1) =
      Gamma ((ν + μ + 2) / 2) * (Gamma (ν + μ + 1))⁻¹ * (Gamma ((1 + ν - μ) / 2))⁻¹ := by
    have harg1 : (ν + μ + 2) / 2 = 1 + (ν + μ) / 2 := by ring
    have harg2 : ν + μ + 1 = 1 + (ν + μ) := by ring
    have harg3 : (1 + ν - μ) / 2 = 1 + (ν + μ) / 2 - (μ + 1 / 2) := by ring
    rw [harg1, harg2, harg3, ← mul_right_inj' (inv_ne_zero hG0_ne), hk1]
    simp only [← mul_assoc, inv_mul_cancel₀ hG0_ne, one_mul]
  have hGb_ne : Gamma (ν + μ + 1) ≠ 0 := gamma_ne_zero_of_not_neg_succ hνμ
  have hcomb :
      Gamma (ν + μ + 1) * (b * F (-1) - 2 * deriv F (-1)) =
      Gamma ((ν + μ + 2) / 2) * (Gamma ((1 + ν - μ) / 2))⁻¹ := by
    rw [h2derivF, sub_sub_cancel, hv1]
    field_simp [hGb_ne]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((ν + μ + 2) / 2)
  rw [show 1 - (ν + μ + 2) / 2 = (-ν - μ) / 2 by ring] at hrefl
  have hcos_eq : Complex.cos (b * (Real.pi / 2)) =
      Complex.sin ((Real.pi : ℂ) * ((ν + μ + 2) / 2)) := by
    dsimp only [b]
    rw [show (ν + μ + 1) * (Real.pi / 2) =
      (Real.pi : ℂ) * ((ν + μ + 2) / 2) - Real.pi / 2 by ring, Complex.cos_sub_pi_div_two]
  have hcos_prod :
      Complex.cos (b * (Real.pi / 2)) * Gamma ((ν + μ + 2) / 2) =
      (Real.pi : ℂ) * (Gamma ((-ν - μ) / 2))⁻¹ := by
    rw [hcos_eq]
    by_cases hs0 : Complex.sin ((Real.pi : ℂ) * ((ν + μ + 2) / 2)) = 0
    · rw [hs0, zero_mul]
      have hG0 : Gamma ((ν + μ + 2) / 2) * Gamma ((-ν - μ) / 2) = 0 := by
        rw [hrefl, hs0, div_zero]
      rcases mul_eq_zero.mp hG0 with h1 | h2
      · exfalso
        have h1' : Gamma ((ν + μ + 2) / 2) ≠ 0 :=
          Gamma_ne_zero fun m hm ↦
            hνμ (2 * m + 1) (by push_cast at hm ⊢; linear_combination 2 * hm)
        exact h1' h1
      · rw [h2, inv_zero, mul_zero]
    · have hG0 : Gamma ((-ν - μ) / 2) ≠ 0 := by
        intro h2
        rw [h2, mul_zero] at hrefl
        exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hs0 hrefl.symm
      field_simp [hs0, hG0]
      rw [mul_assoc, hrefl, show (Real.pi : ℂ) * (ν + μ + 2) / 2 =
        (Real.pi : ℂ) * ((ν + μ + 2) / 2) by ring, mul_div_cancel₀ _ hs0]
  have hpi_ne : (Complex.ofReal (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi_sq : (Complex.ofReal (Real.sqrt Real.pi) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  dsimp only [C0]
  rw [deriv_ferrersP_at_zero]
  calc
    (2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi)) * Gamma (ν + μ + 1) *
        (-Complex.I * (b * F (-1) - 2 * deriv F (-1)) * (2 * Complex.cos (b * (Real.pi / 2))))
      = (2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi)) *
          (-Complex.I * 2 * Complex.cos (b * (Real.pi / 2))) *
          (Gamma (ν + μ + 1) * (b * F (-1) - 2 * deriv F (-1))) := by ring
    _ = (2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi)) *
          (-Complex.I * 2 * Complex.cos (b * (Real.pi / 2))) *
          (Gamma ((ν + μ + 2) / 2) * (Gamma ((1 + ν - μ) / 2))⁻¹) := by rw [hcomb]
    _ = -2 * (2 : ℂ) ^ μ * (Complex.ofReal (Real.sqrt Real.pi))⁻¹ *
          (Complex.cos (b * (Real.pi / 2)) * Gamma ((ν + μ + 2) / 2)) *
          (Gamma ((1 + ν - μ) / 2))⁻¹ := by
        field_simp [hI_ne, hpi_ne]
    _ = -2 * (2 : ℂ) ^ μ * (Complex.ofReal (Real.sqrt Real.pi))⁻¹ *
          ((Real.pi : ℂ) * (Gamma ((-ν - μ) / 2))⁻¹) * (Gamma ((1 + ν - μ) / 2))⁻¹ := by
        rw [hcos_prod]
    _ = _ := by
        rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((-ν - μ) / 2),
          show (-ν - μ) / 2 + 1 = (2 - ν - μ) / 2 by ring, ← hpi_sq]
        field_simp [hI_ne, hpi_ne]
        ring

/-! ### 2. ODE Uniqueness and Cut-Plane Hypergeometric Representation -/

private lemma eqOn_zero_ferrersDomain_of_ode {D : ℂ → ℂ}
    (hD_an : AnalyticOnNhd ℂ D ferrersDomain) (hD0 : D 0 = 0) (hD'0 : deriv D 0 = 0)
    {ν μ : ℂ} (hode : ∀ x ∈ ferrersDomain,
      (1 - x ^ 2) * deriv (deriv D) x - 2 * x * deriv D x +
        (ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * D x = 0) :
    Set.EqOn D 0 ferrersDomain := by
  have hhalf_zero : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), D (t : ℂ) = 0 := by
    intro t ht
    have hx_mem : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), (s : ℂ) ∈ ferrersDomain := fun s hs ↦
      ofReal_mem_ferrersDomain ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let g : ℝ → ℂ × ℂ := fun s ↦ (D (s : ℂ), deriv D (s : ℂ))
    let g' : ℝ → ℂ × ℂ := fun s ↦ (deriv D (s : ℂ), deriv (deriv D) (s : ℂ))
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' s) s := fun s hs ↦
      (((hD_an (s : ℂ) (hx_mem s hs)).differentiableAt.hasDerivAt).comp_ofReal).prodMk
        (((hD_an.deriv (s : ℂ) (hx_mem s hs)).differentiableAt.hasDerivAt).comp_ofReal)
    set K : ℝ := 1 + 4 / 3 + (4 / 3) * (‖ν * (ν + 1)‖ + (4 / 3) * ‖μ ^ 2‖)
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), ‖g' s‖ ≤ K * ‖g s‖ := by
      intro s hs
      have hmem := hx_mem s ⟨hs.1, hs.2.le⟩
      have hden_ge : (3 / 4 : ℝ) ≤ ‖1 - (s : ℂ) ^ 2‖ := by
        have heq : 1 - (s : ℂ) ^ 2 = (((1 - s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [heq, norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hs.1, hs.2])]
        nlinarith [hs.1, hs.2]
      have hden_pos : 0 < ‖1 - (s : ℂ) ^ 2‖ := by linarith
      have hd2_eq : deriv (deriv D) (s : ℂ) =
          (2 * (s : ℂ) * deriv D (s : ℂ) -
            (ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)) * D (s : ℂ)) / (1 - (s : ℂ) ^ 2) := by
        rw [eq_div_iff (norm_pos_iff.mp hden_pos)]
        linear_combination hode (s : ℂ) hmem
      have h1_le : ‖D (s : ℂ)‖ ≤ ‖g s‖ := le_max_left _ _
      have h2_le : ‖deriv D (s : ℂ)‖ ≤ ‖g s‖ := le_max_right _ _
      have hs_norm : ‖(s : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2.le
      have hinv_le : ‖(1 - (s : ℂ) ^ 2)⁻¹‖ ≤ 4 / 3 := by
        rw [norm_inv, inv_le_comm₀ hden_pos (by norm_num)]; linarith
      have hfac_le : ‖ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)‖ ≤
          ‖ν * (ν + 1)‖ + ‖μ ^ 2‖ * (4 / 3) := by
        calc ‖ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)‖
            ≤ ‖ν * (ν + 1)‖ + ‖μ ^ 2 / (1 - (s : ℂ) ^ 2)‖ := norm_sub_le _ _
          _ = ‖ν * (ν + 1)‖ + ‖μ ^ 2‖ * ‖(1 - (s : ℂ) ^ 2)⁻¹‖ := by
              rw [div_eq_mul_inv, norm_mul (μ ^ 2)]
          _ ≤ ‖ν * (ν + 1)‖ + ‖μ ^ 2‖ * (4 / 3) := by gcongr
      have hnum_le :
          ‖2 * (s : ℂ) * deriv D (s : ℂ) -
              (ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)) * D (s : ℂ)‖ ≤
            (1 + (‖ν * (ν + 1)‖ + (4 / 3) * ‖μ ^ 2‖)) * ‖g s‖ := by
        calc ‖2 * (s : ℂ) * deriv D (s : ℂ) -
              (ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)) * D (s : ℂ)‖
            ≤ ‖2 * (s : ℂ) * deriv D (s : ℂ)‖ +
                ‖(ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)) * D (s : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 * (1 / 2) * ‖g s‖ + (‖ν * (ν + 1)‖ + ‖μ ^ 2‖ * (4 / 3)) * ‖g s‖ := by
              refine add_le_add ?_ ?_
              · rw [norm_mul, norm_mul, Complex.norm_ofNat]; gcongr
              · rw [norm_mul]; exact mul_le_mul hfac_le h1_le (norm_nonneg _) (by positivity)
          _ = (1 + (‖ν * (ν + 1)‖ + (4 / 3) * ‖μ ^ 2‖)) * ‖g s‖ := by ring
      have hd2_le : ‖deriv (deriv D) (s : ℂ)‖ ≤ K * ‖g s‖ := by
        rw [hd2_eq, div_eq_mul_inv, norm_mul]
        calc ‖2 * (s : ℂ) * deriv D (s : ℂ) -
              (ν * (ν + 1) - μ ^ 2 / (1 - (s : ℂ) ^ 2)) * D (s : ℂ)‖ * ‖(1 - (s : ℂ) ^ 2)⁻¹‖
            ≤ ((1 + (‖ν * (ν + 1)‖ + (4 / 3) * ‖μ ^ 2‖)) * ‖g s‖) * (4 / 3) :=
              mul_le_mul hnum_le hinv_le (norm_nonneg _) (by positivity)
          _ ≤ K * ‖g s‖ := by
              have hK1 : 4 / 3 + (4 / 3) * (‖ν * (ν + 1)‖ + (4 / 3) * ‖μ ^ 2‖) ≤ K := by
                dsimp only [K]; linarith
              nlinarith [norm_nonneg (g s)]
      rw [Prod.norm_def, max_le_iff]
      refine ⟨h2_le.trans ?_, hd2_le⟩
      have hK_pos : 0 ≤ (4 / 3 : ℝ) * (‖ν * (ν + 1)‖ + (4 / 3) * ‖μ ^ 2‖) := by positivity
      have hK1 : (1 : ℝ) ≤ K := by dsimp only [K]; linarith
      nlinarith [norm_nonneg (g s)]
    have hg0 : g 0 = 0 := by dsimp only [g]; simp [hD0, hD'0]
    exact congrArg Prod.fst (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      hg0 hbound t ht)
  refine hD_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isConnected_ferrersDomain.isPreconnected zero_mem_ferrersDomain ?_
  let z : ℕ → ℂ := fun n ↦ (((1 / ((n : ℝ) + 3) : ℝ)) : ℂ)
  have hz_tendsto : Tendsto z atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ofReal_ne_zero.mpr (by positivity)⟩
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 3) : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring
    exact continuous_ofReal.continuousAt.tendsto.comp h0
  refine hz_tendsto.frequently
    (Filter.Eventually.frequently (f := atTop) (Eventually.of_forall fun k : ℕ ↦ ?_))
  exact hhalf_zero _ ⟨by positivity, by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩

/-- **Cut-plane Gaussian hypergeometric representation of $\mathsf{P}_\nu^\mu(x)$**
(Volkmer, 2021, Theorem 1): for all
$x \in \mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$ and all $\nu, \mu \in \mathbb{C}$
with $\nu + \mu \notin -\{1, 2, 3, \dots\}$,
$$\mathsf{P}_\nu^\mu(x) = \frac{2^\mu}{i\sqrt{\pi}}\,(1 - x^2)^{\mu / 2}\,\Gamma(\nu + \mu + 1)
  \left(
    u^{\nu + \mu + 1}\,\mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2}, \nu + \mu + 1;\,
      \nu + \frac{3}{2};\, \frac{u}{v}\right)
    - v^{\nu + \mu + 1}\,\mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2}, \nu + \mu + 1;\,
      \nu + \frac{3}{2};\, \frac{v}{u}\right)
  \right),$$
where $u = x + i(1 - x^2)^{1/2}$ and $v = x - i(1 - x^2)^{1/2} = u^{-1}$. -/
theorem ferrersP_eq_cutHypergeometric {ν μ x : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) (hx : x ∈ ferrersDomain) :
    ferrersP ν μ x =
      ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
        (1 - x ^ 2) ^ (μ / 2) * Gamma (ν + μ + 1) *
        ((ferrersU x) ^ (ν + μ + 1) *
          regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
            (ferrersU x / ferrersV x) -
         (ferrersV x) ^ (ν + μ + 1) *
          regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
            (ferrersV x / ferrersU x)) := by
  let C : ℂ := ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
    Gamma (ν + μ + 1)
  let B₁ : ℂ → ℂ := ferrersHypergeomBranch 1 ν μ
  let B₂ : ℂ → ℂ := ferrersHypergeomBranch (-1) ν μ
  have hB₁_an : AnalyticOnNhd ℂ B₁ ferrersDomain :=
    analyticOnNhd_ferrersHypergeomBranch (σ := 1) (by norm_num) ν μ
  have hB₂_an : AnalyticOnNhd ℂ B₂ ferrersDomain :=
    analyticOnNhd_ferrersHypergeomBranch (σ := -1) (by norm_num) ν μ
  have hdiff_an : AnalyticOnNhd ℂ (B₁ - B₂) ferrersDomain := hB₁_an.sub hB₂_an
  have heq : ferrersHypergeomRep ν μ = fun t ↦ C * (B₁ - B₂) t :=
    funext (ferrersHypergeomRep_eq_sub_branch ν μ)
  have hR_an : AnalyticOnNhd ℂ (ferrersHypergeomRep ν μ) ferrersDomain := by
    rw [heq]; exact analyticOnNhd_const.mul hdiff_an
  let D : ℂ → ℂ := fun w ↦ ferrersHypergeomRep ν μ w - ferrersP ν μ w
  have hD_an : AnalyticOnNhd ℂ D ferrersDomain := hR_an.sub (analyticOnNhd_ferrersP ν μ)
  have hD0 : D 0 = 0 := sub_eq_zero.mpr (ferrersHypergeomRep_at_zero hνμ)
  have hD'0 : deriv D 0 = 0 := by
    have hdR : DifferentiableAt ℂ (ferrersHypergeomRep ν μ) 0 :=
      (hR_an 0 zero_mem_ferrersDomain).differentiableAt
    have hdP : DifferentiableAt ℂ (ferrersP ν μ) 0 :=
      (analyticOnNhd_ferrersP ν μ 0 zero_mem_ferrersDomain).differentiableAt
    change deriv (ferrersHypergeomRep ν μ - ferrersP ν μ) 0 = 0
    rw [deriv_sub hdR hdP, deriv_ferrersHypergeomRep_at_zero hνμ, sub_self]
  have hR_ode : ∀ w ∈ ferrersDomain,
      (1 - w ^ 2) * deriv (deriv (ferrersHypergeomRep ν μ)) w -
        2 * w * deriv (ferrersHypergeomRep ν μ) w +
        (ν * (ν + 1) - μ ^ 2 / (1 - w ^ 2)) * ferrersHypergeomRep ν μ w = 0 := by
    intro w hw
    have hd1 : deriv (ferrersHypergeomRep ν μ) w = C * (deriv B₁ w - deriv B₂ w) := by
      rw [heq, deriv_const_mul C (hdiff_an w hw).differentiableAt,
        deriv_sub (hB₁_an w hw).differentiableAt (hB₂_an w hw).differentiableAt]
    have hev : deriv (ferrersHypergeomRep ν μ) =ᶠ[𝓝 w] fun t ↦ C * deriv (B₁ - B₂) t := by
      filter_upwards [isOpen_ferrersDomain.mem_nhds hw] with t ht
      rw [heq, deriv_const_mul C (hdiff_an t ht).differentiableAt]
    have hd2 : deriv (deriv (ferrersHypergeomRep ν μ)) w =
        C * (deriv (deriv B₁) w - deriv (deriv B₂) w) := by
      rw [Filter.EventuallyEq.deriv_eq hev,
        deriv_const_mul C (hdiff_an.deriv w hw).differentiableAt]
      have hev_sub : deriv (B₁ - B₂) =ᶠ[𝓝 w] deriv B₁ - deriv B₂ := by
        filter_upwards [isOpen_ferrersDomain.mem_nhds hw] with t ht
        exact deriv_sub (hB₁_an t ht).differentiableAt (hB₂_an t ht).differentiableAt
      rw [Filter.EventuallyEq.deriv_eq hev_sub,
        deriv_sub (hB₁_an.deriv w hw).differentiableAt (hB₂_an.deriv w hw).differentiableAt]
    rw [hd1, hd2, heq]
    dsimp only [Pi.sub_apply]
    linear_combination C * ferrersHypergeomBranch_ode (σ := 1) (by norm_num) ν μ hw -
      C * ferrersHypergeomBranch_ode (σ := -1) (by norm_num) ν μ hw
  have hD_ode : ∀ w ∈ ferrersDomain,
      (1 - w ^ 2) * deriv (deriv D) w - 2 * w * deriv D w +
        (ν * (ν + 1) - μ ^ 2 / (1 - w ^ 2)) * D w = 0 := by
    intro w hw
    have hdR1 : DifferentiableAt ℂ (ferrersHypergeomRep ν μ) w := (hR_an w hw).differentiableAt
    have hdP1 : DifferentiableAt ℂ (ferrersP ν μ) w :=
      (analyticOnNhd_ferrersP ν μ w hw).differentiableAt
    have hdR2 : DifferentiableAt ℂ (deriv (ferrersHypergeomRep ν μ)) w :=
      (hR_an.deriv w hw).differentiableAt
    have hdP2 : DifferentiableAt ℂ (deriv (ferrersP ν μ)) w :=
      ((analyticOnNhd_ferrersP ν μ).deriv w hw).differentiableAt
    have hev : deriv D =ᶠ[𝓝 w] deriv (ferrersHypergeomRep ν μ) - deriv (ferrersP ν μ) := by
      filter_upwards [isOpen_ferrersDomain.mem_nhds hw] with t ht
      exact deriv_sub ((hR_an t ht).differentiableAt)
        ((analyticOnNhd_ferrersP ν μ t ht).differentiableAt)
    have hd1 : deriv D w = deriv (ferrersHypergeomRep ν μ) w - deriv (ferrersP ν μ) w :=
      deriv_sub hdR1 hdP1
    have hd2 : deriv (deriv D) w =
        deriv (deriv (ferrersHypergeomRep ν μ)) w - deriv (deriv (ferrersP ν μ)) w := by
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_sub hdR2 hdP2]
    rw [hd1, hd2]
    dsimp only [D]
    linear_combination hR_ode w hw - ferrersP_ode ν μ hw
  exact (sub_eq_zero.mp (eqOn_zero_ferrersDomain_of_ode hD_an hD0 hD'0 hD_ode hx)).symm

/-! ### 3. Trigonometric Specialization and Fourier Sine Series Expansion -/

/-- **Trigonometric hypergeometric representation of $\mathsf{P}_\nu^\mu(\cos\theta)$**
(Volkmer, 2021, Equation (1)): for $\theta \in \mathbb{C}$ with
$\mathrm{Re}(\theta) \in (0, \pi)$ and $\nu, \mu \in \mathbb{C}$ with
$\nu + \mu \notin -\{1, 2, 3, \dots\}$,
$$\mathsf{P}_\nu^\mu(\cos\theta) = \frac{2^\mu}{i\sqrt{\pi}}\,(\sin\theta)^\mu\,
  \Gamma(\nu + \mu + 1) \left(
    e^{i(\nu + \mu + 1)\theta}\,\mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2},
      \nu + \mu + 1;\, \nu + \frac{3}{2};\, e^{2i\theta}\right)
    - e^{-i(\nu + \mu + 1)\theta}\,\mathbf{F}_{\mathrm{cut}}\!\left(\mu + \frac{1}{2},
      \nu + \mu + 1;\, \nu + \frac{3}{2};\, e^{-2i\theta}\right)
  \right).$$ -/
theorem ferrersP_cos_eq_cutHypergeometric {ν μ θ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) (hθ : θ.re ∈ Set.Ioo 0 π) :
    ferrersP ν μ (Complex.cos θ) =
      ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
        (Complex.sin θ) ^ μ * Gamma (ν + μ + 1) *
        (Complex.exp (Complex.I * (ν + μ + 1) * θ) *
          regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
            (Complex.exp (2 * Complex.I * θ)) -
         Complex.exp (-Complex.I * (ν + μ + 1) * θ) *
          regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
            (Complex.exp (-2 * Complex.I * θ))) := by
  rw [ferrersP_eq_cutHypergeometric hνμ (cos_mem_ferrersDomain hθ),
    one_sub_cos_sq_cpow hθ μ, ferrersU_cos_cpow hθ (ν + μ + 1),
    ferrersV_cos_cpow hθ (ν + μ + 1), ferrersU_div_ferrersV_eq_sq,
    ferrersV_div_ferrersU_eq_sq, ferrersU_cos hθ, ferrersV_cos hθ,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have ha1 : Complex.I * (ν + μ + 1) * θ = θ * Complex.I * (ν + μ + 1) := by ring
  have ha2 : -Complex.I * (ν + μ + 1) * θ = -(θ * Complex.I) * (ν + μ + 1) := by ring
  have hb1 : 2 * Complex.I * θ = (2 : ℕ) * (Complex.I * θ) := by push_cast; ring
  have hb2 : -2 * Complex.I * θ = (2 : ℕ) * (-Complex.I * θ) := by push_cast; ring
  rw [ha1, ha2, hb1, hb2]

/-- Real-angle trigonometric hypergeometric representation of
`ferrersP ν μ (Real.cos θ)` for $\theta \in (0, \pi) \subset \mathbb{R}$. -/
theorem ferrersP_ofReal_cos_eq_cutHypergeometric {ν μ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ferrersP ν μ (Real.cos θ) =
      ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
        (Complex.sin θ) ^ μ * Gamma (ν + μ + 1) *
        (Complex.exp (Complex.I * (ν + μ + 1) * θ) *
          regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
            (Complex.exp (2 * Complex.I * θ)) -
         Complex.exp (-Complex.I * (ν + μ + 1) * θ) *
          regularizedGaussHGFunCut (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)
            (Complex.exp (-2 * Complex.I * θ))) := by
  rw [Complex.ofReal_cos]
  exact ferrersP_cos_eq_cutHypergeometric hνμ (by simpa using hθ)

private lemma norm_exp_two_mul_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show 2 * Complex.I * (θ : ℂ) = (((2 * θ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_two_mul_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-2 * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -2 * Complex.I * (θ : ℂ) = (((-2 * θ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_mul_I_mul_ofReal_ne_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Complex.exp (2 * Complex.I * (θ : ℂ)) ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him : 2 * θ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn; simpa [mul_im] using this
  have hzn : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by nlinarith [hθ.1, Real.pi_pos])
  have hzn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by nlinarith [hθ.2, Real.pi_pos])
  omega

private lemma exp_neg_two_mul_I_mul_ofReal_ne_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Complex.exp (-2 * Complex.I * (θ : ℂ)) ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him : -2 * θ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn; simpa [mul_im] using this
  have hzn : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by nlinarith [hθ.1, Real.pi_pos])
  have hzn1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by nlinarith [hθ.2, Real.pi_pos])
  omega

private lemma gamma_mul_ascPochhammer_eval (z : ℂ) (k : ℕ)
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Gamma z * (ascPochhammer ℂ k).eval z = Gamma (z + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hzk : z + (k : ℂ) ≠ 0 := fun h0 ↦ hz k (by linear_combination h0)
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc,
        Gamma_add_one _ hzk]
      ring

private lemma fourier_term_eq_difference {ν μ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) (θ : ℝ) (k : ℕ) :
    ((2 : ℂ) ^ (μ + 1) / Complex.ofReal (Real.sqrt Real.pi)) * (Complex.sin θ) ^ μ *
      ((Gamma (ν + μ + (k : ℂ) + 1) / Gamma (ν + (k : ℂ) + 3 / 2)) *
        (((ascPochhammer ℂ k).eval (μ + 1 / 2)) / (k ! : ℂ)) *
        Complex.sin ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ))) =
    ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
      (Complex.sin θ) ^ μ * Gamma (ν + μ + 1) *
      (Complex.exp (Complex.I * (ν + μ + 1) * θ) *
          ((regularizedGaussHGFunSeries (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)).coeff k *
            (Complex.exp (2 * Complex.I * θ)) ^ k) -
       Complex.exp (-Complex.I * (ν + μ + 1) * θ) *
          ((regularizedGaussHGFunSeries (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)).coeff k *
            (Complex.exp (-2 * Complex.I * θ)) ^ k)) := by
  have hpoch : Gamma (ν + μ + 1) * (ascPochhammer ℂ k).eval (ν + μ + 1) =
      Gamma (ν + μ + (k : ℂ) + 1) := by
    rw [gamma_mul_ascPochhammer_eval (ν + μ + 1) k fun m hm ↦
      hνμ m (by push_cast at hm ⊢; linear_combination hm)]
    congr 1; ring
  have hcoeff :
      Gamma (ν + μ + 1) *
          (regularizedGaussHGFunSeries (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)).coeff k =
        (Gamma (ν + μ + (k : ℂ) + 1) / Gamma (ν + (k : ℂ) + 3 / 2)) *
          (((ascPochhammer ℂ k).eval (μ + 1 / 2)) / (k ! : ℂ)) := by
    rw [coeff_regularizedGaussHGFunSeries, ← mul_div_assoc, mul_left_comm, hpoch,
      show ν + 3 / 2 + (k : ℂ) = ν + (k : ℂ) + 3 / 2 by ring]
    ring
  have hsin :
      Complex.exp (Complex.I * (ν + μ + 1) * θ) * (Complex.exp (2 * Complex.I * θ)) ^ k -
        Complex.exp (-Complex.I * (ν + μ + 1) * θ) * (Complex.exp (-2 * Complex.I * θ)) ^ k =
      2 * Complex.I * Complex.sin ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    have he1 : Complex.I * (ν + μ + 1) * (θ : ℂ) + (k : ℂ) * (2 * Complex.I * (θ : ℂ)) =
        ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ)) * Complex.I := by ring
    have he2 : -Complex.I * (ν + μ + 1) * (θ : ℂ) + (k : ℂ) * (-2 * Complex.I * (θ : ℂ)) =
        (-((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ))) * Complex.I := by ring
    rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have h2pow : (2 : ℂ) ^ (μ + 1) = (2 : ℂ) ^ μ * 2 := by
    rw [cpow_add _ _ two_ne_zero, cpow_one]
  calc ((2 : ℂ) ^ (μ + 1) / Complex.ofReal (Real.sqrt Real.pi)) * (Complex.sin θ) ^ μ *
        ((Gamma (ν + μ + (k : ℂ) + 1) / Gamma (ν + (k : ℂ) + 3 / 2)) *
          (((ascPochhammer ℂ k).eval (μ + 1 / 2)) / (k ! : ℂ)) *
          Complex.sin ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ)))
      = ((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
          (Complex.sin θ) ^ μ *
          (Gamma (ν + μ + 1) *
            (regularizedGaussHGFunSeries (μ + 1 / 2) (ν + μ + 1) (ν + 3 / 2)).coeff k) *
          (2 * Complex.I * Complex.sin ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ))) := by
        rw [hcoeff, h2pow]; field_simp [Complex.I_ne_zero]
    _ = _ := by rw [← hsin]; ring

/-- **Fourier sine series expansion of $\mathsf{P}_\nu^\mu(\cos\theta)$** (DLMF §14.13.1;
Volkmer, 2021, Equation (2) and Theorem 2(a)–(b)): for $\theta \in (0, \pi)$,
$\nu, \mu \in \mathbb{C}$ with $\nu + \mu \notin -\{1, 2, 3, \dots\}$, and
$\mathrm{Re}(\mu) < 1 / 2$, the partial sums of the Fourier sine series converge to
$\mathsf{P}_\nu^\mu(\cos\theta)$. -/
theorem tendsto_sum_ferrersP_cos_fourier {ν μ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (hμ : μ.re < 1 / 2) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ((2 : ℂ) ^ (μ + 1) / Complex.ofReal (Real.sqrt Real.pi)) * (Complex.sin θ) ^ μ *
          ((Gamma (ν + μ + (k : ℂ) + 1) / Gamma (ν + (k : ℂ) + 3 / 2)) *
            (((ascPochhammer ℂ k).eval (μ + 1 / 2)) / (k ! : ℂ)) *
            Complex.sin ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ))))
      Filter.atTop (nhds (ferrersP ν μ (Real.cos θ))) := by
  have hre : -1 < ((ν + 3 / 2) - (μ + 1 / 2) - (ν + μ + 1)).re := by
    rw [show (ν + 3 / 2) - (μ + 1 / 2) - (ν + μ + 1) = -2 * μ by ring]
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  have h1 := (tendsto_sum_regularizedGaussHGFunCut_of_unit_circle
    (norm_exp_two_mul_I_mul_ofReal θ) (exp_two_mul_I_mul_ofReal_ne_one hθ) hre).const_mul
    (Complex.exp (Complex.I * (ν + μ + 1) * θ))
  have h2 := (tendsto_sum_regularizedGaussHGFunCut_of_unit_circle
    (norm_exp_neg_two_mul_I_mul_ofReal θ) (exp_neg_two_mul_I_mul_ofReal_ne_one hθ) hre).const_mul
    (Complex.exp (-Complex.I * (ν + μ + 1) * θ))
  have hcomb := (h1.sub h2).const_mul
    (((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
      (Complex.sin θ) ^ μ * Gamma (ν + μ + 1))
  rw [← ferrersP_ofReal_cos_eq_cutHypergeometric hνμ hθ] at hcomb
  refine hcomb.congr fun N ↦ ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (fourier_term_eq_difference hνμ θ k).symm

/-- **Unconditional `HasSum` Fourier sine series expansion of $\mathsf{P}_\nu^\mu(\cos\theta)$**
(Volkmer, 2021, Equation (2) and Theorem 2(a)): for $\theta \in (0, \pi)$,
$\nu, \mu \in \mathbb{C}$ with $\nu + \mu \notin -\{1, 2, 3, \dots\}$, and $\mathrm{Re}(\mu) < 0$,
the Fourier sine series sums unconditionally (`HasSum`) to $\mathsf{P}_\nu^\mu(\cos\theta)$. -/
theorem hasSum_ferrersP_cos_fourier {ν μ : ℂ}
    (hνμ : ∀ n : ℕ, ν + μ ≠ -((n + 1 : ℕ) : ℂ)) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (hμ : μ.re < 0) :
    HasSum
      (fun k : ℕ ↦
        ((2 : ℂ) ^ (μ + 1) / Complex.ofReal (Real.sqrt Real.pi)) * (Complex.sin θ) ^ μ *
          ((Gamma (ν + μ + (k : ℂ) + 1) / Gamma (ν + (k : ℂ) + 3 / 2)) *
            (((ascPochhammer ℂ k).eval (μ + 1 / 2)) / (k ! : ℂ)) *
            Complex.sin ((ν + μ + 2 * (k : ℂ) + 1) * (θ : ℂ))))
      (ferrersP ν μ (Real.cos θ)) := by
  have hre : 0 < ((ν + 3 / 2) - (μ + 1 / 2) - (ν + μ + 1)).re := by
    rw [show (ν + 3 / 2) - (μ + 1 / 2) - (ν + μ + 1) = -2 * μ by ring]
    simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  have h1 := (hasSum_regularizedGaussHGFunCut_of_unit_circle
    (norm_exp_two_mul_I_mul_ofReal θ) (exp_two_mul_I_mul_ofReal_ne_one hθ) hre).mul_left
    (Complex.exp (Complex.I * (ν + μ + 1) * θ))
  have h2 := (hasSum_regularizedGaussHGFunCut_of_unit_circle
    (norm_exp_neg_two_mul_I_mul_ofReal θ) (exp_neg_two_mul_I_mul_ofReal_ne_one hθ) hre).mul_left
    (Complex.exp (-Complex.I * (ν + μ + 1) * θ))
  have hcomb := (h1.sub h2).mul_left
    (((2 : ℂ) ^ μ / (Complex.I * Complex.ofReal (Real.sqrt Real.pi))) *
      (Complex.sin θ) ^ μ * Gamma (ν + μ + 1))
  rw [← ferrersP_ofReal_cos_eq_cutHypergeometric hνμ hθ] at hcomb
  exact hcomb.congr_fun fun k ↦ fourier_term_eq_difference hνμ θ k

end PaperLib.Complex

end
