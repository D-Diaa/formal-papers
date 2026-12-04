/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Pointwise Comparison Between Heat Kernel Averages and the Hardy–Littlewood Maximal Function

On `E = EuclideanSpace ℝ (Fin n)`, the Gauss–Weierstrass heat kernel
`K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))` and the centred Hardy–Littlewood maximal function
`M g(x) = ⨆ r > 0, ⨍⁻ y in B(x, r), ‖g y‖ₑ` control each other pointwise up to dimensional
constants:

* **Lower bound on heat averages by `M g`**: for every `r > 0`, setting `t = r²` gives
  `K_{r²}(x - y) ≥ (4π)^(-n/2) e^(-1/4) r^(-n)` on `B(x, r)`, whence
  `M g(x) ≤ C_n ⨆ t > 0, ∫⁻ y, K_t(x - y) g(y) dy`.
* **Upper bound on heat convolutions by `M g`**: decomposing `ℝⁿ` into the parabolic ball
  `B(x, √t)` and dyadic annuli `B(x, 2^(k+1) √t) \ B(x, 2^k √t)` yields
  `∫⁻ y, K_t(x - y) g(y) dy ≤ C'_n M g(x)` uniformly in `t > 0`, together with the corresponding
  `ℝ`-valued Bochner integral estimate for nonnegative integrable functions.
* **Parabolic spatial Lipschitz bound**: for `‖x - z‖ ≤ √t`, the mean value theorem and the
  first-order Gaussian gradient estimate give
  `|K_t(x - y) - K_t(z - y)| ≤ C''_n (‖x - z‖ / √t) K_{4t}(x - y)`.
* **Logarithmic time derivative kernel**: `K̃_s(x) = s ∂_s K_s(x) = (-n/2 + ‖x‖²/(4s)) K_s(x)`
  satisfies `∂_s K_s(x) = K̃_s(x) / s`, has vanishing integral `∫ K̃_s = 0` for `s > 0` (via
  `K̃_s = s Δ K_s` and the vanishing integral of `D² K_s`), obeys the Gaussian bound
  `|K̃_s(x)| ≤ C'''_n K_{2s}(x)`, and satisfies the spatial difference bound
  `|K̃_s(x - y) - K̃_s(z - y)| ≤ C''''_n (‖x - z‖ / √s) K_{4s}(x - y)` for `‖x - z‖ ≤ √s`.

## Main declarations

* `MeasureTheory.maximalFunction_le_mul_iSup_heatKernel`: pointwise domination of the centred
  Hardy–Littlewood maximal function by the supremum over `t > 0` of heat kernel averages.
* `MeasureTheory.exists_lintegral_heatKernel_mul_le_mul_maximalFunction`: uniform pointwise
  domination of heat kernel Lebesgue integrals by the Hardy–Littlewood maximal function.
* `MeasureTheory.exists_ofReal_heatKernel_integral_le_mul_maximalFunction`,
  `MeasureTheory.exists_heatKernel_integral_le_mul_maximalFunction`: `ℝ`-valued Bochner integral
  forms of the heat kernel domination by the maximal function.
* `MeasureTheory.exists_abs_heatKernel_sub_le`: spatial difference bound for `K_t` on parabolic
  balls `‖x - z‖ ≤ √t`.
* `MeasureTheory.heatKernelTimeDeriv`, `MeasureTheory.heatKernelTimeDeriv_def`,
  `MeasureTheory.heatKernelTimeDeriv_neg`, `MeasureTheory.heatKernelTimeDeriv_zero`: the
  logarithmic time derivative kernel `s ∂_s K_s(x)` and its basic evaluation properties.
* `MeasureTheory.hasDerivAt_mul_heatKernel`: `HasDerivAt (fun τ ↦ K_τ(x)) (K̃_s(x) / s) s`.
* `MeasureTheory.heatKernelTimeDeriv_eq_mul_laplacian`,
  `MeasureTheory.integrable_heatKernelTimeDeriv`,
  `MeasureTheory.integral_heatKernelTimeDeriv_eq_zero`: integrability and cancellation
  `∫ K̃_s = 0` for `s > 0`.
* `MeasureTheory.exists_abs_heatKernelTimeDeriv_le`: scale-invariant Gaussian pointwise bound
  `|K̃_s(x)| ≤ C K_{2s}(x)`.
* `MeasureTheory.exists_abs_heatKernelTimeDeriv_sub_le`: spatial difference bound for `K̃_s` on
  parabolic balls `‖x - z‖ ≤ √s`.
-/

public section

noncomputable section

namespace MeasureTheory

open InnerProductSpace Laplacian Metric Real Set
open scoped ENNReal NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section MaximalComparison

/-- On `EuclideanSpace ℝ (Fin n)`, the volume of `ball x r` for `r > 0` equals
`ENNReal.ofReal (r ^ n * ω_n)` where `ω_n = (volume (ball (0 : Euc n) 1)).toReal > 0`. -/
private theorem volume_ball_euc_eq {n : ℕ} (x : Euc n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) =
      ENNReal.ofReal (r ^ n * ENNReal.toReal (volume (ball (0 : Euc n) 1))) := by
  have hfin : volume (ball (0 : Euc n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr.le n), ENNReal.ofReal_toReal hfin]

/-- Positivity of the real unit-ball volume `ω_n` on `EuclideanSpace ℝ (Fin n)`. -/
private theorem toReal_volume_unit_ball_pos (n : ℕ) :
    0 < ENNReal.toReal (volume (ball (0 : Euc n) 1)) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Lower bound for `TauCeti.heatKernel (r ^ 2) (x - y)` when `y ∈ Metric.ball x r` and `r > 0`. -/
private theorem lower_bound_heatKernel_sq_on_ball {n : ℕ} {x y : Euc n} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ ball x r) :
    ((4 * π) ^ ((n : ℝ) / 2) * exp (1 / 4))⁻¹ * (r ^ n)⁻¹ ≤
      TauCeti.heatKernel (r ^ 2) (x - y) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdist : ‖x - y‖ ≤ r := by
    rw [← dist_eq_norm, dist_comm]
    exact (mem_ball.mp hy).le
  have hexp_arg : -(1 / 4 : ℝ) ≤ -‖x - y‖ ^ 2 / (4 * r ^ 2) := by
    have hsq : ‖x - y‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (x - y)]
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    linarith
  have hexp : (exp (1 / 4))⁻¹ ≤ exp (-‖x - y‖ ^ 2 / (4 * r ^ 2)) := by
    rw [← exp_neg]
    exact exp_le_exp.mpr hexp_arg
  have hpref : ((4 * π) ^ ((n : ℝ) / 2))⁻¹ * (r ^ n)⁻¹ =
      (4 * π * r ^ 2) ^ (-(n : ℝ) / 2) := by
    have h1 : ((4 * π) ^ ((n : ℝ) / 2))⁻¹ = (4 * π) ^ (-(n : ℝ) / 2) := by
      rw [neg_div, rpow_neg (by positivity)]
    have h2 : (r ^ n)⁻¹ = (r ^ 2) ^ (-(n : ℝ) / 2) := by
      rw [← rpow_natCast r n, ← rpow_neg hr.le, ← rpow_natCast r 2, ← rpow_mul hr.le]
      congr 1
      ring
    rw [h1, h2, mul_rpow (by positivity) hr2.le]
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, mul_inv, mul_right_comm, hpref]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Pointwise domination of the Hardy–Littlewood maximal function by heat kernel averages.**
On `EuclideanSpace ℝ (Fin n)`, the centred Hardy–Littlewood maximal function `M g(x)` of a
nonnegative extended-real function `g` is bounded by a dimensional constant times
`⨆ t > 0, ∫⁻ y, ENNReal.ofReal (K_t(x - y)) * g y`. -/
theorem maximalFunction_le_mul_iSup_heatKernel {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.maximalFunction volume g x ≤
      ENNReal.ofReal ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.exp (1 / 4) /
        (ENNReal.toReal (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))) *
        ⨆ (t : ℝ) (_ : 0 < t), ∫⁻ y, ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y := by
  set ω : ℝ := ENNReal.toReal (volume (ball (0 : Euc n) 1))
  have hω : 0 < ω := toReal_volume_unit_ball_pos n
  set C : ℝ := (4 * π) ^ ((n : ℝ) / 2) * exp (1 / 4) / ω
  have hC : 0 < C := by positivity
  refine TauCeti.maximalFunction_le fun r hr ↦ ?_
  set t : ℝ := r ^ 2
  have ht : 0 < t := sq_pos_of_pos hr
  have hvol : volume (ball x r) = ENNReal.ofReal (r ^ n * ω) := volume_ball_euc_eq x hr
  have hvol_inv : (volume (ball x r))⁻¹ = ENNReal.ofReal ((r ^ n * ω)⁻¹) := by
    rw [hvol, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hpt : ∀ y ∈ ball x r,
      (volume (ball x r))⁻¹ * ‖g y‖ₑ ≤
        ENNReal.ofReal C * (ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y) := by
    intro y hy
    rw [eNorm_eq_self, hvol_inv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hlb := lower_bound_heatKernel_sq_on_ball hr hy
    have hrew : (r ^ n * ω)⁻¹ = C * (((4 * π) ^ ((n : ℝ) / 2) * exp (1 / 4))⁻¹ * (r ^ n)⁻¹) := by
      simp only [C]
      field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hlb hC.le
  have hint_ball :
      ⨍⁻ y in ball x r, ‖g y‖ₑ ∂volume ≤
        ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
      ← lintegral_const_mul' _ _ (by simp [hvol_inv])]
    calc ∫⁻ y in ball x r, (volume (ball x r))⁻¹ * ‖g y‖ₑ
        ≤ ∫⁻ y in ball x r,
            ENNReal.ofReal C * (ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y) :=
          setLIntegral_mono' measurableSet_ball hpt
      _ ≤ ∫⁻ y, ENNReal.ofReal C * (ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine hint_ball.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact le_iSup₂ (f := fun s (_ : 0 < s) ↦
    ∫⁻ y, ENNReal.ofReal (TauCeti.heatKernel s (x - y)) * g y) t ht

/-- Dyadic annulus `B(x, 2^(k+1) r) \ B(x, 2^k r)` around `x`. -/
private def dyadicAnnulus {n : ℕ} (x : Euc n) (r : ℝ) (k : ℕ) : Set (Euc n) :=
  ball x (2 ^ (k + 1) * r) \ ball x (2 ^ k * r)

private theorem measurableSet_dyadicAnnulus {n : ℕ} (x : Euc n) (r : ℝ) (k : ℕ) :
    MeasurableSet (dyadicAnnulus x r k) :=
  measurableSet_ball.diff measurableSet_ball

private theorem disjoint_ball_dyadicAnnulus {n : ℕ} (x : Euc n) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Disjoint (ball x r) (dyadicAnnulus x r k) := by
  refine disjoint_left.mpr fun y hy1 hy2 ↦ hy2.2 ?_
  refine ball_subset_ball ?_ hy1
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  nlinarith

private theorem pairwise_disjoint_dyadicAnnulus {n : ℕ} (x : Euc n) {r : ℝ} (hr : 0 < r) :
    Pairwise fun i j ↦ Disjoint (dyadicAnnulus x r i) (dyadicAnnulus x r j) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this x hr hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine disjoint_left.mpr fun y hyi hyj ↦ ?_
  simp only [dyadicAnnulus, mem_sdiff] at hyi hyj
  refine hyj.2 (ball_subset_ball ?_ hyi.1)
  have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  exact mul_le_mul_of_nonneg_right hpow hr.le

private theorem union_ball_dyadicAnnulus {n : ℕ} (x : Euc n) {r : ℝ} (hr : 0 < r) :
    ball x r ∪ ⋃ k : ℕ, dyadicAnnulus x r k = univ := by
  ext y
  simp only [mem_union, mem_iUnion, mem_univ, iff_true]
  have hex : ∃ m : ℕ, y ∈ ball x (2 ^ m * r) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (dist y x / r)
    refine ⟨m, mem_ball.mpr ?_⟩
    have hm2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    have hmul : (m : ℝ) * r < (2 : ℝ) ^ m * r := mul_lt_mul_of_pos_right hm2 hr
    have h1 : dist y x ≤ (m : ℝ) * r := (div_le_iff₀ hr).mp hm
    linarith
  classical
  have hk := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, y ∉ ball x (2 ^ m * r) := fun m hm ↦ Nat.find_min hex hm
  generalize hfind : Nat.find hex = k at hk hmin
  rcases k with _ | m
  · left
    simpa using hk
  · right
    exact ⟨m, hk, hmin m (Nat.lt_succ_self m)⟩

/-- Upper bound for `TauCeti.heatKernel t (x - y)` on the `k`-th dyadic annulus at scale `√t`. -/
private theorem heatKernel_le_on_dyadicAnnulus {n : ℕ} {t : ℝ} (ht : 0 < t) {x y : Euc n} {k : ℕ}
    (hy : y ∈ dyadicAnnulus x (√t) k) :
    TauCeti.heatKernel t (x - y) ≤
      (4 * π * t) ^ (-(n : ℝ) / 2) * exp (-(4 : ℝ) ^ k / 4) := by
  have hnot : ¬ dist y x < 2 ^ k * √t := by simpa [mem_ball] using hy.2
  have hge : 2 ^ k * √t ≤ ‖x - y‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.mp hnot
  have hsq : (4 : ℝ) ^ k * t ≤ ‖x - y‖ ^ 2 := by
    have h1 : (2 ^ k * √t) ^ 2 ≤ ‖x - y‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have h2 : (2 ^ k * √t) ^ 2 = (4 : ℝ) ^ k * t := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_sqrt ht.le]
      norm_num
    linarith
  have hexp_arg : -‖x - y‖ ^ 2 / (4 * t) ≤ -(4 : ℝ) ^ k / 4 := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    have hrew : (4 : ℝ) ^ k / 4 = ((4 : ℝ) ^ k * t) / (4 * t) := by field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_arg) (by positivity)

/-- Scale-invariant identity `(4 * π * t) ^ (-n / 2) * (√t) ^ n = (4 * π) ^ (-n / 2)`
for `t > 0`. -/
private theorem rpow_mul_sqrt_pow_eq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (4 * π * t) ^ (-(n : ℝ) / 2) * (√t) ^ n = (4 * π) ^ (-(n : ℝ) / 2) := by
  have h1 : (√t) ^ n = t ^ ((n : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht.le]
    congr 1
    ring
  rw [mul_rpow (by positivity) ht.le, h1, mul_assoc, ← rpow_add ht]
  have hexp : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [hexp, rpow_zero, mul_one]

/-- The dyadic annulus weights `(4π)^(-n/2) ω_n (2^n)^(k+1) exp(-4^k / 4)` are summable over `k`. -/
private theorem summable_dyadicAnnulus_weight (n : ℕ) :
    Summable fun k : ℕ ↦
      (4 * π) ^ (-(n : ℝ) / 2) * ENNReal.toReal (volume (ball (0 : Euc n) 1)) *
        ((2 : ℝ) ^ n) ^ (k + 1) * exp (-(4 : ℝ) ^ k / 4) := by
  set C₀ : ℝ :=
    (4 * π) ^ (-(n : ℝ) / 2) * ENNReal.toReal (volume (ball (0 : Euc n) 1)) *
      (2 : ℝ) ^ n * ((n + 1).factorial * (4 : ℝ) ^ (n + 1))
  set q : ℝ := (2 : ℝ) ^ n / (4 : ℝ) ^ (n + 1)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    simp only [q]
    rw [div_lt_one (by positivity)]
    have hpow : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    rw [pow_succ']
    linarith
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left C₀)
  have hexp : exp (-(4 : ℝ) ^ k / 4) ≤
      ((n + 1).factorial * (4 : ℝ) ^ (n + 1)) * (((4 : ℝ) ^ (n + 1)) ^ k)⁻¹ := by
    have h0 : 0 ≤ (4 : ℝ) ^ k / 4 := by positivity
    have hfac := pow_div_factorial_le_exp ((4 : ℝ) ^ k / 4) h0 (n + 1)
    have hpos_fac : (0 : ℝ) < (n + 1).factorial := by positivity
    have hpos_den : (0 : ℝ) < ((4 : ℝ) ^ (n + 1)) ^ k := by positivity
    rw [div_pow, div_le_iff₀ hpos_fac, ← pow_mul, mul_comm k (n + 1), pow_mul,
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ (n + 1))] at hfac
    have hinv : (exp ((4 : ℝ) ^ k / 4))⁻¹ ≤
        ((n + 1).factorial * (4 : ℝ) ^ (n + 1)) * (((4 : ℝ) ^ (n + 1)) ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos_den, inv_mul_le_iff₀ (exp_pos _)]
      linarith
    have hneg : -(4 : ℝ) ^ k / 4 = -((4 : ℝ) ^ k / 4) := by ring
    rwa [hneg, exp_neg]
  calc (4 * π) ^ (-(n : ℝ) / 2) * ENNReal.toReal (volume (ball (0 : Euc n) 1)) *
        ((2 : ℝ) ^ n) ^ (k + 1) * exp (-(4 : ℝ) ^ k / 4)
      ≤ (4 * π) ^ (-(n : ℝ) / 2) * ENNReal.toReal (volume (ball (0 : Euc n) 1)) *
          ((2 : ℝ) ^ n) ^ (k + 1) *
          (((n + 1).factorial * (4 : ℝ) ^ (n + 1)) * (((4 : ℝ) ^ (n + 1)) ^ k)⁻¹) := by
        gcongr
    _ = C₀ * q ^ k := by
        simp only [C₀, q]
        field_simp
        rw [div_pow, mul_assoc _ (((4 : ℝ) ^ (n + 1)) ^ k),
          mul_div_cancel₀ _ (by positivity), pow_succ']
        ring

/-- **Pointwise domination of heat kernel convolution by the Hardy–Littlewood maximal function.**
For every dimension `n`, there exists `C > 0` independent of `t > 0`,
`g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞`, and `x : EuclideanSpace ℝ (Fin n)` such that
`∫⁻ y, ENNReal.ofReal (K_t(x - y)) * g y ≤ ENNReal.ofReal C * M g(x)`. -/
theorem exists_lintegral_heatKernel_mul_le_mul_maximalFunction (n : ℕ) :
    ∃ C > 0, ∀ (t : ℝ), 0 < t →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)),
        ∫⁻ y, ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y ≤
          ENNReal.ofReal C * TauCeti.maximalFunction volume g x := by
  set ω : ℝ := ENNReal.toReal (volume (ball (0 : Euc n) 1))
  have hω : 0 < ω := toReal_volume_unit_ball_pos n
  set b₀ : ℝ := (4 * π) ^ (-(n : ℝ) / 2) * ω
  set a : ℕ → ℝ := fun k ↦
    (4 * π) ^ (-(n : ℝ) / 2) * ω * ((2 : ℝ) ^ n) ^ (k + 1) * exp (-(4 : ℝ) ^ k / 4)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by positivity
  have ha_sum : Summable a := summable_dyadicAnnulus_weight n
  refine ⟨b₀ + ∑' k, a k, add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg ha_nonneg),
    fun t ht g x ↦ ?_⟩
  set r₀ : ℝ := √t
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ht
  set F : Euc n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * g y
  have hdecomp : ∫⁻ y, F y =
      (∫⁻ y in ball x r₀, F y) + ∑' k : ℕ, ∫⁻ y in dyadicAnnulus x r₀ k, F y := by
    rw [← setLIntegral_univ, ← union_ball_dyadicAnnulus x hr₀,
      lintegral_union (MeasurableSet.iUnion (measurableSet_dyadicAnnulus x r₀))
        (disjoint_iUnion_right.mpr (disjoint_ball_dyadicAnnulus x hr₀)),
      lintegral_iUnion (measurableSet_dyadicAnnulus x r₀) (pairwise_disjoint_dyadicAnnulus x hr₀)]
  have hball : ∫⁻ y in ball x r₀, F y ≤
      ENNReal.ofReal b₀ * TauCeti.maximalFunction volume g x := by
    have hK_le : ∀ y, ENNReal.ofReal (TauCeti.heatKernel t (x - y)) ≤
        ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2)) := fun y ↦
      ENNReal.ofReal_le_ofReal (by
        simpa only [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le ht (x - y))
    calc ∫⁻ y in ball x r₀, F y
        ≤ ∫⁻ y in ball x r₀, ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2)) * ‖g y‖ₑ := by
          refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
          rw [eNorm_eq_self]
          exact mul_le_mul_of_nonneg_right (hK_le y) zero_le
      _ = ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2)) * ∫⁻ y in ball x r₀, ‖g y‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2)) *
            (volume (ball x r₀) * TauCeti.maximalFunction volume g x) :=
          mul_le_mul_of_nonneg_left
            (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hr₀ measure_ball_lt_top.ne)
            zero_le
      _ = ENNReal.ofReal b₀ * TauCeti.maximalFunction volume g x := by
          rw [volume_ball_euc_eq x hr₀, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hrew : (4 * π * t) ^ (-(n : ℝ) / 2) * (r₀ ^ n * ω) =
              ((4 * π * t) ^ (-(n : ℝ) / 2) * (√t) ^ n) * ω := by
            simp only [r₀]; ring
          rw [hrew, rpow_mul_sqrt_pow_eq n ht]
  have hann : ∀ k : ℕ, ∫⁻ y in dyadicAnnulus x r₀ k, F y ≤
      ENNReal.ofReal (a k) * TauCeti.maximalFunction volume g x := by
    intro k
    have hrk : 0 < 2 ^ (k + 1) * r₀ := by positivity
    calc ∫⁻ y in dyadicAnnulus x r₀ k, F y
        ≤ ∫⁻ y in dyadicAnnulus x r₀ k,
            ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2) * exp (-(4 : ℝ) ^ k / 4)) * ‖g y‖ₑ := by
          refine setLIntegral_mono' (measurableSet_dyadicAnnulus x r₀ k) fun y hy ↦ ?_
          rw [eNorm_eq_self]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (heatKernel_le_on_dyadicAnnulus ht hy)) zero_le
      _ = ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2) * exp (-(4 : ℝ) ^ k / 4)) *
            ∫⁻ y in dyadicAnnulus x r₀ k, ‖g y‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2) * exp (-(4 : ℝ) ^ k / 4)) *
            ∫⁻ y in ball x (2 ^ (k + 1) * r₀), ‖g y‖ₑ :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set sdiff_subset) zero_le
      _ ≤ ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2) * exp (-(4 : ℝ) ^ k / 4)) *
            (volume (ball x (2 ^ (k + 1) * r₀)) * TauCeti.maximalFunction volume g x) :=
          mul_le_mul_of_nonneg_left
            (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hrk measure_ball_lt_top.ne)
            zero_le
      _ = ENNReal.ofReal (a k) * TauCeti.maximalFunction volume g x := by
          rw [volume_ball_euc_eq x hrk, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hrew : (4 * π * t) ^ (-(n : ℝ) / 2) * exp (-(4 : ℝ) ^ k / 4) *
              ((2 ^ (k + 1) * r₀) ^ n * ω) =
              ((4 * π * t) ^ (-(n : ℝ) / 2) * (√t) ^ n) * ω *
                ((2 : ℝ) ^ n) ^ (k + 1) * exp (-(4 : ℝ) ^ k / 4) := by
            simp only [r₀, mul_pow, ← pow_mul, mul_comm (k + 1) n]
            ring
          rw [hrew, rpow_mul_sqrt_pow_eq n ht]
  calc ∫⁻ y, F y
      = (∫⁻ y in ball x r₀, F y) + ∑' k : ℕ, ∫⁻ y in dyadicAnnulus x r₀ k, F y := hdecomp
    _ ≤ ENNReal.ofReal b₀ * TauCeti.maximalFunction volume g x +
          ∑' k : ℕ, ENNReal.ofReal (a k) * TauCeti.maximalFunction volume g x :=
        add_le_add hball (tsum_le_tsum hann)
    _ = ENNReal.ofReal b₀ * TauCeti.maximalFunction volume g x +
          (∑' k : ℕ, ENNReal.ofReal (a k)) * TauCeti.maximalFunction volume g x := by
        rw [ENNReal.tsum_mul_right]
    _ = (ENNReal.ofReal b₀ + ENNReal.ofReal (∑' k : ℕ, a k)) *
          TauCeti.maximalFunction volume g x := by
        rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_sum, add_mul]
    _ = ENNReal.ofReal (b₀ + ∑' k : ℕ, a k) * TauCeti.maximalFunction volume g x := by
        rw [ENNReal.ofReal_add (by positivity) (tsum_nonneg ha_nonneg)]

/-- Extended-real Bochner integral domination of heat kernel convolutions by the centred
Hardy–Littlewood maximal function for nonnegative integrable functions. -/
theorem exists_ofReal_heatKernel_integral_le_mul_maximalFunction (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ y, 0 ≤ g y) →
        ∀ {x : EuclideanSpace ℝ (Fin n)},
          Integrable (fun y ↦ TauCeti.heatKernel t (x - y) * g y) →
          ENNReal.ofReal (∫ y, TauCeti.heatKernel t (x - y) * g y) ≤
            ENNReal.ofReal C * TauCeti.maximalFunction volume g x := by
  obtain ⟨C, hC, hdom⟩ := exists_lintegral_heatKernel_mul_le_mul_maximalFunction n
  refine ⟨C, hC, fun {t} ht {g} hg {x} hint ↦ ?_⟩
  have hnonneg : ∀ y : Euc n, 0 ≤ TauCeti.heatKernel t (x - y) * g y := fun y ↦
    mul_nonneg (TauCeti.heatKernel_pos ht (x - y)).le (hg y)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
  have heq : (fun y : Euc n ↦ ENNReal.ofReal (TauCeti.heatKernel t (x - y) * g y)) =
      fun y ↦ ENNReal.ofReal (TauCeti.heatKernel t (x - y)) * ‖g y‖ₑ := by
    funext y
    rw [ENNReal.ofReal_mul (TauCeti.heatKernel_pos ht (x - y)).le, Real.eNorm_eq_ofReal (hg y)]
  rw [heq]
  simpa only [TauCeti.maximalFunction_enorm] using hdom t ht (fun y ↦ ‖g y‖ₑ) x

/-- **Real-valued domination of heat kernel convolution by the Hardy–Littlewood maximal function.**
For a nonnegative function `g : EuclideanSpace ℝ (Fin n) → ℝ` with `K_t(x - ·) g(·)` integrable and
`M g(x) < ∞`, `∫ y, K_t(x - y) g(y) dy ≤ C_n (M g(x)).toReal`. -/
theorem exists_heatKernel_integral_le_mul_maximalFunction (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ y, 0 ≤ g y) →
        ∀ {x : EuclideanSpace ℝ (Fin n)},
          Integrable (fun y ↦ TauCeti.heatKernel t (x - y) * g y) →
          TauCeti.maximalFunction volume g x ≠ ⊤ →
          ∫ y, TauCeti.heatKernel t (x - y) * g y ≤
            C * ENNReal.toReal (TauCeti.maximalFunction volume g x) := by
  obtain ⟨C, hC, hdom⟩ := exists_ofReal_heatKernel_integral_le_mul_maximalFunction n
  refine ⟨C, hC, fun {t} ht {g} hg {x} hint hfin ↦ ?_⟩
  have hle := hdom ht hg hint
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hC.le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

end MaximalComparison

section KernelDifferences

/-- Mean-value increment bound along a segment of length at most `√t` for any smooth function `f`
whose gradient is dominated by `A * K_{2t}`. -/
private theorem abs_sub_le_of_norm_fderiv_le_heatKernel {n : ℕ} {f : Euc n → ℝ}
    (hf : Differentiable ℝ f) {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hgrad : ∀ w : Euc n, ‖fderiv ℝ f w‖ ≤ A * TauCeti.heatKernel (2 * t) w)
    {x z : Euc n} (hxz : ‖x - z‖ ≤ √t) (y : Euc n) :
    |f (x - y) - f (z - y)| ≤
      A * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * ‖x - z‖ * TauCeti.heatKernel (4 * t) (x - y) := by
  set γ : ℝ → Euc n := fun s ↦ (x - y) + s • (z - x)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (z - x) s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const (z - x)).const_add (x - y)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun τ ↦ f (γ τ)) s‖ ≤
        A * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * TauCeti.heatKernel (4 * t) (x - y) * ‖x - z‖ := by
    intro s hs
    have hd : HasDerivAt (fun τ ↦ f (γ τ)) (fderiv ℝ f (γ s) (z - x)) s :=
      (hf (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    rw [hd.deriv]
    have hh_norm : ‖s • (z - x)‖ ≤ √t := by
      rw [norm_smul, Real.norm_of_nonneg hs.1, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hxz
    have hh_sq : ‖s • (z - x)‖ ^ 2 / (4 * (2 * t)) ≤ 1 / 8 := by
      have hsq : ‖s • (z - x)‖ ^ 2 ≤ t := by
        calc ‖s • (z - x)‖ ^ 2 ≤ (√t) ^ 2 := by nlinarith [norm_nonneg (s • (z - x))]
          _ = t := sq_sqrt ht.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hshift : TauCeti.heatKernel (2 * t) (γ s) ≤
        2 ^ ((n : ℝ) / 2) * exp (1 / 8) * TauCeti.heatKernel (4 * t) (x - y) := by
      have hadd := TauCeti.heatKernel_add_le (by positivity : 0 < 2 * t) (x - y) (s • (z - x))
      rw [finrank_euclideanSpace_fin, show 2 * (2 * t) = 4 * t by ring] at hadd
      calc TauCeti.heatKernel (2 * t) (γ s)
          ≤ 2 ^ ((n : ℝ) / 2) * exp (‖s • (z - x)‖ ^ 2 / (4 * (2 * t))) *
              TauCeti.heatKernel (4 * t) (x - y) := hadd
        _ ≤ 2 ^ ((n : ℝ) / 2) * exp (1 / 8) * TauCeti.heatKernel (4 * t) (x - y) := by
            gcongr
            exact (TauCeti.heatKernel_pos (by positivity) (x - y)).le
    calc ‖fderiv ℝ f (γ s) (z - x)‖
        ≤ ‖fderiv ℝ f (γ s)‖ * ‖z - x‖ := (fderiv ℝ f (γ s)).le_opNorm (z - x)
      _ = ‖fderiv ℝ f (γ s)‖ * ‖x - z‖ := by rw [norm_sub_rev]
      _ ≤ (A * TauCeti.heatKernel (2 * t) (γ s)) * ‖x - z‖ :=
          mul_le_mul_of_nonneg_right (hgrad (γ s)) (norm_nonneg _)
      _ ≤ (A * (2 ^ ((n : ℝ) / 2) * exp (1 / 8) * TauCeti.heatKernel (4 * t) (x - y))) *
            ‖x - z‖ := by
          gcongr
      _ = A * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * TauCeti.heatKernel (4 * t) (x - y) * ‖x - z‖ := by
          ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ ((hf (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).differentiableAt)
    hderiv (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = x - y := by simp [γ]
  have hγ1 : γ 1 = z - y := by simp [γ]
  simp only [Function.comp_apply, hγ1, hγ0, Real.norm_eq_abs, abs_sub_comm, sub_zero,
    norm_one, mul_one] at hmvt
  calc |f (x - y) - f (z - y)|
      ≤ A * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * TauCeti.heatKernel (4 * t) (x - y) * ‖x - z‖ :=
        hmvt
    _ = A * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * ‖x - z‖ * TauCeti.heatKernel (4 * t) (x - y) := by
        ring

/-- **Spatial difference bound for the heat kernel.** For every dimension `n`, there exists
`C > 0` such that whenever `t > 0` and `‖x - z‖ ≤ √t`,
`|K_t(x - y) - K_t(z - y)| ≤ C (‖x - z‖ / √t) K_{4t}(x - y)`. -/
theorem exists_abs_heatKernel_sub_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∀ {x z : EuclideanSpace ℝ (Fin n)}, ‖x - z‖ ≤ √t →
        ∀ y : EuclideanSpace ℝ (Fin n),
          |TauCeti.heatKernel t (x - y) - TauCeti.heatKernel t (z - y)| ≤
            C * (‖x - z‖ / √t) * TauCeti.heatKernel (4 * t) (x - y) := by
  obtain ⟨C₁, hC₁, hgrad₁⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := Euc n) 1
  refine ⟨C₁ * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)), by positivity, fun {t} ht {x z} hxz y ↦ ?_⟩
  have hsqrt_inv : t ^ (-(1 : ℝ) / 2) = (√t)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg ht.le]
    congr 1
    ring
  have hgrad : ∀ w : Euc n,
      ‖fderiv ℝ (TauCeti.heatKernel t) w‖ ≤ (C₁ * (√t)⁻¹) * TauCeti.heatKernel (2 * t) w := by
    intro w
    rw [← norm_iteratedFDeriv_one, ← hsqrt_inv]
    simpa using hgrad₁ t ht w
  have hmvt := abs_sub_le_of_norm_fderiv_le_heatKernel
    ((TauCeti.contDiff_heatKernel (k := 1) t).differentiable one_ne_zero)
    ht (by positivity) hgrad hxz y
  calc |TauCeti.heatKernel t (x - y) - TauCeti.heatKernel t (z - y)|
      ≤ C₁ * (√t)⁻¹ * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * ‖x - z‖ *
          TauCeti.heatKernel (4 * t) (x - y) := hmvt
    _ = C₁ * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * (‖x - z‖ / √t) *
          TauCeti.heatKernel (4 * t) (x - y) := by
        rw [div_eq_mul_inv]
        ring

end KernelDifferences

section TimeDerivativeKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The logarithmic time derivative kernel `s ∂_s K_s(x) = (-n / 2 + ‖x‖² / (4s)) K_s(x)` of the
heat kernel `K_s` on a finite-dimensional real inner product space `E` of dimension `n`. -/
@[expose] def heatKernelTimeDeriv (s : ℝ) (x : E) : ℝ :=
  TauCeti.heatKernel s x * (-(Module.finrank ℝ E : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s))

omit [FiniteDimensional ℝ E] in
/-- The defining formula of `MeasureTheory.heatKernelTimeDeriv`. -/
theorem heatKernelTimeDeriv_def (s : ℝ) (x : E) :
    heatKernelTimeDeriv s x =
      TauCeti.heatKernel s x * (-(Module.finrank ℝ E : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s)) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The logarithmic time derivative kernel is radial; in particular it is even in space. -/
@[simp]
theorem heatKernelTimeDeriv_neg (s : ℝ) (x : E) :
    heatKernelTimeDeriv s (-x) = heatKernelTimeDeriv s x := by
  simp [heatKernelTimeDeriv_def]

omit [FiniteDimensional ℝ E] in
/-- At the spatial origin, `heatKernelTimeDeriv s 0 = -(dim E / 2) * K_s(0)`. -/
theorem heatKernelTimeDeriv_zero (s : ℝ) :
    heatKernelTimeDeriv s (0 : E) =
      -(Module.finrank ℝ E : ℝ) / 2 * TauCeti.heatKernel s (0 : E) := by
  simp only [heatKernelTimeDeriv_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, mul_comm]

/-- For `s > 0`, `heatKernelTimeDeriv s x` equals `s * Δ K_s(x)`. -/
theorem heatKernelTimeDeriv_eq_mul_laplacian {s : ℝ} (hs : 0 < s) (x : E) :
    heatKernelTimeDeriv s x = s * Δ (TauCeti.heatKernel s : E → ℝ) x := by
  rw [heatKernelTimeDeriv_def, TauCeti.laplacian_heatKernel]
  field_simp
  ring

/-- **Time derivative of the heat kernel.** For `s > 0`,
`∂_s K_s(x) = heatKernelTimeDeriv s x / s`. -/
theorem hasDerivAt_mul_heatKernel {s : ℝ} (hs : 0 < s) (x : E) :
    HasDerivAt (fun τ ↦ TauCeti.heatKernel τ x) (heatKernelTimeDeriv s x / s) s := by
  refine (TauCeti.hasDerivAt_heatKernel hs x).congr_deriv ?_
  rw [heatKernelTimeDeriv_eq_mul_laplacian hs x, mul_div_cancel_left₀ _ hs.ne']

section IntegrabilityAndCancellation

variable [MeasurableSpace E] [BorelSpace E]

/-- For `s > 0`, the logarithmic time derivative kernel `x ↦ heatKernelTimeDeriv s x` is
integrable. -/
theorem integrable_heatKernelTimeDeriv {s : ℝ} (hs : 0 < s) :
    Integrable (heatKernelTimeDeriv s : E → ℝ) := by
  have heq : (heatKernelTimeDeriv s : E → ℝ) =
      fun x ↦ (-(Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel s x +
        (4 * s)⁻¹ * (‖x‖ ^ (2 : ℝ) * TauCeti.heatKernel s x) := by
    funext x
    rw [heatKernelTimeDeriv_def, rpow_two]
    ring
  rw [heq]
  exact ((TauCeti.integrable_heatKernel hs).const_mul _).add
    ((TauCeti.integrable_norm_rpow_mul_heatKernel hs (by norm_num)).const_mul _)

/-- **Zero-mean cancellation of the logarithmic time derivative kernel.** For every `s > 0`,
`∫ x : E, heatKernelTimeDeriv s x = 0`. -/
@[simp]
theorem integral_heatKernelTimeDeriv_eq_zero {s : ℝ} (hs : 0 < s) :
    ∫ x : E, heatKernelTimeDeriv s x = 0 := by
  have heq : (heatKernelTimeDeriv s : E → ℝ) =
      fun x ↦ s * Δ (TauCeti.heatKernel s : E → ℝ) x :=
    funext fun x ↦ heatKernelTimeDeriv_eq_mul_laplacian hs x
  rw [heq, integral_const_mul]
  let trace2 : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have hlap : (Δ (TauCeti.heatKernel s : E → ℝ)) =
      fun x ↦ trace2 (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : E → ℝ) x) :=
    funext fun x ↦ TauCeti.laplacian_eq_traceL_iteratedFDeriv _ x
  rw [hlap, ContinuousLinearMap.integral_comp_comm trace2
    (TauCeti.integrable_iteratedFDeriv_heatKernel hs 2),
    TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hs (by decide), map_zero, mul_zero]

end IntegrabilityAndCancellation

/-- **Scale-invariant Gaussian pointwise bound for the logarithmic time derivative kernel.**
For every dimension `n`, there exists `C > 0` independent of `s > 0` and `x` such that
`|heatKernelTimeDeriv s x| ≤ C * K_{2s}(x)`. -/
theorem exists_abs_heatKernelTimeDeriv_le (n : ℕ) :
    ∃ C > 0, ∀ {s : ℝ}, 0 < s → ∀ x : EuclideanSpace ℝ (Fin n),
      |heatKernelTimeDeriv s x| ≤ C * TauCeti.heatKernel (2 * s) x := by
  obtain ⟨C₂, hC₂, hmom⟩ :=
    TauCeti.exists_norm_rpow_mul_heatKernel_le (E := Euc n) (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨(n : ℝ) / 2 * 2 ^ ((n : ℝ) / 2) + C₂ / 4, by positivity, fun {s} hs x ↦ ?_⟩
  have hK_pos : 0 < TauCeti.heatKernel s x := TauCeti.heatKernel_pos hs x
  have hpart1 : (n : ℝ) / 2 * TauCeti.heatKernel s x ≤
      ((n : ℝ) / 2 * 2 ^ ((n : ℝ) / 2)) * TauCeti.heatKernel (2 * s) x := by
    have hcomp := TauCeti.heatKernel_le_mul_heatKernel hs (by linarith : s ≤ 2 * s) x
    rw [finrank_euclideanSpace_fin, show 2 * s / s = 2 by field_simp] at hcomp
    calc (n : ℝ) / 2 * TauCeti.heatKernel s x
        ≤ (n : ℝ) / 2 * (2 ^ ((n : ℝ) / 2) * TauCeti.heatKernel (2 * s) x) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = ((n : ℝ) / 2 * 2 ^ ((n : ℝ) / 2)) * TauCeti.heatKernel (2 * s) x := by ring
  have hpart2 : (‖x‖ ^ 2 / (4 * s)) * TauCeti.heatKernel s x ≤
      (C₂ / 4) * TauCeti.heatKernel (2 * s) x := by
    have hm := hmom s hs x
    rw [rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one] at hm
    calc (‖x‖ ^ 2 / (4 * s)) * TauCeti.heatKernel s x
        = (‖x‖ ^ 2 * TauCeti.heatKernel s x) / (4 * s) := by ring
      _ ≤ (C₂ * s * TauCeti.heatKernel (2 * s) x) / (4 * s) :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = (C₂ / 4) * TauCeti.heatKernel (2 * s) x := by field_simp
  rw [heatKernelTimeDeriv_def, abs_mul, abs_of_pos hK_pos, finrank_euclideanSpace_fin]
  have habs : |-(n : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s)| ≤ (n : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s) := by
    calc |-(n : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s)|
        ≤ |-(n : ℝ) / 2| + |‖x‖ ^ 2 / (4 * s)| := abs_add_le _ _
      _ = (n : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s) := by
          rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc TauCeti.heatKernel s x * |-(n : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s)|
      ≤ TauCeti.heatKernel s x * ((n : ℝ) / 2 + ‖x‖ ^ 2 / (4 * s)) :=
        mul_le_mul_of_nonneg_left habs hK_pos.le
    _ = (n : ℝ) / 2 * TauCeti.heatKernel s x + (‖x‖ ^ 2 / (4 * s)) * TauCeti.heatKernel s x := by
        ring
    _ ≤ ((n : ℝ) / 2 * 2 ^ ((n : ℝ) / 2)) * TauCeti.heatKernel (2 * s) x +
          (C₂ / 4) * TauCeti.heatKernel (2 * s) x := add_le_add hpart1 hpart2
    _ = ((n : ℝ) / 2 * 2 ^ ((n : ℝ) / 2) + C₂ / 4) * TauCeti.heatKernel (2 * s) x := by ring

/-- **Spatial difference bound for the logarithmic time derivative kernel.** For every dimension
`n`, there exists `C > 0` such that whenever `s > 0` and `‖x - z‖ ≤ √s`,
`|heatKernelTimeDeriv s (x - y) - heatKernelTimeDeriv s (z - y)| ≤`
`C (‖x - z‖ / √s) K_{4s}(x - y)`. -/
theorem exists_abs_heatKernelTimeDeriv_sub_le (n : ℕ) :
    ∃ C > 0, ∀ {s : ℝ}, 0 < s →
      ∀ {x z : EuclideanSpace ℝ (Fin n)}, ‖x - z‖ ≤ √s →
        ∀ y : EuclideanSpace ℝ (Fin n),
          |heatKernelTimeDeriv s (x - y) - heatKernelTimeDeriv s (z - y)| ≤
            C * (‖x - z‖ / √s) * TauCeti.heatKernel (4 * s) (x - y) := by
  obtain ⟨C₃, hC₃, hgrad₃⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := Euc n) 3
  let trace2 : (Euc n [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc n) ℝ
      ![stdOrthonormalBasis ℝ (Euc n) i, stdOrthonormalBasis ℝ (Euc n) i]
  set L : ℝ := max ‖trace2‖ 1 * C₃
  have hL : 0 < L := by positivity
  refine ⟨L * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)), by positivity, fun {s} hs {x z} hxz y ↦ ?_⟩
  have hdiff_iter2 :
      Differentiable ℝ (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : Euc n → ℝ)) :=
    fun w ↦ (TauCeti.contDiff_heatKernel (k := ⊤) s).differentiable_iteratedFDeriv
      (WithTop.coe_lt_top _) w
  have heq : (heatKernelTimeDeriv s : Euc n → ℝ) =
      fun w ↦ s * trace2 (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s : Euc n → ℝ) w) := by
    funext w
    rw [heatKernelTimeDeriv_eq_mul_laplacian hs w, TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  have hdiff : Differentiable ℝ (heatKernelTimeDeriv s : Euc n → ℝ) := by
    rw [heq]
    exact ((trace2.differentiable).comp hdiff_iter2).const_mul s
  have hsqrt_inv : s * s ^ (-(3 : ℝ) / 2) = (√s)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg hs.le, ← rpow_one_add' hs.le (by norm_num)]
    congr 1
    ring
  have hgrad : ∀ w : Euc n,
      ‖fderiv ℝ (heatKernelTimeDeriv s) w‖ ≤ (L * (√s)⁻¹) * TauCeti.heatKernel (2 * s) w := by
    intro w
    have hfd : fderiv ℝ (heatKernelTimeDeriv s) w =
        s • (trace2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s)) w)) := by
      rw [heq]
      exact ((trace2.hasFDerivAt.comp w (hdiff_iter2 w).hasFDerivAt).const_mul s).fderiv
    rw [hfd, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖trace2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s)) w)‖
        ≤ s * (‖trace2‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s)) w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hs.le
      _ ≤ s * (max ‖trace2‖ 1 * ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) w‖) := by
          rw [norm_fderiv_iteratedFDeriv]
          gcongr
          exact le_max_left _ _
      _ ≤ s * (max ‖trace2‖ 1 * (C₃ * s ^ (-(3 : ℝ) / 2) * TauCeti.heatKernel (2 * s) w)) := by
          gcongr
          exact hgrad₃ s hs w
      _ = L * (s * s ^ (-(3 : ℝ) / 2)) * TauCeti.heatKernel (2 * s) w := by
          simp only [L]; ring
      _ = (L * (√s)⁻¹) * TauCeti.heatKernel (2 * s) w := by rw [hsqrt_inv]
  have hmvt := abs_sub_le_of_norm_fderiv_le_heatKernel hdiff hs (by positivity) hgrad hxz y
  calc |heatKernelTimeDeriv s (x - y) - heatKernelTimeDeriv s (z - y)|
      ≤ L * (√s)⁻¹ * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * ‖x - z‖ *
          TauCeti.heatKernel (4 * s) (x - y) := hmvt
    _ = L * (2 ^ ((n : ℝ) / 2) * exp (1 / 8)) * (‖x - z‖ / √s) *
          TauCeti.heatKernel (4 * s) (x - y) := by
        rw [div_eq_mul_inv]
        ring

end TimeDerivativeKernel

end MeasureTheory
