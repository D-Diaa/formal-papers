module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Bessel ODE Rellich Lyapunov Uniqueness and Radial Flux Conservation

Unconditional (under standard Lean axioms) 1D Bessel ODE uniqueness theorems without Hankel
asymptotics:
1. Liouville-transformed Lyapunov monotonicity
   (`Elasticity.besselODE_real_eq_zero_of_integral_tendsto_zero`,
   `Elasticity.besselODE_eq_zero_of_integral_tendsto_zero`,
   `Elasticity.besselODE_eq_zero_of_sqrt_tendsto_zero`);
2. Radial energy flux (`Elasticity.besselFlux`), flux conservation
   (`Elasticity.besselFlux_eq_const`), and zero-flux radiating uniqueness
   (`Elasticity.besselODE_eq_zero_of_radiation_of_origin_flux`).

## Main declarations

- `Elasticity.besselODE_real_eq_zero_of_integral_tendsto_zero`,
  `Elasticity.besselODE_eq_zero_of_integral_tendsto_zero`,
  `Elasticity.besselODE_eq_zero_of_sqrt_tendsto_zero`: 1D Bessel ODE Rellich uniqueness under
  integral and pointwise `r^{1/2}` decay.
- `Elasticity.besselFlux`, `Elasticity.besselFlux_def`, `Elasticity.besselFlux_radiation_norm_sq`,
  `Elasticity.hasDerivAt_besselFlux_eq_zero`, `Elasticity.besselFlux_eq_const`,
  `Elasticity.besselODE_eq_zero_of_radiation_of_origin_flux`: radial flux conservation and
  zero-flux radiating uniqueness.
-/

@[expose] public section

namespace Elasticity

open Filter MeasureTheory Set
open scoped ContDiff Topology Real

/-! ### 1D Bessel ODE Lyapunov Uniqueness -/

section BesselLyapunov

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx)

private lemma deriv_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ 2 f (Ioi a)) {r : ℝ} (hr : a < r) :
    DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r := by
  have h2 : ContDiffAt ℝ 2 f r := hf.contDiffAt (isOpen_Ioi.mem_nhds hr)
  have h1 : ContDiffAt ℝ 1 (deriv f) r :=
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp r
      (h2.fderiv_right (m := 1) (by norm_num))
  exact ⟨h2.differentiableAt (by norm_num), h1.differentiableAt one_ne_zero⟩

private lemma besselODE_real_gronwall_zero {k R₀ R₁ : ℝ} {n : ℤ} {y : ℝ → ℝ}
    (hR₀ : 0 ≤ R₀) (hy : ContDiffOn ℝ 2 y (Ioi R₀))
    (hode : ∀ r > R₀, r ^ 2 * deriv (deriv y) r + r * deriv y r +
      (k ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * y r = 0)
    (hyR₁ : y R₁ = 0) (hdyR₁ : deriv y R₁ = 0) {a : ℝ} (ha : R₀ < a) (haR₁ : a ≤ R₁) :
    y a = 0 := by
  have ha_pos : 0 < a := lt_of_le_of_lt hR₀ ha
  let H : ℝ → ℝ := fun s ↦ y s ^ 2 + deriv y s ^ 2
  let K : ℝ := 1 + k ^ 2 + (n : ℝ) ^ 2 / a ^ 2
  let M : ℝ := K + 2 / a
  let G : ℝ → ℝ := fun s ↦ H s * Real.exp (M * s)
  have hG_mono : MonotoneOn G (Icc a R₁) := by
    refine monotoneOn_of_hasDerivAt_nonneg (f' := fun s ↦
        (2 * (y s * deriv y s + deriv y s * deriv (deriv y) s) + M * H s) * Real.exp (M * s))
      (convex_Icc a R₁) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨hd1, hd2⟩ := deriv_of_contDiffOn_two hy (lt_of_lt_of_le ha hs.1)
      convert ((hd1.hasDerivAt.fun_pow 2).fun_add (hd2.hasDerivAt.fun_pow 2)).fun_mul
        ((hasDerivAt_id' s).const_mul M).exp using 1; ring
    · refine mul_nonneg ?_ (Real.exp_pos _).le
      have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
      have hdd : deriv (deriv y) s =
          -(deriv y s) / s - (k ^ 2 - (n : ℝ) ^ 2 / s ^ 2) * y s := by
        have := hode s (lt_of_lt_of_le ha hs.1); field_simp [hs_pos.ne']; linarith
      have h2s : 2 / s ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha_pos hs.1
      have hn2 : (n : ℝ) ^ 2 / s ^ 2 ≤ (n : ℝ) ^ 2 / a ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos ha_pos 2)
          (pow_le_pow_left₀ ha_pos.le hs.1 2)
      let c₀ : ℝ := 1 - (k ^ 2 - (n : ℝ) ^ 2 / s ^ 2)
      have hc1 : -K ≤ c₀ := by
        dsimp [K, c₀]; linarith [div_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg s),
          div_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg a)]
      have hc2 : c₀ ≤ K := by dsimp [K, c₀]; linarith [sq_nonneg k]
      have hcross : -K * H s ≤ 2 * c₀ * (y s * deriv y s) := by
        dsimp only [H]; by_cases hcp : 0 ≤ c₀ <;>
          nlinarith [sq_nonneg (y s + deriv y s), sq_nonneg (y s - deriv y s)]
      have hdamp : -(2 / a) * H s ≤ -(2 / s) * deriv y s ^ 2 := by
        dsimp only [H]; nlinarith [sq_nonneg (y s), sq_nonneg (deriv y s),
          div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha_pos.le]
      have hid : 2 * (y s * deriv y s + deriv y s *
          (-(deriv y s) / s - (k ^ 2 - (n : ℝ) ^ 2 / s ^ 2) * y s)) =
          2 * c₀ * (y s * deriv y s) - (2 / s) * deriv y s ^ 2 := by dsimp [c₀]; ring
      rw [hdd, hid]; dsimp only [M]; linarith
  have hle : G a ≤ G R₁ := hG_mono ⟨le_rfl, haR₁⟩ ⟨haR₁, le_rfl⟩ haR₁
  have hHa : H a = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left (by simpa [G, H, hyR₁, hdyR₁] using hle) (Real.exp_pos _))
    (by positivity)
  nlinarith [sq_nonneg (y a), sq_nonneg (deriv y a)]

private lemma quartic_cutoff_integral (R : ℝ) :
    ∫ t in R..(R + 1), (t - R) ^ 2 * (R + 1 - t) ^ 2 = 1 / 30 := by
  let P : ℝ → ℝ := fun t ↦ (t - R) ^ 3 / 3 - (t - R) ^ 4 / 2 + (t - R) ^ 5 / 5
  have hP : ∀ t ∈ uIcc R (R + 1), HasDerivAt P ((t - R) ^ 2 * (R + 1 - t) ^ 2) t := fun t _ ↦ by
    have h1 := (hasDerivAt_id' t).sub_const R
    convert (((h1.fun_pow 3).div_const 3).fun_sub ((h1.fun_pow 4).div_const 2)).fun_add
      ((h1.fun_pow 5).div_const 5) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [P]; norm_num

private lemma bessel_liouville_derivs {k R₀ : ℝ} {n : ℤ} {y : ℝ → ℝ}
    (hR₀ : 0 ≤ R₀) (hy : ContDiffOn ℝ 2 y (Ioi R₀))
    (hode : ∀ r > R₀, r ^ 2 * deriv (deriv y) r + r * deriv y r +
      (k ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * y r = 0) {r : ℝ} (hr : R₀ < r) :
    let w : ℝ → ℝ := fun t ↦ Real.sqrt t * y t
    let q : ℝ → ℝ := fun t ↦ k ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) / t ^ 2
    HasDerivAt w ((2 * Real.sqrt r)⁻¹ * y r + Real.sqrt r * deriv y r) r ∧
    HasDerivAt (deriv w) (-q r * w r) r ∧
    HasDerivAt q (2 * ((n : ℝ) ^ 2 - 1 / 4) / r ^ 3) r ∧
    HasDerivAt (fun t ↦ deriv w t ^ 2 + q t * w t ^ 2)
      (2 * ((n : ℝ) ^ 2 - 1 / 4) / r ^ 3 * w r ^ 2) r := by
  intro w q
  have hw1 : ∀ t > R₀,
      HasDerivAt w ((2 * Real.sqrt t)⁻¹ * y t + Real.sqrt t * deriv y t) t := fun t ht ↦ by
    convert (Real.hasDerivAt_sqrt (lt_of_le_of_lt hR₀ ht).ne').fun_mul
      (deriv_of_contDiffOn_two hy ht).1.hasDerivAt using 1; rw [one_div]
  have hr_pos : 0 < r := lt_of_le_of_lt hR₀ hr
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  obtain ⟨hd1, hd2⟩ := deriv_of_contDiffOn_two hy hr
  have hw2_r : HasDerivAt (deriv w) (-q r * w r) r := by
    have hinv : HasDerivAt (fun t ↦ (2 * Real.sqrt t)⁻¹) (-(4 * r * Real.sqrt r)⁻¹) r := by
      convert ((Real.hasDerivAt_sqrt hr_pos.ne').const_mul 2).fun_inv (by positivity) using 1
      field_simp [hs_pos.ne', hr_pos.ne']; nlinarith [hsq]
    have hg := (hinv.fun_mul hd1.hasDerivAt).fun_add
      ((Real.hasDerivAt_sqrt hr_pos.ne').fun_mul hd2.hasDerivAt)
    refine (hg.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using (hw1 t ht).deriv)).congr_deriv ?_
    dsimp only [q, w]; field_simp [hs_pos.ne', hr_pos.ne']; rw [hsq]
    linear_combination 8 * r * hode r hr
  have hq_r : HasDerivAt q (2 * ((n : ℝ) ^ 2 - 1 / 4) / r ^ 3) r := by
    have hinv2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / r ^ 3) r := by
      convert ((hasDerivAt_id' r).fun_pow 2).fun_inv (pow_ne_zero 2 hr_pos.ne') using 1
      field_simp [hr_pos.ne']; ring
    convert (hasDerivAt_const r (k ^ 2)).fun_sub (hinv2.const_mul ((n : ℝ) ^ 2 - 1 / 4)) using 1
    · ext t; simp [q, div_eq_mul_inv]
    · field_simp [hr_pos.ne']; ring
  have hE_r : HasDerivAt (fun t ↦ deriv w t ^ 2 + q t * w t ^ 2)
      (2 * ((n : ℝ) ^ 2 - 1 / 4) / r ^ 3 * w r ^ 2) r := by
    convert (hw2_r.fun_pow 2).fun_add (hq_r.fun_mul ((hw1 r hr).fun_pow 2)) using 1
    rw [← (hw1 r hr).deriv]; ring
  exact ⟨hw1 r hr, hw2_r, hq_r, hE_r⟩

private lemma bessel_cutoff_ibp_bound {k R₀ R₁ : ℝ} {n : ℤ} {y : ℝ → ℝ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hy : ContDiffOn ℝ 2 y (Ioi R₀))
    (hode : ∀ r > R₀, r ^ 2 * deriv (deriv y) r + r * deriv y r +
      (k ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * y r = 0) (hR₁_gt : R₀ < R₁)
    (hq_bnd : ∀ r ≥ R₁, k ^ 2 / 2 ≤ k ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) / r ^ 2 ∧
      k ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) / r ^ 2 ≤ 3 * k ^ 2 / 2)
    {Φ : ℝ → ℝ} {r₀ R : ℝ} (hr₀ : R₁ ≤ r₀) (hR : r₀ ≤ R)
    (hΦ_le : ∀ t ≥ r₀, Φ r₀ ≤ deriv (fun s ↦ Real.sqrt s * y s) t ^ 2 +
      (k ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) / t ^ 2) * (Real.sqrt t * y t) ^ 2) :
    (1 / 30 : ℝ) * Φ r₀ ≤ (1 + 3 * k ^ 2) * ∫ t in R..(R + 1), t * y t ^ 2 := by
  let w : ℝ → ℝ := fun t ↦ Real.sqrt t * y t
  let q : ℝ → ℝ := fun t ↦ k ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) / t ^ 2
  let E : ℝ → ℝ := fun t ↦ deriv w t ^ 2 + q t * w t ^ 2
  let η : ℝ → ℝ := fun t ↦ (t - R) ^ 2 * (R + 1 - t) ^ 2
  let η' : ℝ → ℝ := fun t ↦ 2 * (t - R) * (R + 1 - t) * (2 * R + 1 - 2 * t)
  let η'' : ℝ → ℝ := fun t ↦ 2 - 12 * (t - R) * (R + 1 - t)
  have hη : ∀ t, HasDerivAt η (η' t) t := fun t ↦ by
    convert (((hasDerivAt_id' t).sub_const R).fun_pow 2).fun_mul
      (((hasDerivAt_const t (R + 1)).fun_sub (hasDerivAt_id' t)).fun_pow 2) using 1
    dsimp only [η']; ring
  have hη' : ∀ t, HasDerivAt η' (η'' t) t := fun t ↦ by
    convert ((((hasDerivAt_id' t).sub_const R).const_mul 2).fun_mul
      ((hasDerivAt_const t (R + 1)).fun_sub (hasDerivAt_id' t))).fun_mul
      ((hasDerivAt_const t (2 * R + 1)).fun_sub ((hasDerivAt_id' t).const_mul 2)) using 1
    dsimp only [η'']; ring
  have hsub : Icc R (R + 1) ⊆ Ioi R₀ := fun t ht ↦
    lt_of_lt_of_le hR₁_gt (le_trans hr₀ (le_trans hR ht.1))
  have hG : ∀ t ∈ uIcc R (R + 1), HasDerivAt (fun s ↦ η s * w s * deriv w s -
      (1 / 2) * η' s * w s ^ 2) (η t * E t - ((1 / 2) * η'' t + 2 * η t * q t) * w t ^ 2) t := by
    intro t ht; rw [uIcc_of_le (by linarith : R ≤ R + 1)] at ht
    obtain ⟨hw1, hw2, _, _⟩ := bessel_liouville_derivs hR₀ hy hode (hsub ht)
    convert (((hη t).fun_mul hw1).fun_mul hw2).fun_sub
      (((hη' t).const_mul (1 / 2)).fun_mul (hw1.fun_pow 2)) using 1
    rw [← hw1.deriv]; dsimp only [E]; ring
  have hcw : ContinuousOn w (Icc R (R + 1)) := fun t ht ↦
    (bessel_liouville_derivs hR₀ hy hode (hsub ht)).1.continuousAt.continuousWithinAt
  have hcdw : ContinuousOn (deriv w) (Icc R (R + 1)) := fun t ht ↦
    (bessel_liouville_derivs hR₀ hy hode (hsub ht)).2.1.continuousAt.continuousWithinAt
  have hcq : ContinuousOn q (Icc R (R + 1)) := fun t ht ↦
    (bessel_liouville_derivs hR₀ hy hode (hsub ht)).2.2.1.continuousAt.continuousWithinAt
  have hIL : IntervalIntegrable (fun t ↦ η t * E t) volume R (R + 1) :=
    ((show Continuous η by fun_prop).continuousOn.mul
      ((hcdw.pow 2).add (hcq.mul (hcw.pow 2)))).intervalIntegrable_of_Icc (by linarith)
  have hIR : IntervalIntegrable
      (fun t ↦ ((1 / 2) * η'' t + 2 * η t * q t) * w t ^ 2) volume R (R + 1) :=
    (((continuousOn_const.mul (show Continuous η'' by fun_prop).continuousOn).add
      ((continuousOn_const.mul (show Continuous η by fun_prop).continuousOn).mul hcq)).mul
        (hcw.pow 2)).intervalIntegrable_of_Icc (by linarith)
  have hFTC : ∫ t in R..(R + 1), (η t * E t - ((1 / 2) * η'' t + 2 * η t * q t) * w t ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hIL.sub hIR)]; simp [η, η']
  have hibp : ∫ t in R..(R + 1), η t * E t =
      ∫ t in R..(R + 1), ((1 / 2) * η'' t + 2 * η t * q t) * w t ^ 2 := by
    linarith [intervalIntegral.integral_sub hIL hIR]
  have hlow : (1 / 30 : ℝ) * Φ r₀ ≤ ∫ t in R..(R + 1), η t * E t := by
    rw [← quartic_cutoff_integral R, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((show Continuous η by fun_prop).mul continuous_const |>.intervalIntegrable _ _) hIL
      fun t ht ↦ mul_le_mul_of_nonneg_left (hΦ_le t (le_trans hR ht.1)) (by positivity)
  have hup : ∫ t in R..(R + 1), ((1 / 2) * η'' t + 2 * η t * q t) * w t ^ 2 ≤
      (1 + 3 * k ^ 2) * ∫ t in R..(R + 1), t * y t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) hIR
      ((continuousOn_const.mul (continuousOn_id.mul
        ((hy.continuousOn.mono hsub).pow 2))).intervalIntegrable_of_Icc (by linarith))
      fun t ht ↦ ?_
    have ht_R₁ : R₁ ≤ t := le_trans hr₀ (le_trans hR ht.1)
    have ht_pos : 0 < t := lt_of_le_of_lt hR₀ (hsub ht)
    rw [show w t ^ 2 = t * y t ^ 2 by rw [mul_pow, Real.sq_sqrt ht_pos.le]]
    have hη'' : η'' t ≤ 2 := by dsimp only [η'']; nlinarith [ht.1, ht.2]
    have hη_le : η t ≤ 1 := by
      dsimp only [η]
      nlinarith [sq_nonneg (t - R), sq_nonneg (R + 1 - t),
        show (t - R) ^ 2 ≤ 1 by nlinarith [ht.1, ht.2],
        show (R + 1 - t) ^ 2 ≤ 1 by nlinarith [ht.1, ht.2]]
    have hq_nn : 0 ≤ q t := by linarith [(hq_bnd t ht_R₁).1, sq_pos_of_pos hk]
    exact mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul hη_le (hq_bnd t ht_R₁).2 hq_nn zero_le_one]) (by positivity)
  linarith

/-- **1D Real Bessel ODE Rellich Uniqueness (Integral Decay Form)**:
Let `k > 0`, `R₀ ≥ 0`, `n : ℤ`, and let `y : ℝ → ℝ` be `C²` on `(R₀, ∞)` solving the real Bessel
equation `r² y'' + r y' + (k² r² - n²) y = 0`. If `∫ r in R..(R + 1), r * (y r)² → 0` as `R → ∞`,
then `y r = 0` for all `r > R₀`. -/
theorem besselODE_real_eq_zero_of_integral_tendsto_zero
    {k R₀ : ℝ} {n : ℤ} {y : ℝ → ℝ} (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hy : ContDiffOn ℝ 2 y (Ioi R₀))
    (hode : ∀ r > R₀, r ^ 2 * deriv (deriv y) r + r * deriv y r +
      (k ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * y r = 0)
    (hdec : Tendsto (fun R ↦ ∫ r in R..(R + 1), r * y r ^ 2) atTop (𝓝 0)) :
    ∀ r > R₀, y r = 0 := by
  let c : ℝ := (n : ℝ) ^ 2 - 1 / 4
  let q : ℝ → ℝ := fun r ↦ k ^ 2 - c / r ^ 2
  let w : ℝ → ℝ := fun r ↦ Real.sqrt r * y r
  let E : ℝ → ℝ := fun r ↦ deriv w r ^ 2 + q r * w r ^ 2
  let R₁ : ℝ := max (R₀ + 1) (2 * ((n : ℝ) ^ 2 + 1) / k ^ 2 + 1)
  have hR₁_gt : R₀ < R₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₁_ge1 : 1 ≤ R₁ := by linarith [le_max_left (R₀ + 1) (2 * ((n : ℝ) ^ 2 + 1) / k ^ 2 + 1)]
  have hq_bnd : ∀ r ≥ R₁, k ^ 2 / 2 ≤ q r ∧ q r ≤ 3 * k ^ 2 / 2 := fun r hr ↦ by
    have hr_pos : 0 < r := by linarith
    have hr2 : 2 * ((n : ℝ) ^ 2 + 1) / k ^ 2 ≤ r ^ 2 := by
      have h1 : 1 ≤ r := le_trans hR₁_ge1 hr
      have h2 := le_max_right (R₀ + 1) (2 * ((n : ℝ) ^ 2 + 1) / k ^ 2 + 1); nlinarith
    have hc_le : |c| ≤ (n : ℝ) ^ 2 + 1 := abs_le.mpr
      ⟨by dsimp [c]; nlinarith [sq_nonneg (n : ℝ)], by dsimp [c]; linarith⟩
    have hdiv : |c / r ^ 2| ≤ k ^ 2 / 2 := by
      rw [abs_div, abs_of_pos (pow_pos hr_pos 2), div_le_iff₀ (pow_pos hr_pos 2)]
      have : k ^ 2 * (2 * ((n : ℝ) ^ 2 + 1) / k ^ 2) = 2 * ((n : ℝ) ^ 2 + 1) := by
        field_simp [hk.ne']
      nlinarith [sq_pos_of_pos hk]
    have hle := abs_le.mp hdiv; dsimp only [q]; constructor <;> linarith
  have hE_nn : ∀ r ≥ R₁, 0 ≤ E r := fun r hr ↦ by
    have : 0 ≤ q r := by linarith [(hq_bnd r hr).1, sq_nonneg k]
    dsimp only [E]; positivity
  let Φ : ℝ → ℝ := fun r ↦ if n = 0 then E r * Real.exp (-1 / (4 * k ^ 2 * r ^ 2)) else E r
  have hΦ_nn : ∀ r ≥ R₁, 0 ≤ Φ r := fun r hr ↦ by
    dsimp only [Φ]; split_ifs
    exacts [mul_nonneg (hE_nn r hr) (Real.exp_pos _).le, hE_nn r hr]
  have hΦ_le_E : ∀ r ≥ R₁, Φ r ≤ E r := fun r hr ↦ by
    dsimp only [Φ]; split_ifs
    · have : Real.exp (-1 / (4 * k ^ 2 * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      nlinarith [hE_nn r hr]
    · exact le_rfl
  have hΦ_mono : MonotoneOn Φ (Ici R₁) := by
    by_cases hn : n = 0
    · rw [show Φ = fun r ↦ E r * Real.exp (-1 / (4 * k ^ 2 * r ^ 2)) by ext r; simp [Φ, hn]]
      have hc0 : c = -1 / 4 := by simp [c, hn]; norm_num
      refine monotoneOn_of_hasDerivAt_nonneg (f' := fun r ↦
          (2 * c / r ^ 3 * w r ^ 2 + E r / (2 * k ^ 2 * r ^ 3)) *
            Real.exp (-1 / (4 * k ^ 2 * r ^ 2)))
        (convex_Ici R₁) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · have hr_gt : R₀ < r := lt_of_lt_of_le hR₁_gt hr
        have hr_pos : 0 < r := lt_of_le_of_lt hR₀ hr_gt
        have harg : HasDerivAt (fun t ↦ -1 / (4 * k ^ 2 * t ^ 2)) (1 / (2 * k ^ 2 * r ^ 3)) r := by
          convert (((hasDerivAt_id' r).fun_pow 2).fun_inv (pow_ne_zero 2 hr_pos.ne')).const_mul
            (-1 / (4 * k ^ 2)) using 1
          · ext t; field_simp
          · field_simp [hk.ne', hr_pos.ne']; ring
        convert (bessel_liouville_derivs hR₀ hy hode hr_gt).2.2.2.fun_mul harg.exp using 1; ring
      · have hr_pos : 0 < r := by linarith [hR₁_ge1, mem_Ici.mp hr]
        have hq0 : k ^ 2 ≤ q r := by
          dsimp only [q]; rw [hc0, show (-1 / 4 : ℝ) / r ^ 2 = -(1 / (4 * r ^ 2)) by ring]
          linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ 4 * r ^ 2)]
        have hEw : k ^ 2 * w r ^ 2 ≤ E r := by
          dsimp only [E]; nlinarith [sq_nonneg (deriv w r), sq_nonneg (w r)]
        have hfac : 2 * c / r ^ 3 * w r ^ 2 + E r / (2 * k ^ 2 * r ^ 3) =
            (E r - k ^ 2 * w r ^ 2) / (2 * k ^ 2 * r ^ 3) := by
          rw [hc0]; field_simp [hk.ne', hr_pos.ne']; ring
        rw [hfac]; exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
    · rw [show Φ = E by ext r; simp [Φ, hn]]
      have hc_nn : 0 ≤ c := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        dsimp only [c]; nlinarith [sq_abs (n : ℝ)]
      refine monotoneOn_of_hasDerivAt_nonneg (convex_Ici R₁)
        (fun r hr ↦ (bessel_liouville_derivs hR₀ hy hode (lt_of_lt_of_le hR₁_gt hr)).2.2.2)
        fun r hr ↦ ?_
      have : 0 < r := lt_of_le_of_lt hR₀ (lt_of_lt_of_le hR₁_gt hr)
      positivity
  have hΦ_zero : ∀ r₀ ≥ R₁, Φ r₀ = 0 := fun r₀ hr₀ ↦ by
    have hle0 : (1 / 30 : ℝ) * Φ r₀ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using hdec.const_mul (1 + 3 * k ^ 2)) ?_
      filter_upwards [eventually_ge_atTop r₀] with R hR
      exact bessel_cutoff_ibp_bound hk hR₀ hy hode hR₁_gt hq_bnd hr₀ hR fun t ht ↦
        le_trans (hΦ_mono hr₀ (le_trans hr₀ ht) ht) (hΦ_le_E t (le_trans hr₀ ht))
    linarith [hΦ_nn r₀ hr₀]
  have hy_tail : ∀ r ≥ R₁, y r = 0 ∧ deriv y r = 0 := fun r hr ↦ by
    have hE0 : E r = 0 := by
      have h0 := hΦ_zero r hr; dsimp only [Φ] at h0
      split_ifs at h0; exacts [(mul_eq_zero.mp h0).resolve_right (Real.exp_pos _).ne', h0]
    have hq_pos : 0 < q r := by linarith [(hq_bnd r hr).1, sq_pos_of_pos hk]
    have hw0 : w r = 0 := sq_eq_zero_iff.mp (by dsimp [E] at hE0; nlinarith [sq_nonneg (deriv w r)])
    have hdw0 : deriv w r = 0 :=
      sq_eq_zero_iff.mp (by dsimp [E] at hE0; nlinarith [sq_nonneg (w r)])
    have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
    have hy0 : y r = 0 := (mul_eq_zero.mp hw0).resolve_left hs_pos.ne'
    have h1 := (bessel_liouville_derivs hR₀ hy hode (lt_of_lt_of_le hR₁_gt hr)).1.deriv
    rw [hdw0, hy0, mul_zero, zero_add] at h1
    exact ⟨hy0, (mul_eq_zero.mp h1.symm).resolve_left hs_pos.ne'⟩
  intro r hr
  by_cases hle : r ≤ R₁
  · exact besselODE_real_gronwall_zero hR₀ hy hode (hy_tail R₁ le_rfl).1
      (hy_tail R₁ le_rfl).2 hr hle
  · exact (hy_tail r (le_of_not_ge hle)).1

/-- **1D Complex Bessel ODE Rellich Uniqueness (Integral Decay Form)**:
Let `k > 0`, `R₀ ≥ 0`, `n : ℤ`, and let `y : ℝ → ℂ` be `C²` on `(R₀, ∞)` solving the Bessel ODE
`r² y'' + r y' + (k² r² - n²) y = 0`. If `∫ r in R..(R + 1), r * ‖y r‖² → 0` as `R → ∞`, then
`y r = 0` for all `r > R₀`. -/
theorem besselODE_eq_zero_of_integral_tendsto_zero
    {k R₀ : ℝ} {n : ℤ} {y : ℝ → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hy : ContDiffOn ℝ 2 y (Ioi R₀))
    (hode : ∀ r : ℝ, R₀ < r → (r ^ 2 : ℂ) * deriv (deriv y) r + (r : ℂ) * deriv y r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * y r = 0)
    (hdec : Tendsto (fun R ↦ ∫ r in R..(R + 1), r * ‖y r‖ ^ 2) atTop (𝓝 0)) :
    ∀ r > R₀, y r = 0 := by
  have hcomp : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z : ℂ, L z ^ 2 ≤ ‖z‖ ^ 2) →
      (∀ (a : ℝ) (z : ℂ), L ((a : ℂ) * z) = a * L z) → ∀ r > R₀, L (y r) = 0 := by
    intro L hLn hLs
    have hd1 : ∀ r > R₀, deriv (fun t ↦ L (y t)) r = L (deriv y r) := fun r hr ↦
      (L.hasFDerivAt.comp_hasDerivAt r (deriv_of_contDiffOn_two hy hr).1.hasDerivAt).deriv
    have hd2 : ∀ r > R₀, deriv (deriv (fun t ↦ L (y t))) r = L (deriv (deriv y) r) := fun r hr ↦
      ((L.hasFDerivAt.comp_hasDerivAt r
        (deriv_of_contDiffOn_two hy hr).2.hasDerivAt).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using hd1 t ht)).deriv
    refine besselODE_real_eq_zero_of_integral_tendsto_zero hk hR₀ (L.contDiff.comp_contDiffOn hy)
      (fun r hr ↦ by
        rw [hd1 r hr, hd2 r hr]
        have h0 := congr_arg L (hode r hr)
        rw [map_zero, map_add, map_add, show (r ^ 2 : ℂ) = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          hLs, hLs, hLs] at h0
        exact h0)
      (squeeze_zero'
        (by filter_upwards [eventually_gt_atTop R₀] with R hR
            exact intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
              mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
        (by filter_upwards [eventually_gt_atTop R₀] with R hR
            have hcy := hy.continuousOn.mono
              (fun t (ht : t ∈ Icc R (R + 1)) ↦ lt_of_lt_of_le hR ht.1)
            have hL_cont : ContinuousOn (fun t ↦ t * L (y t) ^ 2) (Icc R (R + 1)) :=
              continuousOn_id.mul ((L.continuous.comp_continuousOn hcy).pow 2)
            exact intervalIntegral.integral_mono_on (by linarith)
              (hL_cont.intervalIntegrable_of_Icc (by linarith))
              ((continuousOn_id.mul (hcy.norm.pow 2)).intervalIntegrable_of_Icc (by linarith))
              fun t ht ↦ mul_le_mul_of_nonneg_left (hLn (y t)) (by linarith [ht.1])) hdec)
  intro r hr
  exact Complex.ext
    (hcomp Complex.reCLM (fun z ↦ by
      rw [Complex.reCLM_apply, Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.im])
      (fun a z ↦ by simp) r hr)
    (hcomp Complex.imCLM (fun z ↦ by
      rw [Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.re])
      (fun a z ↦ by simp) r hr)

/-- **1D Complex Bessel ODE Rellich Uniqueness (Pointwise Decay Form)**:
Let `k > 0`, `R₀ ≥ 0`, `n : ℤ`, and let `y : ℝ → ℂ` be `C²` on `(R₀, ∞)` solving the Bessel ODE
`r² y'' + r y' + (k² r² - n²) y = 0`. If `Real.sqrt r * ‖y r‖ → 0` as `r → ∞`, then `y r = 0` for
all `r > R₀`. -/
theorem besselODE_eq_zero_of_sqrt_tendsto_zero
    {k R₀ : ℝ} {n : ℤ} {y : ℝ → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hy : ContDiffOn ℝ 2 y (Ioi R₀))
    (hode : ∀ r : ℝ, R₀ < r → (r ^ 2 : ℂ) * deriv (deriv y) r + (r : ℂ) * deriv y r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * y r = 0)
    (hdec : Tendsto (fun r ↦ Real.sqrt r * ‖y r‖) atTop (𝓝 0)) :
    ∀ r > R₀, y r = 0 := by
  apply besselODE_eq_zero_of_integral_tendsto_zero hk hR₀ hy hode
  have hsq : Tendsto (fun r ↦ r * ‖y r‖ ^ 2) atTop (𝓝 0) := by
    have h1 := hdec.pow 2; rw [zero_pow two_ne_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; rw [mul_pow, Real.sq_sqrt hr]
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hsq (ε / 2) (half_pos hε)
  refine ⟨max N (R₀ + 1), fun R hR ↦ ?_⟩
  have hR_gt : R₀ < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
  have hsub : Icc R (R + 1) ⊆ Ioi R₀ := fun t ht ↦ lt_of_lt_of_le hR_gt ht.1
  have hcont : ContinuousOn (fun r ↦ r * ‖y r‖ ^ 2) (Icc R (R + 1)) :=
    continuousOn_id.mul ((hy.continuousOn.mono hsub).norm.pow 2)
  have hnn : 0 ≤ ∫ r in R..(R + 1), r * ‖y r‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
  have hle : ∫ r in R..(R + 1), r * ‖y r‖ ^ 2 ≤ ε / 2 := by
    calc ∫ r in R..(R + 1), r * ‖y r‖ ^ 2 ≤ ∫ _ in R..(R + 1), (ε / 2 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hcont.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const fun t ht ↦ by
            have := hN t (le_trans (le_trans (le_max_left _ _) hR) ht.1)
            rw [Real.dist_eq, sub_zero] at this; exact (abs_lt.mp this).2.le
      _ = ε / 2 := by simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

end BesselLyapunov

/-! ### 1D Bessel Radial Flux and Entire Radiating Uniqueness -/

section BesselFlux

/-- Radial energy flux `r · Im(conj(y r) · y' r)` of a complex radial profile `y : ℝ → ℂ`. -/
noncomputable def besselFlux (y : ℝ → ℂ) (r : ℝ) : ℝ := r * (star (y r) * deriv y r).im

/-- Definitional unfolding of `besselFlux`. -/
lemma besselFlux_def (y : ℝ → ℂ) (r : ℝ) :
    besselFlux y r = r * (star (y r) * deriv y r).im := rfl

/-- At `r = 0`, the radial flux `besselFlux y 0` vanishes. -/
@[simp, grind =] lemma besselFlux_zero_pt (y : ℝ → ℂ) : besselFlux y 0 = 0 := by
  simp [besselFlux_def]

/-- The radial flux of the identically zero profile vanishes everywhere. -/
@[simp, grind =] lemma besselFlux_zero (r : ℝ) : besselFlux 0 r = 0 := by simp [besselFlux_def]

/-- Pointwise radial radiation norm splitting:
`r ‖y'(r) - i k y(r)‖² = r ‖y'(r)‖² + k² r ‖y(r)‖² - 2 k · besselFlux y r`. -/
lemma besselFlux_radiation_norm_sq (k : ℝ) (y : ℝ → ℂ) (r : ℝ) :
    r * ‖deriv y r - Complex.I * (k : ℂ) * y r‖ ^ 2 =
      r * ‖deriv y r‖ ^ 2 + k ^ 2 * r * ‖y r‖ ^ 2 - 2 * k * besselFlux y r := by
  rw [besselFlux_def, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Derivative of `besselFlux y` vanishes on `(0, ∞)` for any `C²` solution of Bessel's ODE. -/
theorem hasDerivAt_besselFlux_eq_zero {k : ℝ} {n : ℤ} {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Ioi (0 : ℝ)))
    (hode : ∀ r : ℝ, 0 < r → (r ^ 2 : ℂ) * deriv (deriv y) r + (r : ℂ) * deriv y r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * y r = 0)
    {r : ℝ} (hr : 0 < r) : HasDerivAt (besselFlux y) 0 r := by
  obtain ⟨hd1, hd2⟩ := deriv_of_contDiffOn_two hy hr
  have hstar : HasDerivAt (fun t ↦ star (y t)) (star (deriv y r)) r :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hd1.hasDerivAt
  have hrc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) r :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id' r)
  have him : HasDerivAt (besselFlux y)
      ((1 : ℂ) * (star (y r) * deriv y r) +
        (r : ℂ) * (star (deriv y r) * deriv y r + star (y r) * deriv (deriv y) r)).im r := by
    refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
      (hrc.fun_mul (hstar.fun_mul hd2.hasDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [besselFlux_def])).congr_deriv (by simp)
  apply him.congr_deriv
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcomb : (r : ℂ) * deriv (deriv y) r + deriv y r =
      -(((k ^ 2 * r - (n : ℝ) ^ 2 / r : ℝ) : ℂ)) * y r := by
    apply mul_left_cancel₀ hr_ne
    have h1 : (r : ℂ) * (((k ^ 2 * r - (n : ℝ) ^ 2 / r : ℝ) : ℂ)) =
        ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hr_ne]
    linear_combination hode r hr + h1 * y r
  have hexpr : (1 : ℂ) * (star (y r) * deriv y r) +
      (r : ℂ) * (star (deriv y r) * deriv y r + star (y r) * deriv (deriv y) r) =
      (r : ℂ) * (star (deriv y r) * deriv y r) -
        (((k ^ 2 * r - (n : ℝ) ^ 2 / r : ℝ) : ℂ)) * (star (y r) * y r) := by
    linear_combination star (y r) * hcomb
  rw [hexpr]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Conservation of `besselFlux y` on `(0, ∞)` for any `C²` solution of Bessel's ODE. -/
theorem besselFlux_eq_const {k : ℝ} {n : ℤ} {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Ioi (0 : ℝ)))
    (hode : ∀ r : ℝ, 0 < r → (r ^ 2 : ℂ) * deriv (deriv y) r + (r : ℂ) * deriv y r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * y r = 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : besselFlux y r₁ = besselFlux y r₂ := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (besselFlux y) 0 r :=
    fun r hr ↦ hasDerivAt_besselFlux_eq_zero hy hode hr
  have hmono : MonotoneOn (besselFlux y) (Ioi (0 : ℝ)) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) hd fun _ _ ↦ le_rfl
  have hneg : MonotoneOn (fun r ↦ -besselFlux y r) (Ioi (0 : ℝ)) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0)
      (fun r hr ↦ by convert (hd r hr).neg using 1; simp) fun _ _ ↦ le_rfl
  rcases le_total r₁ r₂ with h | h
  · exact le_antisymm (hmono hr₁ hr₂ h) (neg_le_neg_iff.mp (hneg hr₁ hr₂ h))
  · exact le_antisymm (neg_le_neg_iff.mp (hneg hr₂ hr₁ h)) (hmono hr₂ hr₁ h)

/-- **1D Bessel Zero-Flux Radiating Uniqueness**:
Let `k > 0`, `n : ℤ`, and `y : ℝ → ℂ` be `C²` on `(0, ∞)` solving Bessel's ODE. If
`besselFlux y r → 0` as `r → 0⁺` and `Real.sqrt r * ‖y'(r) - i k y(r)‖ → 0` as `r → ∞`,
then `y r = 0` for all `r > 0`. -/
theorem besselODE_eq_zero_of_radiation_of_origin_flux
    {k : ℝ} {n : ℤ} {y : ℝ → ℂ} (hk : 0 < k)
    (hy : ContDiffOn ℝ 2 y (Ioi (0 : ℝ)))
    (hode : ∀ r : ℝ, 0 < r → (r ^ 2 : ℂ) * deriv (deriv y) r + (r : ℂ) * deriv y r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * y r = 0)
    (hflux : Tendsto (besselFlux y) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrad : Tendsto (fun r ↦ Real.sqrt r * ‖deriv y r - Complex.I * (k : ℂ) * y r‖)
      atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → y r = 0 := by
  have hflux_zero : ∀ r : ℝ, 0 < r → besselFlux y r = 0 := fun r hr ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using besselFlux_eq_const hy hode hr ht)) hflux
  apply besselODE_eq_zero_of_sqrt_tendsto_zero hk le_rfl hy hode
  refine squeeze_zero' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _; positivity)
    ?_ (by simpa using hrad.const_mul k⁻¹)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hsplit := besselFlux_radiation_norm_sq k y r
  rw [hflux_zero r hr, mul_zero, sub_zero] at hsplit
  have hsq : (k * (Real.sqrt r * ‖y r‖)) ^ 2 ≤
      (Real.sqrt r * ‖deriv y r - Complex.I * (k : ℂ) * y r‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr.le]
    have : 0 ≤ r * ‖deriv y r‖ ^ 2 := by positivity
    linarith
  have h1 : k * (Real.sqrt r * ‖y r‖) ≤ Real.sqrt r * ‖deriv y r - Complex.I * (k : ℂ) * y r‖ := by
    nlinarith [mul_nonneg hk.le (mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg (y r))),
      mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg (deriv y r - Complex.I * (k : ℂ) * y r))]
  rwa [← le_div_iff₀' hk, div_eq_inv_mul] at h1

end BesselFlux

end Elasticity
