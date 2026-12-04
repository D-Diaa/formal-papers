module

public import PaperLib.Analysis.RotationalWaterWaves.DispersionSpectrum

import PaperLib.Analysis.RotationalWaterWaves.StripHolder
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Picone–Poincaré Uniform Spectral Gap

For a principal Sturm–Liouville dispersion eigenpair $(\lambda_1, \varphi_1)$ on $[0, 1]$ with
uniform bounds $0 < m_0 \le H_p \le M_0$, $c_\varphi p \le \varphi_1(p) \le C_\varphi$, and
$c_\varphi \le \varphi_1'(p) \le C_\varphi$, this module establishes the uniform
Picone–Poincaré coercivity estimate on the $\varphi_1$-orthogonal complement for both real- and
complex-valued $C^1([0, 1])$ functions vanishing at $p = 0$.

## Main declarations

- `WaterWave.picone_poincare_real`: uniform positive-definite lower bound on the Robin quadratic
  form $\int_0^1 (u')^2 / H_p^3 - u(1)^2$ for real $u \in C^1([0, 1])$ with $u(0) = 0$ and
  $\int_0^1 (\varphi_1 / H_p) u = 0$.
- `WaterWave.picone_poincare_complex`: complex-valued counterpart obtained by applying
  `picone_poincare_real` to the real and imaginary parts.
-/

namespace WaterWave

open MeasureTheory Set intervalIntegral

section PiconePoincare

/-- One-dimensional weighted boundary trace inequality on $[0, 1]$:
$u(1)^2 \le \frac{1}{2} \int_0^1 (u')^2 / a^3 + C_{\mathrm{tr}} \int_0^1 u^2 / a$
for every $C^1([0, 1])$ real function $u$ whenever $0 < m_0 \le a(p) \le M_0$. -/
private lemma trace_sq_le_energy_add_l2 {a u u' : ℝ → ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (ha_cont : ContinuousOn a (Icc (0 : ℝ) 1))
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ a p ∧ a p ≤ M₀)
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1)) :
    u 1 ^ 2 ≤ (1 / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) +
      (M₀ + 2 * M₀ ^ 4) * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p) := by
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hF_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ t * u t ^ 2) (u p ^ 2 + 2 * p * u p * u' p) (Icc (0 : ℝ) 1) p :=
    fun p hp ↦ by
      have hd1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Icc (0 : ℝ) 1) p :=
        hasDerivWithinAt_id p _
      have hd2 : HasDerivWithinAt (fun t ↦ u t ^ 2) (2 * u p * u' p) (Icc (0 : ℝ) 1) p :=
        (((hu_d p hp).mul (hu_d p hp)).congr (fun t _ ↦ sq (u t))
          (sq (u p))).congr_deriv (by ring)
      exact (hd1.mul hd2).congr_deriv (by ring)
  have hF'_cont : ContinuousOn (fun p ↦ u p ^ 2 + 2 * p * u p * u' p) (Icc (0 : ℝ) 1) :=
    (hu_cont.pow 2).add (((continuousOn_const.mul continuousOn_id).mul hu_cont).mul hu'_cont)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hF_deriv hF'_cont
  simp only [one_mul, zero_mul, sub_zero] at hftc
  have hint1 : IntervalIntegrable (fun p ↦ u' p ^ 2 / a p ^ 3) volume 0 1 :=
    ((hu'_cont.pow 2).div (ha_cont.pow 3) fun p hp ↦
      pow_ne_zero 3 (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun p ↦ u p ^ 2 / a p) volume 0 1 :=
    ((hu_cont.pow 2).div ha_cont fun p hp ↦
      (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc zero_le_one
  rw [← hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (hF'_cont.intervalIntegrable_of_Icc zero_le_one)
    ((hint1.const_mul _).add (hint2.const_mul _)) fun p hp ↦ ?_
  have ha_pos : 0 < a p := hm₀.trans_le (ha_bdd p hp).1
  have ha_hi : a p ≤ M₀ := (ha_bdd p hp).2
  have hM₀ : 0 < M₀ := ha_pos.trans_le ha_hi
  have hcs : 2 * p * u p * u' p ≤
      (1 / 2) * (u' p ^ 2 / a p ^ 3) + 2 * a p ^ 3 * p ^ 2 * u p ^ 2 := by
    have hsq : 0 ≤ (u' p - 2 * a p ^ 3 * p * u p) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (u' p - 2 * a p ^ 3 * p * u p) ^ 2 / (2 * a p ^ 3) :=
      div_nonneg hsq (by positivity)
    have hexp : (u' p - 2 * a p ^ 3 * p * u p) ^ 2 / (2 * a p ^ 3) =
        (1 / 2) * (u' p ^ 2 / a p ^ 3) - 2 * p * u p * u' p + 2 * a p ^ 3 * p ^ 2 * u p ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith
  have hterm1 : u p ^ 2 ≤ M₀ * (u p ^ 2 / a p) := by
    rw [mul_div_assoc', le_div_iff₀ ha_pos]; nlinarith [sq_nonneg (u p)]
  have hterm2 : 2 * a p ^ 3 * p ^ 2 * u p ^ 2 ≤ 2 * M₀ ^ 4 * (u p ^ 2 / a p) := by
    rw [mul_div_assoc', le_div_iff₀ ha_pos]
    have ha4 : a p ^ 4 ≤ M₀ ^ 4 := pow_le_pow_left₀ ha_pos.le ha_hi 4
    have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
    have hmul : a p ^ 4 * p ^ 2 ≤ M₀ ^ 4 * 1 :=
      mul_le_mul ha4 hp2 (sq_nonneg p) (by positivity)
    calc 2 * a p ^ 3 * p ^ 2 * u p ^ 2 * a p = 2 * a p ^ 4 * p ^ 2 * u p ^ 2 := by ring
      _ ≤ 2 * M₀ ^ 4 * 1 * u p ^ 2 := by nlinarith [sq_nonneg (u p)]
      _ = 2 * M₀ ^ 4 * u p ^ 2 := by ring
  linarith

/-- Elementary Cauchy–Schwarz inequality for continuous integrands on $[p, q]$ weighted by a
positive continuous function $w > 0$:
$\left(\int_p^q f\right)^2 \le \left(\int_p^q w\right)\left(\int_p^q w^{-1} f^2\right)$. -/
private lemma sq_integral_le_weighted_mul {w f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hw_cont : ContinuousOn w (Icc p q)) (hf_cont : ContinuousOn f (Icc p q))
    (hw_pos : ∀ t ∈ Icc p q, 0 < w t) :
    (∫ t in p..q, f t) ^ 2 ≤ (∫ t in p..q, w t) * (∫ t in p..q, (w t)⁻¹ * f t ^ 2) := by
  set A := ∫ t in p..q, w t
  set B := ∫ t in p..q, (w t)⁻¹ * f t ^ 2
  have hB_cont : ContinuousOn (fun t ↦ (w t)⁻¹ * f t ^ 2) (Icc p q) :=
    (hw_cont.inv₀ fun t ht ↦ (hw_pos t ht).ne').mul (hf_cont.pow 2)
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hpq fun t ht ↦ (hw_pos t ht).le
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * (∫ t in p..q, f t) + B := fun r ↦ by
    have h1 : 0 ≤ ∫ t in p..q, (r * Real.sqrt (w t) - (Real.sqrt (w t))⁻¹ * f t) ^ 2 :=
      intervalIntegral.integral_nonneg hpq fun _ _ ↦ sq_nonneg _
    have hpt : EqOn (fun t ↦ (r * Real.sqrt (w t) - (Real.sqrt (w t))⁻¹ * f t) ^ 2)
        (fun t ↦ r ^ 2 * w t - 2 * r * f t + (w t)⁻¹ * f t ^ 2) (uIcc p q) := fun t ht ↦ by
      rw [uIcc_of_le hpq] at ht
      have hwt := hw_pos t ht
      have hsq1 : Real.sqrt (w t) ^ 2 = w t := Real.sq_sqrt hwt.le
      have hsq2 : ((Real.sqrt (w t))⁻¹) ^ 2 = (w t)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hwt.le]
      have hprod : Real.sqrt (w t) * (Real.sqrt (w t))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hwt).ne'
      calc (r * Real.sqrt (w t) - (Real.sqrt (w t))⁻¹ * f t) ^ 2
          = r ^ 2 * Real.sqrt (w t) ^ 2 -
              2 * r * (Real.sqrt (w t) * (Real.sqrt (w t))⁻¹) * f t +
              ((Real.sqrt (w t))⁻¹) ^ 2 * f t ^ 2 := by ring
        _ = _ := by rw [hsq1, hsq2, hprod]; ring
    have heq : (∫ t in p..q, (r * Real.sqrt (w t) - (Real.sqrt (w t))⁻¹ * f t) ^ 2) =
        r ^ 2 * A - 2 * r * (∫ t in p..q, f t) + B := by
      rw [intervalIntegral.integral_congr hpt,
        intervalIntegral.integral_add
          (((hw_cont.intervalIntegrable_of_Icc hpq).const_mul _).sub
            ((hf_cont.intervalIntegrable_of_Icc hpq).const_mul _))
          (hB_cont.intervalIntegrable_of_Icc hpq),
        intervalIntegral.integral_sub
          ((hw_cont.intervalIntegrable_of_Icc hpq).const_mul _)
          ((hf_cont.intervalIntegrable_of_Icc hpq).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  by_cases hA0 : A = 0
  · have h2 : ∀ r : ℝ, 0 ≤ -(2 * r * (∫ t in p..q, f t)) + B := fun r ↦ by
      have := hquad r; rw [hA0, mul_zero, zero_sub] at this; exact this
    have hzero : ∫ t in p..q, f t = 0 := by
      by_contra hne
      have := h2 ((B + 1) / (2 * ∫ t in p..q, f t))
      have hcalc : 2 * ((B + 1) / (2 * ∫ t in p..q, f t)) * (∫ t in p..q, f t) = B + 1 := by
        field_simp [hne]
      linarith
    rw [hzero, sq, zero_mul, hA0, zero_mul]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad ((∫ t in p..q, f t) / A)
    have hsimp : ((∫ t in p..q, f t) / A) ^ 2 * A -
        2 * ((∫ t in p..q, f t) / A) * (∫ t in p..q, f t) + B =
        B - (∫ t in p..q, f t) ^ 2 / A := by field_simp [hA_pos.ne']; ring
    rw [hsimp] at hmin
    exact ((div_le_iff₀ hA_pos).mp (by linarith)).trans_eq (mul_comm _ _)

/-- Picone identity on $[\varepsilon, 1]$ for a principal dispersion eigenpair
$(\lambda_1, \varphi_1)$ and $u \in C^1([0, 1])$. -/
private lemma picone_identity_subinterval {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {u u' : ℝ → ℝ}
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let a := laminarDerivProfile Ω s
    let y' : ℝ → ℝ := fun p ↦
      (u' p * φ p - u p * derivWithin φ (Icc (0 : ℝ) 1) p) / φ p ^ 2
    (∫ p in ε..1, φ p ^ 2 / a p ^ 3 * y' p ^ 2) ≤
      (∫ p in ε..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2 +
        derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2 := by
  intro a y'
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hsub : Icc ε 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hε.1.le
  have hφ_pos_sub : ∀ p ∈ Icc ε 1, 0 < φ p := fun p hp ↦
    (mul_pos hcφ (hε.1.trans_le hp.1)).trans_le (hφ_bdd p (hsub hp)).1
  set G : ℝ → ℝ := fun p ↦
    derivWithin φ (Icc (0 : ℝ) 1) p / a p ^ 3 * (u p ^ 2 / φ p)
  set G' : ℝ → ℝ := fun p ↦
    u' p ^ 2 / a p ^ 3 - φ p ^ 2 / a p ^ 3 * y' p ^ 2 - lam ^ 2 * (u p ^ 2 / a p)
  have hdG : ∀ p ∈ Icc ε 1, HasDerivWithinAt G (G' p) (Icc ε 1) p := fun p hp ↦ by
    have hp1 := hsub hp
    have hφp : φ p ≠ 0 := (hφ_pos_sub p hp).ne'
    have hap : a p ≠ 0 := (hm₀.trans_le (ha_bdd p hp1).1).ne'
    have hd1 : HasDerivWithinAt (fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / a τ ^ 3)
        (-(lam ^ 2) * (φ p / a p)) (Icc ε 1) p :=
      (hprinc.robin.2.2.2.2 p hp1).mono hsub
    have hd2 : HasDerivWithinAt (fun τ ↦ u τ ^ 2 / φ τ)
        ((2 * u p * u' p * φ p - u p ^ 2 * derivWithin φ (Icc (0 : ℝ) 1) p) / φ p ^ 2)
        (Icc ε 1) p := by
      have hu2 : HasDerivWithinAt (fun τ ↦ u τ ^ 2) (2 * u p * u' p) (Icc ε 1) p := by
        have hd_sub := (hu_d p hp1).mono hsub
        exact ((hd_sub.mul hd_sub).congr (fun τ _ ↦ sq (u τ))
          (sq (u p))).congr_deriv (by ring)
      exact HasDerivWithinAt.div hu2 ((hprinc.robin.hasDerivWithinAt_phi hp1).mono hsub) hφp
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [G', y']; field_simp [hφp, hap]; ring
  have hφ_c := hprinc.robin.continuousOn_phi.mono hsub
  have hφ'_c := hprinc.robin.continuousOn_derivWithin.mono hsub
  have hu_c := hu_cont.mono hsub
  have hu'_c := hu'_cont.mono hsub
  have ha_c := ha_cont.mono hsub
  have hy'_c : ContinuousOn y' (Icc ε 1) :=
    ((hu'_c.mul hφ_c).sub (hu_c.mul hφ'_c)).div (hφ_c.pow 2) fun p hp ↦
      pow_ne_zero 2 (hφ_pos_sub p hp).ne'
  have hc_u' : ContinuousOn (fun p ↦ u' p ^ 2 / a p ^ 3) (Icc ε 1) :=
    (hu'_c.pow 2).div (ha_c.pow 3) fun p hp ↦
      pow_ne_zero 3 (hm₀.trans_le (ha_bdd p (hsub hp)).1).ne'
  have hc_y' : ContinuousOn (fun p ↦ φ p ^ 2 / a p ^ 3 * y' p ^ 2) (Icc ε 1) :=
    ((hφ_c.pow 2).div (ha_c.pow 3) fun p hp ↦
      pow_ne_zero 3 (hm₀.trans_le (ha_bdd p (hsub hp)).1).ne').mul (hy'_c.pow 2)
  have hc_u : ContinuousOn (fun p ↦ lam ^ 2 * (u p ^ 2 / a p)) (Icc ε 1) :=
    continuousOn_const.mul ((hu_c.pow 2).div ha_c fun p hp ↦
      (hm₀.trans_le (ha_bdd p (hsub hp)).1).ne')
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hε.2.le hdG ((hc_u'.sub hc_y').sub hc_u)
  have hG1 : G 1 = u 1 ^ 2 := by
    dsimp only [G]
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have ha1 : a 1 ≠ 0 := (hm₀.trans_le (ha_bdd 1 h1).1).ne'
    have hφ1 : φ 1 ≠ 0 := (hφ_pos_sub 1 ⟨hε.2.le, le_rfl⟩).ne'
    have hrob : derivWithin φ (Icc (0 : ℝ) 1) 1 = a 1 ^ 3 * φ 1 := hprinc.robin.2.2.2.1
    rw [hrob]; field_simp [ha1, hφ1]
  have hGe : G ε = derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2 := by
    dsimp only [G]; ring
  have hnonneg : 0 ≤ ∫ p in ε..1, lam ^ 2 * (u p ^ 2 / a p) :=
    intervalIntegral.integral_nonneg hε.2.le fun p hp ↦
      mul_nonneg (sq_nonneg lam)
        (div_nonneg (sq_nonneg _) (hm₀.trans_le (ha_bdd p (hsub hp)).1).le)
  rw [hG1, hGe] at hftc
  have hsplit : (∫ p in ε..1, G' p) =
      (∫ p in ε..1, u' p ^ 2 / a p ^ 3) - (∫ p in ε..1, φ p ^ 2 / a p ^ 3 * y' p ^ 2) -
        (∫ p in ε..1, lam ^ 2 * (u p ^ 2 / a p)) := by
    dsimp only [G']
    rw [intervalIntegral.integral_sub
        ((hc_u'.intervalIntegrable_of_Icc (μ := volume) hε.2.le).sub
          (hc_y'.intervalIntegrable_of_Icc (μ := volume) hε.2.le))
        (hc_u.intervalIntegrable_of_Icc (μ := volume) hε.2.le),
      intervalIntegral.integral_sub (hc_u'.intervalIntegrable_of_Icc (μ := volume) hε.2.le)
        (hc_y'.intervalIntegrable_of_Icc (μ := volume) hε.2.le)]
  linarith

/-- Weighted Poincaré variance inequality on $[\varepsilon, 1]$ for $y = u / \varphi_1$ with
weight $\rho = \varphi_1^2 / a$. -/
private lemma weighted_variance_le_picone {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hφ_lin : ∀ p ∈ Icc (0 : ℝ) 1, φ p ≤ Cφ * p)
    {u u' : ℝ → ℝ}
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let a := laminarDerivProfile Ω s
    let y : ℝ → ℝ := fun p ↦ u p / φ p
    let y' : ℝ → ℝ := fun p ↦
      (u' p * φ p - u p * derivWithin φ (Icc (0 : ℝ) 1) p) / φ p ^ 2
    let ρ : ℝ → ℝ := fun p ↦ φ p ^ 2 / a p
    (∫ p in ε..1, ρ p) * (∫ p in ε..1, ρ p * y p ^ 2) -
        (∫ p in ε..1, ρ p * y p) ^ 2 ≤
      (M₀ ^ 3 * Cφ ^ 4 / (cφ ^ 2 * m₀ ^ 2)) * (∫ p in ε..1, φ p ^ 2 / a p ^ 3 * y' p ^ 2) := by
  intro a y y' ρ
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  set Kvar : ℝ := M₀ ^ 3 * Cφ ^ 4 / (cφ ^ 2 * m₀ ^ 2)
  have hKvar_pos : 0 < Kvar := by positivity
  have hsub : Icc ε 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hε.1.le
  have hφ_pos_sub : ∀ p ∈ Icc ε 1, 0 < φ p := fun p hp ↦
    (mul_pos hcφ (hε.1.trans_le hp.1)).trans_le (hφ_bdd p (hsub hp)).1
  have hρ_cont : ContinuousOn ρ (Icc ε 1) :=
    ((hprinc.robin.continuousOn_phi.mono hsub).pow 2).div (ha_cont.mono hsub) fun p hp ↦
      (hm₀.trans_le (ha_bdd p (hsub hp)).1).ne'
  have hy_cont : ContinuousOn y (Icc ε 1) :=
    (hu_cont.mono hsub).div (hprinc.robin.continuousOn_phi.mono hsub) fun p hp ↦
      (hφ_pos_sub p hp).ne'
  have hy'_cont : ContinuousOn y' (Icc ε 1) :=
    (((hu'_cont.mono hsub).mul (hprinc.robin.continuousOn_phi.mono hsub)).sub
      ((hu_cont.mono hsub).mul (hprinc.robin.continuousOn_derivWithin.mono hsub))).div
      ((hprinc.robin.continuousOn_phi.mono hsub).pow 2) fun p hp ↦
        pow_ne_zero 2 (hφ_pos_sub p hp).ne'
  have hy_d : ∀ p ∈ Icc ε 1, HasDerivWithinAt y (y' p) (Icc ε 1) p := fun p hp ↦
    HasDerivWithinAt.div ((hu_d p (hsub hp)).mono hsub)
      ((hprinc.robin.hasDerivWithinAt_phi (hsub hp)).mono hsub) (hφ_pos_sub p hp).ne'
  set E : ℝ := ∫ t in ε..1, φ t ^ 2 / a t ^ 3 * y' t ^ 2
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg hε.2.le fun t ht ↦
    mul_nonneg (div_nonneg (sq_nonneg _)
      (pow_pos (hm₀.trans_le (ha_bdd t (hsub ht)).1) 3).le) (sq_nonneg _)
  have hdiff_sq : ∀ p ∈ Icc ε 1, ∀ q ∈ Icc ε 1, p ≤ q →
      (y q - y p) ^ 2 ≤ (M₀ ^ 3 / (cφ ^ 2 * p)) * E := by
    intro p hp q hq hpq
    have hp_pos : 0 < p := hε.1.trans_le hp.1
    have hq_pos : 0 < q := hp_pos.trans_le hpq
    have hsub_pq : Icc p q ⊆ Icc ε 1 := Icc_subset_Icc hp.1 hq.2
    have hftc_y := integral_eq_sub_of_hasDerivWithinAt_Icc hpq
      (fun t ht ↦ (hy_d t (hsub_pq ht)).mono hsub_pq) (hy'_cont.mono hsub_pq)
    have hA_cont : ContinuousOn (fun t ↦ a t ^ 3 / φ t ^ 2) (Icc p q) :=
      ((ha_cont.mono (hsub_pq.trans hsub)).pow 3).div
        ((hprinc.robin.continuousOn_phi.mono (hsub_pq.trans hsub)).pow 2)
        fun t ht ↦ pow_ne_zero 2 (hφ_pos_sub t (hsub_pq ht)).ne'
    have hcs := sq_integral_le_weighted_mul hpq hA_cont (hy'_cont.mono hsub_pq) fun t ht ↦
      div_pos (pow_pos (hm₀.trans_le (ha_bdd t (hsub (hsub_pq ht))).1) 3)
        (pow_pos (hφ_pos_sub t (hsub_pq ht)) 2)
    have hinv_eq : (∫ t in p..q, (a t ^ 3 / φ t ^ 2)⁻¹ * y' t ^ 2) =
        ∫ t in p..q, φ t ^ 2 / a t ^ 3 * y' t ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [inv_div]
    rw [hinv_eq] at hcs
    have hA_le : (∫ t in p..q, a t ^ 3 / φ t ^ 2) ≤ M₀ ^ 3 / (cφ ^ 2 * p) := by
      have hc_inv : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Icc p q) :=
        continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
          pow_ne_zero 2 (hp_pos.trans_le ht.1).ne'
      have hftc_inv : (∫ t in p..q, (M₀ ^ 3 / cφ ^ 2) * (1 / t ^ 2)) =
          (M₀ ^ 3 / cφ ^ 2) * (1 / p - 1 / q) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hd_inv : ∀ t ∈ Icc p q, HasDerivWithinAt (fun x : ℝ ↦ -(1 / x)) (1 / t ^ 2)
            (Icc p q) t := fun t ht ↦ by
          have ht_pos : 0 < t := hp_pos.trans_le ht.1
          have h1 := ((hasDerivAt_inv ht_pos.ne').neg).hasDerivWithinAt (s := Icc p q)
          exact h1.congr (fun x _ ↦ by simp [one_div]) (by simp [one_div])
            |>.congr_deriv (by ring)
        rw [integral_eq_sub_of_hasDerivWithinAt_Icc hpq hd_inv hc_inv]; ring
      have hmono : (∫ t in p..q, a t ^ 3 / φ t ^ 2) ≤
          ∫ t in p..q, (M₀ ^ 3 / cφ ^ 2) * (1 / t ^ 2) := by
        refine intervalIntegral.integral_mono_on hpq (hA_cont.intervalIntegrable_of_Icc hpq)
          ((continuousOn_const.mul hc_inv).intervalIntegrable_of_Icc hpq)
          fun t ht ↦ ?_
        have ht_pos : 0 < t := hp_pos.trans_le ht.1
        have ha_p := hm₀.trans_le (ha_bdd t (hsub (hsub_pq ht))).1
        rw [show (M₀ ^ 3 / cφ ^ 2) * (1 / t ^ 2) = M₀ ^ 3 / (cφ * t) ^ 2 by ring]
        exact div_le_div₀ (by positivity)
          (pow_le_pow_left₀ ha_p.le (ha_bdd t (hsub (hsub_pq ht))).2 3)
          (by positivity)
          (pow_le_pow_left₀ (by positivity) (hφ_bdd t (hsub (hsub_pq ht))).1 2)
      calc (∫ t in p..q, a t ^ 3 / φ t ^ 2)
          ≤ (M₀ ^ 3 / cφ ^ 2) * (1 / p - 1 / q) := hmono.trans_eq hftc_inv
        _ ≤ (M₀ ^ 3 / cφ ^ 2) * (1 / p) := by
            have : 0 ≤ 1 / q := by positivity
            nlinarith [show 0 ≤ M₀ ^ 3 / cφ ^ 2 by positivity]
        _ = M₀ ^ 3 / (cφ ^ 2 * p) := by ring
    have hB_le : (∫ t in p..q, φ t ^ 2 / a t ^ 3 * y' t ^ 2) ≤ E := by
      have hcontE : ContinuousOn (fun t ↦ φ t ^ 2 / a t ^ 3 * y' t ^ 2) (Icc ε 1) :=
        (((hprinc.robin.continuousOn_phi.mono hsub).pow 2).div
          ((ha_cont.mono hsub).pow 3) fun t ht ↦
            pow_ne_zero 3 (hm₀.trans_le (ha_bdd t (hsub ht)).1).ne').mul (hy'_cont.pow 2)
      have hnnE : ∀ t ∈ Icc ε 1, 0 ≤ φ t ^ 2 / a t ^ 3 * y' t ^ 2 := fun t ht ↦
        mul_nonneg (div_nonneg (sq_nonneg _)
          (pow_pos (hm₀.trans_le (ha_bdd t (hsub ht)).1) 3).le) (sq_nonneg _)
      have h1 : 0 ≤ ∫ t in ε..p, φ t ^ 2 / a t ^ 3 * y' t ^ 2 :=
        intervalIntegral.integral_nonneg hp.1 fun t ht ↦ hnnE t ⟨ht.1, ht.2.trans hp.2⟩
      have h2 : 0 ≤ ∫ t in q..1, φ t ^ 2 / a t ^ 3 * y' t ^ 2 :=
        intervalIntegral.integral_nonneg hq.2 fun t ht ↦ hnnE t ⟨hq.1.trans ht.1, ht.2⟩
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        ((hcontE.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc (μ := volume) hp.1)
        ((hcontE.mono (Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc (μ := volume) hpq)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        ((hcontE.mono (Icc_subset_Icc_right hq.2)).intervalIntegrable_of_Icc (μ := volume) hq.1)
        ((hcontE.mono (Icc_subset_Icc_left hq.1)).intervalIntegrable_of_Icc (μ := volume) hq.2)
      dsimp only [E]; linarith
    have hB_nn : 0 ≤ ∫ t in p..q, φ t ^ 2 / a t ^ 3 * y' t ^ 2 :=
      intervalIntegral.integral_nonneg hpq fun t ht ↦
        mul_nonneg (div_nonneg (sq_nonneg _)
          (pow_pos (hm₀.trans_le (ha_bdd t (hsub (hsub_pq ht))).1) 3).le) (sq_nonneg _)
    rw [← hftc_y]
    exact hcs.trans (mul_le_mul hA_le hB_le hB_nn (by positivity))
  have hint_ρ : IntervalIntegrable ρ volume ε 1 :=
    hρ_cont.intervalIntegrable_of_Icc (μ := volume) hε.2.le
  have hint_ρy : IntervalIntegrable (fun q ↦ ρ q * y q) volume ε 1 :=
    (hρ_cont.mul hy_cont).intervalIntegrable_of_Icc (μ := volume) hε.2.le
  have hint_ρy2 : IntervalIntegrable (fun q ↦ ρ q * y q ^ 2) volume ε 1 :=
    (hρ_cont.mul (hy_cont.pow 2)).intervalIntegrable_of_Icc (μ := volume) hε.2.le
  have hinner_eq : ∀ p ∈ Icc ε 1,
      (∫ q in ε..1, ρ p * ρ q * (y q - y p) ^ 2) =
        ρ p * (∫ q in ε..1, ρ q * y q ^ 2) -
          2 * (ρ p * y p) * (∫ q in ε..1, ρ q * y q) +
          (ρ p * y p ^ 2) * (∫ q in ε..1, ρ q) := fun p _ ↦ by
    have hpt : ∀ q : ℝ, ρ p * ρ q * (y q - y p) ^ 2 =
        ρ p * (ρ q * y q ^ 2) - (2 * (ρ p * y p)) * (ρ q * y q) +
          (ρ p * y p ^ 2) * ρ q := fun q ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
        ((hint_ρy2.const_mul _).sub (hint_ρy.const_mul _)) (hint_ρ.const_mul _),
      intervalIntegral.integral_sub (hint_ρy2.const_mul _) (hint_ρy.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hvar_id : (∫ p in ε..1, ρ p) * (∫ p in ε..1, ρ p * y p ^ 2) -
      (∫ p in ε..1, ρ p * y p) ^ 2 =
      (1 / 2) * ∫ p in ε..1, ∫ q in ε..1, ρ p * ρ q * (y q - y p) ^ 2 := by
    have hcongr : (∫ p in ε..1, ∫ q in ε..1, ρ p * ρ q * (y q - y p) ^ 2) =
        ∫ p in ε..1, (ρ p * (∫ q in ε..1, ρ q * y q ^ 2) -
          2 * (ρ p * y p) * (∫ q in ε..1, ρ q * y q) +
          (ρ p * y p ^ 2) * (∫ q in ε..1, ρ q)) :=
      intervalIntegral.integral_congr fun p hp ↦
        hinner_eq p (by rwa [uIcc_of_le hε.2.le] at hp)
    rw [hcongr,
      intervalIntegral.integral_add
        ((hint_ρ.mul_const _).sub ((hint_ρy.const_mul 2).mul_const _))
        (hint_ρy2.mul_const _),
      intervalIntegral.integral_sub (hint_ρ.mul_const _)
        ((hint_ρy.const_mul 2).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  rw [hvar_id]
  have hρ_le_lin : ∀ p ∈ Icc ε 1, ρ p ≤ (Cφ ^ 2 / m₀) * p := fun p hp ↦ by
    have hp1 := hsub hp
    have hφ_nn : 0 ≤ φ p := (hφ_pos_sub p hp).le
    have hsq : φ p ^ 2 ≤ (Cφ * p) ^ 2 := pow_le_pow_left₀ hφ_nn (hφ_lin p hp1) 2
    have hp2 : p ^ 2 ≤ p := by nlinarith [hp1.1, hp1.2]
    calc ρ p = φ p ^ 2 / a p := rfl
      _ ≤ (Cφ * p) ^ 2 / m₀ := div_le_div₀ (sq_nonneg _) hsq hm₀ (ha_bdd p hp1).1
      _ = (Cφ ^ 2 / m₀) * p ^ 2 := by ring
      _ ≤ (Cφ ^ 2 / m₀) * p := mul_le_mul_of_nonneg_left hp2 (by positivity)
  have hρ_le_const : ∀ p ∈ Icc ε 1, ρ p ≤ Cφ ^ 2 / m₀ := fun p hp ↦
    (hρ_le_lin p hp).trans (by nlinarith [hp.2, show 0 ≤ Cφ ^ 2 / m₀ by positivity])
  have hsym_pt : ∀ p ∈ Icc ε 1, ∀ q ∈ Icc ε 1,
      ρ p * ρ q * (y q - y p) ^ 2 ≤ Kvar * E := by
    intro p hp q hq
    have hρp_nn : 0 ≤ ρ p :=
      div_nonneg (sq_nonneg _) (hm₀.trans_le (ha_bdd p (hsub hp)).1).le
    have hρq_nn : 0 ≤ ρ q :=
      div_nonneg (sq_nonneg _) (hm₀.trans_le (ha_bdd q (hsub hq)).1).le
    rcases le_total p q with hpq | hqp
    · have hp_pos : 0 < p := hε.1.trans_le hp.1
      have h1 : ρ p * ρ q ≤ ((Cφ ^ 2 / m₀) * p) * (Cφ ^ 2 / m₀) :=
        mul_le_mul (hρ_le_lin p hp) (hρ_le_const q hq) hρq_nn (by positivity)
      calc ρ p * ρ q * (y q - y p) ^ 2
          ≤ (((Cφ ^ 2 / m₀) * p) * (Cφ ^ 2 / m₀)) * ((M₀ ^ 3 / (cφ ^ 2 * p)) * E) :=
            mul_le_mul h1 (hdiff_sq p hp q hq hpq) (sq_nonneg _) (by positivity)
        _ = Kvar * E := by dsimp only [Kvar]; field_simp [hp_pos.ne', hm₀.ne', hcφ.ne']
    · have hq_pos : 0 < q := hε.1.trans_le hq.1
      have h1 : ρ p * ρ q ≤ (Cφ ^ 2 / m₀) * ((Cφ ^ 2 / m₀) * q) :=
        mul_le_mul (hρ_le_const p hp) (hρ_le_lin q hq) hρq_nn (by positivity)
      have h2 : (y q - y p) ^ 2 ≤ (M₀ ^ 3 / (cφ ^ 2 * q)) * E := by
        rw [show (y q - y p) ^ 2 = (y p - y q) ^ 2 by ring]
        exact hdiff_sq q hq p hp hqp
      calc ρ p * ρ q * (y q - y p) ^ 2
          ≤ ((Cφ ^ 2 / m₀) * ((Cφ ^ 2 / m₀) * q)) * ((M₀ ^ 3 / (cφ ^ 2 * q)) * E) :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = Kvar * E := by dsimp only [Kvar]; field_simp [hq_pos.ne', hm₀.ne', hcφ.ne']
  have hKE_nn : 0 ≤ Kvar * E := mul_nonneg hKvar_pos.le hE_nn
  have h1mε_le : (1 - ε) * (Kvar * E) ≤ Kvar * E :=
    mul_le_of_le_one_left hKE_nn (by linarith [hε.1])
  have hinner_le : ∀ p ∈ Icc ε 1,
      (∫ q in ε..1, ρ p * ρ q * (y q - y p) ^ 2) ≤ Kvar * E := by
    intro p hp
    have hint_q : IntervalIntegrable (fun q ↦ ρ p * ρ q * (y q - y p) ^ 2) volume ε 1 :=
      (((continuousOn_const.mul hρ_cont).mul
        ((hy_cont.sub continuousOn_const).pow 2))).intervalIntegrable_of_Icc hε.2.le
    have hle := intervalIntegral.integral_mono_on hε.2.le hint_q intervalIntegrable_const
      fun q hq ↦ hsym_pt p hp q hq
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans h1mε_le
  have houter_int : IntervalIntegrable
      (fun p ↦ ∫ q in ε..1, ρ p * ρ q * (y q - y p) ^ 2) volume ε 1 := by
    have hcont_rhs : ContinuousOn (fun p ↦
        ρ p * (∫ q in ε..1, ρ q * y q ^ 2) -
          2 * (ρ p * y p) * (∫ q in ε..1, ρ q * y q) +
          (ρ p * y p ^ 2) * (∫ q in ε..1, ρ q)) (Icc ε 1) :=
      ((hρ_cont.mul continuousOn_const).sub
        ((continuousOn_const.mul (hρ_cont.mul hy_cont)).mul continuousOn_const)).add
        ((hρ_cont.mul (hy_cont.pow 2)).mul continuousOn_const)
    exact (hcont_rhs.congr hinner_eq).intervalIntegrable_of_Icc (μ := volume) hε.2.le
  have houter_le := intervalIntegral.integral_mono_on hε.2.le houter_int
    intervalIntegrable_const hinner_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at houter_le
  linarith

/-- **Real Picone–Poincaré spectral gap on $\varphi_1^\perp$**: for any principal eigenpair
$(\lambda_1, \varphi_1)$ with uniform bounds $m_0 \le a \le M_0$,
$c_\varphi p \le \varphi_1(p) \le C_\varphi$, and $c_\varphi \le \varphi_1'(p) \le C_\varphi$, and
any $C^1([0, 1])$ real function $u$ with $u(0) = 0$ and $\int_0^1 \frac{\varphi_1}{a} u = 0$, the
Robin quadratic form $\int_0^1 \frac{(u')^2}{a^3} - u(1)^2$ controls both the weighted $L^2$ norm
and the Dirichlet energy with explicit positive constants depending only on
$(m_0, M_0, c_\varphi, C_\varphi)$. -/
public theorem picone_poincare_real {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {u u' : ℝ → ℝ}
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    (hu0 : u 0 = 0)
    (horth : (∫ p in (0 : ℝ)..1, φ p / laminarDerivProfile Ω s p * u p) = 0) :
    let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
    let C_tr := M₀ + 2 * M₀ ^ 4
    let θ := μstar / (2 * (C_tr + μstar))
    (θ / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / laminarDerivProfile Ω s p ^ 3) +
      (μstar / 2) * (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) ≤
      (∫ p in (0 : ℝ)..1, u' p ^ 2 / laminarDerivProfile Ω s p ^ 3) - u 1 ^ 2 := by
  intro μstar C_tr θ
  set a := laminarDerivProfile Ω s
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hμstar_pos : 0 < μstar := by positivity
  have hCtr_pos : 0 < C_tr := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 := by
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hφ_lin : ∀ p ∈ Icc (0 : ℝ) 1, φ p ≤ Cφ * p := fun p hp ↦ by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hprinc.robin.hasDerivWithinAt_phi hτ)
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcφ.le.trans (hφ_bdd τ hτ).2.2.1)]
        exact (hφ_bdd τ hτ).2.2.2)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) hp
    rw [hprinc.robin.2.2.1, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hp.1] at hlip
    exact (le_abs_self _).trans hlip
  have hQ_l2 : μstar * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p) ≤
      (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2 := by
    set Q : ℝ := (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2
    set L : ℝ := ∫ p in (0 : ℝ)..1, u p ^ 2 / a p
    set W : ℝ := ∫ p in (0 : ℝ)..1, φ p ^ 2 / a p
    set Kvar : ℝ := M₀ ^ 3 * Cφ ^ 4 / (cφ ^ 2 * m₀ ^ 2)
    have hKvar_pos : 0 < Kvar := by positivity
    have hW_lo : cφ ^ 2 / (3 * M₀) ≤ W := by
      have hint_sq : (∫ p in (0 : ℝ)..1, p ^ 2) = 1 / 3 := by
        have hd : ∀ p ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun t : ℝ ↦ t ^ 3 / 3) (p ^ 2) (Icc (0 : ℝ) 1) p := by
          intro p _
          have h := ((hasDerivAt_pow 3 p).div_const 3).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
          exact h.congr_deriv (by ring)
        rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hd (continuousOn_id.pow 2)]
        norm_num
      have hpow : (∫ p in (0 : ℝ)..1, (cφ ^ 2 / M₀) * p ^ 2) = cφ ^ 2 / (3 * M₀) := by
        rw [intervalIntegral.integral_const_mul, hint_sq]; ring
      rw [← hpow]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
        (((hprinc.robin.continuousOn_phi.pow 2).div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc zero_le_one) ?_
      intro p hp
      rw [show (cφ ^ 2 / M₀) * p ^ 2 = (cφ * p) ^ 2 / M₀ by ring]
      exact div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ (mul_nonneg hcφ.le hp.1) (hφ_bdd p hp).1 2)
        (hm₀.trans_le (ha_bdd p hp).1) (ha_bdd p hp).2
    have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (hm₀.trans_le (ha_bdd p hp).1).le
    have hW_nn : 0 ≤ W := le_trans (by positivity) hW_lo
    obtain ⟨Mu', hMu'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont
    set Mu := max Mu' 0
    have hMu_nn : 0 ≤ Mu := le_max_right _ _
    have hu_lin : ∀ p ∈ Icc (0 : ℝ) 1, |u p| ≤ Mu * p := fun p hp ↦ by
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hu_d
        (fun τ hτ ↦ (hMu' τ hτ).trans (le_max_left Mu' 0))
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) hp
      simpa only [Real.norm_eq_abs, hu0, sub_zero, abs_of_nonneg hp.1] using hlip
    have hpicone := fun (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) ↦
      picone_identity_subinterval hΩ hs hm₀ hcφ ha_bdd hprinc hφ_bdd hu_d hu'_cont hε
    have hvar := fun (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) ↦
      weighted_variance_le_picone hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hφ_lin hu_d hu'_cont hε
    -- Pass to the limit ε → 0+ via elementary uniform error estimates.
    have hWL : W * L ≤ Kvar * Q := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set C1 : ℝ := Cφ ^ 2 / m₀
      set C2 : ℝ := Mu ^ 2 / m₀
      set C3 : ℝ := (Cφ * Mu / m₀) ^ 2
      set C4 : ℝ := Kvar * (Cφ * Mu ^ 2 / (m₀ ^ 3 * cφ))
      set Cerr : ℝ := C1 * L + W * C2 + C3 + C4 + 1
      have hCerr_pos : 0 < Cerr := by positivity
      set ε : ℝ := min (1 / 2) (δ / Cerr)
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hCerr_pos)
      have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt⟩
      have hCerr_eps : Cerr * ε ≤ δ := by
        calc Cerr * ε
            ≤ Cerr * (δ / Cerr) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCerr_pos.le
          _ = δ := mul_div_cancel₀ δ hCerr_pos.ne'
      have hsub : Icc ε 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hε_pos.le
      have hφ_pos_sub : ∀ p ∈ Icc ε 1, 0 < φ p := fun p hp ↦
        (mul_pos hcφ (hε_pos.trans_le hp.1)).trans_le (hφ_bdd p (hsub hp)).1
      have hcomb_ε : (∫ p in ε..1, φ p ^ 2 / a p) * (∫ p in ε..1, u p ^ 2 / a p) -
          (∫ p in ε..1, φ p / a p * u p) ^ 2 ≤
          Kvar * ((∫ p in ε..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2 +
            derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2) := by
        have hv := hvar ε hε
        have hp := hpicone ε hε
        dsimp only at hv hp
        have h1 : (∫ p in ε..1, φ p ^ 2 / a p * (u p / φ p) ^ 2) =
            ∫ p in ε..1, u p ^ 2 / a p :=
          intervalIntegral.integral_congr fun p hpm ↦ by
            rw [uIcc_of_le hε_lt.le] at hpm
            have hφp := (hφ_pos_sub p hpm).ne'
            have hap := (hm₀.trans_le (ha_bdd p (hsub hpm)).1).ne'
            field_simp [hφp, hap]
        have h2 : (∫ p in ε..1, φ p ^ 2 / a p * (u p / φ p)) =
            ∫ p in ε..1, φ p / a p * u p :=
          intervalIntegral.integral_congr fun p hpm ↦ by
            rw [uIcc_of_le hε_lt.le] at hpm
            have hφp := (hφ_pos_sub p hpm).ne'
            have hap := (hm₀.trans_le (ha_bdd p (hsub hpm)).1).ne'
            field_simp [hφp, hap]
        rw [h1, h2] at hv
        exact hv.trans (mul_le_mul_of_nonneg_left hp hKvar_pos.le)
      have hcW : ContinuousOn (fun p ↦ φ p ^ 2 / a p) (Icc (0 : ℝ) 1) :=
        (hprinc.robin.continuousOn_phi.pow 2).div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne'
      have hcL : ContinuousOn (fun p ↦ u p ^ 2 / a p) (Icc (0 : ℝ) 1) :=
        (hu_cont.pow 2).div ha_cont fun p hp ↦ (hm₀.trans_le (ha_bdd p hp).1).ne'
      have hcO : ContinuousOn (fun p ↦ φ p / a p * u p) (Icc (0 : ℝ) 1) :=
        (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne').mul hu_cont
      have hcD : ContinuousOn (fun p ↦ u' p ^ 2 / a p ^ 3) (Icc (0 : ℝ) 1) :=
        (hu'_cont.pow 2).div (ha_cont.pow 3) fun p hp ↦
          pow_ne_zero 3 (hm₀.trans_le (ha_bdd p hp).1).ne'
      have hW_tail : (∫ p in (0 : ℝ)..ε, φ p ^ 2 / a p) ≤ C1 * ε := by
        have hle := intervalIntegral.integral_mono_on (g := fun _ ↦ C1) hε_pos.le
          ((hcW.mono (Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc
            (μ := volume) hε_pos.le)
          intervalIntegrable_const fun p hp ↦ by
            have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hε_lt.le⟩
            have hφ_nn : 0 ≤ φ p := (mul_nonneg hcφ.le hp1.1).trans (hφ_bdd p hp1).1
            exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hφ_nn (hφ_bdd p hp1).2.1 2)
              hm₀ (ha_bdd p hp1).1
        simpa [sub_zero, smul_eq_mul, mul_comm] using hle
      have hL_tail : (∫ p in (0 : ℝ)..ε, u p ^ 2 / a p) ≤ C2 * ε := by
        have hle := intervalIntegral.integral_mono_on (g := fun _ ↦ C2) hε_pos.le
          ((hcL.mono (Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc
            (μ := volume) hε_pos.le)
          intervalIntegrable_const fun p hp ↦ by
            have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hε_lt.le⟩
            have hu_le : |u p| ≤ Mu := (hu_lin p hp1).trans (by nlinarith [hp1.2])
            have hsq : u p ^ 2 ≤ Mu ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
            exact div_le_div₀ (by positivity) hsq hm₀ (ha_bdd p hp1).1
        simpa [sub_zero, smul_eq_mul, mul_comm] using hle
      have hO_tail : (∫ p in ε..1, φ p / a p * u p) ^ 2 ≤ C3 * ε := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hcO.mono (Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc
            (μ := volume) hε_pos.le)
          ((hcO.mono hsub).intervalIntegrable_of_Icc (μ := volume) hε_lt.le)
        have heq_neg :
            (∫ p in ε..1, φ p / a p * u p) = -(∫ p in (0 : ℝ)..ε, φ p / a p * u p) := by
          linarith [horth]
        have habs : |∫ p in (0 : ℝ)..ε, φ p / a p * u p| ≤ (Cφ * Mu / m₀) * ε := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun p ↦ φ p / a p * u p) (C := Cφ * Mu / m₀) fun p hp ↦ by
              rw [uIoc_of_le hε_pos.le] at hp
              have hp1 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.trans hε_lt.le⟩
              have ha_pos := hm₀.trans_le (ha_bdd p hp1).1
              have hφ_nn : 0 ≤ φ p := (mul_nonneg hcφ.le hp1.1).trans (hφ_bdd p hp1).1
              have hu_le : |u p| ≤ Mu := (hu_lin p hp1).trans (by nlinarith [hp1.2])
              rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hφ_nn, abs_of_pos ha_pos]
              exact (mul_le_mul
                (div_le_div₀ hCφ_pos.le (hφ_bdd p hp1).2.1 hm₀ (ha_bdd p hp1).1)
                hu_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
          simpa [Real.norm_eq_abs, sub_zero, abs_of_pos hε_pos, mul_comm] using hle
        rw [heq_neg, neg_sq, ← sq_abs]
        have hsq : |∫ p in (0 : ℝ)..ε, φ p / a p * u p| ^ 2 ≤
            ((Cφ * Mu / m₀) * ε) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_lt]
        calc |∫ p in (0 : ℝ)..ε, φ p / a p * u p| ^ 2
            ≤ C3 * ε ^ 2 := by simpa [C3, mul_pow] using hsq
          _ ≤ C3 * ε := mul_le_mul_of_nonneg_left hε2 (by positivity)
      have hD_le :
          (∫ p in ε..1, u' p ^ 2 / a p ^ 3) ≤ ∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3 := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hcD.mono (Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc
            (μ := volume) hε_pos.le)
          ((hcD.mono hsub).intervalIntegrable_of_Icc (μ := volume) hε_lt.le)
        have hnn : 0 ≤ ∫ p in (0 : ℝ)..ε, u' p ^ 2 / a p ^ 3 :=
          intervalIntegral.integral_nonneg hε_pos.le fun p hp ↦
            div_nonneg (sq_nonneg _)
              (pow_pos (hm₀.trans_le (ha_bdd p ⟨hp.1, hp.2.trans hε_lt.le⟩).1) 3).le
        linarith
      have hbdry : Kvar *
          (derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2) ≤ C4 * ε := by
        have hε1 : ε ∈ Icc (0 : ℝ) 1 := ⟨hε_pos.le, hε_lt.le⟩
        have hφ_lo : cφ * ε ≤ φ ε := (hφ_bdd ε hε1).1
        have ha_pos_ε : 0 < a ε := hm₀.trans_le (ha_bdd ε hε1).1
        have ha_lo : m₀ ^ 3 ≤ a ε ^ 3 := pow_le_pow_left₀ hm₀.le (ha_bdd ε hε1).1 3
        have hden : m₀ ^ 3 * (cφ * ε) ≤ a ε ^ 3 * φ ε :=
          mul_le_mul ha_lo hφ_lo (mul_nonneg hcφ.le hε_pos.le) (pow_pos ha_pos_ε 3).le
        have hfrac : derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) ≤
            Cφ / (m₀ ^ 3 * (cφ * ε)) :=
          div_le_div₀ hCφ_pos.le (hφ_bdd ε hε1).2.2.2 (by positivity) hden
        have hu2 : u ε ^ 2 ≤ (Mu * ε) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_lin ε hε1) 2
        have hprod : derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2 ≤
            (Cφ * Mu ^ 2 / (m₀ ^ 3 * cφ)) * ε := by
          calc derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2
              ≤ Cφ / (m₀ ^ 3 * (cφ * ε)) * (Mu * ε) ^ 2 :=
                mul_le_mul hfrac hu2 (sq_nonneg _) (by positivity)
            _ = (Cφ * Mu ^ 2 / (m₀ ^ 3 * cφ)) * ε := by
                field_simp [hm₀.ne', hcφ.ne', hε_pos.ne']
        exact (mul_le_mul_of_nonneg_left hprod hKvar_pos.le).trans_eq (by dsimp [C4]; ring)
      have hW_split := intervalIntegral.integral_add_adjacent_intervals
        ((hcW.mono (Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc
          (μ := volume) hε_pos.le)
        ((hcW.mono hsub).intervalIntegrable_of_Icc (μ := volume) hε_lt.le)
      have hL_split := intervalIntegral.integral_add_adjacent_intervals
        ((hcL.mono (Icc_subset_Icc_right hε_lt.le)).intervalIntegrable_of_Icc
          (μ := volume) hε_pos.le)
        ((hcL.mono hsub).intervalIntegrable_of_Icc (μ := volume) hε_lt.le)
      set Wε := ∫ p in ε..1, φ p ^ 2 / a p
      set Lε := ∫ p in ε..1, u p ^ 2 / a p
      have hWε_le : Wε ≤ W := by
        have hnn : 0 ≤ ∫ p in (0 : ℝ)..ε, φ p ^ 2 / a p :=
          intervalIntegral.integral_nonneg hε_pos.le fun p hp ↦
            div_nonneg (sq_nonneg _)
              (hm₀.trans_le (ha_bdd p ⟨hp.1, hp.2.trans hε_lt.le⟩).1).le
        dsimp only [W, Wε] at *; linarith
      have hWL_diff : W * L - Wε * Lε ≤ (C1 * L + W * C2) * ε := by
        have h1 : W - Wε ≤ C1 * ε := by dsimp only [W, Wε] at *; linarith
        have h2 : L - Lε ≤ C2 * ε := by dsimp only [L, Lε] at *; linarith
        have hdecomp : W * L - Wε * Lε = (W - Wε) * L + Wε * (L - Lε) := by ring
        rw [hdecomp]
        have ht1 : (W - Wε) * L ≤ (C1 * ε) * L := mul_le_mul_of_nonneg_right h1 hL_nn
        have ht2 : Wε * (L - Lε) ≤ W * (C2 * ε) := by
          have hL_diff_nn : 0 ≤ L - Lε := by
            have hnn : 0 ≤ ∫ p in (0 : ℝ)..ε, u p ^ 2 / a p :=
              intervalIntegral.integral_nonneg hε_pos.le fun p hp ↦
                div_nonneg (sq_nonneg _)
                  (hm₀.trans_le (ha_bdd p ⟨hp.1, hp.2.trans hε_lt.le⟩).1).le
            dsimp only [L, Lε] at *; linarith
          exact mul_le_mul hWε_le h2 hL_diff_nn hW_nn
        linarith
      have hRHS_le : Kvar * ((∫ p in ε..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2 +
          derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2) ≤
          Kvar * Q + C4 * ε := by
        have h1 : Kvar * ((∫ p in ε..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2) ≤ Kvar * Q :=
          mul_le_mul_of_nonneg_left (by dsimp only [Q]; linarith) hKvar_pos.le
        linarith [mul_add Kvar ((∫ p in ε..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2)
          (derivWithin φ (Icc (0 : ℝ) 1) ε / (a ε ^ 3 * φ ε) * u ε ^ 2)]
      have hfinal : W * L ≤ Kvar * Q + (C1 * L + W * C2 + C3 + C4) * ε := by
        dsimp only [Wε, Lε] at *; linarith
      have hlt : (C1 * L + W * C2 + C3 + C4) * ε ≤ Cerr * ε :=
        mul_le_mul_of_nonneg_right (by dsimp only [Cerr]; linarith) hε_pos.le
      linarith
    have hstep : (cφ ^ 2 / (3 * M₀)) * L ≤ Kvar * Q :=
      (mul_le_mul_of_nonneg_right hW_lo hL_nn).trans hWL
    have hcoeff : μstar * Kvar = cφ ^ 2 / (3 * M₀) := by
      dsimp only [μstar, Kvar]; field_simp [hm₀.ne', hM₀.ne', hcφ.ne', hCφ_pos.ne']
    have hmul : Kvar * (μstar * L) ≤ Kvar * Q := by
      calc Kvar * (μstar * L) = (μstar * Kvar) * L := by ring
        _ = (cφ ^ 2 / (3 * M₀)) * L := by rw [hcoeff]
        _ ≤ Kvar * Q := hstep
    exact le_of_mul_le_mul_left hmul hKvar_pos
  -- Combine Q ≥ μstar * L with trace_sq_le_energy_add_l2.
  have htr := trace_sq_le_energy_add_l2 hm₀ ha_cont ha_bdd hu_d hu'_cont
  have hQ_tr : (1 / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) -
      C_tr * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p) ≤
      (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2 := by
    dsimp [C_tr]; linarith
  have hcomb : (1 - θ) * (μstar * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p)) +
      θ * ((1 / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) -
        C_tr * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p)) ≤
      (1 - θ) * ((∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2) +
        θ * ((∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left hQ_l2 (sub_nonneg.mpr hθ_lt.le))
      (mul_le_mul_of_nonneg_left hQ_tr hθ_pos.le)
  have hθ_id : (1 - θ) * μstar - θ * C_tr = μstar / 2 := by
    have hden : C_tr + μstar ≠ 0 := (add_pos hCtr_pos hμstar_pos).ne'
    dsimp only [θ]; field_simp [hden]; ring
  calc (θ / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) +
        (μstar / 2) * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p)
      = (θ / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) +
        ((1 - θ) * μstar - θ * C_tr) * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p) := by rw [hθ_id]
    _ = (1 - θ) * (μstar * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p)) +
        θ * ((1 / 2) * (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) -
          C_tr * (∫ p in (0 : ℝ)..1, u p ^ 2 / a p)) := by ring
    _ ≤ (1 - θ) * ((∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2) +
        θ * ((∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2) := hcomb
    _ = (∫ p in (0 : ℝ)..1, u' p ^ 2 / a p ^ 3) - u 1 ^ 2 := by ring

/-- **Complex Picone–Poincaré spectral gap on $\varphi_1^\perp$**: applying
`picone_poincare_real` separately to the real and imaginary parts yields the identical uniform
positive-definite bound for complex-valued $u \in C^1([0, 1], \mathbb{C})$. -/
public theorem picone_poincare_complex {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {u u' : ℝ → ℂ}
    (hu_d : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' p) (Icc (0 : ℝ) 1) p)
    (hu'_cont : ContinuousOn u' (Icc (0 : ℝ) 1))
    (hu0 : u 0 = 0)
    (horth : (∫ p in (0 : ℝ)..1, ((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ) * u p) = 0) :
    let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
    let C_tr := M₀ + 2 * M₀ ^ 4
    let θ := μstar / (2 * (C_tr + μstar))
    (θ / 2) * (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / laminarDerivProfile Ω s p ^ 3) +
      (μstar / 2) * (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / laminarDerivProfile Ω s p) ≤
      (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / laminarDerivProfile Ω s p ^ 3) - ‖u 1‖ ^ 2 := by
  intro μstar C_tr θ
  set a := laminarDerivProfile Ω s
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hu_d p hp).continuousWithinAt
  have hre_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ (u t).re) (u' p).re (Icc (0 : ℝ) 1) p :=
    fun p hp ↦ HasFDerivAt.comp_hasDerivWithinAt p Complex.reCLM.hasFDerivAt (hu_d p hp)
  have him_d : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ (u t).im) (u' p).im (Icc (0 : ℝ) 1) p :=
    fun p hp ↦ HasFDerivAt.comp_hasDerivWithinAt p Complex.imCLM.hasFDerivAt (hu_d p hp)
  have hint_orth : IntervalIntegrable (fun p ↦ ((φ p / a p : ℝ) : ℂ) * u p) volume 0 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
        (hm₀.trans_le (ha_bdd p hp).1).ne')).mul hu_cont).intervalIntegrable_of_Icc zero_le_one
  have hre_orth : (∫ p in (0 : ℝ)..1, φ p / a p * (u p).re) = 0 := by
    have h := congrArg Complex.re horth
    rw [Complex.zero_re, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_orth] at h
    simpa [Complex.reCLM_apply] using h
  have him_orth : (∫ p in (0 : ℝ)..1, φ p / a p * (u p).im) = 0 := by
    have h := congrArg Complex.im horth
    rw [Complex.zero_im, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hint_orth] at h
    simpa [Complex.imCLM_apply] using h
  have hre := picone_poincare_real hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hre_d
    (Complex.continuous_re.comp_continuousOn hu'_cont) (by simp [hu0]) hre_orth
  have him := picone_poincare_real hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd him_d
    (Complex.continuous_im.comp_continuousOn hu'_cont) (by simp [hu0]) him_orth
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h_u' : (∫ p in (0 : ℝ)..1, ‖u' p‖ ^ 2 / a p ^ 3) =
      (∫ p in (0 : ℝ)..1, (u' p).re ^ 2 / a p ^ 3) +
        (∫ p in (0 : ℝ)..1, (u' p).im ^ 2 / a p ^ 3) := by
    have hr : IntervalIntegrable (fun p ↦ (u' p).re ^ 2 / a p ^ 3) volume 0 1 :=
      (((Complex.continuous_re.comp_continuousOn hu'_cont).pow 2).div (ha_cont.pow 3)
        fun p hp ↦ pow_ne_zero 3 (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc
        zero_le_one
    have hi : IntervalIntegrable (fun p ↦ (u' p).im ^ 2 / a p ^ 3) volume 0 1 :=
      (((Complex.continuous_im.comp_continuousOn hu'_cont).pow 2).div (ha_cont.pow 3)
        fun p hp ↦ pow_ne_zero 3 (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc
        zero_le_one
    rw [← intervalIntegral.integral_add hr hi]
    exact integral_congr fun p _ ↦ by rw [hnorm_sq, add_div]
  have h_u : (∫ p in (0 : ℝ)..1, ‖u p‖ ^ 2 / a p) =
      (∫ p in (0 : ℝ)..1, (u p).re ^ 2 / a p) +
        (∫ p in (0 : ℝ)..1, (u p).im ^ 2 / a p) := by
    have hr : IntervalIntegrable (fun p ↦ (u p).re ^ 2 / a p) volume 0 1 :=
      (((Complex.continuous_re.comp_continuousOn hu_cont).pow 2).div ha_cont
        fun p hp ↦ (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc zero_le_one
    have hi : IntervalIntegrable (fun p ↦ (u p).im ^ 2 / a p) volume 0 1 :=
      (((Complex.continuous_im.comp_continuousOn hu_cont).pow 2).div ha_cont
        fun p hp ↦ (hm₀.trans_le (ha_bdd p hp).1).ne').intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_add hr hi]
    exact integral_congr fun p _ ↦ by rw [hnorm_sq, add_div]
  rw [h_u', h_u, hnorm_sq (u 1)]
  linarith

end PiconePoincare

end WaterWave
