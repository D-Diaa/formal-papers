module

public import PaperLib.Analysis.Sobolev.SharpStability.RadialODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Sector Spectral Gaps via Picone Factorization and Jacobi Reduction

This module completes the one-dimensional radial spectral gap theory for the linearized critical
`p`-Laplacian around `TauCeti.talentiProfile` by establishing:
1. the `ℓ = 1` dipole Picone / ground-state factorization `TauCeti.picone_sector_one`,
2. the change-of-variables bijection `r ↦ t(r) = r ^ (p / (p - 1)) / (1 + r ^ (p / (p - 1)))`
   between `(0, ∞)` and `(0, 1)`, and
3. the three explicit strict radial sector gaps `Λ_0, Λ_1, Λ_2 > sobolevConjugate n p - 1`
   on the spherical-harmonic sectors `ℓ = 0`, `ℓ = 1`, and `ℓ ≥ 2`.

## Main declarations

* `TauCeti.picone_sector_one`:
  Picone / ground-state factorization for the `ℓ = 1` sector with `φ₁(r) = -V'(r) > 0`.
* `TauCeti.talentiRadialGapZero`, `TauCeti.talentiRadialGapOne`, `TauCeti.talentiRadialGapTwo`:
  explicit constants strictly greater than `sobolevConjugate n p - 1`.
* `TauCeti.talenti_radial_sector_zero_gap`:
  strict radial spectral gap for `ℓ = 0` modes orthogonal to `V` and the dilation mode.
* `TauCeti.talenti_radial_sector_one_gap`:
  strict radial spectral gap for `ℓ = 1` modes orthogonal to `-V'`.
* `TauCeti.talenti_radial_sector_ge_two_gap`:
  strict radial spectral gap for `ℓ ≥ 2` modes (no orthogonality needed).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace TauCeti

/-! ### 1. Sector `ℓ = 1` Picone / ground-state factorization -/

section DipolePicone

private lemma radial_param_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < p ∧ (0 : ℝ) < n ∧ 0 < p - 1 ∧ 0 < (n : ℝ) - p ∧
      0 < talentiNormConst n p ∧ 0 < ((n : ℝ) - p) / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  exact ⟨hp0, hp0.trans hpn, hp1, hnp, talentiNormConst_pos hp hpn, div_pos hnp hp1⟩

private lemma continuousOn_talentiDipoleDeriv (n : ℕ) (p : ℝ) :
    ContinuousOn (talentiDipoleDeriv n p) (Ioi 0) := by
  have hpow : ContinuousOn (fun r : ℝ ↦ 1 + r ^ (p / (p - 1))) (Ioi 0) :=
    continuousOn_const.add (continuousOn_id.rpow_const fun _ (hr : 0 < _) ↦ Or.inl hr.ne')
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 1 + r ^ (p / (p - 1)) ≠ 0 := fun r hr ↦
    (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)).ne'
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (1 / (p - 1) - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ (hr : 0 < _) ↦ Or.inl hr.ne'
  have h2 : ContinuousOn (fun r : ℝ ↦ (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) (Ioi 0) :=
    hpow.rpow_const fun r hr ↦ Or.inl (hpos r hr)
  have h3 : ContinuousOn (fun r : ℝ ↦ r ^ (1 / (p - 1) + p / (p - 1) - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ (hr : 0 < _) ↦ Or.inl hr.ne'
  have h4 : ContinuousOn (fun r : ℝ ↦ (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p - 1)) (Ioi 0) :=
    hpow.rpow_const fun r hr ↦ Or.inl (hpos r hr)
  have heq : (talentiDipoleDeriv n p) = fun r ↦
      talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * (1 / (p - 1)) *
          r ^ (1 / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) -
        talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ((n : ℝ) / (p - 1)) *
          r ^ (1 / (p - 1) + p / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p - 1) :=
    funext (talentiDipoleDeriv_def n p)
  rw [heq]
  exact ((continuousOn_const.mul h1).mul h2).sub ((continuousOn_const.mul h3).mul h4)

/-- Pointwise bound on `|talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r)|` on `(0, ∞)`:
`|φ₁'(r) / φ₁(r)| ≤ (n / (p - 1)) * r⁻¹` (since `1 / (p - 1) ≤ n / (p - 1)`). -/
private lemma abs_dipoleDeriv_div_le {n : ℕ} {p r : ℝ}
    (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    |talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r)| ≤
      ((n : ℝ) / (p - 1)) * r⁻¹ := by
  obtain ⟨-, hn0, hp1, -, -, -⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  have hpos : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
  have hratio : talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r) =
      (1 / (p - 1) - ((n : ℝ) / (p - 1)) * (r ^ p' / (1 + r ^ p'))) * r⁻¹ := by
    have hφ_eq : -talentiRadialDeriv n p r =
        talentiNormConst n p * α * r ^ (1 / (p - 1)) * (1 + r ^ p') ^ (-(n : ℝ) / p) := by
      rw [talentiRadialDeriv_def, neg_neg]
    have hφ_pos : 0 < -talentiRadialDeriv n p r := neg_pos.mpr (talentiRadialDeriv_neg hp hpn hr)
    have hr1 : r ^ (1 / (p - 1) - 1) = r ^ (1 / (p - 1)) * r⁻¹ := by
      rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
    have hr2 : r ^ (1 / (p - 1) + p' - 1) = r ^ (1 / (p - 1)) * r ^ p' * r⁻¹ := by
      rw [show 1 / (p - 1) + p' - 1 = (1 / (p - 1) + p') - 1 by ring,
        Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_one, div_eq_mul_inv]
    have h1s : (1 + r ^ p') ^ (-(n : ℝ) / p - 1) =
        (1 + r ^ p') ^ (-(n : ℝ) / p) * (1 + r ^ p')⁻¹ := by
      rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
    rw [div_eq_iff hφ_pos.ne', hφ_eq, talentiDipoleDeriv_def]
    change talentiNormConst n p * α * (1 / (p - 1)) * r ^ (1 / (p - 1) - 1) *
          (1 + r ^ p') ^ (-(n : ℝ) / p) -
        talentiNormConst n p * α * ((n : ℝ) / (p - 1)) * r ^ (1 / (p - 1) + p' - 1) *
          (1 + r ^ p') ^ (-(n : ℝ) / p - 1) = _
    rw [hr1, hr2, h1s, div_eq_mul_inv]; ring
  rw [hratio, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hr.le)
  have ht_nn : 0 ≤ r ^ p' / (1 + r ^ p') := div_nonneg (Real.rpow_nonneg hr.le _) hpos.le
  have ht_le1 : r ^ p' / (1 + r ^ p') ≤ 1 := by rw [div_le_one hpos]; linarith
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by linarith
  rw [abs_le]; constructor
  · have hstep : ((n : ℝ) / (p - 1)) * (r ^ p' / (1 + r ^ p')) ≤ (n : ℝ) / (p - 1) := by
      simpa using mul_le_mul_of_nonneg_left ht_le1 (div_nonneg hn0.le hp1.le)
    have h1p : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one hp1.le
    linarith
  · have hstep : 0 ≤ ((n : ℝ) / (p - 1)) * (r ^ p' / (1 + r ^ p')) :=
      mul_nonneg (div_nonneg hn0.le hp1.le) ht_nn
    have h1n : 1 / (p - 1) ≤ (n : ℝ) / (p - 1) := div_le_div_of_nonneg_right h1_le_n hp1.le
    linarith

/-- **Sector `ℓ = 1` Picone / ground-state factorization** on `(0, ∞)`:
for `φ₁(r) = -talentiRadialDeriv n p r > 0` and `f` `C¹` on `(0, ∞)` with `f → 0` at `∞`,
`(p - 1) * talentiRadialWeight n p r * (f'(r) - (φ₁'(r) / φ₁(r)) f(r))^2` is integrable on
`(0, ∞)` and bounded above by `Q₁(f) - (p* - 1) R(f)`. -/
theorem picone_sector_one {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (Ioi 0))
    (hf_zero : Tendsto f atTop (𝓝 0))
    (hQ : IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' r ^ 2) (Ioi 0))
    (hAng : IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) (Ioi 0))
    (hM : IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f r ^ 2) (Ioi 0)) :
    let q : ℝ → ℝ := fun r ↦ (p - 1) * talentiRadialWeight n p r *
      (f' r - (talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r)) * f r) ^ 2
    IntegrableOn q (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), q r ≤
        (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) +
          ((n : ℝ) - 1) *
            (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) -
          (sobolevConjugate n p - 1) *
            (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) := by
  intro q
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  have hf_cont : ContinuousOn f (Ioi 0) := fun r hr ↦
    (hf r hr).continuousAt.continuousWithinAt
  set φ₁ : ℝ → ℝ := fun r ↦ -talentiRadialDeriv n p r
  set B : ℝ → ℝ := fun r ↦ (p - 1) * talentiRadialWeight n p r *
    (talentiDipoleDeriv n p r / φ₁ r) * f r ^ 2
  have hφ₁_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < φ₁ r := fun r hr ↦
    neg_pos.mpr (talentiRadialDeriv_neg hp hpn hr)
  -- Differentiate `B` using `talenti_radial_dipole_ode`.
  have hB_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt B
      ((p - 1) * talentiRadialWeight n p r * f' r ^ 2 +
        ((n : ℝ) - 1) * r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 -
        (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r * f r ^ 2 - q r) r := by
    intro r hr
    have hd_f2 : HasDerivAt (fun s : ℝ ↦ f s ^ 2) (2 * f r * f' r) r :=
      (((hf r hr).mul (hf r hr)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ sq (f s))).congr_deriv (by ring)
    have hd_quot : HasDerivAt (fun s : ℝ ↦ f s ^ 2 / φ₁ s)
        ((2 * f r * f' r * φ₁ r - f r ^ 2 * talentiDipoleDeriv n p r) / φ₁ r ^ 2) r :=
      hd_f2.div (hasDerivAt_neg_talentiRadialDeriv hp hr) (hφ₁_pos r hr).ne'
    refine (((talenti_radial_dipole_ode hp hpn hr).mul hd_quot).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; dsimp [B]; ring)).congr_deriv ?_
    have hV'ne : talentiRadialDeriv n p r ≠ 0 := (talentiRadialDeriv_neg hp hpn hr).ne
    dsimp [q, φ₁]; field_simp [hV'ne]; ring
  have hq_cont : ContinuousOn q (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_talentiRadialWeight n hp hpn)).mul
      ((hf'_cont.sub (((continuousOn_talentiDipoleDeriv n p).div
        (continuousOn_talentiRadialDeriv n p).neg fun r hr ↦ (hφ₁_pos r hr).ne').mul
        hf_cont)).pow 2)
  have hB_cont : ContinuousOn B (Ioi 0) := fun r hr ↦
    (hB_deriv r hr).continuousAt.continuousWithinAt
  -- Exact interval Picone identity on `[ε, R]`.
  have hpicone_Ioo : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      ∫ r in Ioo ε R, q r =
        (p - 1) * (∫ r in Ioo ε R, talentiRadialWeight n p r * f' r ^ 2) +
          ((n : ℝ) - 1) *
            (∫ r in Ioo ε R, r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) -
          (sobolevConjugate n p - 1) *
            (∫ r in Ioo ε R, talentiRadialMassWeight n p r * f r ^ 2) -
          (B R - B ε) := by
    intro ε R hε hεR
    have hsub : Icc ε R ⊆ Ioi (0 : ℝ) := fun r hr ↦ hε.trans_le hr.1
    have hc1 : ContinuousOn (fun r ↦ (p - 1) * talentiRadialWeight n p r * f' r ^ 2) (Icc ε R) :=
      (continuousOn_const.mul ((continuousOn_talentiRadialWeight n hp hpn).mono hsub)).mul
        ((hf'_cont.mono hsub).pow 2)
    have hc2 : ContinuousOn
        (fun r ↦ ((n : ℝ) - 1) * r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2)
        (Icc ε R) :=
      ((continuousOn_const.mul
          (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hsub hr).ne')).mul
        ((continuousOn_talentiRadialWeight n hp hpn).mono hsub)).mul ((hf_cont.mono hsub).pow 2)
    have hc3 : ContinuousOn
        (fun r ↦ (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r * f r ^ 2)
        (Icc ε R) :=
      (continuousOn_const.mul ((continuousOn_talentiRadialMassWeight n hp hpn).mono hsub)).mul
        ((hf_cont.mono hsub).pow 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεR (hB_cont.mono hsub)
      (fun r hr ↦ hB_deriv r (hsub ⟨hr.1.le, hr.2.le⟩))
      ((((hc1.add hc2).sub hc3).sub (hq_cont.mono hsub)).intervalIntegrable_of_Icc (μ := volume)
        hεR)
    have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) hεR
    have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) hεR
    have hi3 := hc3.intervalIntegrable_of_Icc (μ := volume) hεR
    have hiq := (hq_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hεR
    rw [intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hiq,
      intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hεR,
      intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hεR,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hftc
    have hcm1 : ∫ r in Ioo ε R, (p - 1) * talentiRadialWeight n p r * f' r ^ 2 =
        (p - 1) * ∫ r in Ioo ε R, talentiRadialWeight n p r * f' r ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hcm2 : ∫ r in Ioo ε R,
          ((n : ℝ) - 1) * r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 =
        ((n : ℝ) - 1) *
          ∫ r in Ioo ε R, r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hcm3 : ∫ r in Ioo ε R,
          (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r * f r ^ 2 =
        (sobolevConjugate n p - 1) *
          ∫ r in Ioo ε R, talentiRadialMassWeight n p r * f r ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hcm1, hcm2, hcm3] at hftc; linarith
  -- Pointwise bound `|B(r)| ≤ n * talentiRadialWeight n p r * r⁻¹ * f(r)^2` on `(0, ∞)`.
  have hB_le : ∀ r ∈ Ioi (0 : ℝ),
      |B r| ≤ (n : ℝ) * talentiRadialWeight n p r * r⁻¹ * f r ^ 2 := fun r hr ↦ by
    have hw := talentiRadialWeight_pos hp hpn hr
    dsimp [B]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hw, abs_of_nonneg (sq_nonneg (f r))]
    calc (p - 1) * talentiRadialWeight n p r * |talentiDipoleDeriv n p r / φ₁ r| * f r ^ 2
        ≤ (p - 1) * talentiRadialWeight n p r * (((n : ℝ) / (p - 1)) * r⁻¹) * f r ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_dipoleDeriv_div_le hp hpn hr)
              (mul_nonneg hp1.le hw.le)) (sq_nonneg _)
      _ = (n : ℝ) * talentiRadialWeight n p r * r⁻¹ * f r ^ 2 := by field_simp [hp1.ne']
  set e : ℝ := -(n : ℝ) * (p - 2) / p
  -- `B(R) → 0` as `R → ∞` (using `tendsto_rpow_mul_sq_atTop_zero`).
  have hB_atTop : Tendsto B atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    set C₀ : ℝ := (n : ℝ) * (talentiNormConst n p * α) ^ (p - 2) * max 1 ((2 : ℝ) ^ e)
    have hdom : ∀ r : ℝ, 1 ≤ r → |B r| ≤ C₀ * (r ^ α * f r ^ 2) := fun r hr1 ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      have hpos : 0 < 1 + r ^ p' := by positivity
      have hsp1 : 1 ≤ r ^ p' := Real.one_le_rpow hr1 (by positivity)
      have hw_fac : talentiRadialWeight n p r = (talentiNormConst n p * α) ^ (p - 2) *
          (r ^ ((n : ℝ) - 1) * r ^ (1 / (p - 1) * (p - 2))) * (1 + r ^ p') ^ e := by
        rw [talentiRadialWeight_def, abs_talentiRadialDeriv_eq hp hpn hr0.le,
          Real.mul_rpow (mul_nonneg (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hr0.le _))
            (Real.rpow_nonneg hpos.le _),
          Real.mul_rpow (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hr0.le _),
          ← Real.rpow_mul hr0.le, ← Real.rpow_mul hpos.le,
          show -(n : ℝ) / p * (p - 2) = e by dsimp [e]; ring]
        ring
      have h1s_ub : (1 + r ^ p') ^ e ≤ max 1 ((2 : ℝ) ^ e) * r ^ (p' * e) := by
        have hrpe : (r ^ p') ^ e = r ^ (p' * e) := (Real.rpow_mul hr0.le p' e).symm
        rcases le_total 0 e with he | he
        · calc (1 + r ^ p') ^ e ≤ (2 * r ^ p') ^ e := Real.rpow_le_rpow hpos.le (by linarith) he
            _ = (2 : ℝ) ^ e * r ^ (p' * e) := by
                rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hr0.le _), hrpe]
            _ ≤ max 1 ((2 : ℝ) ^ e) * r ^ (p' * e) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _)
        · calc (1 + r ^ p') ^ e ≤ (r ^ p') ^ e :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) (by linarith) he
            _ = 1 * r ^ (p' * e) := by rw [one_mul, hrpe]
            _ ≤ max 1 ((2 : ℝ) ^ e) * r ^ (p' * e) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)
      have hrexp : r ^ ((n : ℝ) - 1) * r ^ (1 / (p - 1) * (p - 2)) * r ^ (p' * e) * r⁻¹ =
          r ^ α := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr0, ← Real.rpow_add hr0,
          ← Real.rpow_add hr0]
        congr 1; dsimp [p', e, α]; field_simp [hp0.ne', hp1.ne']; ring
      have hw_ub : talentiRadialWeight n p r * r⁻¹ ≤
          (talentiNormConst n p * α) ^ (p - 2) * max 1 ((2 : ℝ) ^ e) * r ^ α := by
        rw [hw_fac]
        set P := (talentiNormConst n p * α) ^ (p - 2) *
          (r ^ ((n : ℝ) - 1) * r ^ (1 / (p - 1) * (p - 2))) * r⁻¹
        have hP_nn : 0 ≤ P := by dsimp [P]; positivity
        calc (talentiNormConst n p * α) ^ (p - 2) *
                (r ^ ((n : ℝ) - 1) * r ^ (1 / (p - 1) * (p - 2))) * (1 + r ^ p') ^ e * r⁻¹
            = P * (1 + r ^ p') ^ e := by dsimp [P]; ring
          _ ≤ P * (max 1 ((2 : ℝ) ^ e) * r ^ (p' * e)) :=
              mul_le_mul_of_nonneg_left h1s_ub hP_nn
          _ = (talentiNormConst n p * α) ^ (p - 2) * max 1 ((2 : ℝ) ^ e) *
                (r ^ ((n : ℝ) - 1) * r ^ (1 / (p - 1) * (p - 2)) * r ^ (p' * e) * r⁻¹) := by
              dsimp [P]; ring
          _ = _ := by rw [hrexp]
      calc |B r| ≤ (n : ℝ) * (talentiRadialWeight n p r * r⁻¹) * f r ^ 2 := by
            have := hB_le r hr0; linarith
        _ ≤ (n : ℝ) * ((talentiNormConst n p * α) ^ (p - 2) * max 1 ((2 : ℝ) ^ e) * r ^ α) *
              f r ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ub hn0.le) (sq_nonneg _)
        _ = C₀ * (r ^ α * f r ^ 2) := by dsimp [C₀]; ring
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_ge_atTop (1 : ℝ) |>.mono hdom)
      (by simpa [mul_zero] using
        (tendsto_rpow_mul_sq_atTop_zero hp hpn hf hf'_cont hf_zero hQ).const_mul C₀)
  -- Dyadic averaging from `hAng`: `∫ r⁻¹ |B| ≤ n ∫ r⁻² w f² → 0` while `∫ r⁻¹ ≥ 1/2`.
  have hε_seq_ex : ∀ k : ℕ, ∃ ε ∈ Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
      |B ε| ≤ 2 * (n : ℝ) *
        (∫ r in Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
          r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) + (1 / 2 : ℝ) ^ k := by
    intro k
    set a : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    set b : ℝ := (1 / 2 : ℝ) ^ k
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have hab : a < b := by dsimp [a, b]; rw [pow_succ]; linarith
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun r hr ↦ ha0.trans_le hr.1
    set I_k : ℝ := ∫ r in Ioo a b, r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2
    by_contra hno; push Not at hno
    have hB_abs_cont : ContinuousOn (fun r ↦ |B r|) (Icc a b) := (hB_cont.mono hsub).abs
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ fun r hr ↦ (hsub hr).ne'
    have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo a b) :=
      hinv_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h1 : (2 * (n : ℝ) * I_k + b) * (∫ r in Ioo a b, r⁻¹) ≤
        ∫ r in Ioo a b, |B r| * r⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hinv_int.const_mul _)
        ((hB_abs_cont.mul hinv_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun r hr ↦
          mul_le_mul_of_nonneg_right (hno r hr).le (inv_nonneg.mpr (ha0.trans hr.1).le)
    have h2 : ∫ r in Ioo a b, |B r| * r⁻¹ ≤ (n : ℝ) * I_k := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((hB_abs_cont.mul hinv_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hAng.mono_set fun r (hr : r ∈ Ioo a b) ↦ ha0.trans hr.1).const_mul (n : ℝ))
        measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := ha0.trans hr.1
      have hrr : r⁻¹ * r⁻¹ = r ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le,
          Real.rpow_natCast, sq, mul_inv]
      calc |B r| * r⁻¹ ≤ ((n : ℝ) * talentiRadialWeight n p r * r⁻¹ * f r ^ 2) * r⁻¹ :=
            mul_le_mul_of_nonneg_right (hB_le r hr0) (inv_nonneg.mpr hr0.le)
        _ = (n : ℝ) * ((r⁻¹ * r⁻¹) * talentiRadialWeight n p r * f r ^ 2) := by ring
        _ = (n : ℝ) * (r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) := by rw [hrr]
    have h3 : (1 / 2 : ℝ) ≤ ∫ r in Ioo a b, r⁻¹ := by
      have hle : ∫ _ in Ioo a b, b⁻¹ ≤ ∫ r in Ioo a b, r⁻¹ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hinv_int
          measurableSet_Ioo fun r hr ↦ (inv_strictAnti₀ (ha0.trans hr.1) hr.2).le
      have hvol : ∫ _ in Ioo a b, b⁻¹ = 1 / 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
          show b - a = b / 2 by dsimp [a, b]; rw [pow_succ]; ring]
        field_simp [hb0.ne']
      linarith
    have hIk_nn : 0 ≤ I_k := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (ha0.trans hr.1).le _)
        (talentiRadialWeight_pos hp hpn (ha0.trans hr.1)).le) (sq_nonneg _)
    nlinarith [mul_nonneg hn0.le hIk_nn]
  choose ε hε_mem hε_bd using hε_seq_ex
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ lt_trans (by positivity) (hε_mem k).1
  have hε_lt : ∀ k : ℕ, ε k < (1 / 2 : ℝ) ^ k := fun k ↦ (hε_mem k).2
  have hε_anti : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → ε k₂ ≤ ε k₁ := fun k₁ k₂ hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (hε_mem k₂).2.le.trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt).trans (hε_mem k₁).1.le)
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hε_pos k).le) (fun k ↦ (hε_lt k).le) hpow_lim
  have hAng_tail : Tendsto
      (fun k : ℕ ↦ ∫ r in Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ k),
        r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) atTop (𝓝 0) := by
    have h0 := tendsto_setIntegral_of_antitone (μ := volume)
      (f := fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2)
      (s := fun k : ℕ ↦ Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ k))
      (fun _ ↦ measurableSet_Ioo)
      (fun _ _ hk ↦ Ioo_subset_Ioo_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
      ⟨0, hAng.mono_set fun _ hr ↦ hr.1⟩
    have hemp : (⋂ k : ℕ, Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ k)) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false]
      intro h; obtain ⟨k, hk⟩ := (hpow_lim.eventually (gt_mem_nhds (h 0).1)).exists
      linarith [(h k).2]
    rwa [hemp, setIntegral_empty] at h0
  have hBε : Tendsto (fun k : ℕ ↦ B (ε k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hmono_k : ∀ k : ℕ,
        ∫ r in Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
            r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 ≤
          ∫ r in Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ k),
            r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 := fun k ↦
      setIntegral_mono_set (hAng.mono_set fun _ (hr : _ ∈ Ioo (0 : ℝ) _) ↦ hr.1)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
            (talentiRadialWeight_pos hp hpn hr.1).le) (sq_nonneg _))
        (Eventually.of_forall fun _
            (hr : _ ∈ Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ↦
          ⟨lt_trans (by positivity) hr.1, hr.2⟩)
    refine squeeze_zero (fun k ↦ abs_nonneg _) (fun k ↦ ?_)
      (by have hlim := (hAng_tail.const_mul (2 * (n : ℝ))).add hpow_lim
          rwa [mul_zero, add_zero] at hlim)
    dsimp only [Function.comp_apply]
    linarith [hε_bd k,
      mul_le_mul_of_nonneg_left (hmono_k k) (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)]
  -- Exhaust `(0, ∞)` by `Ioo (ε k) (k + 2)` to deduce integrability and the global bound.
  have hq_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ q r := fun r hr ↦
    mul_nonneg (mul_nonneg hp1.le (talentiRadialWeight_pos hp hpn hr).le) (sq_nonneg _)
  have hε_le_R : ∀ k : ℕ, ε k ≤ (k : ℝ) + 2 := fun k ↦ by
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hε_lt k, Nat.cast_nonneg (α := ℝ) k]
  have hunion : (⋃ k : ℕ, Ioo (ε k) ((k : ℝ) + 2)) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]; constructor
    · rintro ⟨k, hx1, _⟩; exact (hε_pos k).trans hx1
    · intro hx
      obtain ⟨k₁, hk₁⟩ := (hε_lim.eventually (gt_mem_nhds hx)).exists_forall_of_atTop
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt x
      refine ⟨max k₁ k₂, hk₁ _ (le_max_left _ _), ?_⟩
      have hle : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right k₁ k₂
      linarith
  have hBR : Tendsto (fun k : ℕ ↦ B ((k : ℝ) + 2)) atTop (𝓝 0) :=
    hB_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hBdiff : Tendsto (fun k : ℕ ↦ B (ε k) - B ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa using hBε.sub hBR
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((hBdiff.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hps_pos : 0 < sobolevConjugate n p - 1 := sub_pos.mpr (one_lt_sobolevConjugate hp hpn)
  have hmono : Monotone (fun k : ℕ ↦ Ioo (ε k) ((k : ℝ) + 2)) := fun _ _ hk ↦
    Ioo_subset_Ioo (hε_anti hk) (by gcongr)
  have hint_q : IntegrableOn q (Ioi 0) := by
    set C_q : ℝ := (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) +
      ((n : ℝ) - 1) *
        (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) + 1
    have hint_k : ∀ k : ℕ, IntegrableOn q (Ioo (ε k) ((k : ℝ) + 2)) := fun k ↦
      (hq_cont.mono fun r (hr : r ∈ Icc (ε k) ((k : ℝ) + 2)) ↦
        (hε_pos k).trans_le hr.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hle_k : ∀ k : ℕ, K₀ ≤ k →
        ∫⁻ r in Ioo (ε k) ((k : ℝ) + 2), ‖q r‖ₑ ≤ ENNReal.ofReal C_q := by
      intro k hk
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_norm :
          ∫ r in Ioo (ε k) ((k : ℝ) + 2), ‖q r‖ =
            ∫ r in Ioo (ε k) ((k : ℝ) + 2), q r :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
          Real.norm_of_nonneg (hq_nn r ((hε_pos k).trans hr.1))
      rw [heq_norm, hpicone_Ioo _ _ (hε_pos k) (hε_le_R k)]
      have hQ_le : ∫ r in Ioo (ε k) ((k : ℝ) + 2), talentiRadialWeight n p r * f' r ^ 2 ≤
          ∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2 :=
        setIntegral_mono_set hQ
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
            mul_nonneg (talentiRadialWeight_pos hp hpn hr).le (sq_nonneg _))
          (Eventually.of_forall fun _ hr ↦ (hε_pos k).trans hr.1)
      have hA_le : ∫ r in Ioo (ε k) ((k : ℝ) + 2),
            r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 ≤
          ∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 :=
        setIntegral_mono_set hAng
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
              (talentiRadialWeight_pos hp hpn hr).le) (sq_nonneg _))
          (Eventually.of_forall fun _ hr ↦ (hε_pos k).trans hr.1)
      have hM_nn :
          0 ≤ ∫ r in Ioo (ε k) ((k : ℝ) + 2), talentiRadialMassWeight n p r * f r ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          mul_nonneg (talentiRadialMassWeight_pos hp hpn ((hε_pos k).trans hr.1)).le (sq_nonneg _)
      have hB_bd := hK₀ k hk
      dsimp [C_q]; nlinarith
    have hfin : ∫⁻ r in Ioi (0 : ℝ), ‖q r‖ₑ < ⊤ := by
      have hlim_enorm : Tendsto
          (fun k : ℕ ↦ ∫⁻ r in Ioo (ε k) ((k : ℝ) + 2), ‖q r‖ₑ)
          atTop (𝓝 (∫⁻ r in Ioi (0 : ℝ), ‖q r‖ₑ)) := by
        have hcov : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
            (fun k : ℕ ↦ Ioo (ε k) ((k : ℝ) + 2)) :=
          ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
            have hmem : r ∈ ⋃ k : ℕ, Ioo (ε k) ((k : ℝ) + 2) := by rwa [hunion]
            obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hmem
            exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ hmono hk hk₀⟩,
            fun _ ↦ measurableSet_Ioo⟩
        refine (hcov.lintegral_tendsto_of_countably_generated
          (hq_cont.aestronglyMeasurable measurableSet_Ioi).eNorm).congr fun k ↦ ?_
        have hsub : Ioo (ε k) ((k : ℝ) + 2) ⊆ Ioi (0 : ℝ) :=
          fun _ hr ↦ (hε_pos k).trans hr.1
        rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
      exact lt_of_le_of_lt (le_of_tendsto hlim_enorm (eventually_atTop.mpr ⟨K₀, hle_k⟩))
        ENNReal.ofReal_lt_top
    exact ⟨hq_cont.aestronglyMeasurable measurableSet_Ioi, hfin⟩
  refine ⟨hint_q, ?_⟩
  have hlim_seq : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioi 0) →
      Tendsto (fun k : ℕ ↦ ∫ r in Ioo (ε k) ((k : ℝ) + 2), g r)
        atTop (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := fun g hg ↦ by
    have h0 := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
      (s := fun k : ℕ ↦ Ioo (ε k) ((k : ℝ) + 2))
      (fun _ ↦ measurableSet_Ioo) hmono (by rwa [hunion])
    rwa [hunion] at h0
  have h1 := hlim_seq q hint_q
  have hrhs := ((((hlim_seq _ hQ).const_mul (p - 1)).add
    ((hlim_seq _ hAng).const_mul ((n : ℝ) - 1))).sub
    ((hlim_seq _ hM).const_mul (sobolevConjugate n p - 1))).sub (hBR.sub hBε)
  have heq_fn : (fun k : ℕ ↦ ∫ r in Ioo (ε k) ((k : ℝ) + 2), q r) =
      fun k : ℕ ↦ (p - 1) * (∫ r in Ioo (ε k) ((k : ℝ) + 2),
          talentiRadialWeight n p r * f' r ^ 2) +
        ((n : ℝ) - 1) * (∫ r in Ioo (ε k) ((k : ℝ) + 2),
          r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) -
        (sobolevConjugate n p - 1) * (∫ r in Ioo (ε k) ((k : ℝ) + 2),
          talentiRadialMassWeight n p r * f r ^ 2) -
        (B ((k : ℝ) + 2) - B (ε k)) := funext fun k ↦ hpicone_Ioo _ _ (hε_pos k) (hε_le_R k)
  rw [heq_fn] at h1
  linarith [tendsto_nhds_unique h1 hrhs]

end DipolePicone

/-! ### 2. Change of variables `r(t) = (t / (1 - t)) ^ ((p - 1) / p)` on `(0, 1) ↔ (0, ∞)` -/

section JacobiChangeOfVars

/-- The Talenti-to-Jacobi radial coordinate `r(t) = (t / (1 - t)) ^ ((p - 1) / p)` mapping
`(0, 1)` bijectively onto `(0, ∞)` with inverse
`t(r) = r ^ (p / (p - 1)) / (1 + r ^ (p / (p - 1)))`. -/
def talentiToJacobiInv (p t : ℝ) : ℝ :=
  (t / (1 - t)) ^ ((p - 1) / p)

/-- Unfolding lemma for `TauCeti.talentiToJacobiInv`. -/
theorem talentiToJacobiInv_def (p t : ℝ) :
    talentiToJacobiInv p t = (t / (1 - t)) ^ ((p - 1) / p) := rfl

/-- At `t = 2⁻¹`, `talentiToJacobiInv p 2⁻¹ = 1`. -/
@[simp] theorem talentiToJacobiInv_half (p : ℝ) : talentiToJacobiInv p 2⁻¹ = 1 := by
  rw [talentiToJacobiInv_def]; norm_num

/-- At `t = 0`, `talentiToJacobiInv p 0 = 0` for `1 < p`. -/
@[simp] theorem talentiToJacobiInv_zero {p : ℝ} (hp : 1 < p) : talentiToJacobiInv p 0 = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [talentiToJacobiInv_def, zero_div, Real.zero_rpow (div_pos hp1 hp0).ne']

/-- Derivative of `talentiToJacobiInv p` on `(0, 1)`:
`r'(t) = ((p - 1) / p) * t ^ (-1 / p) * (1 - t) ^ (-2 + 1 / p)`. -/
def talentiToJacobiInvDeriv (p t : ℝ) : ℝ :=
  ((p - 1) / p) * t ^ (-1 / p) * (1 - t) ^ (-(2 : ℝ) + 1 / p)

/-- Unfolding lemma for `TauCeti.talentiToJacobiInvDeriv`. -/
theorem talentiToJacobiInvDeriv_def (p t : ℝ) :
    talentiToJacobiInvDeriv p t =
      ((p - 1) / p) * t ^ (-1 / p) * (1 - t) ^ (-(2 : ℝ) + 1 / p) := rfl

/-- At `t = 2⁻¹`, `talentiToJacobiInvDeriv p 2⁻¹ = 4 * ((p - 1) / p)`. -/
@[simp] theorem talentiToJacobiInvDeriv_half (p : ℝ) :
    talentiToJacobiInvDeriv p 2⁻¹ = 4 * ((p - 1) / p) := by
  have h1 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  rw [talentiToJacobiInvDeriv_def, h1, mul_assoc, ← Real.rpow_add hhalf]
  have hexp : -1 / p + (-(2 : ℝ) + 1 / p) = -2 := by ring
  rw [hexp]; norm_num; ring

private lemma talentiToJacobiInv_pos {p t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < talentiToJacobiInv p t :=
  Real.rpow_pos_of_pos (div_pos ht.1 (sub_pos.mpr ht.2)) _

private lemma talentiToJacobiInv_rpow_conj {p t : ℝ} (hp : 1 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    talentiToJacobiInv p t ^ (p / (p - 1)) = t / (1 - t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 0 < t / (1 - t) := div_pos ht.1 (sub_pos.mpr ht.2)
  rw [talentiToJacobiInv_def, ← Real.rpow_mul hq.le,
    show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]

private lemma one_add_talentiToJacobiInv_rpow {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 1 + talentiToJacobiInv p t ^ (p / (p - 1)) = (1 - t)⁻¹ := by
  rw [talentiToJacobiInv_rpow_conj hp ht]
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  field_simp [h1t]; ring

private lemma hasDerivAt_talentiToJacobiInv {p t : ℝ} (hp : 1 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (talentiToJacobiInv p) (talentiToJacobiInvDeriv p t) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hq : 0 < t / (1 - t) := div_pos ht0 h1t
  have hquot : HasDerivAt (fun s : ℝ ↦ s / (1 - s)) ((1 - t) ^ (-2 : ℝ)) t := by
    refine ((hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1) h1t.ne').congr_deriv ?_
    simp only [id_eq]
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1t.le, Real.rpow_natCast]
    field_simp [h1t.ne']; ring
  refine (hquot.rpow_const (p := (p - 1) / p) (Or.inl hq.ne')).congr_deriv ?_
  have hexp : (p - 1) / p - 1 = -1 / p := by field_simp [hp0.ne']; ring
  have hdiv : (t / (1 - t)) ^ (-1 / p) = t ^ (-1 / p) * (1 - t) ^ (-(-1 / p)) := by
    rw [Real.div_rpow ht0.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le]
  have hcomb : (1 - t) ^ (-2 : ℝ) * (1 - t) ^ (-(-1 / p)) = (1 - t) ^ (-(2 : ℝ) + 1 / p) := by
    rw [← Real.rpow_add h1t]; congr 1; ring
  rw [talentiToJacobiInvDeriv_def, hexp, hdiv]
  calc (1 - t) ^ (-2 : ℝ) * ((p - 1) / p) * (t ^ (-1 / p) * (1 - t) ^ (-(-1 / p)))
      = (p - 1) / p * t ^ (-1 / p) * ((1 - t) ^ (-2 : ℝ) * (1 - t) ^ (-(-1 / p))) := by ring
    _ = _ := by rw [hcomb]

private lemma talentiToJacobiInv_image {p : ℝ} (hp : 1 < p) :
    talentiToJacobiInv p '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  ext r; simp only [mem_image, mem_Ioo, mem_Ioi]; constructor
  · rintro ⟨t, ht, rfl⟩; exact talentiToJacobiInv_pos ht
  · intro hr
    set p' : ℝ := p / (p - 1)
    set t : ℝ := r ^ p' / (1 + r ^ p')
    have hpos : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
    refine ⟨t, ⟨div_pos (Real.rpow_pos_of_pos hr _) hpos,
      by rw [div_lt_one hpos]; linarith⟩, ?_⟩
    have h1sub : 1 - t = 1 / (1 + r ^ p') := by dsimp [t]; field_simp [hpos.ne']; ring
    have hq : t / (1 - t) = r ^ p' := by dsimp [t]; rw [h1sub]; field_simp [hpos.ne']
    rw [talentiToJacobiInv_def, hq, ← Real.rpow_mul hr.le,
      show p' * ((p - 1) / p) = 1 by dsimp [p']; field_simp [hp0.ne', hp1.ne'], Real.rpow_one]

private lemma talentiToJacobiInv_injOn {p : ℝ} (hp : 1 < p) :
    InjOn (talentiToJacobiInv p) (Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hq : t₁ / (1 - t₁) = t₂ / (1 - t₂) := by
    rw [← talentiToJacobiInv_rpow_conj hp ht₁, ← talentiToJacobiInv_rpow_conj hp ht₂, heq]
  rw [div_eq_div_iff (sub_pos.mpr ht₁.2).ne' (sub_pos.mpr ht₂.2).ne'] at hq
  linarith

private lemma talentiToJacobiInvDeriv_pos {p t : ℝ} (hp : 1 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < talentiToJacobiInvDeriv p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [talentiToJacobiInvDeriv_def]; positivity

private lemma continuousOn_talentiToJacobiInv {p : ℝ} (hp : 1 < p) :
    ContinuousOn (talentiToJacobiInv p) (Ioo 0 1) := fun _ ht ↦
  (hasDerivAt_talentiToJacobiInv hp ht).continuousAt.continuousWithinAt

private lemma continuousOn_talentiToJacobiInvDeriv (p : ℝ) :
    ContinuousOn (talentiToJacobiInvDeriv p) (Ioo 0 1) :=
  (continuousOn_const.mul (continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl ht.1.ne')).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl (sub_pos.mpr ht.2).ne')

/-- Change of variables `r = talentiToJacobiInv p t` for Bochner integrals on `(0, ∞)` ↔ `(0, 1)`.
-/
private lemma integral_Ioi_eq_integral_Ioo_jacobi {p : ℝ} (hp : 1 < p) (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), g r =
      ∫ t in Ioo (0 : ℝ) 1, talentiToJacobiInvDeriv p t * g (talentiToJacobiInv p t) := by
  rw [← talentiToJacobiInv_image hp,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ ht ↦ (hasDerivAt_talentiToJacobiInv hp ht).hasDerivWithinAt)
      (talentiToJacobiInv_injOn hp) g]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by
    rw [smul_eq_mul, abs_of_pos (talentiToJacobiInvDeriv_pos hp ht)]

/-- Integrability transfer under `r = talentiToJacobiInv p t` on `(0, ∞)` ↔ `(0, 1)`. -/
private lemma integrableOn_Ioi_iff_jacobi {p : ℝ} (hp : 1 < p) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi 0) ↔
      IntegrableOn (fun t ↦ talentiToJacobiInvDeriv p t * g (talentiToJacobiInv p t))
        (Ioo 0 1) := by
  rw [← talentiToJacobiInv_image hp,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ ht ↦ (hasDerivAt_talentiToJacobiInv hp ht).hasDerivWithinAt)
      (talentiToJacobiInv_injOn hp) g]
  exact integrableOn_congr_fun (fun _ ht ↦ by
    rw [smul_eq_mul, abs_of_pos (talentiToJacobiInvDeriv_pos hp ht)]) measurableSet_Ioo

private lemma talentiToJacobiInv_rpow_eq {p t γ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    talentiToJacobiInv p t ^ γ =
      t ^ (γ * ((p - 1) / p)) * (1 - t) ^ (-(γ * ((p - 1) / p))) := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [talentiToJacobiInv_def, ← Real.rpow_mul (div_pos ht0 h1t).le, Real.div_rpow ht0.le h1t.le,
    div_eq_mul_inv, ← Real.rpow_neg h1t.le, mul_comm γ]

/-- Exact mass weight Jacobian identity for sector `ℓ = 0`:
`r'(t) * talentiRadialMassWeight n p (r t) * V(r t)^2` equals
`(S^{-p} * κ^{p*} * (p - 1) / p) * w_{a₀, b₀}(t)` (`a₀ = n (p - 1) / p`, `b₀ = n / p`). -/
private lemma jacobi_mass_weight_zero {n : ℕ} {p t : ℝ}
    (hp : 1 < p) (hpn : p < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    talentiToJacobiInvDeriv p t *
        (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
          talentiRadial n p (talentiToJacobiInv p t) ^ 2) =
      (sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ sobolevConjugate n p *
          ((p - 1) / p)) *
        jacobiWeight ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p) t := by
  obtain ⟨hp0, -, -, hnp, hκ, -⟩ := radial_param_pos hp hpn
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set r := talentiToJacobiInv p t
  have hr0 : 0 < r := talentiToJacobiInv_pos ht
  have hV_comb : talentiRadial n p r ^ (sobolevConjugate n p - 2) * talentiRadial n p r ^ 2 =
      talentiRadial n p r ^ sobolevConjugate n p := by
    rw [← Real.rpow_natCast (talentiRadial n p r) 2,
      ← Real.rpow_add (talentiRadial_pos hp hpn hr0.le)]
    congr 1; push_cast; ring
  have hV_star : talentiRadial n p r ^ sobolevConjugate n p =
      talentiNormConst n p ^ sobolevConjugate n p * (1 - t) ^ (n : ℝ) := by
    rw [talentiRadial_def, talentiRaw_def, one_add_talentiToJacobiInv_rpow hp ht,
      Real.mul_rpow hκ.le (Real.rpow_nonneg (inv_nonneg.mpr h1t.le) _),
      ← Real.rpow_mul (inv_nonneg.mpr h1t.le), Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le]
    congr 2; rw [sobolevConjugate_def]; field_simp [hp0.ne', hnp.ne']
  rw [talentiRadialMassWeight_def, mul_assoc (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1)),
    hV_comb, hV_star, talentiToJacobiInv_rpow_eq (p := p) (γ := (n : ℝ) - 1) ht,
    talentiToJacobiInvDeriv_def, jacobiWeight_def]
  have ht_exp : t ^ (-1 / p) * t ^ (((n : ℝ) - 1) * ((p - 1) / p)) =
      t ^ ((n : ℝ) * (p - 1) / p - 1) := by
    rw [← Real.rpow_add ht0]; congr 1; field_simp [hp0.ne']; ring
  have h1t_exp : (1 - t) ^ (-(2 : ℝ) + 1 / p) * (1 - t) ^ (-(((n : ℝ) - 1) * ((p - 1) / p))) *
      (1 - t) ^ (n : ℝ) = (1 - t) ^ ((n : ℝ) / p - 1) := by
    rw [← Real.rpow_add h1t, ← Real.rpow_add h1t]; congr 1; field_simp [hp0.ne']; ring
  rw [← ht_exp, ← h1t_exp]; ring

/-- Exact stiffness weight Jacobian identity for sector `ℓ = 0`:
`(p - 1) * talentiRadialWeight n p (r t) * V(r t)^2 / r'(t)` equals
`(p * κ^p * α^{p-2}) * w_{a₀+1, b₀+1}(t)`. -/
private lemma jacobi_stiff_weight_zero {n : ℕ} {p t : ℝ}
    (hp : 1 < p) (hpn : p < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (p - 1) * talentiRadialWeight n p (talentiToJacobiInv p t) *
        talentiRadial n p (talentiToJacobiInv p t) ^ 2 / talentiToJacobiInvDeriv p t =
      (p * talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1)) ^ (p - 2)) *
        jacobiWeight ((n : ℝ) * (p - 1) / p + 1) ((n : ℝ) / p + 1) t := by
  obtain ⟨hp0, -, hp1, -, hκ, hα_pos⟩ := radial_param_pos hp hpn
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set r := talentiToJacobiInv p t
  have hr0 : 0 < r := talentiToJacobiInv_pos ht
  have h1r : 1 + r ^ (p / (p - 1)) = (1 - t)⁻¹ := one_add_talentiToJacobiInv_rpow hp ht
  have hw_eq : talentiRadialWeight n p r =
      talentiNormConst n p ^ (p - 2) * α ^ (p - 2) *
        r ^ ((n : ℝ) - 1 + (p - 2) / (p - 1)) * (1 - t) ^ ((n : ℝ) * (p - 2) / p) := by
    rw [talentiRadialWeight_def, abs_talentiRadialDeriv_eq hp hpn hr0.le, h1r,
      Real.mul_rpow (mul_nonneg (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hr0.le _))
        (Real.rpow_nonneg (inv_nonneg.mpr h1t.le) _),
      Real.mul_rpow (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hr0.le _),
      Real.mul_rpow hκ.le hα_pos.le, ← Real.rpow_mul hr0.le,
      ← Real.rpow_mul (inv_nonneg.mpr h1t.le), Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le]
    have hr_c : r ^ ((n : ℝ) - 1) * r ^ (1 / (p - 1) * (p - 2)) =
        r ^ ((n : ℝ) - 1 + (p - 2) / (p - 1)) := by rw [← Real.rpow_add hr0]; congr 1; ring
    rw [show -(-(n : ℝ) / p * (p - 2)) = (n : ℝ) * (p - 2) / p by ring, ← hr_c]; ring
  have hV2_eq : talentiRadial n p r ^ 2 =
      talentiNormConst n p ^ (2 : ℝ) * (1 - t) ^ (2 * ((n : ℝ) - p) / p) := by
    rw [talentiRadial_def, talentiRaw_def, h1r, mul_pow,
      ← Real.rpow_natCast (talentiNormConst n p) 2, ← Real.rpow_natCast ((1 - t)⁻¹ ^ _) 2,
      ← Real.rpow_mul (inv_nonneg.mpr h1t.le), Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le]
    push_cast; congr 2; ring
  have hκ_comb : talentiNormConst n p ^ (p - 2) * talentiNormConst n p ^ (2 : ℝ) =
      talentiNormConst n p ^ p := by rw [← Real.rpow_add hκ]; congr 1; ring
  rw [hw_eq, hV2_eq,
    talentiToJacobiInv_rpow_eq (p := p) (γ := (n : ℝ) - 1 + (p - 2) / (p - 1)) ht,
    talentiToJacobiInvDeriv_def, jacobiWeight_def]
  have hcoeff : (p - 1) / ((p - 1) / p) = p := by field_simp [hp0.ne', hp1.ne']
  have ht_exp : t ^ (((n : ℝ) - 1 + (p - 2) / (p - 1)) * ((p - 1) / p)) / t ^ (-1 / p) =
      t ^ ((n : ℝ) * (p - 1) / p + 1 - 1) := by
    rw [← Real.rpow_sub ht0]; congr 1; field_simp [hp0.ne', hp1.ne']; ring
  have h1t_exp : (1 - t) ^ (-(((n : ℝ) - 1 + (p - 2) / (p - 1)) * ((p - 1) / p))) *
        (1 - t) ^ ((n : ℝ) * (p - 2) / p) * (1 - t) ^ (2 * ((n : ℝ) - p) / p) /
        (1 - t) ^ (-(2 : ℝ) + 1 / p) = (1 - t) ^ ((n : ℝ) / p + 1 - 1) := by
    rw [← Real.rpow_add h1t, ← Real.rpow_add h1t, ← Real.rpow_sub h1t]
    congr 1; field_simp [hp0.ne', hp1.ne']; ring
  have hden_ne : (p - 1) / p ≠ 0 := (div_pos hp1 hp0).ne'
  have ht_ne : t ^ (-1 / p) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  have h1t_ne : (1 - t) ^ (-(2 : ℝ) + 1 / p) ≠ 0 := (Real.rpow_pos_of_pos h1t _).ne'
  rw [← ht_exp, ← h1t_exp, ← hκ_comb]
  have hre : (p - 1) / ((p - 1) / p) *
      (talentiNormConst n p ^ (p - 2) * talentiNormConst n p ^ (2 : ℝ)) =
      p * (talentiNormConst n p ^ (p - 2) * talentiNormConst n p ^ (2 : ℝ)) := by rw [hcoeff]
  rw [← hre]; field_simp [hden_ne, ht_ne, h1t_ne]

/-- Exact stiffness-to-mass ratio `(p * κ^p * α^{p-2}) / (S^{-p} * κ^{p*} * (p-1) / p)`. -/
private lemma jacobi_stiff_mass_ratio {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    (p * talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1)) ^ (p - 2)) /
        (sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ sobolevConjugate n p *
          ((p - 1) / p)) = p ^ 2 / ((n : ℝ) * ((n : ℝ) - p)) := by
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  rw [sharpSobolevConst_neg_rpow_eq hp hpn]
  have hκ_comb : talentiNormConst n p ^ (p - sobolevConjugate n p) *
      talentiNormConst n p ^ sobolevConjugate n p = talentiNormConst n p ^ p := by
    rw [← Real.rpow_add hκ]; congr 1; ring
  have hα_comb : α ^ (p - 1) = α * α ^ (p - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hα_pos.ne']; congr 1; ring
  have hden : (n : ℝ) * α ^ (p - 1) * talentiNormConst n p ^ (p - sobolevConjugate n p) *
      talentiNormConst n p ^ sobolevConjugate n p * ((p - 1) / p) =
      talentiNormConst n p ^ p * α ^ (p - 2) * ((n : ℝ) * ((n : ℝ) - p) / p) := by
    rw [hα_comb, show (n : ℝ) * (α * α ^ (p - 2)) *
        talentiNormConst n p ^ (p - sobolevConjugate n p) *
        talentiNormConst n p ^ sobolevConjugate n p * ((p - 1) / p) =
      (talentiNormConst n p ^ (p - sobolevConjugate n p) *
        talentiNormConst n p ^ sobolevConjugate n p) * α ^ (p - 2) *
        ((n : ℝ) * α * ((p - 1) / p)) by ring, hκ_comb]
    dsimp [α]; field_simp [hp0.ne', hp1.ne']
  change (p * talentiNormConst n p ^ p * α ^ (p - 2)) /
      ((n : ℝ) * α ^ (p - 1) * talentiNormConst n p ^ (p - sobolevConjugate n p) *
        talentiNormConst n p ^ sobolevConjugate n p * ((p - 1) / p)) = _
  rw [hden]
  have hκp : talentiNormConst n p ^ p ≠ 0 := (Real.rpow_pos_of_pos hκ p).ne'
  have hα2 : α ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
  field_simp [hp0.ne', hn0.ne', hnp.ne', hκp, hα2]

/-- Exact ratio `φ₁(r t) / V(r t) = α * t^{1/p} * (1 - t)^{1 - 1/p}` for sector `ℓ = 1`. -/
private lemma dipole_div_talentiRadial_jacobi {n : ℕ} {p t : ℝ}
    (hp : 1 < p) (hpn : p < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (-talentiRadialDeriv n p (talentiToJacobiInv p t)) /
        talentiRadial n p (talentiToJacobiInv p t) =
      (((n : ℝ) - p) / (p - 1)) * t ^ (1 / p) * (1 - t) ^ (1 - 1 / p) := by
  obtain ⟨hp0, -, hp1, -, hκ, -⟩ := radial_param_pos hp hpn
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set r := talentiToJacobiInv p t
  rw [talentiRadialDeriv_def, neg_neg, talentiRadial_def, talentiRaw_def,
    one_add_talentiToJacobiInv_rpow hp ht]
  have hr_pow : r ^ (1 / (p - 1)) = t ^ (1 / p) * (1 - t) ^ (-1 / p) := by
    rw [talentiToJacobiInv_rpow_eq ht,
      show 1 / (p - 1) * ((p - 1) / p) = 1 / p by field_simp [hp0.ne', hp1.ne'],
      show -(1 / p) = -1 / p by ring]
  have h1s_div :
      (1 - t)⁻¹ ^ (-(n : ℝ) / p) / (1 - t)⁻¹ ^ (-((n : ℝ) - p) / p) = 1 - t := by
    rw [← Real.rpow_sub (inv_pos.mpr h1t),
      show -(n : ℝ) / p - -((n : ℝ) - p) / p = -1 by field_simp [hp0.ne']; ring,
      Real.rpow_neg_one, inv_inv]
  have h1t_comb : (1 - t) ^ (-1 / p) * (1 - t) = (1 - t) ^ (1 - 1 / p) := by
    rw [← Real.rpow_add_one h1t.ne']; congr 1; ring
  calc talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
          (1 - t)⁻¹ ^ (-(n : ℝ) / p) /
        (talentiNormConst n p * (1 - t)⁻¹ ^ (-((n : ℝ) - p) / p))
      = (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
          ((1 - t)⁻¹ ^ (-(n : ℝ) / p) / (1 - t)⁻¹ ^ (-((n : ℝ) - p) / p)) := by
        field_simp [hκ.ne']
    _ = (((n : ℝ) - p) / (p - 1)) * t ^ (1 / p) * ((1 - t) ^ (-1 / p) * (1 - t)) := by
        rw [hr_pow, h1s_div]; ring
    _ = _ := by rw [h1t_comb]

private lemma dipole_sq_eq_talentiRadial_sq_mul {n : ℕ} {p t : ℝ}
    (hp : 1 < p) (hpn : p < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (-talentiRadialDeriv n p (talentiToJacobiInv p t)) ^ 2 =
      talentiRadial n p (talentiToJacobiInv p t) ^ 2 *
        ((((n : ℝ) - p) / (p - 1)) ^ 2 * (t ^ (2 / p) * (1 - t) ^ (2 - 2 / p))) := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hV0 := talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le
  have hφ_eq : -talentiRadialDeriv n p (talentiToJacobiInv p t) =
      ((((n : ℝ) - p) / (p - 1)) * t ^ (1 / p) * (1 - t) ^ (1 - 1 / p)) *
        talentiRadial n p (talentiToJacobiInv p t) := by
    rw [← dipole_div_talentiRadial_jacobi hp hpn ht, div_mul_cancel₀ _ hV0.ne']
  rw [hφ_eq, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (t ^ _) 2,
    ← Real.rpow_natCast ((1 - t) ^ _) 2, ← Real.rpow_mul ht0.le, ← Real.rpow_mul h1t.le]
  push_cast
  rw [show 1 / p * 2 = 2 / p by ring, show (1 - 1 / p) * 2 = 2 - 2 / p by ring]; ring

private lemma jacobiWeight_mul_dipole_factor {p t a b : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    jacobiWeight a b t * (t ^ (2 / p) * (1 - t) ^ (2 - 2 / p)) =
      jacobiWeight (a + 2 / p) (b + (2 - 2 / p)) t := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [jacobiWeight_def, jacobiWeight_def]
  calc t ^ (a - 1) * (1 - t) ^ (b - 1) * (t ^ (2 / p) * (1 - t) ^ (2 - 2 / p))
      = (t ^ (a - 1) * t ^ (2 / p)) * ((1 - t) ^ (b - 1) * (1 - t) ^ (2 - 2 / p)) := by ring
    _ = t ^ (a + 2 / p - 1) * (1 - t) ^ (b + (2 - 2 / p) - 1) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add h1t]; congr 2 <;> ring

/-- Exact weight transfer for sector `ℓ = 1` mass weight. -/
private lemma jacobi_mass_weight_one {n : ℕ} {p t : ℝ}
    (hp : 1 < p) (hpn : p < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    talentiToJacobiInvDeriv p t *
        (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
          (-talentiRadialDeriv n p (talentiToJacobiInv p t)) ^ 2) =
      (sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ sobolevConjugate n p *
          (((n : ℝ) - p) / (p - 1)) ^ 2 * ((p - 1) / p)) *
        jacobiWeight (((n : ℝ) * (p - 1) + 2) / p) (((n : ℝ) + 2 * (p - 1)) / p) t := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hw := jacobiWeight_mul_dipole_factor (p := p)
    (a := (n : ℝ) * (p - 1) / p) (b := (n : ℝ) / p) ht
  rw [show (n : ℝ) * (p - 1) / p + 2 / p = ((n : ℝ) * (p - 1) + 2) / p by field_simp [hp0],
    show (n : ℝ) / p + (2 - 2 / p) = ((n : ℝ) + 2 * (p - 1)) / p by field_simp [hp0]] at hw
  rw [dipole_sq_eq_talentiRadial_sq_mul hp hpn ht, ← hw]
  have h0 := jacobi_mass_weight_zero hp hpn ht
  linear_combination
    (((n : ℝ) - p) / (p - 1)) ^ 2 * (t ^ (2 / p) * (1 - t) ^ (2 - 2 / p)) * h0

/-- Exact weight transfer for sector `ℓ = 1` stiffness weight. -/
private lemma jacobi_stiff_weight_one {n : ℕ} {p t : ℝ}
    (hp : 1 < p) (hpn : p < n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (p - 1) * talentiRadialWeight n p (talentiToJacobiInv p t) *
        (-talentiRadialDeriv n p (talentiToJacobiInv p t)) ^ 2 / talentiToJacobiInvDeriv p t =
      (p * talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1)) ^ (p - 2) *
          (((n : ℝ) - p) / (p - 1)) ^ 2) *
        jacobiWeight (((n : ℝ) * (p - 1) + 2) / p + 1) (((n : ℝ) + 2 * (p - 1)) / p + 1) t := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hw := jacobiWeight_mul_dipole_factor (p := p)
    (a := (n : ℝ) * (p - 1) / p + 1) (b := (n : ℝ) / p + 1) ht
  rw [show (n : ℝ) * (p - 1) / p + 1 + 2 / p = ((n : ℝ) * (p - 1) + 2) / p + 1 by
      field_simp [hp0]; ring,
    show (n : ℝ) / p + 1 + (2 - 2 / p) = ((n : ℝ) + 2 * (p - 1)) / p + 1 by
      field_simp [hp0]; ring] at hw
  rw [dipole_sq_eq_talentiRadial_sq_mul hp hpn ht, ← hw]
  have h0 := jacobi_stiff_weight_zero hp hpn ht
  linear_combination
    (((n : ℝ) - p) / (p - 1)) ^ 2 * (t ^ (2 / p) * (1 - t) ^ (2 - 2 / p)) * h0

end JacobiChangeOfVars

/-! ### 3. Explicit strict radial spectral gaps on sectors `ℓ = 0`, `ℓ = 1`, `ℓ ≥ 2` -/

section RadialSectorGaps

/-- Explicit strict spectral-gap constant on the radial (`ℓ = 0`) sector. -/
def talentiRadialGapZero (n : ℕ) (p : ℝ) : ℝ :=
  (sobolevConjugate n p - 1) +
    (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
      jacobiPoincareConst ((n : ℝ) * (p - 1) / p + 1) ((n : ℝ) / p + 1)

/-- Unfolding lemma for `TauCeti.talentiRadialGapZero`. -/
theorem talentiRadialGapZero_def (n : ℕ) (p : ℝ) :
    talentiRadialGapZero n p = (sobolevConjugate n p - 1) +
      (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
        jacobiPoincareConst ((n : ℝ) * (p - 1) / p + 1) ((n : ℝ) / p + 1) := rfl

/-- Explicit strict spectral-gap constant on the dipole (`ℓ = 1`) sector. -/
def talentiRadialGapOne (n : ℕ) (p : ℝ) : ℝ :=
  (sobolevConjugate n p - 1) +
    (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
      jacobiPoincareConst (((n : ℝ) * (p - 1) + 2) / p) (((n : ℝ) + 2 * (p - 1)) / p)

/-- Unfolding lemma for `TauCeti.talentiRadialGapOne`. -/
theorem talentiRadialGapOne_def (n : ℕ) (p : ℝ) :
    talentiRadialGapOne n p = (sobolevConjugate n p - 1) +
      (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
        jacobiPoincareConst (((n : ℝ) * (p - 1) + 2) / p) (((n : ℝ) + 2 * (p - 1)) / p) := rfl

/-- Explicit strict spectral-gap constant on the higher-harmonic (`ℓ ≥ 2`) sectors. -/
def talentiRadialGapTwo (n : ℕ) (p : ℝ) : ℝ :=
  (sobolevConjugate n p - 1) +
    4 * ((n : ℝ) + 1) * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p)))

/-- Unfolding lemma for `TauCeti.talentiRadialGapTwo`. -/
theorem talentiRadialGapTwo_def (n : ℕ) (p : ℝ) :
    talentiRadialGapTwo n p = (sobolevConjugate n p - 1) +
      4 * ((n : ℝ) + 1) * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) := rfl

private lemma dipole_jacobi_param_gt_one {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    1 < ((n : ℝ) * (p - 1) + 2) / p ∧ 1 < ((n : ℝ) + 2 * (p - 1)) / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨?_, by rw [one_lt_div hp0]; linarith⟩
  rw [one_lt_div hp0]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by
    have h1lt : (1 : ℕ) < n := by
      by_contra h
      push Not at h
      have : (n : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    exact_mod_cast h1lt
  nlinarith

private lemma integrableOn_of_jacobi_scale {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      talentiToJacobiInvDeriv p t * g (talentiToJacobiInv p t) = c * h t) :
    IntegrableOn h (Ioo 0 1) := by
  have h1 : IntegrableOn (fun t ↦ c * h t) (Ioo 0 1) :=
    ((integrableOn_Ioi_iff_jacobi hp g).mp hg).congr_fun hpt measurableSet_Ioo
  have h2 : IntegrableOn (fun t ↦ c⁻¹ * (c * h t)) (Ioo 0 1) := h1.const_mul c⁻¹
  exact h2.congr_fun (fun t _ ↦ inv_mul_cancel_left₀ hc.ne' (h t)) measurableSet_Ioo

theorem sobolevConjugate_sub_one_lt_talentiRadialGapZero {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    sobolevConjugate n p - 1 < talentiRadialGapZero n p := by
  obtain ⟨hp0, hn0, hp1, hnp, -, -⟩ := radial_param_pos hp hpn
  have hc := jacobiPoincareConst_pos
    (a := (n : ℝ) * (p - 1) / p + 1) (b := (n : ℝ) / p + 1)
    (by linarith [show 0 < (n : ℝ) * (p - 1) / p by positivity])
    (by linarith [show 0 < (n : ℝ) / p by positivity])
  rw [talentiRadialGapZero_def]
  have hadd : 0 < (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
      jacobiPoincareConst ((n : ℝ) * (p - 1) / p + 1) ((n : ℝ) / p + 1) := by positivity
  linarith

theorem sobolevConjugate_sub_one_lt_talentiRadialGapOne {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    sobolevConjugate n p - 1 < talentiRadialGapOne n p := by
  obtain ⟨hp0, hn0, -, hnp, -, -⟩ := radial_param_pos hp hpn
  obtain ⟨ha1, hb1⟩ := dipole_jacobi_param_gt_one hp hpn
  have hc := jacobiPoincareConst_pos ha1 hb1
  rw [talentiRadialGapOne_def]
  have hadd : 0 < (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
      jacobiPoincareConst (((n : ℝ) * (p - 1) + 2) / p) (((n : ℝ) + 2 * (p - 1)) / p) := by
    positivity
  linarith

theorem sobolevConjugate_sub_one_lt_talentiRadialGapTwo {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    sobolevConjugate n p - 1 < talentiRadialGapTwo n p := by
  obtain ⟨-, hn0, hp1, hnp, -, -⟩ := radial_param_pos hp hpn
  rw [talentiRadialGapTwo_def]
  have hadd : 0 < 4 * ((n : ℝ) + 1) * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) := by positivity
  linarith

/-- **Radial (`ℓ = 0`) strict spectral gap**: if `f` is `C¹` on `(0, ∞)`, bounded near `0`,
vanishing at `∞`, and orthogonal in `L²(talentiRadialMassWeight)` to both `V(r)` and the radial
dilation mode `((n - p) / p) * V(r) + r * V'(r)`, then
`talentiRadialGapZero n p * ∫ M f^2 ≤ (p - 1) * ∫ w f'^2`. -/
theorem talenti_radial_sector_zero_gap {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (Ioi 0))
    (hf_bdd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |f r| ≤ C)
    (hf_zero : Tendsto f atTop (𝓝 0))
    (hQ : IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' r ^ 2) (Ioi 0))
    (hM : IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f r ^ 2) (Ioi 0))
    (horth0 : ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * talentiRadial n p r * f r = 0)
    (horthDil : ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r *
      ((((n : ℝ) - p) / p) * talentiRadial n p r + r * talentiRadialDeriv n p r) * f r = 0) :
    talentiRadialGapZero n p * (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) := by
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  have hS : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  set a₀ : ℝ := (n : ℝ) * (p - 1) / p
  set b₀ : ℝ := (n : ℝ) / p
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  obtain ⟨hq_int, hq_le⟩ := picone_sector_zero hp hpn hf hf'_cont hf_bdd hf_zero hQ hM
  set G : ℝ → ℝ := fun t ↦
    f (talentiToJacobiInv p t) / talentiRadial n p (talentiToJacobiInv p t)
  set G' : ℝ → ℝ := fun t ↦
    talentiToJacobiInvDeriv p t *
      (f' (talentiToJacobiInv p t) -
        (talentiRadialDeriv n p (talentiToJacobiInv p t) /
          talentiRadial n p (talentiToJacobiInv p t)) * f (talentiToJacobiInv p t)) /
      talentiRadial n p (talentiToJacobiInv p t)
  have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t := fun t ht ↦ by
    set r := talentiToJacobiInv p t
    have hr0 : 0 < r := talentiToJacobiInv_pos ht
    have hV0 : 0 < talentiRadial n p r := talentiRadial_pos hp hpn hr0.le
    have hdr := hasDerivAt_talentiToJacobiInv hp ht
    have hdf : HasDerivAt (fun s ↦ f (talentiToJacobiInv p s))
        (f' r * talentiToJacobiInvDeriv p t) t := (hf r hr0).comp t hdr
    have hdV : HasDerivAt (fun s ↦ talentiRadial n p (talentiToJacobiInv p s))
        (talentiRadialDeriv n p r * talentiToJacobiInvDeriv p t) t :=
      HasDerivAt.comp (h₂ := talentiRadial n p) (h := talentiToJacobiInv p) t
        (hasDerivAt_talentiRadial hp hr0) hdr
    refine (hdf.div hdV hV0.ne').congr_deriv ?_
    dsimp [G', r] at hV0 ⊢; field_simp [hV0.ne']
  have hG'_cont : ContinuousOn G' (Ioo 0 1) := by
    have hmap : MapsTo (talentiToJacobiInv p) (Ioo 0 1) (Ioi 0) :=
      fun _ ht ↦ talentiToJacobiInv_pos ht
    have hr_cont := continuousOn_talentiToJacobiInv hp
    have hf_cont : ContinuousOn f (Ioi 0) := fun r hr ↦
      (hf r hr).continuousAt.continuousWithinAt
    have hf'c := hf'_cont.comp hr_cont hmap
    have hfc := hf_cont.comp hr_cont hmap
    have hVc := (continuousOn_talentiRadial n p).comp hr_cont hmap
    have hV'c := (continuousOn_talentiRadialDeriv n p).comp hr_cont hmap
    exact ((continuousOn_talentiToJacobiInvDeriv p).mul (hf'c.sub ((hV'c.div hVc fun t ht ↦
      (talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le).ne').mul hfc))).div hVc
      fun t ht ↦ (talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le).ne'
  set c_M : ℝ := sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ sobolevConjugate n p *
    ((p - 1) / p)
  set c_K : ℝ := p * talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1)) ^ (p - 2)
  have hcM_pos : 0 < c_M := by dsimp [c_M]; positivity
  have hcK_pos : 0 < c_K := by dsimp [c_K]; positivity
  -- Transfer mass integral `∫ M f^2 = c_M * ∫ w_{a₀, b₀} G^2`.
  have hM_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      talentiToJacobiInvDeriv p t *
          (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
            f (talentiToJacobiInv p t) ^ 2) =
        c_M * (jacobiWeight a₀ b₀ t * G t ^ 2) := fun t ht ↦ by
    have hV0 := talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le
    have hjm := jacobi_mass_weight_zero hp hpn ht
    rw [show c_M * (jacobiWeight a₀ b₀ t * G t ^ 2) =
      (c_M * jacobiWeight a₀ b₀ t) * G t ^ 2 by ring]
    dsimp [G, c_M, a₀, b₀]; rw [← hjm]; field_simp [hV0.ne']
  have hG2_int : IntegrableOn (fun t ↦ jacobiWeight a₀ b₀ t * G t ^ 2) (Ioo 0 1) :=
    integrableOn_of_jacobi_scale hp hcM_pos hM hM_pt
  have hM_eq : ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2 =
      c_M * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a₀ b₀ t * G t ^ 2 := by
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hM_pt, integral_const_mul]
  -- Transfer Picone integral `∫ q = c_K * ∫ w_{a₀+1, b₀+1} G'^2`.
  have hK_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      talentiToJacobiInvDeriv p t *
          ((p - 1) * talentiRadialWeight n p (talentiToJacobiInv p t) *
            (f' (talentiToJacobiInv p t) -
              (talentiRadialDeriv n p (talentiToJacobiInv p t) /
                talentiRadial n p (talentiToJacobiInv p t)) * f (talentiToJacobiInv p t)) ^ 2) =
        c_K * (jacobiWeight (a₀ + 1) (b₀ + 1) t * G' t ^ 2) := fun t ht ↦ by
    have hV0 := talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le
    have hr'0 := talentiToJacobiInvDeriv_pos hp ht
    have hjk := jacobi_stiff_weight_zero hp hpn ht
    rw [show c_K * (jacobiWeight (a₀ + 1) (b₀ + 1) t * G' t ^ 2) =
      (c_K * jacobiWeight (a₀ + 1) (b₀ + 1) t) * G' t ^ 2 by ring]
    dsimp [G', c_K, a₀, b₀]; rw [← hjk]; field_simp [hV0.ne', hr'0.ne']
  have hG'2_int :
      IntegrableOn (fun t ↦ jacobiWeight (a₀ + 1) (b₀ + 1) t * G' t ^ 2) (Ioo 0 1) :=
    integrableOn_of_jacobi_scale hp hcK_pos hq_int hK_pt
  have hK_eq : ∫ r in Ioi (0 : ℝ), (p - 1) * talentiRadialWeight n p r *
        (f' r - (talentiRadialDeriv n p r / talentiRadial n p r) * f r) ^ 2 =
      c_K * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a₀ + 1) (b₀ + 1) t * G' t ^ 2 := by
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hK_pt, integral_const_mul]
  -- Transfer orthogonality `horth0` → `∫ w_{a₀, b₀} G = 0`.
  have hG_orth0 : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a₀ b₀ t * G t = 0 := by
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        talentiToJacobiInvDeriv p t *
            (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
              talentiRadial n p (talentiToJacobiInv p t) * f (talentiToJacobiInv p t)) =
          c_M * (jacobiWeight a₀ b₀ t * G t) := fun t ht ↦ by
      have hV0 := talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le
      have hjm := jacobi_mass_weight_zero hp hpn ht
      rw [show c_M * (jacobiWeight a₀ b₀ t * G t) =
        (c_M * jacobiWeight a₀ b₀ t) * G t by ring]
      dsimp [G, c_M, a₀, b₀]; rw [← hjm]; field_simp [hV0.ne']
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul] at horth0
    exact (mul_eq_zero.mp horth0).resolve_left hcM_pos.ne'
  -- Transfer orthogonality `horthDil` → `∫ w_{a₀, b₀} (a₀ - (a₀ + b₀) t) G = 0`.
  have hG_orth1 :
      ∫ t in Ioo (0 : ℝ) 1,
        jacobiWeight a₀ b₀ t * (a₀ - (a₀ + b₀) * t) * G t = 0 := by
    have hdil_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
        (((n : ℝ) - p) / p) * talentiRadial n p (talentiToJacobiInv p t) +
            talentiToJacobiInv p t * talentiRadialDeriv n p (talentiToJacobiInv p t) =
          (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) *
            (a₀ - (a₀ + b₀) * t) *
            talentiRadial n p (talentiToJacobiInv p t) := fun t ht ↦ by
      set r := talentiToJacobiInv p t
      have hr0 : 0 < r := talentiToJacobiInv_pos ht
      have h1r := one_add_talentiToJacobiInv_rpow hp ht
      have hrp := talentiToJacobiInv_rpow_conj hp ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hrV' : r * talentiRadialDeriv n p r =
          -(((n : ℝ) - p) / (p - 1)) * t * talentiRadial n p r := by
        rw [talentiRadialDeriv_def, talentiRadial_def, talentiRaw_def]
        have hr1 : r * r ^ (1 / (p - 1)) = r ^ (p / (p - 1)) := by
          rw [mul_comm, ← Real.rpow_add_one hr0.ne']; congr 1; field_simp [hp1.ne']; ring
        have h1s : (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
            (1 + r ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) * (1 - t) := by
          rw [h1r, Real.inv_rpow h1t.le, Real.inv_rpow h1t.le,
            ← Real.rpow_neg h1t.le, ← Real.rpow_neg h1t.le, ← Real.rpow_add_one h1t.ne']
          congr 1; field_simp [hp0.ne']; ring
        calc r * -(talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
                (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p))
            = -(((n : ℝ) - p) / (p - 1)) * (r * r ^ (1 / (p - 1))) *
                talentiNormConst n p * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by ring
          _ = -(((n : ℝ) - p) / (p - 1)) * (t / (1 - t)) * talentiNormConst n p *
                ((1 + r ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) * (1 - t)) := by
              rw [h1s, hr1]; nth_rw 1 [hrp]
          _ = -(((n : ℝ) - p) / (p - 1)) * t *
                (talentiNormConst n p * (1 + r ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) := by
              field_simp [h1t.ne']
      rw [hrV']
      have hlin : (((n : ℝ) - p) / p) - (((n : ℝ) - p) / (p - 1)) * t =
          (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) * (a₀ - (a₀ + b₀) * t) := by
        dsimp [a₀, b₀]; field_simp [hp0.ne', hn0.ne', hp1.ne']; ring
      calc (((n : ℝ) - p) / p) * talentiRadial n p r +
            -(((n : ℝ) - p) / (p - 1)) * t * talentiRadial n p r
          = ((((n : ℝ) - p) / p) - (((n : ℝ) - p) / (p - 1)) * t) *
              talentiRadial n p r := by ring
        _ = _ := by rw [hlin]
    set c_D : ℝ := c_M * (((n : ℝ) - p) / ((n : ℝ) * (p - 1)))
    have hcD_pos : 0 < c_D := by dsimp [c_D]; positivity
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        talentiToJacobiInvDeriv p t *
            (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
              ((((n : ℝ) - p) / p) * talentiRadial n p (talentiToJacobiInv p t) +
                talentiToJacobiInv p t * talentiRadialDeriv n p (talentiToJacobiInv p t)) *
              f (talentiToJacobiInv p t)) =
          c_D * (jacobiWeight a₀ b₀ t * (a₀ - (a₀ + b₀) * t) * G t) := fun t ht ↦ by
      have hV0 := talentiRadial_pos hp hpn (talentiToJacobiInv_pos (p := p) ht).le
      have hjm := jacobi_mass_weight_zero hp hpn ht
      rw [hdil_eq t ht, show c_D * (jacobiWeight a₀ b₀ t * (a₀ - (a₀ + b₀) * t) * G t) =
        (c_M * jacobiWeight a₀ b₀ t) *
          ((((n : ℝ) - p) / ((n : ℝ) * (p - 1))) * (a₀ - (a₀ + b₀) * t) * G t) by
        dsimp [c_D]; ring]
      dsimp [c_M, a₀, b₀, G]; rw [← hjm]; field_simp [hV0.ne']
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul] at horthDil
    exact (mul_eq_zero.mp horthDil).resolve_left hcD_pos.ne'
  have hgap := jacobi_second_gap ha₀ hb₀ hG_deriv hG'_cont hG2_int hG'2_int hG_orth0 hG_orth1
  have hrat : c_K = (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * c_M := by
    have h := jacobi_stiff_mass_ratio hp hpn
    dsimp [c_K, c_M]; rw [← h, div_mul_cancel₀ _ hcM_pos.ne']
  have heig : (p - 1) + (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * (a₀ + b₀) =
      sobolevConjugate n p - 1 := by
    rw [sobolevConjugate_def]; dsimp [a₀, b₀]; field_simp [hp0.ne', hn0.ne', hnp.ne']; ring
  have hstep : (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
        (a₀ + b₀ + jacobiPoincareConst (a₀ + 1) (b₀ + 1)) *
        (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) -
        (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) := by
    calc (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
            (a₀ + b₀ + jacobiPoincareConst (a₀ + 1) (b₀ + 1)) *
            (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2)
        = (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * c_M *
            ((a₀ + b₀ + jacobiPoincareConst (a₀ + 1) (b₀ + 1)) *
              ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a₀ b₀ t * G t ^ 2) := by rw [hM_eq]; ring
      _ ≤ (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * c_M *
            ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a₀ + 1) (b₀ + 1) t * G' t ^ 2 :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = c_K * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a₀ + 1) (b₀ + 1) t * G' t ^ 2 := by
          rw [hrat]
      _ = ∫ r in Ioi (0 : ℝ), (p - 1) * talentiRadialWeight n p r *
            (f' r - (talentiRadialDeriv n p r / talentiRadial n p r) * f r) ^ 2 := hK_eq.symm
      _ ≤ _ := hq_le
  have hcoeff_eq : talentiRadialGapZero n p =
      (p - 1) + (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
        (a₀ + b₀ + jacobiPoincareConst (a₀ + 1) (b₀ + 1)) := by
    rw [talentiRadialGapZero_def]; dsimp [a₀, b₀] at heig ⊢; linarith
  rw [hcoeff_eq]; linarith

/-- **Dipole (`ℓ = 1`) strict spectral gap**: for `f` `C¹` on `(0, ∞)` with `f → 0` at `∞`,
finite weighted energy, and orthogonal in `L²(talentiRadialMassWeight)` to `-V'(r)`,
`talentiRadialGapOne n p * ∫ M f^2 ≤ (p - 1) * ∫ w f'^2 + (n - 1) * ∫ r^{-2} w f^2`. -/
theorem talenti_radial_sector_one_gap {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (Ioi 0))
    (hf_zero : Tendsto f atTop (𝓝 0))
    (hQ : IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' r ^ 2) (Ioi 0))
    (hAng : IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) (Ioi 0))
    (hM : IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f r ^ 2) (Ioi 0))
    (horth1 : ∫ r in Ioi (0 : ℝ),
      talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) * f r = 0) :
    talentiRadialGapOne n p * (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) +
        ((n : ℝ) - 1) *
          (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) := by
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  have hS : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  set a₁ : ℝ := ((n : ℝ) * (p - 1) + 2) / p
  set b₁ : ℝ := ((n : ℝ) + 2 * (p - 1)) / p
  obtain ⟨ha₁, hb₁⟩ := dipole_jacobi_param_gt_one hp hpn
  obtain ⟨hq_int, hq_le⟩ := picone_sector_one hp hpn hf hf'_cont hf_zero hQ hAng hM
  set φ₁ : ℝ → ℝ := fun r ↦ -talentiRadialDeriv n p r
  set G : ℝ → ℝ := fun t ↦ f (talentiToJacobiInv p t) / φ₁ (talentiToJacobiInv p t)
  set G' : ℝ → ℝ := fun t ↦
    talentiToJacobiInvDeriv p t *
      (f' (talentiToJacobiInv p t) -
        (talentiDipoleDeriv n p (talentiToJacobiInv p t) / φ₁ (talentiToJacobiInv p t)) *
          f (talentiToJacobiInv p t)) / φ₁ (talentiToJacobiInv p t)
  have hφ₁_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < φ₁ r := fun r hr ↦
    neg_pos.mpr (talentiRadialDeriv_neg hp hpn hr)
  have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t := fun t ht ↦ by
    set r := talentiToJacobiInv p t
    have hr0 : 0 < r := talentiToJacobiInv_pos ht
    have hφ0 : 0 < φ₁ r := hφ₁_pos r hr0
    have hdr := hasDerivAt_talentiToJacobiInv hp ht
    have hdf : HasDerivAt (fun s ↦ f (talentiToJacobiInv p s))
        (f' r * talentiToJacobiInvDeriv p t) t := (hf r hr0).comp t hdr
    have hdφ : HasDerivAt (fun s ↦ φ₁ (talentiToJacobiInv p s))
        (talentiDipoleDeriv n p r * talentiToJacobiInvDeriv p t) t :=
      HasDerivAt.comp (h₂ := φ₁) (h := talentiToJacobiInv p) t
        (hasDerivAt_neg_talentiRadialDeriv hp hr0) hdr
    refine (hdf.div hdφ hφ0.ne').congr_deriv ?_
    have hV'ne : talentiRadialDeriv n p r ≠ 0 := (talentiRadialDeriv_neg hp hpn hr0).ne
    dsimp [G', φ₁, r] at hV'ne ⊢; field_simp [hV'ne]; ring
  have hG'_cont : ContinuousOn G' (Ioo 0 1) := by
    have hmap : MapsTo (talentiToJacobiInv p) (Ioo 0 1) (Ioi 0) :=
      fun _ ht ↦ talentiToJacobiInv_pos ht
    have hr_cont := continuousOn_talentiToJacobiInv hp
    have hf_cont : ContinuousOn f (Ioi 0) := fun r hr ↦
      (hf r hr).continuousAt.continuousWithinAt
    have hf'c := hf'_cont.comp hr_cont hmap
    have hfc := hf_cont.comp hr_cont hmap
    have hφc := (continuousOn_talentiRadialDeriv n p).neg.comp hr_cont hmap
    have hφ'c := (continuousOn_talentiDipoleDeriv n p).comp hr_cont hmap
    exact ((continuousOn_talentiToJacobiInvDeriv p).mul (hf'c.sub ((hφ'c.div hφc fun t ht ↦
      (hφ₁_pos _ (talentiToJacobiInv_pos ht)).ne').mul hfc))).div hφc
      fun t ht ↦ (hφ₁_pos _ (talentiToJacobiInv_pos ht)).ne'
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set c_M1 : ℝ := sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ sobolevConjugate n p *
    α ^ 2 * ((p - 1) / p)
  set c_K1 : ℝ := p * talentiNormConst n p ^ p * α ^ (p - 2) * α ^ 2
  have hcM1_pos : 0 < c_M1 := by dsimp [c_M1]; positivity
  have hcK1_pos : 0 < c_K1 := by dsimp [c_K1]; positivity
  -- Transfer mass integral `∫ M f^2 = c_M1 * ∫ w_{a₁, b₁} G^2`.
  have hM_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      talentiToJacobiInvDeriv p t *
          (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
            f (talentiToJacobiInv p t) ^ 2) =
        c_M1 * (jacobiWeight a₁ b₁ t * G t ^ 2) := fun t ht ↦ by
    have hV'ne := (talentiRadialDeriv_neg hp hpn (talentiToJacobiInv_pos (p := p) ht)).ne
    have hjm := jacobi_mass_weight_one hp hpn ht
    rw [show c_M1 * (jacobiWeight a₁ b₁ t * G t ^ 2) =
      (c_M1 * jacobiWeight a₁ b₁ t) * G t ^ 2 by ring]
    dsimp [G, φ₁, c_M1, a₁, b₁, α]; rw [← hjm]; field_simp [hV'ne]
  have hG2_int : IntegrableOn (fun t ↦ jacobiWeight a₁ b₁ t * G t ^ 2) (Ioo 0 1) :=
    integrableOn_of_jacobi_scale hp hcM1_pos hM hM_pt
  have hM_eq : ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2 =
      c_M1 * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a₁ b₁ t * G t ^ 2 := by
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hM_pt, integral_const_mul]
  -- Transfer Picone integral `∫ q = c_K1 * ∫ w_{a₁+1, b₁+1} G'^2`.
  have hK_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      talentiToJacobiInvDeriv p t *
          ((p - 1) * talentiRadialWeight n p (talentiToJacobiInv p t) *
            (f' (talentiToJacobiInv p t) -
              (talentiDipoleDeriv n p (talentiToJacobiInv p t) /
                (-talentiRadialDeriv n p (talentiToJacobiInv p t))) *
                f (talentiToJacobiInv p t)) ^ 2) =
        c_K1 * (jacobiWeight (a₁ + 1) (b₁ + 1) t * G' t ^ 2) := fun t ht ↦ by
    have hV'ne := (talentiRadialDeriv_neg hp hpn (talentiToJacobiInv_pos (p := p) ht)).ne
    have hr'0 := talentiToJacobiInvDeriv_pos hp ht
    have hjk := jacobi_stiff_weight_one hp hpn ht
    rw [show c_K1 * (jacobiWeight (a₁ + 1) (b₁ + 1) t * G' t ^ 2) =
      (c_K1 * jacobiWeight (a₁ + 1) (b₁ + 1) t) * G' t ^ 2 by ring]
    dsimp [G', φ₁, c_K1, a₁, b₁, α]; rw [← hjk]; field_simp [hV'ne, hr'0.ne']
  have hG'2_int :
      IntegrableOn (fun t ↦ jacobiWeight (a₁ + 1) (b₁ + 1) t * G' t ^ 2) (Ioo 0 1) :=
    integrableOn_of_jacobi_scale hp hcK1_pos hq_int hK_pt
  have hK_eq : ∫ r in Ioi (0 : ℝ), (p - 1) * talentiRadialWeight n p r *
        (f' r - (talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r)) * f r) ^ 2 =
      c_K1 * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a₁ + 1) (b₁ + 1) t * G' t ^ 2 := by
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hK_pt, integral_const_mul]
  -- Transfer orthogonality `horth1` → `∫ w_{a₁, b₁} G = 0`.
  have hG_orth : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a₁ b₁ t * G t = 0 := by
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        talentiToJacobiInvDeriv p t *
            (talentiRadialMassWeight n p (talentiToJacobiInv p t) *
              (-talentiRadialDeriv n p (talentiToJacobiInv p t)) * f (talentiToJacobiInv p t)) =
          c_M1 * (jacobiWeight a₁ b₁ t * G t) := fun t ht ↦ by
      have hV'ne := (talentiRadialDeriv_neg hp hpn (talentiToJacobiInv_pos (p := p) ht)).ne
      have hjm := jacobi_mass_weight_one hp hpn ht
      rw [show c_M1 * (jacobiWeight a₁ b₁ t * G t) =
        (c_M1 * jacobiWeight a₁ b₁ t) * G t by ring]
      dsimp [G, φ₁, c_M1, a₁, b₁, α]; rw [← hjm]; field_simp [hV'ne]
    rw [integral_Ioi_eq_integral_Ioo_jacobi hp,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul] at horth1
    exact (mul_eq_zero.mp horth1).resolve_left hcM1_pos.ne'
  have hpoin := jacobi_poincare ha₁ hb₁ hG_deriv hG'_cont hG2_int hG'2_int hG_orth
  have hrat : c_K1 = (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * c_M1 := by
    have h := jacobi_stiff_mass_ratio hp hpn
    have hM0_pos : 0 < sharpSobolevConst n p ^ (-p) *
        talentiNormConst n p ^ sobolevConjugate n p * ((p - 1) / p) := by positivity
    have hrel : p * talentiNormConst n p ^ p * α ^ (p - 2) =
        (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) *
          (sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ sobolevConjugate n p *
            ((p - 1) / p)) := by rw [← h, div_mul_cancel₀ _ hM0_pos.ne']
    dsimp [c_K1, c_M1]; rw [hrel]; ring
  have hstep : (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * jacobiPoincareConst a₁ b₁ *
        (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) +
        ((n : ℝ) - 1) *
          (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) -
        (sobolevConjugate n p - 1) *
          (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) := by
    calc (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * jacobiPoincareConst a₁ b₁ *
            (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2)
        = (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * c_M1 *
            (jacobiPoincareConst a₁ b₁ *
              ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a₁ b₁ t * G t ^ 2) := by rw [hM_eq]; ring
      _ ≤ (p ^ 2 / ((n : ℝ) * ((n : ℝ) - p))) * c_M1 *
            ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a₁ + 1) (b₁ + 1) t * G' t ^ 2 :=
          mul_le_mul_of_nonneg_left hpoin (by positivity)
      _ = c_K1 * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a₁ + 1) (b₁ + 1) t * G' t ^ 2 := by
          rw [hrat]
      _ = ∫ r in Ioi (0 : ℝ), (p - 1) * talentiRadialWeight n p r *
            (f' r - (talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r)) * f r) ^ 2 :=
          hK_eq.symm
      _ ≤ _ := hq_le
  rw [talentiRadialGapOne_def]; dsimp [a₁, b₁] at hstep; linarith

/-- **Higher-harmonic (`ℓ ≥ 2`) strict spectral gap** (no orthogonality needed):
for `ℓ ≥ 2` and `f` `C¹` on `(0, ∞)` with `f → 0` at `∞` and finite weighted energy,
`talentiRadialGapTwo n p * ∫ M f^2 ≤ (p - 1) ∫ w f'^2 + ℓ (ℓ + n - 2) ∫ r⁻² w f^2`. -/
theorem talenti_radial_sector_ge_two_gap {n ℓ : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (hℓ : 2 ≤ ℓ)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (Ioi 0))
    (hf_zero : Tendsto f atTop (𝓝 0))
    (hQ : IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' r ^ 2) (Ioi 0))
    (hAng : IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) (Ioi 0))
    (hM : IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f r ^ 2) (Ioi 0)) :
    talentiRadialGapTwo n p * (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) +
        ((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 2)) *
          (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) := by
  obtain ⟨-, hn0, hp1, -, -, -⟩ := radial_param_pos hp hpn
  obtain ⟨_, hq_le⟩ := picone_sector_one hp hpn hf hf'_cont hf_zero hQ hAng hM
  have hq_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), (p - 1) * talentiRadialWeight n p r *
      (f' r - (talentiDipoleDeriv n p r / (-talentiRadialDeriv n p r)) * f r) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (mul_nonneg hp1.le (talentiRadialWeight_pos hp hpn hr).le) (sq_nonneg _)
  have hℓ_gap :
      (n : ℝ) + 1 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 2) - ((n : ℝ) - 1) := by
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hn2 : (1 : ℝ) < (n : ℝ) := hp.trans hpn
    nlinarith
  have hAng_ge : 4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) *
        (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (hM.const_mul (4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))))) hAng measurableSet_Ioi
      fun r hr ↦ ?_
    calc 4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) * (talentiRadialMassWeight n p r * f r ^ 2)
        = (4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) * talentiRadialMassWeight n p r) *
            f r ^ 2 := by ring
      _ ≤ (r ^ (-2 : ℝ) * talentiRadialWeight n p r) * f r ^ 2 :=
          mul_le_mul_of_nonneg_right (angular_weight_ge_mul_massWeight hp hpn hr) (sq_nonneg _)
  have hAng_nn :
      0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
        (talentiRadialWeight_pos hp hpn hr).le) (sq_nonneg _)
  have hstep : 4 * ((n : ℝ) + 1) * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) *
        (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      ((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 2) - ((n : ℝ) - 1)) *
        (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) := by
    calc 4 * ((n : ℝ) + 1) * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) *
            (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2)
        = ((n : ℝ) + 1) * (4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) *
            (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2)) := by ring
      _ ≤ ((n : ℝ) + 1) *
            (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) :=
          mul_le_mul_of_nonneg_left hAng_ge (by linarith)
      _ ≤ ((ℓ : ℝ) * ((ℓ : ℝ) + (n : ℝ) - 2) - ((n : ℝ) - 1)) *
            (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) :=
          mul_le_mul_of_nonneg_right hℓ_gap hAng_nn
  rw [talentiRadialGapTwo_def]; linarith

end RadialSectorGaps

end TauCeti
