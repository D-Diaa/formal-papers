module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.Wave.SphericalMean
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Real-Argument Hankel Bounds and Radial Helmholtz Darboux Calculus

This module establishes unconditional real-argument asymptotics and bounds for the outgoing
Hankel function `Complex.hankelH1` across all real orders `ν : ℝ`, introduces the `d`-dimensional
radial Helmholtz profile `Distribution.helmholtzRadialProfile`, and proves the radial Bessel–Darboux
Wronskian identity on Euclidean balls for `d ≥ 3` under standard Lean axioms.

## Main declarations

* `Complex.exists_norm_hankelH1_ofReal_le_rpow_neg_half`: Sonin–Pólya large-argument bound
  `‖H_ν^{(1)}(r)‖ ≤ C * r ^ (-1 / 2)` for every real order `ν : ℝ` and `1 ≤ r`.
* `Complex.tendsto_rpow_mul_hankelH1_ofReal_nhdsGT_zero`: near-zero power asymptotics
  `r ^ ν * H_ν^{(1)}(r) → -i * 2 ^ ν * Γ(ν) / π` as `r → 0⁺` for every `ν > 0`.
* `Distribution.helmholtzRadialProfile`: radial profile
  `ψ_d(r) = (i / 4) (2π r)^(1 - d / 2) H_{d / 2 - 1}^{(1)}(r)` on `(0, ∞)` (zero on `(-∞, 0]`).
* `Distribution.contDiffAt_helmholtzRadialProfile`,
  `Distribution.hasDerivAt_helmholtzRadialProfile`,
  `Distribution.deriv_helmholtzRadialProfile_of_pos`,
  `Distribution.hasDerivAt_pow_mul_deriv_helmholtzRadialProfile`: `C^∞` smoothness, contiguous
  first derivative, and divergence-form radial Helmholtz equation `(r^{d-1} ψ_d')' = -r^{d-1} ψ_d`.
* `Distribution.tendsto_pow_mul_helmholtzRadialProfile_nhdsGT_zero`,
  `Distribution.tendsto_neg_pow_mul_deriv_helmholtzRadialProfile_nhdsGT_zero`,
  `Distribution.exists_norm_helmholtzRadialProfile_le_near_zero`,
  `Distribution.exists_norm_helmholtzRadialProfile_le_atTop`,
  `Distribution.locallyIntegrable_helmholtzRadialProfile_norm`: Newton-singularity limits, global
  radial bounds, and local integrability on `ℝᵈ` (`d ≥ 3`).
* `Distribution.integral_ball_laplacian_add_smul_helmholtzRadialProfile`: ball Helmholtz–Darboux
  flux formula extracting `-f 0` plus the spherical Wronskian on `∂B(0, R)` for `f ∈ C²(ℝᵈ, ℝ)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Real RealInnerProductSpace

namespace Complex

/-- **Unconditional real-order Sonin–Pólya bound** for `Complex.hankelH1`: for every `ν : ℝ`,
there exists `C > 0` such that `‖H_ν^{(1)}(r)‖ ≤ C * r ^ (-1 / 2)` for all `1 ≤ r`. -/
theorem exists_norm_hankelH1_ofReal_le_rpow_neg_half (ν : ℝ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → ‖hankelH1 (ν : ℂ) (r : ℂ)‖ ≤ C * r ^ (-(1 / 2 : ℝ)) := by
  by_cases hInt : ∃ n : ℤ, ν = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hInt
    obtain ⟨C, hC, hbd⟩ := exists_norm_hankelH1Int_le_rpow_neg_half n
    refine ⟨C, hC, fun r hr ↦ ?_⟩
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    rw [show ((n : ℝ) : ℂ) = (n : ℂ) by push_cast; rfl, hankelH1_intCast_ofReal n hr0]
    exact hbd r hr
  · push Not at hInt
    have hne_int : ∀ k : ℤ, (ν : ℂ) ≠ (k : ℂ) := fun k hk ↦
      hInt k (by exact_mod_cast hk)
    have hsin_ne : Real.sin (Real.pi * ν) ≠ 0 := by
      intro hs
      have hsc : Complex.sin (Real.pi * (ν : ℂ)) = 0 := by
        rw [show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_sin, hs, ofReal_zero]
      obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff (ν : ℂ)).mp hsc
      exact hne_int k hk
    have hsin_pos : 0 < |Real.sin (Real.pi * ν)| := abs_pos.mpr hsin_ne
    obtain ⟨C₁, hC₁, hJ₁⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (-ν)
    obtain ⟨C₂, hC₂, hJ₂⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all ν
    refine ⟨(C₁ + C₂) / |Real.sin (Real.pi * ν)|, div_pos (add_pos hC₁ hC₂) hsin_pos,
      fun r hr ↦ ?_⟩
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
    rw [hankelH1_eq_of_forall_ne_int hrc hne_int,
      show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
      ← Real.ofReal_besselJ_of_pos (-ν) hr0,
      ← Real.ofReal_besselJ_of_pos ν hr0]
    have hden : ‖I * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))‖ = |Real.sin (Real.pi * ν)| := by
      rw [norm_mul, norm_I, one_mul,
        show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_sin, norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-I * (Real.pi : ℂ) * (ν : ℂ))‖ = 1 := by
      rw [show -I * (Real.pi : ℂ) * (ν : ℂ) = ((-(Real.pi * ν) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [norm_div, hden, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsin_pos]
    calc ‖(Real.besselJ (-ν) r : ℂ) -
            Complex.exp (-I * (Real.pi : ℂ) * (ν : ℂ)) * (Real.besselJ ν r : ℂ)‖
        ≤ ‖(Real.besselJ (-ν) r : ℂ)‖ +
            ‖Complex.exp (-I * (Real.pi : ℂ) * (ν : ℂ)) * (Real.besselJ ν r : ℂ)‖ :=
          norm_sub_le _ _
      _ = |Real.besselJ (-ν) r| + |Real.besselJ ν r| := by
          rw [norm_mul, hexp, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ C₁ * r ^ (-(1 / 2 : ℝ)) + C₂ * r ^ (-(1 / 2 : ℝ)) := add_le_add (hJ₁ r hr) (hJ₂ r hr)
      _ = (C₁ + C₂) * r ^ (-(1 / 2 : ℝ)) := by ring

/-- **Near-zero power asymptotics** of `Complex.hankelH1` for positive real orders `ν > 0`:
`r ^ ν * H_ν^{(1)}(r) → -i * (2 ^ ν * Γ(ν) / π)` as `r → 0⁺`. -/
theorem tendsto_rpow_mul_hankelH1_ofReal_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun r : ℝ ↦ ((r ^ ν : ℝ) : ℂ) * hankelH1 (ν : ℂ) (r : ℂ)) (𝓝[>] 0)
      (𝓝 (-I * (((2 : ℝ) ^ ν * Real.Gamma ν / Real.pi : ℝ) : ℂ))) := by
  by_cases hInt : ∃ n : ℤ, ν = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hInt
    have hn_pos : 0 < n := by exact_mod_cast hν
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn_pos.le
    have hm1 : 1 ≤ m := by exact_mod_cast hn_pos
    have hJ : Tendsto (fun r : ℝ ↦ r ^ m * Real.besselJ (m : ℝ) r) (𝓝[>] 0) (𝓝 0) := by
      have h1 := PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (m : ℝ)
      have h2 : Tendsto (fun r : ℝ ↦ r ^ (2 * m)) (𝓝[>] 0) (𝓝 0) := by
        have hpos : 0 < 2 * m := by omega
        simpa [zero_pow hpos.ne'] using
          ((continuous_pow (2 * m)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      have hmul := h2.mul h1
      rw [zero_mul] at hmul
      refine hmul.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
      dsimp only
      rw [← Real.rpow_natCast r (2 * m), ← mul_assoc, ← Real.rpow_add hr,
        show ((2 * m : ℕ) : ℝ) + -(m : ℝ) = ((m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hY := Real.tendsto_pow_mul_besselYInt_natCast hm1
    have hJc : Tendsto (fun r : ℝ ↦ ((r ^ m * Real.besselJ (m : ℝ) r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      rw [← ofReal_zero]
      exact (continuous_ofReal.continuousAt.tendsto.comp hJ).congr' (.of_forall fun _ ↦ rfl)
    have hYc : Tendsto (fun r : ℝ ↦ I * ((r ^ m * Real.besselYInt (m : ℤ) r : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (I * ((-(2 ^ m * ((m - 1).factorial : ℝ)) / Real.pi : ℝ) : ℂ))) :=
      ((continuous_ofReal.continuousAt.tendsto.comp hY).const_mul I).congr'
        (.of_forall fun _ ↦ rfl)
    have hsum := hJc.add hYc
    have htarget : (0 : ℂ) + I * ((-(2 ^ m * ((m - 1).factorial : ℝ)) / Real.pi : ℝ) : ℂ) =
        -I * (((2 : ℝ) ^ (((m : ℤ) : ℝ)) * Real.Gamma ((m : ℤ) : ℝ) / Real.pi : ℝ) : ℂ) := by
      have hgam : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
        rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub hm1, Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
      rw [zero_add, Int.cast_natCast, Real.rpow_natCast, hgam]
      push_cast; ring
    rw [htarget] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    dsimp only
    rw [Int.cast_natCast, Real.rpow_natCast,
      show ((m : ℝ) : ℂ) = ((m : ℤ) : ℂ) by push_cast; rfl,
      hankelH1_intCast_ofReal (m : ℤ) hr, hankelH1Int_def]
    push_cast; ring
  · push Not at hInt
    have hne_int : ∀ k : ℤ, (ν : ℂ) ≠ (k : ℂ) := fun k hk ↦
      hInt k (by exact_mod_cast hk)
    have hsin_ne : Real.sin (Real.pi * ν) ≠ 0 := by
      intro hs
      have hsc : Complex.sin (Real.pi * (ν : ℂ)) = 0 := by
        rw [show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_sin, hs, ofReal_zero]
      obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff (ν : ℂ)).mp hsc
      exact hne_int k hk
    have hJ_neg : Tendsto (fun r : ℝ ↦ ((r ^ ν * Real.besselJ (-ν) r : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν))⁻¹ : ℝ) : ℂ)) := by
      have h1 := PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (-ν)
      rw [neg_neg, show -ν + 1 = 1 - ν by ring] at h1
      exact (continuous_ofReal.continuousAt.tendsto.comp h1).congr' (.of_forall fun _ ↦ rfl)
    have hJ_pos : Tendsto (fun r : ℝ ↦ ((r ^ ν * Real.besselJ ν r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν
      have h2 : Tendsto (fun r : ℝ ↦ r ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ r ^ (2 * ν)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 * ν))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const (Or.inr (by linarith))
        rwa [Real.zero_rpow (by linarith)] at h0
      have hmul := h2.mul h1
      rw [zero_mul] at hmul
      have hreal : Tendsto (fun r : ℝ ↦ r ^ ν * Real.besselJ ν r) (𝓝[>] 0) (𝓝 0) :=
        hmul.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
          dsimp only
          rw [← mul_assoc, ← Real.rpow_add hr, show 2 * ν + -ν = ν by ring])
      rw [← ofReal_zero]
      exact (continuous_ofReal.continuousAt.tendsto.comp hreal).congr' (.of_forall fun _ ↦ rfl)
    have hcomb : Tendsto
        (fun r : ℝ ↦ (((r ^ ν * Real.besselJ (-ν) r : ℝ) : ℂ) -
          Complex.exp (-I * (Real.pi : ℂ) * (ν : ℂ)) * ((r ^ ν * Real.besselJ ν r : ℝ) : ℂ)) /
          (I * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))))
        (𝓝[>] 0)
        (𝓝 (((((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν))⁻¹ : ℝ) : ℂ) /
          (I * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))))) := by
      have hnum := hJ_neg.sub (hJ_pos.const_mul (Complex.exp (-I * (Real.pi : ℂ) * (ν : ℂ))))
      rw [mul_zero, sub_zero] at hnum
      exact hnum.div_const _
    have hrefl : Real.Gamma ν * Real.Gamma (1 - ν) = Real.pi / Real.sin (Real.pi * ν) :=
      Real.Gamma_mul_Gamma_one_sub ν
    have hgam_pos : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
    have hgam1_ne : Real.Gamma (1 - ν) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hrefl
      exact (div_ne_zero Real.pi_ne_zero hsin_ne) hrefl.symm
    let A : ℝ := ((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν))⁻¹
    let S : ℝ := Real.sin (Real.pi * ν)
    have hreal_id : A / S = (2 : ℝ) ^ ν * Real.Gamma ν / Real.pi := by
      dsimp [A, S]
      have h2 : ((2 : ℝ) ^ (-ν))⁻¹ = (2 : ℝ) ^ ν := by rw [Real.rpow_neg zero_le_two, inv_inv]
      have hpi_eq : Real.Gamma ν * Real.Gamma (1 - ν) * Real.sin (Real.pi * ν) = Real.pi :=
        ((div_eq_iff hsin_ne).mp hrefl.symm).symm
      rw [mul_inv, h2, div_eq_iff hsin_ne]
      calc (2 : ℝ) ^ ν * (Real.Gamma (1 - ν))⁻¹
          = (2 : ℝ) ^ ν * Real.Gamma ν /
              (Real.Gamma ν * Real.Gamma (1 - ν) * Real.sin (Real.pi * ν)) *
              Real.sin (Real.pi * ν) := by
            have hprod_ne : Real.Gamma ν * Real.Gamma (1 - ν) * Real.sin (Real.pi * ν) ≠ 0 :=
              mul_ne_zero (mul_ne_zero hgam_pos.ne' hgam1_ne) hsin_ne
            field_simp [hprod_ne, hgam_pos.ne', hgam1_ne, hsin_ne]
            rw [mul_comm ν Real.pi]
            exact (mul_inv_cancel₀ hsin_ne).symm
        _ = (2 : ℝ) ^ ν * Real.Gamma ν / Real.pi * Real.sin (Real.pi * ν) := by rw [hpi_eq]
    have htarget : (A : ℂ) / (I * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))) =
        -I * (((2 : ℝ) ^ ν * Real.Gamma ν / Real.pi : ℝ) : ℂ) := by
      have hsc : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin_ne
      rw [show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin,
        show Real.sin (Real.pi * ν) = S from rfl, ← hreal_id, ofReal_div]
      field_simp [hsc, I_ne_zero]
      linear_combination (A : ℂ) * I_sq
    rw [htarget] at hcomb
    refine hcomb.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    dsimp only
    have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [hankelH1_eq_of_forall_ne_int hrc hne_int,
      show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
      ← Real.ofReal_besselJ_of_pos (-ν) hr,
      ← Real.ofReal_besselJ_of_pos ν hr]
    push_cast
    ring

end Complex

namespace Distribution

/-! ### 1. Radial Helmholtz profile `ψ_d` and contiguous Bessel–Darboux ODE -/

/-- Outgoing `d`-dimensional radial Helmholtz profile on `ℝ`:
`ψ_d(r) = (i / 4) * (1 / (2π r)) ^ (d / 2 - 1) * H_{d / 2 - 1}^{(1)}(r)` for `0 < r`,
extended by `0` on `(-∞, 0]`. -/
@[expose] def helmholtzRadialProfile (d : ℕ) (r : ℝ) : ℂ :=
  if 0 < r then
    (Complex.I / 4) * (((1 / (2 * Real.pi * r)) ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
      Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ)
  else 0

/-- Definitional unfolding of `Distribution.helmholtzRadialProfile`. -/
theorem helmholtzRadialProfile_def (d : ℕ) (r : ℝ) :
    helmholtzRadialProfile d r =
      if 0 < r then
        (Complex.I / 4) * (((1 / (2 * Real.pi * r)) ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
          Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ)
      else 0 := rfl

/-- Evaluation of `Distribution.helmholtzRadialProfile` for `0 < r`. -/
theorem helmholtzRadialProfile_of_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    helmholtzRadialProfile d r =
      (Complex.I / 4) * (((1 / (2 * Real.pi * r)) ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
        Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ) := by
  rw [helmholtzRadialProfile_def, ite_eq_left hr]

/-- Vanishing of `Distribution.helmholtzRadialProfile` on `(-∞, 0]`. -/
theorem helmholtzRadialProfile_of_nonpos (d : ℕ) {r : ℝ} (hr : r ≤ 0) :
    helmholtzRadialProfile d r = 0 := by
  rw [helmholtzRadialProfile_def, ite_eq_right (not_lt.mpr hr)]

@[simp, grind =]
theorem helmholtzRadialProfile_zero (d : ℕ) : helmholtzRadialProfile d 0 = 0 :=
  helmholtzRadialProfile_of_nonpos d le_rfl

/-- Concrete `d = 3` closed form `ψ_3(r) = exp(i r) / (4π r)` for `0 < r`. -/
theorem helmholtzRadialProfile_three_of_pos {r : ℝ} (hr : 0 < r) :
    helmholtzRadialProfile 3 r =
      Complex.exp (Complex.I * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) := by
  rw [helmholtzRadialProfile_of_pos 3 hr]
  have hord : ((3 : ℕ) : ℝ) / 2 - 1 = (1 / 2 : ℝ) := by norm_num
  have hordC : ((((3 : ℕ) : ℝ) / 2 - 1 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [hordC, Complex.hankelH1_one_half hr, hord, ← Real.sqrt_eq_rpow]
  have hsqrt_mul :
      Real.sqrt (1 / (2 * Real.pi * r)) * Real.sqrt (2 / (Real.pi * r)) =
        1 / (Real.pi * r) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (1 / (2 * Real.pi * r)) * (2 / (Real.pi * r)) = (1 / (Real.pi * r)) ^ 2 := by
      have hne : Real.pi * r ≠ 0 := mul_ne_zero Real.pi_ne_zero hr.ne'
      field_simp [hne]
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hexp : Complex.I * ((Real.sin r : ℂ) - Complex.I * (Real.cos r : ℂ)) =
      Complex.exp (Complex.I * (r : ℂ)) := by
    rw [mul_comm Complex.I (r : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf; rw [Complex.I_sq]; ring
  calc (Complex.I / 4) * ((Real.sqrt (1 / (2 * Real.pi * r)) : ℝ) : ℂ) *
          (((Real.sqrt (2 / (Real.pi * r)) : ℝ) : ℂ) *
            ((Real.sin r : ℂ) - Complex.I * (Real.cos r : ℂ)))
      = ((Real.sqrt (1 / (2 * Real.pi * r)) * Real.sqrt (2 / (Real.pi * r)) : ℝ) : ℂ) *
          (Complex.I * ((Real.sin r : ℂ) - Complex.I * (Real.cos r : ℂ))) / 4 := by
          push_cast; ring
    _ = ((1 / (Real.pi * r) : ℝ) : ℂ) * Complex.exp (Complex.I * (r : ℂ)) / 4 := by
          rw [hsqrt_mul, hexp]
    _ = Complex.exp (Complex.I * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) := by
          have hne : (Real.pi * r : ℂ) ≠ 0 := by
            exact_mod_cast (mul_ne_zero Real.pi_ne_zero hr.ne')
          push_cast; field_simp [hne]

private lemma inv_two_pi_mul_rpow_eq (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    (1 / (2 * Real.pi * r)) ^ ν = (2 * Real.pi) ^ (-ν) * r ^ (-ν) := by
  rw [one_div, mul_inv_rev, mul_comm r⁻¹,
    Real.mul_rpow (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr hr.le),
    Real.inv_rpow (by positivity), Real.inv_rpow hr.le,
    Real.rpow_neg (by positivity), Real.rpow_neg hr.le]

/-- `C^∞` smoothness of `Distribution.helmholtzRadialProfile` at every `r > 0`. -/
theorem contDiffAt_helmholtzRadialProfile (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ (helmholtzRadialProfile d) r := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hH : ContDiffAt ℝ ∞ (fun s : ℝ ↦ Complex.hankelH1 (ν : ℂ) (s : ℂ)) r :=
    ((Complex.analyticOnNhd_hankelH1 (ν : ℂ) (r : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr hr)).contDiffAt.restrict_scalars ℝ).comp r
      Complex.ofRealCLM.contDiff.contDiffAt
  have hrpow : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (((s ^ (-ν) : ℝ) : ℂ))) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r
      (contDiffAt_id.rpow_const_of_ne hr.ne')
  have hmain : ContDiffAt ℝ ∞
      (fun s : ℝ ↦ (Complex.I / 4) * (((2 * Real.pi) ^ (-ν) : ℝ) : ℂ) *
        ((s ^ (-ν) : ℝ) : ℂ) * Complex.hankelH1 (ν : ℂ) (s : ℂ)) r :=
    ((contDiffAt_const.mul hrpow).mul hH)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr] with s hs
  rw [helmholtzRadialProfile_of_pos d hs, inv_two_pi_mul_rpow_eq ν hs, Complex.ofReal_mul]
  dsimp [ν]; ring

/-- Contiguous first-derivative formula for `Distribution.helmholtzRadialProfile` on `(0, ∞)`:
`ψ_d'(r) = -(i / 4) * (2π) ^ (1 - d / 2) * r ^ (1 - d / 2) * H_{d / 2}^{(1)}(r)`. -/
theorem hasDerivAt_helmholtzRadialProfile (d : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (helmholtzRadialProfile d)
      (-(Complex.I / 4) * (((2 * Real.pi) ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) *
        ((r ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.hankelH1 (((d : ℝ) / 2 : ℝ) : ℂ) (r : ℂ)) r := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  let c : ℂ := (Complex.I / 4) * (((2 * Real.pi) ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ)
  have hpow : HasDerivAt (fun s : ℝ ↦ ((s ^ (-ν) : ℝ) : ℂ))
      (((-ν * r ^ (-ν - 1) : ℝ) : ℂ)) r :=
    (Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hr.ne')).ofReal_comp
  have hH : HasDerivAt (fun s : ℝ ↦ Complex.hankelH1 (ν : ℂ) (s : ℂ))
      ((ν : ℂ) / (r : ℂ) * Complex.hankelH1 (ν : ℂ) (r : ℂ) -
        Complex.hankelH1 ((ν : ℂ) + 1) (r : ℂ)) r := by
    have h1 := (Complex.hasDerivAt_hankelH1 (ν : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr hr)).scomp r ((hasDerivAt_id r).ofReal_comp)
    exact (h1.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (one_smul _ _)
  have hprod := (hpow.mul hH).const_mul c
  have hnegν : -ν = 1 - (d : ℝ) / 2 := by dsimp [ν]; ring
  have hev : helmholtzRadialProfile d =ᶠ[𝓝 r]
      fun s : ℝ ↦ c * (((s ^ (-ν) : ℝ) : ℂ) * Complex.hankelH1 (ν : ℂ) (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    rw [helmholtzRadialProfile_of_pos d hs, inv_two_pi_mul_rpow_eq ν hs, hnegν, Complex.ofReal_mul]
    dsimp [c, ν]; ring
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hr_sub : r ^ (-ν - 1) = r ^ (1 - (d : ℝ) / 2) / r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, hnegν, ← div_eq_mul_inv]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hord1 : (ν : ℂ) + 1 = (((d : ℝ) / 2 : ℝ) : ℂ) := by dsimp [ν]; push_cast; ring
  let a : ℂ := ((r ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ)
  have ha : (((-ν * r ^ (-ν - 1) : ℝ) : ℂ)) = -(ν : ℂ) * a / (r : ℂ) := by
    rw [hr_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
    dsimp [a]; ring
  have ha' : ((r ^ (-ν) : ℝ) : ℂ) = a := by rw [hnegν]
  have hnegc : -(Complex.I / 4) * (((2 * Real.pi) ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) = -c := by
    dsimp [c]; ring
  rw [ha, ha', hord1, hnegc]
  change c * (-(ν : ℂ) * a / (r : ℂ) * Complex.hankelH1 (ν : ℂ) (r : ℂ) +
      a * ((ν : ℂ) / (r : ℂ) * Complex.hankelH1 (ν : ℂ) (r : ℂ) -
        Complex.hankelH1 (((d : ℝ) / 2 : ℝ) : ℂ) (r : ℂ))) =
    -c * a * Complex.hankelH1 (((d : ℝ) / 2 : ℝ) : ℂ) (r : ℂ)
  field_simp [hrc]
  ring

/-- Explicit formula for `deriv (helmholtzRadialProfile d) r` when `0 < r`. -/
theorem deriv_helmholtzRadialProfile_of_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (helmholtzRadialProfile d) r =
      -(Complex.I / 4) * (((2 * Real.pi) ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) *
        ((r ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.hankelH1 (((d : ℝ) / 2 : ℝ) : ℂ) (r : ℂ) :=
  (hasDerivAt_helmholtzRadialProfile d hr).deriv

/-- Divergence-form radial Helmholtz ODE on `(0, ∞)` (`d ≥ 1`):
`d/dr (r ^ (d - 1) * deriv ψ_d r) = -r ^ (d - 1) * ψ_d(r)`. -/
theorem hasDerivAt_pow_mul_deriv_helmholtzRadialProfile {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun s : ℝ ↦ ((s ^ (d - 1) : ℝ) : ℂ) * deriv (helmholtzRadialProfile d) s)
      (-((r ^ (d - 1) : ℝ) : ℂ) * helmholtzRadialProfile d r) r := by
  let μ : ℝ := (d : ℝ) / 2
  let c : ℂ := -(Complex.I / 4) * (((2 * Real.pi) ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ)
  have hpow : HasDerivAt (fun s : ℝ ↦ ((s ^ μ : ℝ) : ℂ)) (((μ * r ^ (μ - 1) : ℝ) : ℂ)) r :=
    (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hr.ne')).ofReal_comp
  have hH : HasDerivAt (fun s : ℝ ↦ Complex.hankelH1 (μ : ℂ) (s : ℂ))
      (Complex.hankelH1 ((μ : ℂ) - 1) (r : ℂ) -
        (μ : ℂ) / (r : ℂ) * Complex.hankelH1 (μ : ℂ) (r : ℂ)) r := by
    have h1 := (Complex.hasDerivAt_hankelH1_sub (μ : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr hr)).scomp r ((hasDerivAt_id r).ofReal_comp)
    exact (h1.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (one_smul _ _)
  have hprod := (hpow.mul hH).const_mul c
  have hexp_eq : ∀ {s : ℝ}, 0 < s → s ^ (d - 1) * s ^ (1 - μ) = s ^ μ := fun {s} hs ↦ by
    rw [← Real.rpow_natCast s (d - 1), ← Real.rpow_add hs]
    congr 1
    rw [Nat.cast_sub hd, Nat.cast_one]
    dsimp [μ]; ring
  have hev : (fun s : ℝ ↦ ((s ^ (d - 1) : ℝ) : ℂ) * deriv (helmholtzRadialProfile d) s) =ᶠ[𝓝 r]
      fun s : ℝ ↦ c * (((s ^ μ : ℝ) : ℂ) * Complex.hankelH1 (μ : ℂ) (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    rw [deriv_helmholtzRadialProfile_of_pos d hs]
    have h1 : ((s ^ (d - 1) : ℝ) : ℂ) * ((s ^ (1 - μ) : ℝ) : ℂ) = ((s ^ μ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hexp_eq hs]
    change ((s ^ (d - 1) : ℝ) : ℂ) * (c * ((s ^ (1 - μ) : ℝ) : ℂ) *
        Complex.hankelH1 (μ : ℂ) (s : ℂ)) =
      c * (((s ^ μ : ℝ) : ℂ) * Complex.hankelH1 (μ : ℂ) (s : ℂ))
    linear_combination c * Complex.hankelH1 (μ : ℂ) (s : ℂ) * h1
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hr_sub : r ^ (μ - 1) = r ^ μ / r := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one, div_eq_mul_inv]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hord_sub : (μ : ℂ) - 1 = ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) := by dsimp [μ]; push_cast; ring
  let b : ℂ := ((r ^ μ : ℝ) : ℂ)
  have hb1 : (((μ * r ^ (μ - 1) : ℝ) : ℂ)) = (μ : ℂ) * b / (r : ℂ) := by
    rw [hr_sub, Complex.ofReal_mul μ, Complex.ofReal_div (r ^ μ) r]
    exact (mul_div_assoc (μ : ℂ) b (r : ℂ)).symm
  have hb2 : ((r ^ (d - 1) : ℝ) : ℂ) * ((r ^ (1 - μ) : ℝ) : ℂ) = b := by
    rw [← Complex.ofReal_mul, hexp_eq hr]
  have hposc : (Complex.I / 4) * (((2 * Real.pi) ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) = -c := by
    dsimp [c]; ring
  have hψ_r : -((r ^ (d - 1) : ℝ) : ℂ) * helmholtzRadialProfile d r =
      c * b * Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ) := by
    rw [helmholtzRadialProfile_of_pos d hr, inv_two_pi_mul_rpow_eq ((d : ℝ) / 2 - 1) hr,
      show -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring, Complex.ofReal_mul,
      ← mul_assoc (Complex.I / 4), hposc]
    change -((r ^ (d - 1) : ℝ) : ℂ) * (-c * ((r ^ (1 - μ) : ℝ) : ℂ) *
        Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ)) =
      c * b * Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ)
    linear_combination c * Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ) * hb2
  rw [hb1, hord_sub, hψ_r]
  change c * ((μ : ℂ) * b / (r : ℂ) * Complex.hankelH1 (μ : ℂ) (r : ℂ) +
      b * (Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ) -
        (μ : ℂ) / (r : ℂ) * Complex.hankelH1 (μ : ℂ) (r : ℂ))) =
    c * b * Complex.hankelH1 ((((d : ℝ) / 2 - 1 : ℝ) : ℂ)) (r : ℂ)
  field_simp [hrc]
  ring

/-! ### 2. Near-zero Newton limits, global bounds, and local integrability (`d ≥ 3`) -/

private lemma quarter_I_mul_neg_I_ofReal (a b : ℝ) :
    (Complex.I / 4) * (a : ℂ) * (-Complex.I * (b : ℂ)) = ((a * b / 4 : ℝ) : ℂ) := by
  push_cast
  linear_combination -((a : ℂ) * (b : ℂ) / 4) * Complex.I_sq

/-- Near-zero Newton-kernel limit for `d ≥ 3`:
`r ^ (d - 2) * ψ_d(r) → Γ(d / 2 - 1) / (4 * π ^ (d / 2))` as `r → 0⁺`. -/
theorem tendsto_pow_mul_helmholtzRadialProfile_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun r : ℝ ↦ ((r ^ ((d : ℝ) - 2) : ℝ) : ℂ) * helmholtzRadialProfile d r)
      (𝓝[>] 0)
      (𝓝 (((Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ))) := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hν : 0 < ν := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [ν]; linarith
  have hlim := (Complex.tendsto_rpow_mul_hankelH1_ofReal_nhdsGT_zero hν).const_mul
    ((Complex.I / 4) * (((2 * Real.pi) ^ (-ν) : ℝ) : ℂ))
  have hconst : (Complex.I / 4) * (((2 * Real.pi) ^ (-ν) : ℝ) : ℂ) *
      (-Complex.I * (((2 : ℝ) ^ ν * Real.Gamma ν / Real.pi : ℝ) : ℂ)) =
      (((Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ)) := by
    rw [quarter_I_mul_neg_I_ofReal]
    congr 1
    have h2pi : (2 * Real.pi) ^ (-ν) * (2 : ℝ) ^ ν / Real.pi = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
      rw [Real.mul_rpow zero_le_two Real.pi_pos.le, mul_comm ((2 : ℝ) ^ (-ν)), mul_assoc,
        ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one,
        div_eq_mul_inv, ← Real.rpow_neg_one Real.pi, ← Real.rpow_add Real.pi_pos,
        show -ν + -1 = -((d : ℝ) / 2) by dsimp [ν]; ring, Real.rpow_neg Real.pi_pos.le]
    calc (2 * Real.pi) ^ (-ν) * ((2 : ℝ) ^ ν * Real.Gamma ν / Real.pi) / 4
        = ((2 * Real.pi) ^ (-ν) * (2 : ℝ) ^ ν / Real.pi) * Real.Gamma ν / 4 := by ring
      _ = (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2 - 1) / 4 := by rw [h2pi]
      _ = Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2)) := by
          field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne']
  rw [hconst] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
  dsimp only
  rw [helmholtzRadialProfile_of_pos d hr, inv_two_pi_mul_rpow_eq ν hr, Complex.ofReal_mul]
  have hr_c : ((r ^ ((d : ℝ) - 2) : ℝ) : ℂ) * ((r ^ (-ν) : ℝ) : ℂ) = ((r ^ ν : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hr]
    congr 2; dsimp [ν]; ring
  linear_combination (Complex.I / 4) * (((2 * Real.pi) ^ (-ν) : ℝ) : ℂ) *
    Complex.hankelH1 (ν : ℂ) (r : ℂ) * hr_c.symm

/-- Near-zero radial flux limit (`d ≥ 1`):
`-r ^ (d - 1) * deriv ψ_d r → Γ(d / 2) / (2 * π ^ (d / 2)) = |S^{d-1}|⁻¹` as `r → 0⁺`. -/
theorem tendsto_neg_pow_mul_deriv_helmholtzRadialProfile_nhdsGT_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun r : ℝ ↦ -((r ^ (d - 1) : ℝ) : ℂ) * deriv (helmholtzRadialProfile d) r)
      (𝓝[>] 0)
      (𝓝 (((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ))) := by
  let μ : ℝ := (d : ℝ) / 2
  have hμ : 0 < μ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [μ]; positivity
  have hlim := (Complex.tendsto_rpow_mul_hankelH1_ofReal_nhdsGT_zero hμ).const_mul
    ((Complex.I / 4) * (((2 * Real.pi) ^ (1 - μ) : ℝ) : ℂ))
  have hconst : (Complex.I / 4) * (((2 * Real.pi) ^ (1 - μ) : ℝ) : ℂ) *
      (-Complex.I * (((2 : ℝ) ^ μ * Real.Gamma μ / Real.pi : ℝ) : ℂ)) =
      (((Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ)) := by
    rw [quarter_I_mul_neg_I_ofReal]
    congr 1
    have h2pi : (2 * Real.pi) ^ (1 - μ) * (2 : ℝ) ^ μ / Real.pi = 2 * (Real.pi ^ μ)⁻¹ := by
      rw [Real.mul_rpow zero_le_two Real.pi_pos.le, mul_comm ((2 : ℝ) ^ (1 - μ)), mul_assoc,
        ← Real.rpow_add zero_lt_two, show 1 - μ + μ = (1 : ℝ) by ring, Real.rpow_one,
        mul_comm _ (2 : ℝ), div_eq_mul_inv, mul_assoc (2 : ℝ),
        ← Real.rpow_neg_one Real.pi, ← Real.rpow_add Real.pi_pos,
        show 1 - μ + -1 = -μ by ring, Real.rpow_neg Real.pi_pos.le]
    calc (2 * Real.pi) ^ (1 - μ) * ((2 : ℝ) ^ μ * Real.Gamma μ / Real.pi) / 4
        = ((2 * Real.pi) ^ (1 - μ) * (2 : ℝ) ^ μ / Real.pi) * Real.Gamma μ / 4 := by ring
      _ = (2 * (Real.pi ^ μ)⁻¹) * Real.Gamma ((d : ℝ) / 2) / 4 := by rw [h2pi]
      _ = Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) := by
          dsimp [μ]; field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne']; ring
  rw [hconst] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
  dsimp only
  rw [deriv_helmholtzRadialProfile_of_pos d hr]
  have hr_c : ((r ^ (d - 1) : ℝ) : ℂ) * ((r ^ (1 - μ) : ℝ) : ℂ) = ((r ^ μ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr]
    congr 2; rw [Nat.cast_sub hd, Nat.cast_one]; dsimp [μ]; ring
  change (Complex.I / 4) * (((2 * Real.pi) ^ (1 - μ) : ℝ) : ℂ) *
      (((r ^ μ : ℝ) : ℂ) * Complex.hankelH1 (μ : ℂ) (r : ℂ)) =
    -((r ^ (d - 1) : ℝ) : ℂ) *
      (-(Complex.I / 4) * (((2 * Real.pi) ^ (1 - μ) : ℝ) : ℂ) *
        ((r ^ (1 - μ) : ℝ) : ℂ) * Complex.hankelH1 (μ : ℂ) (r : ℂ))
  linear_combination (Complex.I / 4) * (((2 * Real.pi) ^ (1 - μ) : ℝ) : ℂ) *
    Complex.hankelH1 (μ : ℂ) (r : ℂ) * hr_c.symm

/-- Near-zero upper bound `‖ψ_d(r)‖ ≤ C * r ^ (2 - d)` for `0 < r ≤ 2` and `d ≥ 3`. -/
theorem exists_norm_helmholtzRadialProfile_le_near_zero {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → r ≤ 2 →
      ‖helmholtzRadialProfile d r‖ ≤ C * r ^ (2 - (d : ℝ)) := by
  let L : ℂ := ((Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2)) : ℝ) : ℂ)
  have htend : Tendsto (fun r : ℝ ↦ ((r ^ ((d : ℝ) - 2) : ℝ) : ℂ) * helmholtzRadialProfile d r)
      (𝓝[>] 0) (𝓝 L) := tendsto_pow_mul_helmholtzRadialProfile_nhdsGT_zero hd
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend 1 zero_lt_one
  let δ₀ : ℝ := min δ 2
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_two
  let g : ℝ → ℝ := fun r ↦ r ^ ((d : ℝ) - 2) * ‖helmholtzRadialProfile d r‖
  have hg_cont : ContinuousOn g (Icc δ₀ 2) := by
    refine (ContinuousOn.rpow_const continuousOn_id
      (fun r (hr : r ∈ Icc δ₀ 2) ↦ Or.inl (hδ₀.trans_le hr.1).ne')).mul ?_
    intro r hr
    exact (contDiffAt_helmholtzRadialProfile d (hδ₀.trans_le hr.1)).continuousAt.norm
      |>.continuousWithinAt
  obtain ⟨rm, _, hrm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨δ₀, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Icc δ₀ 2).Nonempty) hg_cont
  let C : ℝ := max (‖L‖ + 1) (g rm)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C, hC, fun r hr0 hr2 ↦ ?_⟩
  have hgr_le : g r ≤ C := by
    by_cases hrδ : r < δ₀
    · have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
        exact hrδ.trans_le (min_le_left _ _)
      have hdist : ‖((r ^ ((d : ℝ) - 2) : ℝ) : ℂ) * helmholtzRadialProfile d r - L‖ < 1 := by
        rw [← dist_eq_norm]
        exact hδ_bd hr0 hr_dist
      have hnorm_eq : ‖((r ^ ((d : ℝ) - 2) : ℝ) : ℂ) * helmholtzRadialProfile d r‖ = g r := by
        dsimp [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have h1 : g r ≤ ‖L‖ + 1 := by
        have htri := norm_sub_norm_le (((r ^ ((d : ℝ) - 2) : ℝ) : ℂ) * helmholtzRadialProfile d r) L
        rw [hnorm_eq] at htri
        linarith
      exact h1.trans (le_max_left _ _)
    · push Not at hrδ
      exact (hrm ⟨hrδ, hr2⟩).trans (le_max_right _ _)
  have hpow_pos : 0 < r ^ ((d : ℝ) - 2) := Real.rpow_pos_of_pos hr0 _
  calc ‖helmholtzRadialProfile d r‖
      = g r * (r ^ ((d : ℝ) - 2))⁻¹ := by
          dsimp [g]
          rw [mul_comm (r ^ ((d : ℝ) - 2)), mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one]
    _ ≤ C * (r ^ ((d : ℝ) - 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hgr_le (inv_nonneg.mpr hpow_pos.le)
    _ = C * r ^ (2 - (d : ℝ)) := by
          rw [← Real.rpow_neg hr0.le]; congr 2; ring

/-- Large-argument Sonin–Pólya decay for `ψ_d` and `ψ_d'` on `[1, ∞)` for every `d : ℕ`:
both `‖ψ_d(r)‖` and `‖deriv ψ_d r‖` are `O(r ^ (-(d - 1) / 2))`. -/
theorem exists_norm_helmholtzRadialProfile_le_atTop (d : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖helmholtzRadialProfile d r‖ ≤ C * r ^ (-(((d : ℝ) - 1) / 2)) ∧
      ‖deriv (helmholtzRadialProfile d) r‖ ≤ C * r ^ (-(((d : ℝ) - 1) / 2)) := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  obtain ⟨C₀, hC₀, hH₀⟩ := Complex.exists_norm_hankelH1_ofReal_le_rpow_neg_half ν
  obtain ⟨C₁, hC₁, hH₁⟩ := Complex.exists_norm_hankelH1_ofReal_le_rpow_neg_half ((d : ℝ) / 2)
  let K : ℝ := (1 / 4) * (2 * Real.pi) ^ (1 - (d : ℝ) / 2) * max C₀ C₁
  have hK : 0 < K := by
    have : 0 < max C₀ C₁ := lt_max_of_lt_left hC₀
    positivity
  refine ⟨K, hK, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hexp : r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 / 2 : ℝ)) = r ^ (-(((d : ℝ) - 1) / 2)) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  constructor
  · rw [helmholtzRadialProfile_of_pos d hr0, inv_two_pi_mul_rpow_eq ν hr0,
      show -ν = 1 - (d : ℝ) / 2 by dsimp [ν]; ring]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hr0.le _))]
    calc (1 / 4 : ℝ) * ((2 * Real.pi) ^ (1 - (d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2)) *
            ‖Complex.hankelH1 (ν : ℂ) (r : ℂ)‖
        ≤ (1 / 4 : ℝ) * ((2 * Real.pi) ^ (1 - (d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2)) *
            (max C₀ C₁ * r ^ (-(1 / 2 : ℝ))) := by
          gcongr
          exact (hH₀ r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hr0.le _))
      _ = K * (r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 / 2 : ℝ))) := by dsimp [K]; ring
      _ = K * r ^ (-(((d : ℝ) - 1) / 2)) := by rw [hexp]
  · rw [deriv_helmholtzRadialProfile_of_pos d hr0, norm_mul, norm_mul, norm_mul, norm_neg,
      norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc (1 / 4 : ℝ) * (2 * Real.pi) ^ (1 - (d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
            ‖Complex.hankelH1 (((d : ℝ) / 2 : ℝ) : ℂ) (r : ℂ)‖
        ≤ (1 / 4 : ℝ) * (2 * Real.pi) ^ (1 - (d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
            (max C₀ C₁ * r ^ (-(1 / 2 : ℝ))) := by
          gcongr
          exact (hH₁ r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hr0.le _))
      _ = K * (r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 / 2 : ℝ))) := by dsimp [K]; ring
      _ = K * r ^ (-(((d : ℝ) - 1) / 2)) := by rw [hexp]

section EuclideanSpaceGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local integrability of `y ↦ helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖` on any
finite-dimensional real inner product space `E` of dimension `dim E ≥ 3`. -/
theorem locallyIntegrable_helmholtzRadialProfile_norm (hd : 3 ≤ Module.finrank ℝ E) :
    LocallyIntegrable
      (fun y : E ↦ helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖) volume := by
  let d : ℕ := Module.finrank ℝ E
  have hd3 : 3 ≤ d := hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hmeas : Measurable (fun y : E ↦ helmholtzRadialProfile d ‖y‖) :=
    measurable_of_continuousOn_compl_singleton (0 : E) fun y hy ↦
      ((contDiffAt_helmholtzRadialProfile d (norm_pos_iff.mpr hy)).continuousAt.comp
        (continuous_norm.continuousAt (x := y))).continuousWithinAt
  obtain ⟨C₀, hC₀, hnear⟩ := exists_norm_helmholtzRadialProfile_le_near_zero hd3
  obtain ⟨C₁, hC₁, hfar⟩ := exists_norm_helmholtzRadialProfile_le_atTop d
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 2 R₀
  have hKR : K ⊆ ball 0 (R + 1) := fun y hy ↦ by
    have hy0 : ‖y‖ ≤ R₀ := by simpa [mem_closedBall] using hKR₀ hy
    have hle : R₀ ≤ R := le_max_right 2 R₀
    simp only [mem_ball, dist_zero_right]
    linarith
  have hs : -(Module.finrank ℝ E : ℝ) < 2 - (d : ℝ) := by dsimp [d]; linarith
  have hdom : IntegrableOn
      (fun y : E ↦ C₀ * ‖y‖ ^ (2 - (d : ℝ)) + C₁)
      (ball 0 (R + 1)) volume :=
    ((TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs (R := R + 1)).const_mul C₀).add
      (integrableOn_const (C := C₁) measure_ball_lt_top.ne)
  refine (hdom.mono_set hKR).mono' hmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y _
  by_cases hy0 : y = 0
  · subst hy0
    simp only [norm_zero, helmholtzRadialProfile_zero]
    positivity
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    by_cases hy2 : ‖y‖ ≤ 2
    · exact (hnear ‖y‖ hy_pos hy2).trans (le_add_of_nonneg_right hC₁.le)
    · push Not at hy2
      have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      have h1 : ‖helmholtzRadialProfile d ‖y‖‖ ≤ C₁ :=
        ((hfar ‖y‖ (by linarith)).1).trans
          (mul_le_of_le_one_right hC₁.le
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
      exact h1.trans (le_add_of_nonneg_left (by positivity))

/-! ### 3. Ball Helmholtz–Darboux Wronskian formula (`dim E ≥ 3`) -/

private lemma ball_laplacian_add_eq_radial_integral (hd : 3 ≤ Module.finrank ℝ E)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∫ y in ball (0 : E) R,
        (Δ f y + f y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖ =
      (((volume : Measure E).toSphere.real univ : ℝ) : ℂ) *
        ∫ s in Ioo 0 R, ((s ^ (Module.finrank ℝ E - 1) : ℝ) : ℂ) *
          (((TauCeti.sphericalMean (Δ f) s (0 : E) +
            TauCeti.sphericalMean f s (0 : E) : ℝ) : ℂ) *
            helmholtzRadialProfile (Module.finrank ℝ E) s) := by
  let d : ℕ := Module.finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hloc := locallyIntegrable_helmholtzRadialProfile_norm hd
  have hcont_sum : Continuous (fun y : E ↦ Δ f y + f y) :=
    hf.continuous_laplacian.add hf.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hcont_sum.continuousOn
  have hint_ball : IntegrableOn
      (fun y : E ↦ (Δ f y + f y) • helmholtzRadialProfile d ‖y‖)
      (ball (0 : E) R) volume := by
    have hψ_int : IntegrableOn (fun y : E ↦ helmholtzRadialProfile d ‖y‖)
        (ball (0 : E) R) volume :=
      (hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall
    refine (hψ_int.norm.const_mul (max 0 B)).mono'
      (hcont_sum.aestronglyMeasurable.restrict.smul hψ_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hB y (ball_subset_closedBall hy)).trans (le_max_right 0 B)) (norm_nonneg _)
  let σ_d : ℝ := (volume : Measure E).toSphere.real univ
  have hσ_eq : σ_d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    dsimp [σ_d, d]
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by
      have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
      linarith
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ,
      ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos hd_pos).le)]
  have hσ_pos : 0 < σ_d := by
    have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [hσ_eq]; exact div_pos (by positivity) (Real.Gamma_pos_of_pos hd_pos)
  have : IsFiniteMeasure ((volume : Measure E).toSphere) :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := hs.1
  have hnorm_θ : ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
  have hi_lap : Integrable (fun θ : sphere (0 : E) 1 ↦ Δ f (s • (θ : E)))
      (volume : Measure E).toSphere :=
    (hf.continuous_laplacian.comp (continuous_const.smul continuous_subtype_val))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_f : Integrable (fun θ : sphere (0 : E) 1 ↦ f (s • (θ : E)))
      (volume : Measure E).toSphere :=
    (hf.continuous.comp (continuous_const.smul continuous_subtype_val))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq_fn :
      (fun θ : sphere (0 : E) 1 ↦
        (Δ f (s • (θ : E)) + f (s • (θ : E))) • helmholtzRadialProfile d ‖s • (θ : E)‖) =
      fun θ : sphere (0 : E) 1 ↦
        helmholtzRadialProfile d s *
          (((Δ f (s • (θ : E)) + f (s • (θ : E)) : ℝ) : ℂ)) := by
    ext θ; rw [hnorm_θ θ, Complex.real_smul, mul_comm]
  have hmean_lap : ∫ θ : sphere (0 : E) 1, Δ f (s • (θ : E)) ∂(volume : Measure E).toSphere =
      σ_d * TauCeti.sphericalMean (Δ f) s 0 := by
    have h := TauCeti.sphericalMean_eq_integral (Δ f) s (0 : E)
    simp only [zero_add, smul_eq_mul] at h
    dsimp [σ_d] at hσ_pos ⊢
    rw [h, mul_inv_cancel_left₀ hσ_pos.ne']
  have hmean_f : ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂(volume : Measure E).toSphere =
      σ_d * TauCeti.sphericalMean f s 0 := by
    have h := TauCeti.sphericalMean_eq_integral f s (0 : E)
    simp only [zero_add, smul_eq_mul] at h
    dsimp [σ_d] at hσ_pos ⊢
    rw [h, mul_inv_cancel_left₀ hσ_pos.ne']
  change s ^ (d - 1) • ∫ θ : sphere (0 : E) 1,
      (Δ f (s • (θ : E)) + f (s • (θ : E))) • helmholtzRadialProfile d ‖s • (θ : E)‖
      ∂(volume : Measure E).toSphere =
    (σ_d : ℂ) * (((s ^ (d - 1) : ℝ) : ℂ) *
      (((TauCeti.sphericalMean (Δ f) s 0 + TauCeti.sphericalMean f s 0 : ℝ) : ℂ) *
        helmholtzRadialProfile d s))
  have hofReal :
      (∫ a : sphere (0 : E) 1,
        ((Δ f (s • (a : E)) + f (s • (a : E)) : ℝ) : ℂ) ∂(volume : Measure E).toSphere) =
      ((∫ a : sphere (0 : E) 1,
        (Δ f (s • (a : E)) + f (s • (a : E))) ∂(volume : Measure E).toSphere : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hi_lap.add hi_f)
  rw [heq_fn, integral_const_mul, hofReal, integral_add hi_lap hi_f,
    hmean_lap, hmean_f, Complex.real_smul]
  push_cast; ring

/-- **Ball Helmholtz–Darboux Wronskian identity** (`dim E ≥ 3`): for every `f ∈ C²(E, ℝ)` and every
radius `R > 0`,
`∫_{y ∈ ball 0 R} (Δ f y + f y) • ψ_d ‖y‖` equals
`-f 0 + |S^{d-1}| R^{d-1} (M_f'(R) ψ_d(R) - M_f(R) ψ_d'(R))`,
where `d = Module.finrank ℝ E` and `M_f(r) = TauCeti.sphericalMean f r 0`. -/
theorem integral_ball_laplacian_add_smul_helmholtzRadialProfile
    (hd : 3 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 < R) :
    ∫ y in ball (0 : E) R,
        (Δ f y + f y) • helmholtzRadialProfile (Module.finrank ℝ E) ‖y‖ =
      -(f 0 : ℂ) +
        ((((volume : Measure E).toSphere.real univ *
          R ^ (Module.finrank ℝ E - 1) : ℝ) : ℂ)) *
        (Complex.ofReal (deriv (fun r : ℝ ↦ TauCeti.sphericalMean f r (0 : E)) R) *
          helmholtzRadialProfile (Module.finrank ℝ E) R -
          Complex.ofReal (TauCeti.sphericalMean f R (0 : E)) *
            deriv (helmholtzRadialProfile (Module.finrank ℝ E)) R) := by
  let d : ℕ := Module.finrank ℝ E
  have hd3 : 3 ≤ d := hd
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let σ_d : ℝ := (volume : Measure E).toSphere.real univ
  have hσ_eq : σ_d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    dsimp [σ_d, d]
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by
      have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
      linarith
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ,
      ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos hd_pos).le)]
  have hσ_pos : 0 < σ_d := by
    have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    rw [hσ_eq]; exact div_pos (by positivity) (Real.Gamma_pos_of_pos hd_pos)
  let M_f : ℝ → ℝ := fun r ↦ TauCeti.sphericalMean f r (0 : E)
  let M_lap : ℝ → ℝ := fun r ↦ TauCeti.sphericalMean (Δ f) r (0 : E)
  let F_rad : ℝ → ℂ := fun s ↦ ((s ^ (d - 1) : ℝ) : ℂ) *
    (((M_lap s + M_f s : ℝ) : ℂ) * helmholtzRadialProfile d s)
  let W : ℝ → ℂ := fun s ↦
    (((s ^ (d - 1) * deriv M_f s : ℝ) : ℂ)) * helmholtzRadialProfile d s -
      (M_f s : ℂ) * (((s ^ (d - 1) : ℝ) : ℂ) * deriv (helmholtzRadialProfile d) s)
  have hM2 : ContDiff ℝ 2 M_f := by
    have hp : ContDiff ℝ 2 (fun r : ℝ ↦ (r, (0 : E))) := contDiff_id.prodMk contDiff_const
    exact (TauCeti.contDiff_sphericalMean (k := 2) hf).comp hp
  have hM_lap_cont : Continuous M_lap := by
    have hp : Continuous (fun r : ℝ ↦ (r, (0 : E))) := continuous_id.prodMk continuous_const
    exact (TauCeti.contDiff_sphericalMean (k := 0)
      (contDiff_zero.mpr hf.continuous_laplacian)).continuous.comp hp
  have hW_deriv : ∀ s : ℝ, 0 < s → HasDerivAt W (F_rad s) s := fun s hs ↦ by
    have hd_M : HasDerivAt (fun u : ℝ ↦ (((u ^ (d - 1) * deriv M_f u : ℝ) : ℂ)))
        (((s ^ (d - 1) * M_lap s : ℝ) : ℂ)) s := by
      have h := TauCeti.hasDerivAt_pow_mul_deriv_sphericalMean hf (0 : E) s
      simpa only [smul_eq_mul] using h.ofReal_comp
    have hd_Mf : HasDerivAt (fun u : ℝ ↦ (M_f u : ℂ)) ((deriv M_f s : ℝ) : ℂ) s :=
      ((hM2.differentiable (by norm_num) s).hasDerivAt).ofReal_comp
    have hd_ψ := hasDerivAt_helmholtzRadialProfile d hs
    have hd_dψ := hasDerivAt_pow_mul_deriv_helmholtzRadialProfile hd1 hs
    refine ((hd_M.mul hd_ψ).sub (hd_Mf.mul hd_dψ)).congr_deriv ?_
    rw [← deriv_helmholtzRadialProfile_of_pos d hs]
    dsimp [F_rad]
    push_cast; ring
  have hF_rad_int : IntegrableOn F_rad (Ioo 0 R) volume := by
    have hF_cont : ContinuousOn F_rad (Ioo 0 R) := fun s hs ↦
      ((Complex.continuous_ofReal.continuousAt.comp
        ((continuous_pow (d - 1)).continuousAt)).mul
        ((Complex.continuous_ofReal.continuousAt.comp
          ((hM_lap_cont.add hM2.continuous).continuousAt)).mul
          (contDiffAt_helmholtzRadialProfile d hs.1).continuousAt)).continuousWithinAt
    obtain ⟨C_sum, hC_sum⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
      (hM_lap_cont.add hM2.continuous).continuousOn
    obtain ⟨C₀, hC₀, hnear⟩ := exists_norm_helmholtzRadialProfile_le_near_zero hd3
    obtain ⟨C₁, hC₁, hfar⟩ := exists_norm_helmholtzRadialProfile_le_atTop d
    let B_rad : ℝ := max 0 C_sum * (C₀ * R + C₁ * R ^ (d - 1))
    refine (integrableOn_const (C := B_rad) (μ := volume) (s := Ioo 0 R)
      measure_Ioo_lt_top.ne).mono' (hF_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := hs.1
    have hsR : s ≤ R := hs.2.le
    have hsum_le : |M_lap s + M_f s| ≤ max 0 C_sum := by
      simpa [Real.norm_eq_abs] using (hC_sum s ⟨hs0.le, hsR⟩).trans (le_max_right 0 C_sum)
    have hψ_bd : s ^ (d - 1) * ‖helmholtzRadialProfile d s‖ ≤ C₀ * R + C₁ * R ^ (d - 1) := by
      by_cases hs2 : s ≤ 2
      · have hexp : s ^ (d - 1) * s ^ (2 - (d : ℝ)) = s := by
          rw [← Real.rpow_natCast s (d - 1), ← Real.rpow_add hs0,
            Nat.cast_sub hd1, Nat.cast_one, show (d : ℝ) - 1 + (2 - (d : ℝ)) = 1 by ring,
            Real.rpow_one]
        calc s ^ (d - 1) * ‖helmholtzRadialProfile d s‖
            ≤ s ^ (d - 1) * (C₀ * s ^ (2 - (d : ℝ))) :=
              mul_le_mul_of_nonneg_left (hnear s hs0 hs2) (pow_nonneg hs0.le _)
          _ = C₀ * (s ^ (d - 1) * s ^ (2 - (d : ℝ))) := by ring
          _ = C₀ * s := by rw [hexp]
          _ ≤ C₀ * R + C₁ * R ^ (d - 1) :=
              (mul_le_mul_of_nonneg_left hsR hC₀.le).trans
                (le_add_of_nonneg_right (mul_nonneg hC₁.le (pow_nonneg hR.le _)))
      · push Not at hs2
        have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        have h1 : ‖helmholtzRadialProfile d s‖ ≤ C₁ :=
          ((hfar s (by linarith)).1).trans (mul_le_of_le_one_right hC₁.le
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
        calc s ^ (d - 1) * ‖helmholtzRadialProfile d s‖
            ≤ s ^ (d - 1) * C₁ := mul_le_mul_of_nonneg_left h1 (pow_nonneg hs0.le _)
          _ ≤ R ^ (d - 1) * C₁ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le hsR _) hC₁.le
          _ ≤ C₀ * R + C₁ * R ^ (d - 1) := by
              have : 0 ≤ C₀ * R := by positivity
              linarith
    dsimp only [F_rad]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hs0.le _), Real.norm_eq_abs]
    calc s ^ (d - 1) * (|M_lap s + M_f s| * ‖helmholtzRadialProfile d s‖)
        = |M_lap s + M_f s| * (s ^ (d - 1) * ‖helmholtzRadialProfile d s‖) := by ring
      _ ≤ max 0 C_sum * (C₀ * R + C₁ * R ^ (d - 1)) :=
          mul_le_mul hsum_le hψ_bd (by positivity) (le_max_left 0 C_sum)
  have hftc : ∀ δ ∈ Ioo 0 R, ∫ s in Ioo δ R, F_rad s = W R - W δ := fun δ hδ ↦ by
    have hcont_F : ContinuousOn F_rad (uIcc δ R) := by
      rw [uIcc_of_le hδ.2.le]
      exact fun s hs ↦ ((Complex.continuous_ofReal.continuousAt.comp
        ((continuous_pow (d - 1)).continuousAt)).mul
        ((Complex.continuous_ofReal.continuousAt.comp
          ((hM_lap_cont.add hM2.continuous).continuousAt)).mul
          (contDiffAt_helmholtzRadialProfile d (hδ.1.trans_le hs.1)).continuousAt))
        |>.continuousWithinAt
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hW_deriv s (hδ.1.trans_le (uIcc_of_le hδ.2.le ▸ hs).1))
      (hcont_F.intervalIntegrable)
  have hlim_int : Tendsto (fun δ : ℝ ↦ ∫ s in Ioo δ R, F_rad s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioo 0 R, F_rad s)) := by
    refine tendsto_nhdsWithin_congr (fun δ (hδ : 0 < δ) ↦ by
      rw [← inter_eq_self_of_subset_right (Ioo_subset_Ioo_left hδ.le),
        ← setIntegral_indicator measurableSet_Ioo]) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖F_rad s‖)
      (eventually_nhdsWithin_of_forall fun _ _ ↦
        hF_rad_int.aestronglyMeasurable.indicator measurableSet_Ioo)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ .of_forall fun s ↦
        norm_indicator_le_norm_self F_rad s)
      hF_rad_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hev : (fun δ : ℝ ↦ (Ioo δ R).indicator F_rad s) =ᶠ[𝓝[>] 0] fun _ ↦ F_rad s :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hs.1) fun δ hδ ↦
        indicator_of_mem (mem_Ioo.mpr ⟨hδ.2, hs.2⟩) _
    exact tendsto_const_nhds.congr' hev.symm
  have hlim_W0 : Tendsto W (𝓝[>] 0) (𝓝 (((σ_d⁻¹ : ℝ) : ℂ) * (f 0 : ℂ))) := by
    have h1 : Tendsto
        (fun s : ℝ ↦ (((s ^ (d - 1) * deriv M_f s : ℝ) : ℂ)) * helmholtzRadialProfile d s)
        (𝓝[>] 0) (𝓝 0) := by
      have hdM : Tendsto (fun s : ℝ ↦ ((s * deriv M_f s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ ((s * deriv M_f s : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_id.mul (hM2.continuous_deriv (by norm_num)))
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hm := hdM.mul (tendsto_pow_mul_helmholtzRadialProfile_nhdsGT_zero hd3)
      rw [zero_mul] at hm
      refine hm.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
      dsimp only
      have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      have hexp : s * s ^ ((d : ℝ) - 2) = s ^ (d - 1) := by
        rw [← Real.rpow_one_add' hs.le (by linarith),
          show 1 + ((d : ℝ) - 2) = ((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hd1, Nat.cast_one]; ring,
          Real.rpow_natCast]
      have hc : ((s : ℂ) * ((s ^ ((d : ℝ) - 2) : ℝ) : ℂ)) = ((s ^ (d - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp]
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination ((deriv M_f s : ℝ) : ℂ) * helmholtzRadialProfile d s * hc
    have h2 : Tendsto
        (fun s : ℝ ↦ (M_f s : ℂ) * (-((s ^ (d - 1) : ℝ) : ℂ) * deriv (helmholtzRadialProfile d) s))
        (𝓝[>] 0) (𝓝 ((f 0 : ℂ) * ((σ_d⁻¹ : ℝ) : ℂ))) := by
      have hM0 : M_f 0 = f 0 := TauCeti.sphericalMean_zero_radius f (0 : E)
      have hMc : Tendsto (fun s : ℝ ↦ (M_f s : ℂ)) (𝓝[>] 0) (𝓝 (f 0 : ℂ)) := by
        rw [← hM0]
        exact ((Complex.continuous_ofReal.comp hM2.continuous).continuousAt (x := 0)).tendsto
          |>.mono_left nhdsWithin_le_nhds
      have hdψ := tendsto_neg_pow_mul_deriv_helmholtzRadialProfile_nhdsGT_zero hd1
      have hinv : Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) = σ_d⁻¹ := by
        rw [hσ_eq, inv_div]
      rw [hinv] at hdψ
      exact hMc.mul hdψ
    have hsum := h1.add h2
    rw [zero_add, mul_comm (f 0 : ℂ)] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    dsimp [W]; ring
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ W R - W δ) (𝓝[>] 0)
      (𝓝 (W R - ((σ_d⁻¹ : ℝ) : ℂ) * (f 0 : ℂ))) :=
    tendsto_const_nhds.sub hlim_W0
  have heq_Ioo : ∫ s in Ioo 0 R, F_rad s = W R - ((σ_d⁻¹ : ℝ) : ℂ) * (f 0 : ℂ) :=
    tendsto_nhds_unique (hlim_int.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hR)
      fun δ hδ ↦ hftc δ hδ)) hlim_rhs
  rw [ball_laplacian_add_eq_radial_integral hd hf R]
  change (σ_d : ℂ) * ∫ s in Ioo 0 R, F_rad s =
    -(f 0 : ℂ) + ((σ_d * R ^ (d - 1) : ℝ) : ℂ) *
      (((deriv M_f R : ℝ) : ℂ) * helmholtzRadialProfile d R -
        (M_f R : ℂ) * deriv (helmholtzRadialProfile d) R)
  rw [heq_Ioo]
  dsimp [W]
  have hσ_c : (σ_d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  push_cast
  field_simp [hσ_c]
  ring

end EuclideanSpaceGeneral

end Distribution

end
