module

public import TauCeti.Probability.Distributions.VonMises.Basic
public import Mathlib.Algebra.Order.ToIntervalMod

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Generalized von Mises Distributions

This module develops the generalized von Mises distribution `GvM₂` on `AddCircle (2 * π)` and
`[0, 2π)` with unnormalized density `θ ↦ exp (κ₁ cos (θ - m₁) + κ₂ cos (2 (θ - m₂)))` and
Haar normalizing constant `ProbabilityTheory.gvmNormConst δ κ₁ κ₂` (`δ = μ₁ - μ₂`).

Parseval's identity on `AddCircle (2 * π)` yields the Bessel series
`gvmNormConst δ κ₁ κ₂ = I₀(κ₁) I₀(κ₂) + ∑' j, 2 I_{2(j+1)}(κ₁) I_{j+1}(κ₂) cos (2(j+1) δ)`,
giving `π`-periodicity, evenness in `δ`, and a strict peak at `δ = 0` for `κ₁, κ₂ > 0`.
Setting `κ₂ = 0` recovers `TauCeti.Probability.vonMisesMeasure`; `κ₁ = 0` gives the axial law
`ProbabilityTheory.axialVonMisesMeasure` on `[0, π)`. At `δ = 0`, the density is unimodal for
`4 κ₂ ≤ κ₁` and bimodal for `κ₁ < 4 κ₂`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

local instance instFactTwoPiPosGvm : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Normalizing constant `G₀(δ, κ₁, κ₂)` -/

section NormConst

/-- The generalized von Mises normalizing constant
`G₀(δ, κ₁, κ₂) = ∫ θ, exp (κ₁ cos θ + κ₂ cos (2 (θ + δ))) ∂haarAddCircle`. -/
def gvmNormConst (δ κ₁ κ₂ : ℝ) : ℝ :=
  ∫ θ : AddCircle (2 * π), Real.exp (κ₁ * Real.cos_periodic.lift θ +
    κ₂ * Real.cos_periodic.lift (2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π))))
    ∂AddCircle.haarAddCircle

theorem gvmNormConst_def (δ κ₁ κ₂ : ℝ) :
    gvmNormConst δ κ₁ κ₂ = ∫ θ : AddCircle (2 * π), Real.exp (κ₁ * Real.cos_periodic.lift θ +
      κ₂ * Real.cos_periodic.lift (2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π))))
      ∂AddCircle.haarAddCircle := by rw [gvmNormConst]

private lemma cos_periodic_lift_neg (θ : AddCircle (2 * π)) :
    Real.cos_periodic.lift (-θ) = Real.cos_periodic.lift θ := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep θ
  rw [← AddCircle.coe_neg, Function.Periodic.lift_coe, Function.Periodic.lift_coe, Real.cos_neg]

private lemma continuous_cos_two_nsmul_add (c : AddCircle (2 * π)) :
    Continuous fun θ : AddCircle (2 * π) ↦ Real.cos_periodic.lift (2 • θ + c) := by
  simp_rw [two_nsmul]
  exact Real.Angle.continuous_cos.comp ((continuous_id.add continuous_id).add continuous_const)

/-- Interval-integral formula for `gvmNormConst` over `[0, 2π]`. -/
theorem gvmNormConst_eq_intervalIntegral (δ κ₁ κ₂ : ℝ) :
    gvmNormConst δ κ₁ κ₂ = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      Real.exp (κ₁ * Real.cos θ + κ₂ * Real.cos (2 * (θ + δ))) := by
  rw [gvmNormConst_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  simp only [smul_eq_mul]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show 2 • (θ : AddCircle (2 * π)) + ((2 * δ : ℝ) : AddCircle (2 * π)) =
      ((2 * (θ + δ) : ℝ) : AddCircle (2 * π)) by
    rw [two_nsmul, ← AddCircle.coe_add, ← AddCircle.coe_add]; congr 1; ring,
    Function.Periodic.lift_coe, Function.Periodic.lift_coe]

/-- The normalizing constant `gvmNormConst δ κ₁ κ₂` is strictly positive for all parameters. -/
theorem gvmNormConst_pos (δ κ₁ κ₂ : ℝ) : 0 < gvmNormConst δ κ₁ κ₂ := by
  rw [gvmNormConst_eq_intervalIntegral]
  exact mul_pos (inv_pos.mpr two_pi_pos)
    (intervalIntegral.integral_pos two_pi_pos (by fun_prop : ContinuousOn _ _)
      (fun θ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, two_pi_pos.le⟩, Real.exp_pos _⟩)

/-- The normalizing constant `gvmNormConst δ κ₁ κ₂` is `π`-periodic in `δ`. -/
theorem gvmNormConst_periodic (κ₁ κ₂ : ℝ) :
    Function.Periodic (fun δ ↦ gvmNormConst δ κ₁ κ₂) π := fun δ ↦ by
  have hcoe : ((2 * (δ + π) : ℝ) : AddCircle (2 * π)) = ((2 * δ : ℝ) : AddCircle (2 * π)) := by
    rw [show 2 * (δ + π) = 2 * δ + 2 * π by ring, AddCircle.coe_add_period]
  simp only [gvmNormConst_def, hcoe]

@[simp] theorem gvmNormConst_toIcoMod (δ κ₁ κ₂ : ℝ) :
    gvmNormConst (toIcoMod Real.pi_pos 0 δ) κ₁ κ₂ = gvmNormConst δ κ₁ κ₂ := by
  rw [eq_add_of_sub_eq' (toIcoMod_sub_self Real.pi_pos 0 δ)]
  exact ((gvmNormConst_periodic κ₁ κ₂).zsmul (-(toIcoDiv Real.pi_pos 0 δ))) δ

/-- The normalizing constant `gvmNormConst δ κ₁ κ₂` is even in `δ`. -/
theorem gvmNormConst_neg (δ κ₁ κ₂ : ℝ) : gvmNormConst (-δ) κ₁ κ₂ = gvmNormConst δ κ₁ κ₂ := by
  rw [gvmNormConst_def, gvmNormConst_def, ← integral_neg_eq_self _ AddCircle.haarAddCircle]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [cos_periodic_lift_neg, show 2 • (-θ) + ((2 * (-δ) : ℝ) : AddCircle (2 * π)) =
      -(2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π))) by
    rw [smul_neg, show (2 * (-δ) : ℝ) = -(2 * δ) by ring, AddCircle.coe_neg, neg_add],
    cos_periodic_lift_neg]

@[simp] theorem gvmNormConst_zero_right (δ κ₁ : ℝ) : gvmNormConst δ κ₁ 0 = Real.besselI 0 κ₁ := by
  simp only [gvmNormConst_def, zero_mul, add_zero]
  simpa using Real.integral_exp_mul_cos_sub (0 : AddCircle (2 * π)) κ₁

private lemma integral_haarAddCircle_comp_two_nsmul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : AddCircle (2 * π) → E) (hφ : Continuous φ) :
    ∫ θ : AddCircle (2 * π), φ (2 • θ) ∂AddCircle.haarAddCircle =
      ∫ θ : AddCircle (2 * π), φ θ ∂AddCircle.haarAddCircle := by
  let ψ : ℝ → E := fun u ↦ φ (u : AddCircle (2 * π))
  have hψ_cont : Continuous ψ := hφ.comp (AddCircle.continuous_mk' (2 * π))
  have hψ_per : Function.Periodic ψ (2 * π) := fun u ↦ by simp only [ψ, AddCircle.coe_add_period]
  simp only [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0,
    zero_add]
  congr 1
  have h2 : ∫ x in (0 : ℝ)..(2 * π), φ (2 • (x : AddCircle (2 * π))) =
      ∫ x in (0 : ℝ)..(2 * π), ψ (2 * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      simp only [ψ, two_nsmul, ← AddCircle.coe_add, two_mul x]
  have hper := hψ_per.intervalIntegral_add_eq (2 * π) 0; rw [zero_add] at hper
  rw [h2, intervalIntegral.integral_comp_mul_left ψ (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
    show 2 * (2 * π) = (2 * π) + (2 * π) by ring, ← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) 0 (2 * π))
      (hψ_cont.intervalIntegrable (μ := volume) (2 * π) (2 * π + 2 * π)),
    hper, ← two_smul ℝ, smul_smul]; norm_num; rfl

@[simp] theorem gvmNormConst_zero_left (δ κ₂ : ℝ) : gvmNormConst δ 0 κ₂ = Real.besselI 0 κ₂ := by
  rw [gvmNormConst_def]; simp only [zero_mul, zero_add]
  let φ : AddCircle (2 * π) → ℝ := fun u ↦
    Real.exp (κ₂ * Real.cos_periodic.lift (u + ((2 * δ : ℝ) : AddCircle (2 * π))))
  have hφ : Continuous φ := continuous_exp.comp
    (continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_id.add continuous_const)))
  change ∫ θ : AddCircle (2 * π), φ (2 • θ) ∂AddCircle.haarAddCircle = Real.besselI 0 κ₂
  rw [integral_haarAddCircle_comp_two_nsmul φ hφ]
  simp_rw [show ∀ u : AddCircle (2 * π),
      φ u = Real.exp (κ₂ * Real.cos_periodic.lift (u - ((-(2 * δ) : ℝ) : AddCircle (2 * π)))) from
    fun u ↦ by simp only [φ, AddCircle.coe_neg, sub_neg_eq_add]]
  exact Real.integral_exp_mul_cos_sub ((-(2 * δ) : ℝ) : AddCircle (2 * π)) κ₂

/-- The normalizing constant `gvmNormConst δ κ₁ κ₂` is jointly continuous in `(δ, κ₁, κ₂)`. -/
theorem continuous_gvmNormConst :
    Continuous fun p : ℝ × ℝ × ℝ ↦ gvmNormConst p.1 p.2.1 p.2.2 := by
  simp_rw [gvmNormConst_eq_intervalIntegral]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 (2 * π))

private lemma gvm_fourierCoeff_right (δ κ₂ : ℝ) (k : ℤ) :
    fourierCoeff (fun θ : AddCircle (2 * π) ↦ (Real.exp (κ₂ * Real.cos_periodic.lift
        (2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π)))) : ℂ)) k =
      if 2 ∣ k then fourier (-(k / 2)) ((-(2 * δ) : ℝ) : AddCircle (2 * π)) *
        (Real.besselI (k / 2).natAbs κ₂ : ℂ) else 0 := by
  let g : AddCircle (2 * π) → ℂ := fun θ ↦ (Real.exp (κ₂ * Real.cos_periodic.lift
    (2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π)))) : ℂ)
  change fourierCoeff g k = _
  split_ifs with hdiv
  · obtain ⟨r, rfl⟩ := hdiv
    rw [Int.mul_ediv_cancel_left r (by norm_num)]
    let φ : AddCircle (2 * π) → ℂ := fun u ↦ (Real.exp (κ₂ * Real.cos_periodic.lift
      (u + ((2 * δ : ℝ) : AddCircle (2 * π)))) : ℂ) * fourier (-r) u
    have hφ : Continuous φ := (Complex.continuous_ofReal.comp (continuous_exp.comp
      (continuous_const.mul (Real.Angle.continuous_cos.comp
        (continuous_id.add continuous_const))))).mul (fourier (-r)).continuous
    have hcongr : (fun θ : AddCircle (2 * π) ↦ fourier (-(2 * r)) θ • g θ) =
        fun θ ↦ φ (2 • θ) := funext fun θ ↦ by
      dsimp only [φ, g]; rw [smul_eq_mul, fourier_apply, fourier_apply, mul_comm]
      congr 3; rw [show -(2 * r) = (-r) * 2 by ring, mul_zsmul, two_zsmul, two_nsmul]
    rw [fourierCoeff, hcongr, integral_haarAddCircle_comp_two_nsmul φ hφ,
      show φ = fun u ↦ (Real.exp (κ₂ * Real.cos_periodic.lift
          (u - ((-(2 * δ) : ℝ) : AddCircle (2 * π)))) : ℂ) * fourier (-r) u from
        funext fun u ↦ by simp only [φ, AddCircle.coe_neg, sub_neg_eq_add]]
    simpa [Int.natAbs_neg] using
      Real.integral_exp_mul_cos_sub_mul_fourier ((-(2 * δ) : ℝ) : AddCircle (2 * π)) κ₂ (-r)
  · have hmod : k % 2 ≠ 0 := fun hm ↦ hdiv (Int.dvd_of_emod_eq_zero hm)
    have h2pi : (2 : ℕ) • (π : AddCircle (2 * π)) = 0 := by
      rw [two_nsmul, ← AddCircle.coe_add, show π + π = 2 * π by ring, AddCircle.coe_period]
    have hfpi : fourier (-k) (π : AddCircle (2 * π)) = -1 := by
      rw [fourier_coe_apply, show 2 * (π : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (π : ℂ) /
          ((2 * π : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (π * Complex.I) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
      exact (Int.odd_iff.mpr (by omega)).neg_one_zpow
    have harg : ∀ θ : AddCircle (2 * π),
        fourier (-k) (θ + (π : AddCircle (2 * π))) • g (θ + (π : AddCircle (2 * π))) =
          -(fourier (-k) θ • g θ) := fun θ ↦ by
      have hg : g (θ + (π : AddCircle (2 * π))) = g θ := by
        dsimp only [g]; rw [smul_add, h2pi, add_zero]
      have hf : fourier (-k) (θ + (π : AddCircle (2 * π))) = -fourier (-k) θ := by
        simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
        rw [← fourier_apply, ← fourier_apply, hfpi]; ring
      rw [hg, smul_eq_mul, smul_eq_mul, hf]; ring
    have hshift : ∫ θ : AddCircle (2 * π), fourier (-k) θ • g θ ∂AddCircle.haarAddCircle =
        -(∫ θ : AddCircle (2 * π), fourier (-k) θ • g θ ∂AddCircle.haarAddCircle) := by
      conv_lhs => rw [← integral_add_right_eq_self _ (π : AddCircle (2 * π))]; simp only [harg]
      exact integral_neg _
    rw [fourierCoeff]
    exact (mul_eq_zero.mp (by linear_combination hshift : (2 : ℂ) * _ = 0)).resolve_left
      (by norm_num)

/-- **Parseval–Bessel Fourier series for `gvmNormConst`**:
`G₀(δ, κ₁, κ₂) - I₀(κ₁) I₀(κ₂) = ∑' j, 2 I_{2(j+1)}(κ₁) I_{j+1}(κ₂) cos (2(j+1) δ)`. -/
theorem hasSum_gvmNormConst (δ κ₁ κ₂ : ℝ) :
    HasSum
      (fun j : ℕ ↦ 2 * Real.besselI (2 * (j + 1)) κ₁ * Real.besselI (j + 1) κ₂ *
        Real.cos (2 * (j + 1) * δ))
      (gvmNormConst δ κ₁ κ₂ - Real.besselI 0 κ₁ * Real.besselI 0 κ₂) := by
  let f : AddCircle (2 * π) → ℂ := fun θ ↦ (Real.exp (κ₁ * Real.cos_periodic.lift θ) : ℂ)
  let g : AddCircle (2 * π) → ℂ := fun θ ↦ (Real.exp (κ₂ * Real.cos_periodic.lift
    (2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π)))) : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp
    (continuous_exp.comp (continuous_const.mul Real.Angle.continuous_cos))
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    (continuous_exp.comp (continuous_const.mul (continuous_cos_two_nsmul_add _)))
  have hbdd : ∀ (κ : ℝ) (θ : AddCircle (2 * π)),
      ‖(Real.exp (κ * Real.cos_periodic.lift θ) : ℂ)‖ ≤ Real.exp |κ| := fun κ θ ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep θ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x))
  have hprod := (MemLp.of_bound hf_cont.aestronglyMeasurable (Real.exp |κ₁|)
    (ae_of_all _ fun θ ↦ hbdd κ₁ θ)).hasSum_fourierCoeff_mul
    (MemLp.of_bound hg_cont.aestronglyMeasurable (Real.exp |κ₂|)
      (ae_of_all _ fun θ ↦ hbdd κ₂ _)) 0
  have hfc_f : ∀ m : ℤ, fourierCoeff f m = (Real.besselI m.natAbs κ₁ : ℂ) := fun m ↦ by
    rw [fourierCoeff, show (fun θ : AddCircle (2 * π) ↦ fourier (-m) θ • f θ) = fun θ ↦
        (Real.exp (κ₁ * Real.cos_periodic.lift (θ - 0)) : ℂ) * fourier (-m) θ by
      funext θ; simp [f, smul_eq_mul, mul_comm],
      Real.integral_exp_mul_cos_sub_mul_fourier 0 κ₁ (-m)]
    simp [Int.natAbs_neg]
  have hfc_prod : fourierCoeff (f * g) 0 = (gvmNormConst δ κ₁ κ₂ : ℂ) := by
    rw [fourierCoeff, gvmNormConst_def]; simp only [neg_zero, fourier_zero, one_smul, Pi.mul_apply]
    rw [show (fun θ : AddCircle (2 * π) ↦ f θ * g θ) = fun θ ↦
        ((Real.exp (κ₁ * Real.cos_periodic.lift θ + κ₂ * Real.cos_periodic.lift
          (2 • θ + ((2 * δ : ℝ) : AddCircle (2 * π)))) : ℝ) : ℂ) from
      funext fun θ ↦ by simp only [f, g, ← Complex.ofReal_mul, ← Real.exp_add],
      integral_complex_ofReal]
  have hre : HasSum (fun m : ℤ ↦ (fourierCoeff f m * fourierCoeff g (0 - m)).re)
      (gvmNormConst δ κ₁ κ₂) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, hfc_prod, Complex.ofReal_re] using
      hprod.map Complex.reCLM Complex.reCLM.continuous
  let d : ℤ → ℝ := fun r ↦ (fourierCoeff f (2 * r) * fourierCoeff g (0 - 2 * r)).re
  have heven : HasSum d (gvmNormConst δ κ₁ κ₂) := by
    refine ((mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0)).hasSum_iff fun m hm ↦ ?_).mpr hre
    have hnot : ¬ (2 : ℤ) ∣ m := fun ⟨r, hr⟩ ↦ hm ⟨r, hr.symm⟩
    have hnot' : ¬ (2 : ℤ) ∣ (0 - m) := fun ⟨r, hr⟩ ↦ hnot ⟨-r, by omega⟩
    rw [gvm_fourierCoeff_right, ite_eq_right_iff.mpr fun h ↦ absurd h hnot', mul_zero,
      Complex.zero_re]
  have hd_val : ∀ r : ℤ, d r = Real.besselI (2 * r.natAbs) κ₁ * Real.besselI r.natAbs κ₂ *
        Real.cos (2 * (r : ℝ) * δ) := fun r ↦ by
    dsimp only [d]; rw [hfc_f, zero_sub, gvm_fourierCoeff_right]
    split_ifs with hd
    swap; · exact absurd ⟨-r, by ring⟩ hd
    rw [show -(2 * r) / 2 = -r by omega, Int.natAbs_neg, Int.natAbs_mul,
      show (2 : ℤ).natAbs = 2 from rfl, neg_neg, fourier_coe_apply]
    rw [show 2 * (π : ℂ) * Complex.I * (r : ℂ) * ((-(2 * δ) : ℝ) : ℂ) / ((2 * π : ℝ) : ℂ) =
        ((-(2 * (r : ℝ) * δ) : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      mul_comm (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    push_cast; ring
  have hs_Z := heven.summable
  have hnat : Summable fun n : ℕ ↦ d (n : ℤ) := hs_Z.comp_injective Int.ofNat_injective
  have hneg : Summable fun n : ℕ ↦ d (-((n + 1 : ℕ) : ℤ)) :=
    hs_Z.comp_injective fun a b h ↦ by omega
  have hpos : Summable fun j : ℕ ↦ d ((j + 1 : ℕ) : ℤ) :=
    hs_Z.comp_injective fun a b h ↦ by omega
  have hsplit := tsum_of_nat_of_neg_add_one hnat hneg
  have h0 : ∑' n : ℕ, d (n : ℤ) = d 0 + ∑' j : ℕ, d ((j + 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hnat.tsum_eq_zero_add
  have hneg_eq : ∑' n : ℕ, d (-((n : ℤ) + 1)) = ∑' j : ℕ, d ((j + 1 : ℕ) : ℤ) :=
    tsum_congr fun j ↦ by
      rw [show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by omega, hd_val, hd_val, Int.natAbs_neg]
      congr 1; rw [Int.cast_neg, mul_neg, neg_mul, Real.cos_neg]
  have hd0 : d 0 = Real.besselI 0 κ₁ * Real.besselI 0 κ₂ := by simp [hd_val]
  have hts : 2 * ∑' j : ℕ, d ((j + 1 : ℕ) : ℤ) =
      gvmNormConst δ κ₁ κ₂ - Real.besselI 0 κ₁ * Real.besselI 0 κ₂ := by linarith [heven.tsum_eq]
  refine (hts ▸ hpos.hasSum.mul_left 2).congr_fun fun j ↦ ?_
  rw [hd_val ((j + 1 : ℕ) : ℤ), Int.natAbs_natCast]; push_cast; ring

/-- Series formula
`G₀(δ, κ₁, κ₂) = I₀(κ₁) I₀(κ₂) + ∑' j, 2 I_{2(j+1)}(κ₁) I_{j+1}(κ₂) cos (2(j+1) δ)`. -/
theorem gvmNormConst_eq_tsum (δ κ₁ κ₂ : ℝ) :
    gvmNormConst δ κ₁ κ₂ = Real.besselI 0 κ₁ * Real.besselI 0 κ₂ +
      ∑' j : ℕ, 2 * Real.besselI (2 * (j + 1)) κ₁ * Real.besselI (j + 1) κ₂ *
        Real.cos (2 * (j + 1) * δ) := by linarith [(hasSum_gvmNormConst δ κ₁ κ₂).tsum_eq]

private lemma besselI_natCast_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ Real.besselI n κ := by
  rcases hκ.eq_or_lt with rfl | hpos
  · rw [Real.besselI_zero]; split_ifs <;> norm_num
  · exact (Real.besselI_pos (by linarith [n.cast_nonneg (α := ℝ)]) hpos).le

private lemma gvm_series_term_le (δ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (j : ℕ) :
    2 * Real.besselI (2 * (j + 1)) κ₁ * Real.besselI (j + 1) κ₂ * Real.cos (2 * (j + 1) * δ) ≤
      2 * Real.besselI (2 * (j + 1)) κ₁ * Real.besselI (j + 1) κ₂ *
        Real.cos (2 * (j + 1) * 0) := by
  have h1 : 0 ≤ Real.besselI (2 * (↑j + 1)) κ₁ := by
    simpa using besselI_natCast_nonneg (2 * (j + 1)) hκ₁
  have h2 : 0 ≤ Real.besselI (↑j + 1) κ₂ := by
    simpa using besselI_natCast_nonneg (j + 1) hκ₂
  exact mul_le_mul_of_nonneg_left (by simpa using Real.cos_le_one (2 * (↑j + 1) * δ))
    (by positivity)

/-- For nonnegative concentrations `κ₁, κ₂ ≥ 0`, `gvmNormConst δ κ₁ κ₂` attains its maximum at
`δ = 0`. -/
theorem gvmNormConst_le_zero (δ : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) :
    gvmNormConst δ κ₁ κ₂ ≤ gvmNormConst 0 κ₁ κ₂ := by
  linarith [hasSum_le (gvm_series_term_le δ hκ₁ hκ₂)
    (hasSum_gvmNormConst δ κ₁ κ₂) (hasSum_gvmNormConst 0 κ₁ κ₂)]

/-- For strictly positive concentrations `κ₁, κ₂ > 0`, `gvmNormConst δ κ₁ κ₂` is strictly smaller
than `gvmNormConst 0 κ₁ κ₂` whenever `δ ∈ (0, π)`. -/
theorem gvmNormConst_lt_zero {δ κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hδ : δ ∈ Set.Ioo 0 π) : gvmNormConst δ κ₁ κ₂ < gvmNormConst 0 κ₁ κ₂ := by
  have hcoeff : 0 < 2 * Real.besselI (2 : ℕ) κ₁ * Real.besselI (1 : ℕ) κ₂ :=
    mul_pos (mul_pos (by norm_num) (Real.besselI_pos (by norm_num) hκ₁))
      (Real.besselI_pos (by norm_num) hκ₂)
  have hc : Real.cos (2 * δ) < 1 := by
    rcases le_or_gt (2 * δ) π with hle | _
    · exact (Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨by linarith [hδ.1], hle⟩
        (by linarith [hδ.1])).trans_eq Real.cos_zero
    · rw [← Real.cos_two_pi_sub (2 * δ)]
      exact (Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨by linarith [hδ.2], by linarith⟩
        (by linarith [hδ.2])).trans_eq Real.cos_zero
  linarith [hasSum_lt (i := 0) (gvm_series_term_le δ hκ₁.le hκ₂.le)
    (by simpa using mul_lt_mul_of_pos_left hc hcoeff)
    (hasSum_gvmNormConst δ κ₁ κ₂) (hasSum_gvmNormConst 0 κ₁ κ₂)]

end NormConst

/-! ### Circular generalized von Mises density and measure on `AddCircle (2 * π)` -/

section CircleMeasure

/-- Generalized von Mises circular density with respect to `AddCircle.haarAddCircle`. -/
def gvmCirclePDFReal (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  Real.exp (κ₁ * Real.cos_periodic.lift (θ - m₁) +
    κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))) /
    gvmNormConst (AddCircle.equivIco (2 * π) 0 (m₁ - m₂)) κ₁ κ₂

/-- Extended nonnegative real generalized von Mises circular density. -/
def gvmCirclePDF (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) (θ : AddCircle (2 * π)) : ℝ≥0∞ :=
  ENNReal.ofReal (gvmCirclePDFReal m₁ m₂ κ₁ κ₂ θ)

theorem gvmCirclePDFReal_def (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    gvmCirclePDFReal m₁ m₂ κ₁ κ₂ = fun θ ↦ Real.exp (κ₁ * Real.cos_periodic.lift (θ - m₁) +
      κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))) /
      gvmNormConst (AddCircle.equivIco (2 * π) 0 (m₁ - m₂)) κ₁ κ₂ := by
  funext θ; rw [gvmCirclePDFReal]

theorem gvmCirclePDF_def (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    gvmCirclePDF m₁ m₂ κ₁ κ₂ = fun θ ↦ ENNReal.ofReal (gvmCirclePDFReal m₁ m₂ κ₁ κ₂ θ) := by
  funext θ; rw [gvmCirclePDF]

private lemma gvmNormConst_equivIco_coe (μ₁ μ₂ κ₁ κ₂ : ℝ) :
    gvmNormConst (AddCircle.equivIco (2 * π) 0
      ((μ₁ : AddCircle (2 * π)) - (μ₂ : AddCircle (2 * π)))) κ₁ κ₂ =
      gvmNormConst (μ₁ - μ₂) κ₁ κ₂ := by
  have hsub : (((AddCircle.equivIco (2 * π) 0
      ((μ₁ : AddCircle (2 * π)) - (μ₂ : AddCircle (2 * π))) : ℝ) - (μ₁ - μ₂) : ℝ) :
      AddCircle (2 * π)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_sub, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  rw [show (AddCircle.equivIco (2 * π) 0
      ((μ₁ : AddCircle (2 * π)) - (μ₂ : AddCircle (2 * π))) : ℝ) = (μ₁ - μ₂) + (2 * k) • π by
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat] at hk ⊢; linarith]
  exact ((gvmNormConst_periodic κ₁ κ₂).zsmul (2 * k)) (μ₁ - μ₂)

@[simp] theorem gvmCirclePDFReal_coe_coe (μ₁ μ₂ κ₁ κ₂ x : ℝ) :
    gvmCirclePDFReal (μ₁ : AddCircle (2 * π)) (μ₂ : AddCircle (2 * π)) κ₁ κ₂
      (x : AddCircle (2 * π)) =
      Real.exp (κ₁ * Real.cos (x - μ₁) + κ₂ * Real.cos (2 * (x - μ₂))) /
        gvmNormConst (μ₁ - μ₂) κ₁ κ₂ := by
  rw [gvmCirclePDFReal_def]; dsimp only
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, two_nsmul, ← AddCircle.coe_add,
    ← two_mul, Function.Periodic.lift_coe, Function.Periodic.lift_coe, gvmNormConst_equivIco_coe]

/-- The generalized von Mises circular density is strictly positive everywhere. -/
theorem gvmCirclePDFReal_pos (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ)
    (θ : AddCircle (2 * π)) : 0 < gvmCirclePDFReal m₁ m₂ κ₁ κ₂ θ := by
  rw [gvmCirclePDFReal_def]; exact div_pos (Real.exp_pos _) (gvmNormConst_pos _ κ₁ κ₂)

@[simp] theorem toReal_gvmCirclePDF (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ)
    (θ : AddCircle (2 * π)) :
    (gvmCirclePDF m₁ m₂ κ₁ κ₂ θ).toReal = gvmCirclePDFReal m₁ m₂ κ₁ κ₂ θ := by
  rw [gvmCirclePDF_def]; exact ENNReal.toReal_ofReal (gvmCirclePDFReal_pos m₁ m₂ κ₁ κ₂ θ).le

private lemma continuous_gvm_unnorm (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    Continuous fun θ : AddCircle (2 * π) ↦ Real.exp (κ₁ * Real.cos_periodic.lift (θ - m₁) +
        κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))) := by
  simp_rw [two_nsmul]
  exact continuous_exp.comp
    ((continuous_const.mul (Real.Angle.continuous_cos.comp (by fun_prop))).add
      (continuous_const.mul (Real.Angle.continuous_cos.comp (by fun_prop))))

/-- The generalized von Mises circular density is continuous on `AddCircle (2 * π)`. -/
theorem continuous_gvmCirclePDFReal (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    Continuous (gvmCirclePDFReal m₁ m₂ κ₁ κ₂) := by
  rw [gvmCirclePDFReal_def]; exact (continuous_gvm_unnorm m₁ m₂ κ₁ κ₂).div_const _

/-- The generalized von Mises circular density is measurable. -/
@[fun_prop] theorem measurable_gvmCirclePDFReal (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    Measurable (gvmCirclePDFReal m₁ m₂ κ₁ κ₂) :=
  (continuous_gvmCirclePDFReal m₁ m₂ κ₁ κ₂).measurable

/-- The extended generalized von Mises circular density is measurable. -/
@[fun_prop] theorem measurable_gvmCirclePDF (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    Measurable (gvmCirclePDF m₁ m₂ κ₁ κ₂) :=
  ENNReal.measurable_ofReal.comp (measurable_gvmCirclePDFReal m₁ m₂ κ₁ κ₂)

private lemma integral_exp_gvm_circle (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    ∫ θ : AddCircle (2 * π), Real.exp (κ₁ * Real.cos_periodic.lift (θ - m₁) +
        κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))) ∂AddCircle.haarAddCircle =
      gvmNormConst (AddCircle.equivIco (2 * π) 0 (m₁ - m₂)) κ₁ κ₂ := by
  rw [← integral_add_right_eq_self _ m₁, gvmNormConst_def]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, show 2 • (θ + m₁ - m₂) =
      2 • θ + ((2 * (AddCircle.equivIco (2 * π) 0 (m₁ - m₂) : ℝ) : ℝ) : AddCircle (2 * π)) by
    rw [two_nsmul, two_nsmul, two_mul (AddCircle.equivIco (2 * π) 0 (m₁ - m₂) : ℝ),
      AddCircle.coe_add, AddCircle.coe_equivIco]; abel]

/-- The generalized von Mises circular density integrates to `1` against
`AddCircle.haarAddCircle`. -/
theorem integral_gvmCirclePDFReal (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    ∫ θ : AddCircle (2 * π), gvmCirclePDFReal m₁ m₂ κ₁ κ₂ θ ∂AddCircle.haarAddCircle = 1 := by
  simp only [gvmCirclePDFReal_def]
  rw [integral_div, integral_exp_gvm_circle, div_self (gvmNormConst_pos _ κ₁ κ₂).ne']

/-- The extended generalized von Mises circular density has total Haar mass `1`. -/
theorem lintegral_gvmCirclePDF (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    ∫⁻ θ : AddCircle (2 * π), gvmCirclePDF m₁ m₂ κ₁ κ₂ θ ∂AddCircle.haarAddCircle = 1 := by
  simp only [gvmCirclePDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_gvmCirclePDFReal m₁ m₂ κ₁ κ₂
      ).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun θ ↦ (gvmCirclePDFReal_pos m₁ m₂ κ₁ κ₂ θ).le),
    integral_gvmCirclePDFReal, ENNReal.ofReal_one]

/-- The generalized von Mises probability measure on `AddCircle (2 * π)`, totalized to `0` when
`κ₁ < 0 ∨ κ₂ < 0`. -/
def gvmMeasure (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) : Measure (AddCircle (2 * π)) :=
  if 0 ≤ κ₁ ∧ 0 ≤ κ₂ then AddCircle.haarAddCircle.tilted fun θ ↦
    κ₁ * Real.cos_periodic.lift (θ - m₁) + κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))
  else 0

theorem gvmMeasure_def (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    gvmMeasure m₁ m₂ κ₁ κ₂ = if 0 ≤ κ₁ ∧ 0 ≤ κ₂ then AddCircle.haarAddCircle.tilted fun θ ↦
      κ₁ * Real.cos_periodic.lift (θ - m₁) + κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))
    else 0 := by rw [gvmMeasure]

/-- For `κ₁, κ₂ ≥ 0`, `gvmMeasure` is the exponential tilt of `AddCircle.haarAddCircle`. -/
theorem gvmMeasure_eq_tilted {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) : gvmMeasure m₁ m₂ κ₁ κ₂ = AddCircle.haarAddCircle.tilted fun θ ↦
      κ₁ * Real.cos_periodic.lift (θ - m₁) + κ₂ * Real.cos_periodic.lift (2 • (θ - m₂)) := by
  rw [gvmMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hκ₁, hκ₂⟩ h]

/-- For `κ₁, κ₂ ≥ 0`, `gvmMeasure` equals `haarAddCircle.withDensity (gvmCirclePDF m₁ m₂ κ₁ κ₂)`. -/
theorem gvmMeasure_of_nonneg {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) :
    gvmMeasure m₁ m₂ κ₁ κ₂ = AddCircle.haarAddCircle.withDensity (gvmCirclePDF m₁ m₂ κ₁ κ₂) := by
  rw [gvmMeasure_eq_tilted hκ₁ hκ₂, Measure.tilted, integral_exp_gvm_circle, gvmCirclePDF_def,
    gvmCirclePDFReal_def]

@[simp] theorem gvmMeasure_of_neg_left {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ < 0) :
    gvmMeasure m₁ m₂ κ₁ κ₂ = 0 := by
  rw [gvmMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hκ₁.not_ge]

@[simp] theorem gvmMeasure_of_neg_right {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ} (hκ₂ : κ₂ < 0) :
    gvmMeasure m₁ m₂ κ₁ κ₂ = 0 := by
  rw [gvmMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hκ₂.not_ge]

/-- For nonnegative concentrations `κ₁, κ₂ ≥ 0`, `gvmMeasure` is a probability measure. -/
theorem isProbabilityMeasure_gvmMeasure (m₁ m₂ : AddCircle (2 * π)) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) : IsProbabilityMeasure (gvmMeasure m₁ m₂ κ₁ κ₂) := by
  rw [gvmMeasure_eq_tilted hκ₁ hκ₂]
  exact isProbabilityMeasure_tilted
    ((continuous_gvm_unnorm m₁ m₂ κ₁ κ₂).integrable_of_hasCompactSupport (.of_compactSpace _))

@[simp] theorem isProbabilityMeasure_gvmMeasure_iff (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    IsProbabilityMeasure (gvmMeasure m₁ m₂ κ₁ κ₂) ↔ 0 ≤ κ₁ ∧ 0 ≤ κ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_gvmMeasure m₁ m₂ h.1 h.2⟩
  by_contra hnot
  rcases not_and_or.mp hnot with h1 | h2
  · rw [gvmMeasure_of_neg_left (not_le.mp h1)] at h; exact not_isProbabilityMeasure_zero h
  · rw [gvmMeasure_of_neg_right (not_le.mp h2)] at h; exact not_isProbabilityMeasure_zero h

/-- For nonnegative concentrations, `gvmMeasure` has topological support the entire circle. -/
theorem support_gvmMeasure (m₁ m₂ : AddCircle (2 * π)) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) : (gvmMeasure m₁ m₂ κ₁ κ₂).support = Set.univ := by
  rw [gvmMeasure_of_nonneg hκ₁ hκ₂, Measure.support_withDensity_eq_closure
    (measurable_gvmCirclePDF m₁ m₂ κ₁ κ₂) isOpen_univ, closure_univ]
  exact Set.eq_univ_of_forall fun θ ↦ (ENNReal.ofReal_pos.2 (gvmCirclePDFReal_pos _ _ _ _ θ)).ne'

/-- For nonnegative concentrations, `(gvmMeasure m₁ m₂ κ₁ κ₂).rnDeriv haarAddCircle` equals
`gvmCirclePDF m₁ m₂ κ₁ κ₂` almost everywhere. -/
theorem rnDeriv_gvmMeasure (m₁ m₂ : AddCircle (2 * π)) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) :
    (gvmMeasure m₁ m₂ κ₁ κ₂).rnDeriv AddCircle.haarAddCircle =ᵐ[AddCircle.haarAddCircle]
      gvmCirclePDF m₁ m₂ κ₁ κ₂ := by
  rw [gvmMeasure_of_nonneg hκ₁ hκ₂]
  exact Measure.rnDeriv_withDensity _ (measurable_gvmCirclePDF m₁ m₂ κ₁ κ₂)

/-- The totalized `gvmMeasure` family is jointly measurable in `(m₁, m₂, κ₁, κ₂)`. -/
@[fun_prop] theorem measurable_gvmMeasure :
    Measurable fun p : (AddCircle (2 * π) × AddCircle (2 * π)) × ℝ × ℝ ↦
      gvmMeasure p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hcont : Continuous fun q : ((AddCircle (2 * π) × AddCircle (2 * π)) × ℝ × ℝ) ×
      AddCircle (2 * π) ↦ q.1.2.1 * Real.cos_periodic.lift (q.2 - q.1.1.1) +
        q.1.2.2 * Real.cos_periodic.lift (2 • (q.2 - q.1.1.2)) := by
    simp_rw [two_nsmul]
    exact ((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul
        (Real.Angle.continuous_cos.comp (by fun_prop))).add
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul
        (Real.Angle.continuous_cos.comp (by fun_prop)))
  have hm := Measure.measurable_tilted (AddCircle.haarAddCircle (T := 2 * π))
    (f := fun (p : (AddCircle (2 * π) × AddCircle (2 * π)) × ℝ × ℝ) θ ↦
      p.2.1 * Real.cos_periodic.lift (θ - p.1.1) +
        p.2.2 * Real.cos_periodic.lift (2 • (θ - p.1.2))) hcont.measurable
  simp_rw [gvmMeasure_def]
  exact Measurable.ite
    ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))) hm measurable_const

@[simp] theorem gvmMeasure_zero_right (m₁ m₂ : AddCircle (2 * π)) (κ₁ : ℝ) :
    gvmMeasure m₁ m₂ κ₁ 0 = TauCeti.Probability.vonMisesMeasure m₁ κ₁ := by
  rcases le_or_gt 0 κ₁ with hκ₁ | hκ₁
  · rw [gvmMeasure_eq_tilted hκ₁ le_rfl, TauCeti.Probability.vonMisesMeasure_eq_tilted hκ₁]
    simp only [zero_mul, add_zero]
  · rw [gvmMeasure_of_neg_left hκ₁, TauCeti.Probability.vonMisesMeasure_of_neg hκ₁]

/-- At zero concentrations `κ₁ = κ₂ = 0`, `gvmMeasure` reduces to `AddCircle.haarAddCircle`. -/
theorem gvmMeasure_zero_concentration (m₁ m₂ : AddCircle (2 * π)) :
    gvmMeasure m₁ m₂ 0 0 = AddCircle.haarAddCircle := by
  rw [gvmMeasure_zero_right, TauCeti.Probability.vonMisesMeasure_zero_concentration]

end CircleMeasure

/-! ### Real-angle GvM density and angle measure on `[0, 2π)` -/

section RealAngle

/-- The `2π`-periodic generalized von Mises density on `ℝ` with offset reduced to `[0, π)`. -/
def gvmPDFReal (μ₁ μ₂ κ₁ κ₂ θ : ℝ) : ℝ :=
  Real.exp (κ₁ * Real.cos (θ - μ₁) + κ₂ * Real.cos (2 * (θ - μ₂))) /
    (2 * π * gvmNormConst (toIcoMod Real.pi_pos 0 (μ₁ - μ₂)) κ₁ κ₂)

theorem gvmPDFReal_def (μ₁ μ₂ κ₁ κ₂ θ : ℝ) :
    gvmPDFReal μ₁ μ₂ κ₁ κ₂ θ = Real.exp (κ₁ * Real.cos (θ - μ₁) + κ₂ * Real.cos (2 * (θ - μ₂))) /
      (2 * π * gvmNormConst (toIcoMod Real.pi_pos 0 (μ₁ - μ₂)) κ₁ κ₂) := by rw [gvmPDFReal]

/-- The real-angle generalized von Mises density is strictly positive everywhere. -/
theorem gvmPDFReal_pos (μ₁ μ₂ κ₁ κ₂ θ : ℝ) : 0 < gvmPDFReal μ₁ μ₂ κ₁ κ₂ θ := by
  rw [gvmPDFReal_def]
  exact div_pos (Real.exp_pos _) (mul_pos two_pi_pos (gvmNormConst_pos _ κ₁ κ₂))

/-- The real-angle density equals the circular density divided by `2π`. -/
theorem gvmPDFReal_eq_gvmCirclePDFReal_div (μ₁ μ₂ κ₁ κ₂ θ : ℝ) :
    gvmPDFReal μ₁ μ₂ κ₁ κ₂ θ = gvmCirclePDFReal (μ₁ : AddCircle (2 * π))
      (μ₂ : AddCircle (2 * π)) κ₁ κ₂ (θ : AddCircle (2 * π)) / (2 * π) := by
  rw [gvmPDFReal_def, gvmCirclePDFReal_coe_coe, gvmNormConst_toIcoMod, div_div, mul_comm _ (2 * π)]

/-- `gvmPDFReal μ₁ μ₂ κ₁ κ₂` is `2π`-periodic in the angle `θ`. -/
theorem gvmPDFReal_periodic (μ₁ μ₂ κ₁ κ₂ : ℝ) :
    Function.Periodic (gvmPDFReal μ₁ μ₂ κ₁ κ₂) (2 * π) := fun θ ↦ by
  simp only [gvmPDFReal_def]
  rw [show θ + 2 * π - μ₁ = (θ - μ₁) + 2 * π by ring, Real.cos_add_two_pi,
    show 2 * (θ + 2 * π - μ₂) = (2 * (θ - μ₂) + 2 * π) + 2 * π by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- The real-angle generalized von Mises density integrates to `1` over `[0, 2π]`. -/
theorem integral_gvmPDFReal_eq_one (μ₁ μ₂ κ₁ κ₂ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), gvmPDFReal μ₁ μ₂ κ₁ κ₂ θ = 1 := by
  rw [show gvmPDFReal μ₁ μ₂ κ₁ κ₂ = fun θ : ℝ ↦ (2 * π)⁻¹ * gvmCirclePDFReal
      (μ₁ : AddCircle (2 * π)) (μ₂ : AddCircle (2 * π)) κ₁ κ₂ (θ : AddCircle (2 * π)) by
    funext θ; rw [gvmPDFReal_eq_gvmCirclePDFReal_div, div_eq_inv_mul],
    intervalIntegral.integral_const_mul]
  have hint := AddCircle.intervalIntegral_preimage (2 * π) 0
    (gvmCirclePDFReal (μ₁ : AddCircle (2 * π)) (μ₂ : AddCircle (2 * π)) κ₁ κ₂)
  rw [zero_add] at hint
  rw [hint, ← smul_eq_mul, ← AddCircle.integral_haarAddCircle]
  exact integral_gvmCirclePDFReal _ _ _ _

/-- At `κ₂ = 0`, `gvmPDFReal` reduces to `(2π)⁻¹` times `TauCeti.Probability.vonMisesPDFReal`. -/
theorem gvmPDFReal_zero_right (μ₁ μ₂ κ₁ θ : ℝ) :
    gvmPDFReal μ₁ μ₂ κ₁ 0 θ = (2 * π)⁻¹ * TauCeti.Probability.vonMisesPDFReal
        (μ₁ : AddCircle (2 * π)) κ₁ (θ : AddCircle (2 * π)) := by
  rw [gvmPDFReal_def, gvmNormConst_toIcoMod, gvmNormConst_zero_right,
    TauCeti.Probability.vonMisesPDFReal_coe_coe]
  simp only [zero_mul, add_zero]; ring

/-- Pushforward of `gvmMeasure` onto `[0, 2π)` along `AddCircle.equivIco (2 * π) 0`. -/
def gvmAngleMeasure (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) : Measure ℝ :=
  (gvmMeasure m₁ m₂ κ₁ κ₂).map (fun θ ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ))

theorem gvmAngleMeasure_def (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ) :
    gvmAngleMeasure m₁ m₂ κ₁ κ₂ =
      (gvmMeasure m₁ m₂ κ₁ κ₂).map (fun θ ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) := by
  rw [gvmAngleMeasure]

@[simp] theorem gvmAngleMeasure_of_neg_left {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ < 0) :
    gvmAngleMeasure m₁ m₂ κ₁ κ₂ = 0 := by
  simp [gvmAngleMeasure_def, gvmMeasure_of_neg_left hκ₁]

@[simp] theorem gvmAngleMeasure_of_neg_right {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ}
    (hκ₂ : κ₂ < 0) : gvmAngleMeasure m₁ m₂ κ₁ κ₂ = 0 := by
  simp [gvmAngleMeasure_def, gvmMeasure_of_neg_right hκ₂]

/-- For nonnegative concentrations `κ₁, κ₂ ≥ 0`, `gvmAngleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_gvmAngleMeasure (m₁ m₂ : AddCircle (2 * π)) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) : IsProbabilityMeasure (gvmAngleMeasure m₁ m₂ κ₁ κ₂) := by
  have := isProbabilityMeasure_gvmMeasure m₁ m₂ hκ₁ hκ₂; rw [gvmAngleMeasure_def]; infer_instance

/-- For `κ₁, κ₂ ≥ 0`, `gvmAngleMeasure` has Lebesgue density `gvmCirclePDFReal / (2π)` on
`[0, 2π)`. -/
theorem gvmAngleMeasure_eq_withDensity {m₁ m₂ : AddCircle (2 * π)} {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) :
    gvmAngleMeasure m₁ m₂ κ₁ κ₂ = (volume.restrict (Set.Ico 0 (2 * π))).withDensity
        (fun θ : ℝ ↦ ENNReal.ofReal (gvmCirclePDFReal m₁ m₂ κ₁ κ₂ θ / (2 * π))) := by
  rw [gvmAngleMeasure_def, gvmMeasure_of_nonneg hκ₁ hκ₂,
    AddCircle.map_coe_equivIco_withDensity_haarAddCircle 0, zero_add]
  congr 1; funext θ; rw [gvmCirclePDF_def]; dsimp only
  rw [ENNReal.ofReal_div_of_pos two_pi_pos, div_eq_mul_inv, mul_comm]

end RealAngle

/-! ### Axial von Mises distribution `vM₂(μ, κ)` -/

section AxialVonMises

/-- Real-valued probability density of the axial (`π`-periodic) von Mises law `vM₂(μ, κ)`. -/
def axialVonMisesPDFReal (μ κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos (2 * (θ - μ))) / (π * Real.besselI 0 κ)

theorem axialVonMisesPDFReal_def (μ κ θ : ℝ) :
    axialVonMisesPDFReal μ κ θ = Real.exp (κ * Real.cos (2 * (θ - μ))) / (π * Real.besselI 0 κ) :=
  by rw [axialVonMisesPDFReal]

/-- The axial von Mises density is strictly positive everywhere. -/
theorem axialVonMisesPDFReal_pos (μ κ θ : ℝ) : 0 < axialVonMisesPDFReal μ κ θ := by
  rw [axialVonMisesPDFReal_def]
  exact div_pos (Real.exp_pos _) (mul_pos pi_pos (Real.besselI_zero_left_pos κ))

/-- The axial von Mises measure `vM₂(μ, κ)` on `[0, π)`, totalized to `0` for `κ < 0`. -/
def axialVonMisesMeasure (μ κ : ℝ) : Measure ℝ :=
  if 0 ≤ κ then (volume.restrict (Set.Ico 0 π)).withDensity
    (fun θ ↦ ENNReal.ofReal (axialVonMisesPDFReal μ κ θ)) else 0

theorem axialVonMisesMeasure_def (μ κ : ℝ) :
    axialVonMisesMeasure μ κ = if 0 ≤ κ then (volume.restrict (Set.Ico 0 π)).withDensity
      (fun θ ↦ ENNReal.ofReal (axialVonMisesPDFReal μ κ θ)) else 0 := by
  rw [axialVonMisesMeasure]

/-- For `0 ≤ κ`, `axialVonMisesMeasure` is restricted Lebesgue measure weighted by
`axialVonMisesPDFReal`. -/
theorem axialVonMisesMeasure_of_nonneg (μ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    axialVonMisesMeasure μ κ = (volume.restrict (Set.Ico 0 π)).withDensity
        (fun θ ↦ ENNReal.ofReal (axialVonMisesPDFReal μ κ θ)) := by
  rw [axialVonMisesMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]

@[simp] theorem axialVonMisesMeasure_of_neg (μ : ℝ) {κ : ℝ} (hκ : κ < 0) :
    axialVonMisesMeasure μ κ = 0 := by
  rw [axialVonMisesMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hκ.not_ge]

/-- The axial von Mises density integrates to `1` over `[0, π]`. -/
theorem integral_axialVonMisesPDFReal_eq_one (μ κ : ℝ) :
    ∫ θ in (0 : ℝ)..π, axialVonMisesPDFReal μ κ θ = 1 := by
  simp only [axialVonMisesPDFReal_def, intervalIntegral.integral_div]
  have hsub : ∫ θ in (0 : ℝ)..π, Real.exp (κ * Real.cos (2 * (θ - μ))) =
      ∫ t in (-μ)..(-μ + π), Real.exp (κ * Real.cos (2 * t)) := by
    rw [show -μ + π = π - μ by ring]
    simpa [sub_eq_add_neg] using intervalIntegral.integral_comp_sub_right
      (fun t ↦ Real.exp (κ * Real.cos (2 * t))) μ (a := 0) (b := π)
  have hper : Function.Periodic (fun t : ℝ ↦ Real.exp (κ * Real.cos (2 * t))) π := fun t ↦ by
    simp [mul_add, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-μ) 0
  rw [zero_add] at hshift
  have hmul : ∫ t in (0 : ℝ)..π, Real.exp (κ * Real.cos (2 * t)) =
      (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos u) := by
    simpa [smul_eq_mul, mul_zero] using intervalIntegral.integral_comp_mul_left
      (fun u ↦ Real.exp (κ * Real.cos u)) (by norm_num : (2 : ℝ) ≠ 0) (a := 0) (b := π)
  have hper2 : Function.Periodic (fun u : ℝ ↦ Real.exp (κ * Real.cos u)) (2 * π) := fun u ↦ by
    simp [Real.cos_add_two_pi]
  have hpi_int := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hpi_int
  have h := hper2.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at h
  rw [hsub, hshift, hmul, h, hpi_int]
  field_simp [Real.pi_ne_zero, (Real.besselI_zero_left_pos κ).ne']

/-- For `0 ≤ κ`, `axialVonMisesMeasure μ κ` is a probability measure. -/
theorem isProbabilityMeasure_axialVonMisesMeasure (μ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (axialVonMisesMeasure μ κ) := by
  refine ⟨?_⟩
  rw [axialVonMisesMeasure_of_nonneg μ hκ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hcont : Continuous fun θ : ℝ ↦ axialVonMisesPDFReal μ κ θ := by
    simp only [axialVonMisesPDFReal_def]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun θ ↦ (axialVonMisesPDFReal_pos μ κ θ).le),
    ← intervalIntegral.integral_of_le pi_pos.le, integral_axialVonMisesPDFReal_eq_one,
    ENNReal.ofReal_one]

@[simp]
theorem isProbabilityMeasure_axialVonMisesMeasure_iff (μ κ : ℝ) :
    IsProbabilityMeasure (axialVonMisesMeasure μ κ) ↔ 0 ≤ κ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_axialVonMisesMeasure μ h⟩
  by_contra hnot; rw [axialVonMisesMeasure_of_neg μ (not_le.mp hnot)] at h
  exact not_isProbabilityMeasure_zero h

/-- Setting `κ₁ = 0` reduces `gvmPDFReal` to half of the axial von Mises density. -/
theorem gvmPDFReal_zero_left (μ₁ μ₂ κ₂ θ : ℝ) :
    gvmPDFReal μ₁ μ₂ 0 κ₂ θ = axialVonMisesPDFReal μ₂ κ₂ θ / 2 := by
  rw [gvmPDFReal_def, gvmNormConst_toIcoMod, gvmNormConst_zero_left, axialVonMisesPDFReal_def]
  simp only [zero_mul, zero_add]; ring

end AxialVonMises

/-! ### Unimodality vs. bimodality at `δ = 0` and witnesses -/

section ModalityAndWitnesses

private lemma gvmPDFReal_symm_lt_iff {μ₁ κ₁ κ₂ θ₁ θ₂ : ℝ} :
    gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ₁ < gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ₂ ↔
      κ₁ * Real.cos (θ₁ - μ₁) + κ₂ * Real.cos (2 * (θ₁ - μ₁)) <
        κ₁ * Real.cos (θ₂ - μ₁) + κ₂ * Real.cos (2 * (θ₂ - μ₁)) := by
  simp only [gvmPDFReal_def]
  rw [div_lt_div_iff_of_pos_right (mul_pos two_pi_pos (gvmNormConst_pos _ κ₁ κ₂)), Real.exp_lt_exp]

private lemma gvmPDFReal_symm_le_iff {μ₁ κ₁ κ₂ θ₁ θ₂ : ℝ} :
    gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ₁ ≤ gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ₂ ↔
      κ₁ * Real.cos (θ₁ - μ₁) + κ₂ * Real.cos (2 * (θ₁ - μ₁)) ≤
        κ₁ * Real.cos (θ₂ - μ₁) + κ₂ * Real.cos (2 * (θ₂ - μ₁)) := by
  simp only [gvmPDFReal_def]
  rw [div_le_div_iff_of_pos_right (mul_pos two_pi_pos (gvmNormConst_pos _ κ₁ κ₂)), Real.exp_le_exp]

private lemma gvm_quad_min_diff (κ₁ κ₂ : ℝ) (hκ₂ : κ₂ ≠ 0) (u : ℝ) :
    (κ₁ * u + κ₂ * (2 * u ^ 2 - 1)) -
      (κ₁ * (-κ₁ / (4 * κ₂)) + κ₂ * (2 * (-κ₁ / (4 * κ₂)) ^ 2 - 1)) =
      2 * κ₂ * (u - (-κ₁ / (4 * κ₂))) ^ 2 := by field_simp [hκ₂]; ring

/-- **Unimodality regime at `δ = 0`**: when `0 < κ₁`, `0 < κ₂`, and `4 * κ₂ ≤ κ₁`, the density
`θ ↦ gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ` is strictly decreasing on `[μ₁, μ₁ + π]` and attains its global
maximum at `μ₁`. -/
theorem gvmPDFReal_unimodal_of_le {μ₁ κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hle : 4 * κ₂ ≤ κ₁) :
    StrictAntiOn (fun θ ↦ gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ) (Set.Icc μ₁ (μ₁ + π)) ∧
      ∀ θ : ℝ, gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ ≤ gvmPDFReal μ₁ μ₁ κ₁ κ₂ μ₁ := by
  refine ⟨fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ ?_, fun θ ↦ ?_⟩
  · rw [gvmPDFReal_symm_lt_iff]
    have hu : Real.cos (θ₂ - μ₁) < Real.cos (θ₁ - μ₁) := Real.strictAntiOn_cos
      ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩ ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
      (by linarith)
    have hdiff : 0 < (Real.cos (θ₁ - μ₁) - Real.cos (θ₂ - μ₁)) *
        (κ₁ + 2 * κ₂ * (Real.cos (θ₁ - μ₁) + Real.cos (θ₂ - μ₁))) :=
      mul_pos (sub_pos.mpr hu) (by nlinarith [Real.neg_one_le_cos (θ₂ - μ₁)])
    simp only [Real.cos_two_mul]; nlinarith
  · rw [gvmPDFReal_symm_le_iff]; simp only [sub_self, mul_zero, Real.cos_zero, mul_one]
    exact add_le_add (mul_le_of_le_one_right hκ₁.le (Real.cos_le_one _))
      (mul_le_of_le_one_right hκ₂.le (Real.cos_le_one _))

/-- **Bimodality regime at `δ = 0`**: when `0 < κ₁`, `0 < κ₂`, and `κ₁ < 4 * κ₂`, the density
`θ ↦ gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ` attains its global minimum at `μ₁ + arccos (-κ₁ / (4 * κ₂))`,
has a secondary strict local maximum at `μ₁ + π` strictly exceeding the global minimum, and
attains its unique global maximum (strictly exceeding the secondary mode) at `μ₁`. -/
theorem gvmPDFReal_bimodal_of_lt {μ₁ κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hlt : κ₁ < 4 * κ₂) :
    (∀ θ : ℝ, gvmPDFReal μ₁ μ₁ κ₁ κ₂ (μ₁ + Real.arccos (-κ₁ / (4 * κ₂))) ≤
        gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ) ∧
      gvmPDFReal μ₁ μ₁ κ₁ κ₂ (μ₁ + Real.arccos (-κ₁ / (4 * κ₂))) <
        gvmPDFReal μ₁ μ₁ κ₁ κ₂ (μ₁ + π) ∧
      (∃ ε > 0, ∀ θ : ℝ, θ ≠ μ₁ + π → |θ - (μ₁ + π)| < ε →
        gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ < gvmPDFReal μ₁ μ₁ κ₁ κ₂ (μ₁ + π)) ∧
      ((∀ θ : ℝ, gvmPDFReal μ₁ μ₁ κ₁ κ₂ θ ≤ gvmPDFReal μ₁ μ₁ κ₁ κ₂ μ₁) ∧
        gvmPDFReal μ₁ μ₁ κ₁ κ₂ (μ₁ + π) < gvmPDFReal μ₁ μ₁ κ₁ κ₂ μ₁) := by
  let u₀ : ℝ := -κ₁ / (4 * κ₂)
  let t₀ : ℝ := Real.arccos u₀
  have hu₀_gt : -1 < u₀ := by
    dsimp only [u₀]; rw [neg_div, neg_lt, neg_neg, div_lt_one (by positivity)]; exact hlt
  have hu₀_lt : u₀ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hκ₁) (by positivity)
  have hcos_t₀ : Real.cos (Real.arccos (-κ₁ / (4 * κ₂))) = -κ₁ / (4 * κ₂) :=
    Real.cos_arccos hu₀_gt.le (hu₀_lt.le.trans zero_le_one)
  have ht₀_pos : 0 < t₀ := Real.arccos_pos.mpr (hu₀_lt.trans zero_lt_one)
  have ht₀_lt : t₀ < π := Real.arccos_lt_pi.mpr hu₀_gt
  refine ⟨fun θ ↦ ?_, ?_, ⟨π - t₀, sub_pos.mpr ht₀_lt, fun θ hne hdist ↦ ?_⟩, ⟨fun θ ↦ ?_, ?_⟩⟩
  · rw [gvmPDFReal_symm_le_iff]
    have hdif := gvm_quad_min_diff κ₁ κ₂ hκ₂.ne' (Real.cos (θ - μ₁))
    have hnn : 0 ≤ 2 * κ₂ * (Real.cos (θ - μ₁) - (-κ₁ / (4 * κ₂))) ^ 2 := by positivity
    simp only [add_sub_cancel_left, Real.cos_two_mul, hcos_t₀] at hdif ⊢; linarith
  · rw [gvmPDFReal_symm_lt_iff]
    have hdif := gvm_quad_min_diff κ₁ κ₂ hκ₂.ne' (-1)
    have hpos : 0 < 2 * κ₂ * (-1 - (-κ₁ / (4 * κ₂))) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (by change -1 - u₀ ≠ 0; linarith))
    simp only [add_sub_cancel_left, Real.cos_two_mul, Real.cos_pi, hcos_t₀] at hdif ⊢; linarith
  · rw [gvmPDFReal_symm_lt_iff]
    have habs := abs_lt.mp hdist
    let s : ℝ := if θ - μ₁ ≤ π then θ - μ₁ else 2 * π - (θ - μ₁)
    have hs_eq : Real.cos (θ - μ₁) = Real.cos s := by
      dsimp only [s]; split_ifs <;> [rfl; rw [Real.cos_two_pi_sub]]
    have hs_mem : s ∈ Set.Ioo t₀ π := by
      dsimp only [s]; split_ifs with hle
      · exact ⟨by linarith, lt_of_le_of_ne hle fun h ↦ hne (by linarith)⟩
      · exact ⟨by linarith, by linarith⟩
    have hgt_s : -1 < Real.cos s := Real.cos_pi ▸ Real.strictAntiOn_cos
      ⟨(ht₀_pos.trans hs_mem.1).le, hs_mem.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hs_mem.2
    have hlt_s : Real.cos s < u₀ := (show Real.cos t₀ = u₀ from hcos_t₀) ▸ Real.strictAntiOn_cos
      ⟨ht₀_pos.le, ht₀_lt.le⟩ ⟨(ht₀_pos.trans hs_mem.1).le, hs_mem.2.le⟩ hs_mem.1
    have hsq : (Real.cos (θ - μ₁) - (-κ₁ / (4 * κ₂))) ^ 2 < (-1 - (-κ₁ / (4 * κ₂))) ^ 2 := by
      rw [hs_eq, ← neg_sub u₀ (Real.cos s), neg_sq, ← neg_sub u₀ (-1), neg_sq]; nlinarith
    have hd1 := gvm_quad_min_diff κ₁ κ₂ hκ₂.ne' (Real.cos (θ - μ₁))
    have hd2 := gvm_quad_min_diff κ₁ κ₂ hκ₂.ne' (-1)
    simp only [add_sub_cancel_left, Real.cos_two_mul, Real.cos_pi] at hd1 hd2 ⊢
    linarith [mul_lt_mul_of_pos_left hsq (by positivity : 0 < 2 * κ₂)]
  · rw [gvmPDFReal_symm_le_iff]; simp only [sub_self, mul_zero, Real.cos_zero, mul_one]
    exact add_le_add (mul_le_of_le_one_right hκ₁.le (Real.cos_le_one _))
      (mul_le_of_le_one_right hκ₂.le (Real.cos_le_one _))
  · rw [gvmPDFReal_symm_lt_iff]
    simp only [add_sub_cancel_left, Real.cos_two_mul, Real.cos_pi, sub_self, mul_zero,
      Real.cos_zero]
    linarith

private instance instIsOpenPosHaarAddCircleGvm :
    Measure.IsOpenPosMeasure (AddCircle.haarAddCircle (T := 2 * π)) := by
  rw [AddCircle.haarAddCircle_eq_smul_volume]
  exact Measure.isOpenPosMeasure_smul (μ := (volume : Measure (AddCircle (2 * π))))
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- Separation witness: for every `m₁, m₂ ∈ AddCircle (2 * π)`, `κ₁ ≥ 0`, and `κ₂ > 0`, the
generalized von Mises measure `gvmMeasure m₁ m₂ κ₁ κ₂` is distinct from `vonMisesMeasure m₁ κ₁`. -/
theorem gvmMeasure_ne_vonMisesMeasure (m₁ m₂ : AddCircle (2 * π)) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 < κ₂) :
    gvmMeasure m₁ m₂ κ₁ κ₂ ≠ TauCeti.Probability.vonMisesMeasure m₁ κ₁ := by
  intro heq
  have hae : gvmCirclePDF m₁ m₂ κ₁ κ₂ =ᵐ[AddCircle.haarAddCircle]
      TauCeti.Probability.vonMisesPDF m₁ κ₁ := by
    have hrn := rnDeriv_gvmMeasure m₁ m₂ hκ₁ hκ₂.le; rw [heq] at hrn
    exact hrn.symm.trans (TauCeti.Probability.rnDeriv_vonMisesMeasure m₁ hκ₁)
  have hae_real : gvmCirclePDFReal m₁ m₂ κ₁ κ₂ =ᵐ[AddCircle.haarAddCircle]
      TauCeti.Probability.vonMisesPDFReal m₁ κ₁ := by
    filter_upwards [hae] with θ hθ
    simpa only [gvmCirclePDF_def, TauCeti.Probability.vonMisesPDF_def,
      ENNReal.toReal_ofReal (gvmCirclePDFReal_pos _ _ _ _ θ).le,
      ENNReal.toReal_ofReal (TauCeti.Probability.vonMisesPDFReal_pos _ _ θ).le] using
      congrArg ENNReal.toReal hθ
  have hpt := Measure.eq_of_ae_eq hae_real (continuous_gvmCirclePDFReal m₁ m₂ κ₁ κ₂)
    (TauCeti.Probability.continuous_vonMisesPDFReal m₁ κ₁)
  let c : ℝ := gvmNormConst (AddCircle.equivIco (2 * π) 0 (m₁ - m₂)) κ₁ κ₂ / Real.besselI 0 κ₁
  have hratio : ∀ θ : AddCircle (2 * π),
      Real.exp (κ₂ * Real.cos_periodic.lift (2 • (θ - m₂))) = c := fun θ ↦ by
    have hθ := congrFun hpt θ
    rw [gvmCirclePDFReal_def, TauCeti.Probability.vonMisesPDFReal_def] at hθ
    dsimp only at hθ; rw [Real.exp_add] at hθ
    dsimp only [c]; field_simp [(gvmNormConst_pos _ κ₁ κ₂).ne',
      (Real.besselI_zero_left_pos κ₁).ne', (Real.exp_pos _).ne'] at hθ ⊢; linarith
  have h0 := hratio m₂; have hpi := hratio (m₂ + ((π / 2 : ℝ) : AddCircle (2 * π)))
  rw [sub_self, smul_zero, ← AddCircle.coe_zero, Function.Periodic.lift_coe, Real.cos_zero,
    mul_one] at h0
  rw [add_sub_cancel_left, two_nsmul, ← AddCircle.coe_add, add_halves, Function.Periodic.lift_coe,
    Real.cos_pi, mul_neg_one] at hpi
  linarith [Real.exp_injective (h0.trans hpi.symm)]

/-- Non-vacuity witness: there exists a genuinely bimodal generalized von Mises probability law
(`m₁ = m₂ = 0`, `κ₁ = 1`, `κ₂ = 1`) distinct from `vonMisesMeasure 0 1` whose normalizing constant
strictly peaks at zero offset. -/
theorem exists_gvmMeasure_nondegenerate :
    ∃ (m₁ m₂ : AddCircle (2 * π)) (κ₁ κ₂ : ℝ),
      0 < κ₁ ∧ 0 < κ₂ ∧ IsProbabilityMeasure (gvmMeasure m₁ m₂ κ₁ κ₂) ∧
        gvmMeasure m₁ m₂ κ₁ κ₂ ≠ TauCeti.Probability.vonMisesMeasure m₁ κ₁ ∧
        gvmNormConst (π / 2) κ₁ κ₂ < gvmNormConst 0 κ₁ κ₂ :=
  ⟨0, 0, 1, 1, zero_lt_one, zero_lt_one,
    isProbabilityMeasure_gvmMeasure 0 0 zero_le_one zero_le_one,
    gvmMeasure_ne_vonMisesMeasure 0 0 zero_le_one zero_lt_one,
    gvmNormConst_lt_zero zero_lt_one zero_lt_one ⟨by positivity, by linarith [pi_pos]⟩⟩

end ModalityAndWitnesses

end ProbabilityTheory

end
