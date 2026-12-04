module

public import PaperLib.Dynamics.NilfactorGowers.ResidueDecoupling

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Magyar–Stein–Wainger Periodic Sampling Theorem

This module proves the Hilbert-space-valued **Magyar–Stein–Wainger periodic sampling theorem**
(`MeasureTheory.IonescuWainger.exists_periodic_sampling_hilbert_le`, together with the sharp
open-cube variant `exists_periodic_sampling_hilbert_open_le`) for $Q^{-1}$-periodic multipliers
($Q \ge 1$) on $\ell^p(\mathbb{Z}^d)$, $1 \le p < \infty$, with constant depending only on the
dimension $d$ (independent of $p$, $Q$, the Hilbert dimension $M$, the multiplier norm $A$, and
the function $f$).
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace MeasureTheory.IonescuWainger

private lemma norm_exp_two_pi_I_real {d : ℕ} (u v : Fin d → ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : (2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]
    have hmul : (2 * Real.pi * Complex.I : ℂ) * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma norm_exp_neg_two_pi_I_real {d : ℕ} (u v : Fin d → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have hre : (-2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ)).re = 0 := by
    have hsum : (∑ i : Fin d, (u i : ℂ) * (v i : ℂ)) = ((∑ i : Fin d, u i * v i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum]
    have hmul : (-2 * Real.pi * Complex.I : ℂ) * ((∑ i : Fin d, u i * v i : ℝ) : ℂ) =
        ((-2 * Real.pi * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integral_comp_smul_pi {d : ℕ} {c : ℝ} (hc : 0 < c) (g : (Fin d → ℝ) → ℂ) :
    ∫ x : Fin d → ℝ, g (c • x) = ((c ^ d)⁻¹ : ℝ) • ∫ y : Fin d → ℝ, g y := by
  have himg : (fun x : Fin d → ℝ ↦ c • x) '' Set.univ = Set.univ := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨c⁻¹ • y, by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    volume MeasurableSet.univ
    (f := fun x : Fin d → ℝ ↦ c • x)
    (f' := fun _ ↦ c • ContinuousLinearMap.id ℝ (Fin d → ℝ))
    (fun x _ ↦ ((hasFDerivAt_id x).const_smul c).hasFDerivWithinAt)
    (smul_right_injective (Fin d → ℝ) hc.ne').injOn g
  rw [himg, Measure.restrict_univ] at hchg
  have hdet : |(c • ContinuousLinearMap.id ℝ (Fin d → ℝ)).det| = c ^ d := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun, abs_pow,
      abs_of_pos hc]
  simp_rw [hdet] at hchg
  rw [integral_smul] at hchg
  have hinv := congrArg ((c ^ d)⁻¹ • ·) hchg
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero d hc.ne'), one_smul] at hinv
  exact hinv.symm

private lemma eLpNorm_comp_smul_pi {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) {g : (Fin d → ℝ) → E} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x : Fin d → ℝ ↦ g (c • x)) p volume =
      ENNReal.ofReal (c ^ (-(d : ℝ) / p.toReal)) * eLpNorm g p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hmap : Measure.map (fun x : Fin d → ℝ ↦ c • x) volume =
      ENNReal.ofReal ((c⁻¹) ^ d) • (volume : Measure (Fin d → ℝ)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c) hs, smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_smul volume hc.ne' s, Module.finrank_fin_fun,
      abs_of_pos (inv_pos.mpr (pow_pos hc d)), inv_pow]
  have hg_comp : AEStronglyMeasurable (fun x : Fin d → ℝ ↦ g (c • x)) volume :=
    hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hc.ne')
  rw [eLpNorm_eq_eLpNorm' hp0 hpt hg_comp, eLpNorm_eq_eLpNorm' hp0 hpt hg,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  have hlint : ∫⁻ x : Fin d → ℝ, ‖g (c • x)‖ₑ ^ p.toReal =
      ENNReal.ofReal ((c⁻¹) ^ d) * ∫⁻ y : Fin d → ℝ, ‖g y‖ₑ ^ p.toReal := by
    have hac : Measure.map (fun x : Fin d → ℝ ↦ c • x) volume ≪ volume := by
      rw [hmap]; exact Measure.AbsolutelyContinuous.rfl.smul_left _
    have h1 := lintegral_map' ((hg.eNorm.pow_const p.toReal).mono_ac hac)
      (measurable_const_smul c).aemeasurable
    rw [hmap, lintegral_smul_measure] at h1
    exact h1.symm
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hc) d), ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  congr 2
  ring

private lemma contMult_dilate {d : ℕ} {m : (Fin d → ℝ) → ℂ} {Q : ℕ} (hQ : 0 < Q)
    {F : (Fin d → ℝ) → ℂ} (x : Fin d → ℝ) :
    contMult (fun ζ : Fin d → ℝ ↦ m (fun i ↦ ζ i / (Q : ℝ))) F x =
      contMult m (fun y : Fin d → ℝ ↦ F (fun i ↦ y i / (Q : ℝ))) (fun i ↦ (Q : ℝ) * x i) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
  have hQ0C : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hF : ∀ ξ : Fin d → ℝ,
      contFourier (fun y : Fin d → ℝ ↦ F (fun i ↦ y i / (Q : ℝ))) ξ =
        (Q : ℂ) ^ d * contFourier F (fun i ↦ (Q : ℝ) * ξ i) := fun ξ ↦ by
    change ∫ y : Fin d → ℝ, F (fun i ↦ y i / (Q : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) =
      (Q : ℂ) ^ d * ∫ u : Fin d → ℝ, F u *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (u i : ℂ) * (((Q : ℝ) * ξ i : ℝ) : ℂ))
    have hchg := integral_comp_smul_pi (d := d) hQpos
      (fun y : Fin d → ℝ ↦ F (fun i ↦ y i / (Q : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)))
    have h2 : (fun u : Fin d → ℝ ↦ F (fun i ↦ ((Q : ℝ) • u) i / (Q : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((Q : ℝ) • u) i : ℂ) * (ξ i : ℂ))) =
        fun u ↦ F u * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (u i : ℂ) * (((Q : ℝ) * ξ i : ℝ) : ℂ)) := by
      ext u
      simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hQ0]
      congr 3
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [h2] at hchg
    have h3 := congrArg (((Q : ℝ) ^ d) • ·) hchg
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d hQ0), one_smul] at h3
    rw [← h3, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast]
  change ∫ ζ : Fin d → ℝ, m (fun i ↦ ζ i / (Q : ℝ)) * contFourier F ζ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ)) =
    ∫ ξ : Fin d → ℝ, m ξ * contFourier (fun y : Fin d → ℝ ↦ F (fun i ↦ y i / (Q : ℝ))) ξ *
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (((Q : ℝ) * x i : ℝ) : ℂ) * (ξ i : ℂ))
  simp_rw [hF]
  have hchg := integral_comp_smul_pi (d := d) (inv_pos.mpr hQpos)
    (fun ξ : Fin d → ℝ ↦ m ξ * ((Q : ℂ) ^ d * contFourier F (fun i ↦ (Q : ℝ) * ξ i)) *
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (((Q : ℝ) * x i : ℝ) : ℂ) * (ξ i : ℂ)))
  have hrew : (fun ζ : Fin d → ℝ ↦ m ((Q : ℝ)⁻¹ • ζ) *
        ((Q : ℂ) ^ d * contFourier F (fun i ↦ (Q : ℝ) * ((Q : ℝ)⁻¹ • ζ) i)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((Q : ℝ) * x i : ℝ) : ℂ) * (((Q : ℝ)⁻¹ • ζ) i : ℂ))) =
      fun ζ ↦ (Q : ℂ) ^ d * (m (fun i ↦ ζ i / (Q : ℝ)) * contFourier F ζ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ))) := by
    ext ζ
    have h1 : (Q : ℝ)⁻¹ • ζ = fun i ↦ ζ i / (Q : ℝ) := by
      ext i; simp [Pi.smul_apply, div_eq_inv_mul]
    have h2 : (fun i : Fin d ↦ (Q : ℝ) * ((Q : ℝ)⁻¹ • ζ) i) = ζ := by
      ext i; simp [Pi.smul_apply, mul_inv_cancel_left₀ hQ0]
    have h3 : (∑ i : Fin d, (((Q : ℝ) * x i : ℝ) : ℂ) * (((Q : ℝ)⁻¹ • ζ) i : ℂ)) =
        ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; field_simp [hQ0C]
    rw [h2, h3, h1]; ring
  rw [hrew, integral_const_mul, inv_pow, inv_inv, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_natCast] at hchg
  exact mul_left_cancel₀ (pow_ne_zero d hQ0C) hchg

/-! ### 2×-Dilated Reproducing Kernel for Open Half-Unit Cube `(-1/2, 1/2)^d` -/

private noncomputable def stdKernel2 (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (2 : ℂ) ^ d * stdKernel d ((2 : ℝ) • x)

private lemma continuous_stdKernel2 (d : ℕ) : Continuous (stdKernel2 d) :=
  continuous_const.mul ((continuous_stdKernel d).comp (continuous_const_smul 2))

private lemma continuous_stdKernel2_sub {d : ℕ} (a : Fin d → ℝ) :
    Continuous fun x : Fin d → ℝ ↦ stdKernel2 d (fun i ↦ x i - a i) :=
  (continuous_stdKernel2 d).comp (continuous_pi fun i ↦ (continuous_apply i).sub continuous_const)

private lemma continuous_stdKernel2_const_sub {d : ℕ} (b : Fin d → ℝ) :
    Continuous fun u : Fin d → ℝ ↦ stdKernel2 d (fun i ↦ b i - u i) :=
  (continuous_stdKernel2 d).comp (continuous_pi fun i ↦ continuous_const.sub (continuous_apply i))

private lemma integrable_stdKernel2 (d : ℕ) : Integrable (stdKernel2 d) volume :=
  ((integrable_stdKernel d).comp_smul (by norm_num : (2 : ℝ) ≠ 0)).const_mul _

private lemma contFourier_stdKernel2 {d : ℕ} (ξ : Fin d → ℝ) :
    contFourier (stdKernel2 d) ξ = ∏ i : Fin d, stdBump1D (ξ i / 2) := by
  change ∫ x : Fin d → ℝ, (2 : ℂ) ^ d * stdKernel d ((2 : ℝ) • x) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = _
  have hrew : (fun x : Fin d → ℝ ↦ (2 : ℂ) ^ d * stdKernel d ((2 : ℝ) • x) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun x ↦ (2 : ℂ) ^ d * (stdKernel d ((2 : ℝ) • x) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((2 : ℝ) • x) i : ℂ) * ((ξ i / 2 : ℝ) : ℂ))) := by
    ext x; rw [mul_assoc]
    have hsum : (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        ∑ i : Fin d, (((2 : ℝ) • x) i : ℂ) * ((ξ i / 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsum]
  rw [hrew, integral_const_mul,
    integral_comp_smul_pi (d := d) (by norm_num : (0 : ℝ) < 2)
      (fun y : Fin d → ℝ ↦ stdKernel d y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * ((ξ i / 2 : ℝ) : ℂ))),
    Complex.real_smul, ← mul_assoc]
  have hcancel : (2 : ℂ) ^ d * (((((2 : ℝ) ^ d)⁻¹ : ℝ) : ℂ)) = 1 := by
    push_cast; exact mul_inv_cancel₀ (pow_ne_zero d two_ne_zero)
  rw [hcancel, one_mul]
  exact contFourier_stdKernel (fun i ↦ ξ i / 2)

private lemma contFourier_stdKernel2_eq_one {d : ℕ} {ξ : Fin d → ℝ}
    (hξ : ξ ∈ symmCube d (1 / 2)) : contFourier (stdKernel2 d) ξ = 1 := by
  rw [contFourier_stdKernel2]
  refine Finset.prod_eq_one fun i _ ↦ stdBump1D_eq_one ?_
  have hi := abs_le.mpr (hξ i (Set.mem_univ i))
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma lintegral_enorm_stdKernel2 {d : ℕ} (b : Fin d → ℝ) :
    ∫⁻ u : Fin d → ℝ, ‖stdKernel2 d (b - u)‖ₑ = ENNReal.ofReal (stdKernel1DL1 ^ d) := by
  have htrans : ∫⁻ u : Fin d → ℝ, ‖stdKernel2 d (b - u)‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖stdKernel2 d y‖ₑ :=
    MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun y ↦ ‖stdKernel2 d y‖ₑ) b
  rw [htrans]
  have hlp := eLpNorm_comp_smul_pi (d := d) (p := 1) one_ne_zero ENNReal.one_ne_top
    (by norm_num : (0 : ℝ) < 2) (continuous_stdKernel d).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x : Fin d → ℝ ↦ stdKernel d ((2 : ℝ) • x)) volume :=
    ((continuous_stdKernel d).comp (continuous_const_smul 2)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm2,
    eLpNorm_one_eq_lintegral_eNorm (continuous_stdKernel d).aestronglyMeasurable] at hlp
  have h0 : ∫⁻ y : Fin d → ℝ, ‖stdKernel d y‖ₑ = ENNReal.ofReal (stdKernel1DL1 ^ d) := by
    have h := lintegral_enorm_stdKernel (d := d) 0
    have hneg : ∫⁻ u : Fin d → ℝ, ‖stdKernel d (0 - u)‖ₑ =
        ∫⁻ y : Fin d → ℝ, ‖stdKernel d y‖ₑ :=
      MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure (Fin d → ℝ)))
        (fun y ↦ ‖stdKernel d y‖ₑ) 0
    rw [← hneg, h]
  have hnorm : ∀ y : Fin d → ℝ,
      ‖stdKernel2 d y‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ d) * ‖stdKernel d ((2 : ℝ) • y)‖ₑ := fun y ↦ by
    unfold stdKernel2
    rw [eNorm_mul, ← ofReal_norm, norm_pow, Complex.norm_ofNat]
  simp_rw [hnorm]
  have hmeas2 : AEMeasurable (fun y : Fin d → ℝ ↦ ‖stdKernel d ((2 : ℝ) • y)‖ₑ) volume :=
    ((continuous_stdKernel d).comp (continuous_const_smul 2)).measurable.eNorm.aemeasurable
  rw [lintegral_const_mul'' _ hmeas2,
    hlp, h0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpow : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ) / (1 : ℝ≥0∞).toReal) = 1 := by
    simp only [ENNReal.toReal_one, div_one, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  rw [hpow, ENNReal.ofReal_one, one_mul]

private lemma lintegral_enorm_stdKernel2_sub_right {d : ℕ} (a : Fin d → ℝ) :
    ∫⁻ x : Fin d → ℝ, ‖stdKernel2 d (fun i ↦ x i - a i)‖ₑ = ENNReal.ofReal (stdKernel1DL1 ^ d) := by
  have htrans : ∫⁻ x : Fin d → ℝ, ‖stdKernel2 d (fun i ↦ x i - a i)‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖stdKernel2 d y‖ₑ :=
    MeasureTheory.lintegral_sub_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun y ↦ ‖stdKernel2 d y‖ₑ) a
  have hneg : ∫⁻ u : Fin d → ℝ, ‖stdKernel2 d (0 - u)‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖stdKernel2 d y‖ₑ :=
    MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun y ↦ ‖stdKernel2 d y‖ₑ) 0
  rw [htrans, ← hneg, lintegral_enorm_stdKernel2 0]

private lemma tsum_enorm_stdKernel2_le {d : ℕ} {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D (u - (n : ℝ))‖ₑ ≤ ENNReal.ofReal C₂) (u : Fin d → ℝ) :
    ∑' n : Fin d → ℤ, ‖stdKernel2 d (fun i ↦ u i - (n i : ℝ))‖ₑ ≤
      ENNReal.ofReal ((2 * C₂) ^ d) := by
  have hnorm : ∀ n : Fin d → ℤ,
      ‖stdKernel2 d (fun i ↦ u i - (n i : ℝ))‖ₑ =
        ENNReal.ofReal ((2 : ℝ) ^ d) *
          ‖stdKernel d (fun i ↦ (2 * u i) - ((2 * n i : ℤ) : ℝ))‖ₑ := fun n ↦ by
    unfold stdKernel2
    rw [eNorm_mul, ← ofReal_norm, norm_pow, Complex.norm_ofNat]
    congr 3; ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  simp_rw [hnorm, ENNReal.tsum_mul_left]
  have hinj : Function.Injective (fun n : Fin d → ℤ ↦ fun i : Fin d ↦ (2 : ℤ) * n i) := by
    intro a b h; ext i; have hi := congr_fun h i; dsimp only at hi; omega
  have hsub : (∑' n : Fin d → ℤ, ‖stdKernel d (fun i ↦ 2 * u i - ((2 * n i : ℤ) : ℝ))‖ₑ) ≤
      ∑' m : Fin d → ℤ, ‖stdKernel d (fun i ↦ 2 * u i - (m i : ℝ))‖ₑ :=
    tsum_comp_le_tsum_of_injective hinj
      (fun m : Fin d → ℤ ↦ ‖stdKernel d (fun i ↦ 2 * u i - (m i : ℝ))‖ₑ)
  calc ENNReal.ofReal ((2 : ℝ) ^ d) *
          ∑' n : Fin d → ℤ, ‖stdKernel d (fun i ↦ 2 * u i - ((2 * n i : ℤ) : ℝ))‖ₑ
      ≤ ENNReal.ofReal ((2 : ℝ) ^ d) *
          ∑' m : Fin d → ℤ, ‖stdKernel d (fun i ↦ 2 * u i - (m i : ℝ))‖ₑ := by gcongr
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (C₂ ^ d) := by
          gcongr; exact tsum_enorm_stdKernel_le hC₂0 hC₂ (fun i ↦ 2 * u i)
    _ = ENNReal.ofReal ((2 * C₂) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]

private lemma tsum_enorm_stdKernel2_sub_le {d : ℕ} {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D ((n : ℝ) - u)‖ₑ ≤ ENNReal.ofReal C₂) (u : Fin d → ℝ) :
    ∑' n : Fin d → ℤ, ‖stdKernel2 d (fun i ↦ (n i : ℝ) - u i)‖ₑ ≤
      ENNReal.ofReal ((2 * C₂) ^ d) := by
  have hnorm : ∀ n : Fin d → ℤ,
      ‖stdKernel2 d (fun i ↦ (n i : ℝ) - u i)‖ₑ =
        ENNReal.ofReal ((2 : ℝ) ^ d) *
          ‖stdKernel d (fun i ↦ ((2 * n i : ℤ) : ℝ) - (2 * u i))‖ₑ := fun n ↦ by
    unfold stdKernel2
    rw [eNorm_mul, ← ofReal_norm, norm_pow, Complex.norm_ofNat]
    congr 3; ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  simp_rw [hnorm, ENNReal.tsum_mul_left]
  have hinj : Function.Injective (fun n : Fin d → ℤ ↦ fun i : Fin d ↦ (2 : ℤ) * n i) := by
    intro a b h; ext i; have hi := congr_fun h i; dsimp only at hi; omega
  have hsub : (∑' n : Fin d → ℤ, ‖stdKernel d (fun i ↦ ((2 * n i : ℤ) : ℝ) - 2 * u i)‖ₑ) ≤
      ∑' m : Fin d → ℤ, ‖stdKernel d (fun i ↦ (m i : ℝ) - 2 * u i)‖ₑ :=
    tsum_comp_le_tsum_of_injective hinj
      (fun m : Fin d → ℤ ↦ ‖stdKernel d (fun i ↦ (m i : ℝ) - 2 * u i)‖ₑ)
  calc ENNReal.ofReal ((2 : ℝ) ^ d) *
          ∑' n : Fin d → ℤ, ‖stdKernel d (fun i ↦ ((2 * n i : ℤ) : ℝ) - 2 * u i)‖ₑ
      ≤ ENNReal.ofReal ((2 : ℝ) ^ d) *
          ∑' m : Fin d → ℤ, ‖stdKernel d (fun i ↦ (m i : ℝ) - 2 * u i)‖ₑ := by gcongr
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal (C₂ ^ d) := by
          gcongr; exact tsum_enorm_stdKernel_sub_le hC₂0 hC₂ (fun i ↦ 2 * u i)
    _ = ENNReal.ofReal ((2 * C₂) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]

private lemma contFourierInv_reproduce_half {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh : Integrable h volume) (hsupp : ∀ ξ, ξ ∉ symmCube d (1 / 2) → h ξ = 0)
    (x : Fin d → ℝ) :
    contFourierInv h x = ∫ y : Fin d → ℝ, contFourierInv h (x - y) * stdKernel2 d y := by
  let h₂ : (Fin d → ℝ) → ℂ := fun η ↦ (2 : ℂ) ^ d * h ((2 : ℝ) • η)
  have hh₂ : Integrable h₂ volume :=
    (hh.comp_smul (by norm_num : (2 : ℝ) ≠ 0)).const_mul _
  have hsupp₂ : ∀ η, η ∉ symmCube d (1 / 4) → h₂ η = 0 := fun η hη ↦ by
    have hnot : (2 : ℝ) • η ∉ symmCube d (1 / 2) := fun hmem ↦ hη fun i _ ↦ by
      have hi := hmem i (Set.mem_univ i)
      simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hi ⊢
      constructor <;> linarith
    simp [h₂, hsupp _ hnot]
  have hcf₂ : ∀ z : Fin d → ℝ, contFourierInv h₂ ((2 : ℝ) • z) = contFourierInv h z := fun z ↦ by
    change ∫ η : Fin d → ℝ, (2 : ℂ) ^ d * h ((2 : ℝ) • η) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (((2 : ℝ) • z) i : ℂ) * (η i : ℂ)) =
      ∫ ξ : Fin d → ℝ, h ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (z i : ℂ) * (ξ i : ℂ))
    have hrew : (fun η : Fin d → ℝ ↦ (2 : ℂ) ^ d * h ((2 : ℝ) • η) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (((2 : ℝ) • z) i : ℂ) * (η i : ℂ))) =
        fun η ↦ (2 : ℂ) ^ d * (h ((2 : ℝ) • η) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (z i : ℂ) * (((2 : ℝ) • η) i : ℂ))) := by
      ext η; rw [mul_assoc]
      have hsum : (∑ i : Fin d, (((2 : ℝ) • z) i : ℂ) * (η i : ℂ)) =
          ∑ i : Fin d, (z i : ℂ) * (((2 : ℝ) • η) i : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hsum]
    rw [hrew, integral_const_mul,
      integral_comp_smul_pi (d := d) (by norm_num : (0 : ℝ) < 2)
        (fun ξ : Fin d → ℝ ↦ h ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (z i : ℂ) * (ξ i : ℂ))),
      Complex.real_smul, ← mul_assoc]
    have hcancel : (2 : ℂ) ^ d * (((((2 : ℝ) ^ d)⁻¹ : ℝ) : ℂ)) = 1 := by
      push_cast; exact mul_inv_cancel₀ (pow_ne_zero d two_ne_zero)
    rw [hcancel, one_mul]
  have hrep := contFourierInv_reproduce hh₂ hsupp₂ ((2 : ℝ) • x)
  rw [hcf₂ x] at hrep
  rw [hrep]
  have hchg := integral_comp_smul_pi (d := d) (by norm_num : (0 : ℝ) < 2)
    (fun w : Fin d → ℝ ↦ contFourierInv h₂ ((2 : ℝ) • x - w) * stdKernel d w)
  have hinv := congrArg (((2 : ℝ) ^ d) • ·) hchg
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d (by norm_num)), one_smul] at hinv
  rw [← hinv, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hsub : (2 : ℝ) • x - (2 : ℝ) • y = (2 : ℝ) • (x - y) := (smul_sub (2 : ℝ) x y).symm
  rw [hsub, hcf₂ (x - y)]
  unfold stdKernel2
  ring

private lemma sqrt_sum_sq_le_integral {d M : ℕ} {g : Fin M → (Fin d → ℝ) → ℂ}
    {K : (Fin d → ℝ) → ℂ} {b : Fin d → ℝ}
    (hg_int : ∀ k : Fin M, Integrable (fun u : Fin d → ℝ ↦ g k u * K (b - u)) volume)
    (hrep : ∀ k : Fin M, g k b = ∫ u : Fin d → ℝ, g k u * K (b - u))
    (hG_int : Integrable (fun u : Fin d → ℝ ↦
      Real.sqrt (∑ k : Fin M, ‖g k u‖ ^ 2) * ‖K (b - u)‖) volume) :
    Real.sqrt (∑ k : Fin M, ‖g k b‖ ^ 2) ≤
      ∫ u : Fin d → ℝ, Real.sqrt (∑ k : Fin M, ‖g k u‖ ^ 2) * ‖K (b - u)‖ := by
  set R : ℝ := Real.sqrt (∑ k : Fin M, ‖g k b‖ ^ 2)
  by_cases hR : R = 0
  · rw [hR]
    exact integral_nonneg fun u ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    let v : Fin M → ℂ := fun k ↦ starRingEnd ℂ (g k b) / (R : ℂ)
    have hv_norm : ∑ k : Fin M, ‖v k‖ ^ 2 = 1 := by
      have hsq : R ^ 2 = ∑ k : Fin M, ‖g k b‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hterm : ∀ k : Fin M, ‖v k‖ ^ 2 = ‖g k b‖ ^ 2 / R ^ 2 := fun k ↦ by
        simp only [v, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
          div_pow]
      simp_rw [hterm, ← Finset.sum_div, ← hsq]
      exact div_self (pow_ne_zero 2 hRpos.ne')
    have hEqR : (R : ℂ) = ∑ k : Fin M, v k * g k b := by
      have hsq : R ^ 2 = ∑ k : Fin M, ‖g k b‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hterm : ∀ k : Fin M,
          v k * g k b = ((‖g k b‖ ^ 2 : ℝ) : ℂ) / (R : ℂ) := fun k ↦ by
        simp only [v, div_mul_eq_mul_div]
        congr 1
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hterm, ← Finset.sum_div, ← Complex.ofReal_sum, ← hsq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hRpos.ne')]
    have hR_le : R ≤ ‖∫ u : Fin d → ℝ, (∑ k : Fin M, v k * g k u) * K (b - u)‖ := by
      have hint : (∑ k : Fin M, v k * g k b) =
          ∫ u : Fin d → ℝ, (∑ k : Fin M, v k * g k u) * K (b - u) := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (hg_int k).const_mul (v k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, hrep k]
      rw [← hint, ← hEqR, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    refine hR_le.trans ((norm_integral_le_integral_norm _).trans ?_)
    have hint_lhs : Integrable (fun u : Fin d → ℝ ↦
        ‖(∑ k : Fin M, v k * g k u) * K (b - u)‖) volume := by
      have h1 : Integrable (fun u : Fin d → ℝ ↦
          ∑ k : Fin M, v k * (g k u * K (b - u))) volume :=
        integrable_finsetSum Finset.univ fun k _ ↦ (hg_int k).const_mul (v k)
      exact h1.norm.congr (ae_of_all _ fun u ↦ by simp [Finset.sum_mul, mul_assoc])
    refine integral_mono hint_lhs hG_int fun u ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hcs : ‖∑ k : Fin M, v k * g k u‖ ≤
        Real.sqrt (∑ k : Fin M, ‖v k‖ ^ 2) * Real.sqrt (∑ k : Fin M, ‖g k u‖ ^ 2) := by
      have h1 : ‖∑ k : Fin M, v k * g k u‖ ≤ ∑ k : Fin M, ‖v k‖ * ‖g k u‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
      exact h1.trans
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖v k‖) (fun k ↦ ‖g k u‖))
    rw [hv_norm, Real.sqrt_one, one_mul] at hcs
    exact hcs

private lemma lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f w : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hw : AEMeasurable w μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x * w x ∂μ) ^ p ≤
      (∫⁻ x, w x ∂μ) ^ (p - 1) * ∫⁻ x, f x ^ p * w x ∂μ := by
  by_cases hp1 : p = 1
  · subst hp1
    simp
  · have hplt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    let q : ℝ := p / (p - 1)
    have hconj : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hplt, ?_⟩
      have hp0 : p ≠ 0 := by linarith
      have hp1' : p - 1 ≠ 0 := by linarith
      simp only [q]
      field_simp [hp0, hp1']
      ring
    have hfac : ∀ x, f x * w x = (f x * w x ^ (1 / p)) * (w x ^ (1 / q)) := fun x ↦ by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := w x) (1 / p) (1 / q)
        (by positivity) (by positivity), one_div, one_div, hconj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    simp_rw [hfac]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (hf.mul (hw.pow_const (1 / p))) (hw.pow_const (1 / q))
    have hpow := ENNReal.rpow_le_rpow hhold (by linarith : 0 ≤ p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one] at hpow
    have hdiv : 1 / q * p = p - 1 := by
      have hp0 : p ≠ 0 := by linarith
      have hp1' : p - 1 ≠ 0 := by linarith
      simp only [q]; field_simp [hp0, hp1']
    rw [hdiv] at hpow
    simp only [Pi.mul_apply] at hpow
    have h1 : (fun x ↦ (f x * w x ^ (1 / p)) ^ p) = fun x ↦ f x ^ p * w x := by
      ext x
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
    have h2 : (fun x ↦ (w x ^ (1 / q)) ^ q) = w := by
      ext x
      have hq0 : q ≠ 0 := hconj.symm.ne_zero
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one]
    rw [h1, h2, mul_comm] at hpow
    exact hpow

private lemma synthesis_fourier {d : ℕ} {fr : (Fin d → ℤ) → ℂ}
    (hfr : (Function.support fr).Finite) (ζ : Fin d → ℝ) :
    contFourier (fun x : Fin d → ℝ ↦
        ∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))) ζ =
      discFourier fr ζ * contFourier (stdKernel2 d) ζ := by
  let Sr := hfr.toFinset
  change ∫ x : Fin d → ℝ,
      (∑ a ∈ Sr, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ)) = _
  have hterm : ∀ a ∈ Sr,
      Integrable (fun x : Fin d → ℝ ↦
        fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ))) volume := fun a _ ↦ by
    have hint : Integrable (fun x : Fin d → ℝ ↦
        ‖fr a‖ * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖) volume :=
      ((integrable_stdKernel2 d).comp_sub_right (fun i ↦ (a i : ℝ))).norm.const_mul _
    refine hint.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have h1 := continuous_stdKernel2_sub (fun i ↦ (a i : ℝ))
      exact (by fun_prop : Continuous fun x : Fin d → ℝ ↦
        fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_exp_neg_two_pi_I_real x ζ, mul_one]
  simp_rw [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum Sr hterm,
    discFourier_eq_sum (fun x hx ↦ hfr.mem_toFinset.mpr hx), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have htrans := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun y : Fin d → ℝ ↦ fr a * stdKernel2 d y *
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((y i + (a i : ℝ) : ℝ) : ℂ) * (ζ i : ℂ)))
    (fun i ↦ -(a i : ℝ))
  have hL : (∫ x : Fin d → ℝ, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ζ i : ℂ))) =
      ∫ y : Fin d → ℝ, fr a * stdKernel2 d y *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((y i + (a i : ℝ) : ℝ) : ℂ) * (ζ i : ℂ)) := by
    rw [← htrans]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h1 : x + (fun i : Fin d ↦ -(a i : ℝ)) = fun i ↦ x i - (a i : ℝ) := by
      ext i; simp [Pi.add_apply, sub_eq_add_neg]
    dsimp only
    rw [h1]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hL]
  have hrew : (fun y : Fin d → ℝ ↦ fr a * stdKernel2 d y *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((y i + (a i : ℝ) : ℝ) : ℂ) * (ζ i : ℂ))) =
      fun y ↦ (fr a * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ))) *
        (stdKernel2 d y * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (y i : ℂ) * (ζ i : ℂ))) := by
    ext y
    have hexp : Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((y i + (a i : ℝ) : ℝ) : ℂ) * (ζ i : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ζ i : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; simp only [add_mul, Finset.sum_add_distrib]; ring
    rw [hexp]; ring
  rw [hrew, integral_const_mul]
  rfl

private lemma synthesis_integrable_fourier {d : ℕ} {fr : (Fin d → ℤ) → ℂ}
    (hfr : (Function.support fr).Finite) :
    Integrable (contFourier fun x : Fin d → ℝ ↦
        ∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))) volume := by
  have hcomp : IsCompact (symmCube d 1) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hEq : (contFourier fun x : Fin d → ℝ ↦
      ∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))) =
      fun ζ ↦ discFourier fr ζ * ∏ i : Fin d, stdBump1D (ζ i / 2) := by
    ext ζ; rw [synthesis_fourier hfr, contFourier_stdKernel2]
  have hcont_cf : Continuous (contFourier fun x : Fin d → ℝ ↦
      ∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))) := by
    rw [hEq]
    have h1 := continuous_discFourier_of_finite_support hfr
    have h2 := continuous_stdBump1D
    fun_prop
  have hsupp_cf : Function.support (contFourier fun x : Fin d → ℝ ↦
      ∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))) ⊆
      symmCube d 1 := by
    intro ζ hζ
    by_contra hnot
    apply hζ
    rw [hEq]
    dsimp only
    have hex : ∃ i : Fin d, ¬(-(1 : ℝ) ≤ ζ i ∧ ζ i ≤ 1) := by
      by_contra hall; push Not at hall; exact hnot fun i _ ↦ hall i
    obtain ⟨i₀, hi₀⟩ := hex
    have habs : 1 / 2 ≤ |ζ i₀ / 2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rcases le_or_gt (ζ i₀) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; by_contra h; apply hi₀; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hgt]; by_contra h; apply hi₀; exact ⟨by linarith, by linarith⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (stdBump1D_eq_zero habs), mul_zero]
  exact hcont_cf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hcomp hsupp_cf)

private lemma continuous_contMult_of_bdd {d : ℕ} {m F : (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable m volume) (hmb : ∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B)
    (hF : Integrable (contFourier F) volume) : Continuous (contMult m F) := by
  obtain ⟨B, hB⟩ := hmb
  have hint_m : Integrable (fun ξ : Fin d → ℝ ↦ m ξ * contFourier F ξ) volume := by
    refine (hF.norm.const_mul (max B 0)).mono'
      (hm.mul hF.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB ξ).trans (le_max_left _ _)) (norm_nonneg _)
  refine continuous_of_dominated (bound := fun ξ ↦ ‖m ξ * contFourier F ξ‖) ?_ ?_
    hint_m.norm ?_
  · intro x
    have h1 : Continuous fun ξ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by fun_prop
    exact hint_m.aestronglyMeasurable.mul h1.aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun ξ ↦ ?_
    rw [norm_mul, norm_exp_two_pi_I_real x ξ, mul_one]
  · refine ae_of_all _ fun ξ ↦ ?_; fun_prop

private lemma contMult_dilated_bound {d Q M : ℕ} {p : ℝ≥0∞} {A : ℝ≥0}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hQ : 0 < Q)
    {m : Fin M → (Fin d → ℝ) → ℂ}
    (hm : ∀ k : Fin M, AEStronglyMeasurable (m k) volume)
    (hmb : ∀ k : Fin M, ∃ B : ℝ, ∀ ξ, ‖m k ξ‖ ≤ B)
    (hcont : ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
      Integrable (contFourier F) volume →
      eLpNorm (fun x : Fin d → ℝ ↦
          Real.sqrt (∑ k : Fin M, ‖contMult (m k) F x‖ ^ 2)) p volume ≤
        A * eLpNorm F p volume)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) (hF_int : Integrable F volume)
    (hF_fourier_int : Integrable (contFourier F) volume) :
    eLpNorm (fun x : Fin d → ℝ ↦
        Real.sqrt (∑ k : Fin M,
          ‖contMult (fun ζ : Fin d → ℝ ↦ m k (fun i ↦ ζ i / (Q : ℝ))) F x‖ ^ 2)) p volume ≤
      A * eLpNorm F p volume := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
  let G : (Fin d → ℝ) → ℂ := fun y ↦ F (fun i ↦ y i / (Q : ℝ))
  have hG_cont : Continuous G := by
    change Continuous fun y : Fin d → ℝ ↦ F (fun i ↦ y i / (Q : ℝ))
    fun_prop
  have hG_int : Integrable G volume := by
    have h := hF_int.comp_smul (inv_ne_zero hQ0)
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    change F ((Q : ℝ)⁻¹ • y) = F (fun i ↦ y i / (Q : ℝ))
    congr 1; ext i; simp [Pi.smul_apply, div_eq_inv_mul]
  have hG_fourier_int : Integrable (contFourier G) volume := by
    have hEq : contFourier G = fun ξ ↦ (Q : ℂ) ^ d * contFourier F ((Q : ℝ) • ξ) := by
      ext ξ
      have h1 := integral_comp_smul_pi (d := d) hQpos
        (fun y : Fin d → ℝ ↦ G y *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)))
      have h2 : (fun u : Fin d → ℝ ↦ G ((Q : ℝ) • u) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, (((Q : ℝ) • u) i : ℂ) * (ξ i : ℂ))) =
          fun u ↦ F u * Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (u i : ℂ) * (((Q : ℝ) • ξ) i : ℂ)) := by
        ext u
        have hGu : G ((Q : ℝ) • u) = F u := by
          change F (fun i ↦ ((Q : ℝ) • u) i / (Q : ℝ)) = F u
          congr 1; ext i; simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hQ0]
        rw [hGu]; congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [h2] at h1
      have h3 := congrArg (((Q : ℝ) ^ d) • ·) h1
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d hQ0), one_smul] at h3
      change ∫ y : Fin d → ℝ, G y *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) =
        (Q : ℂ) ^ d * ∫ u : Fin d → ℝ, F u *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (((Q : ℝ) • ξ) i : ℂ))
      rw [← h3, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hEq]
    exact (hF_fourier_int.comp_smul hQ0).const_mul _
  have hG_bound := hcont G hG_cont hG_int hG_fourier_int
  have hvec_dil : (fun x : Fin d → ℝ ↦
      Real.sqrt (∑ k : Fin M,
        ‖contMult (fun ζ : Fin d → ℝ ↦ m k (fun i ↦ ζ i / (Q : ℝ))) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) G ((Q : ℝ) • x)‖ ^ 2) := by
    ext x
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := contMult_dilate (m := m k) hQ (F := F) x
    rw [h]
    rfl
  have hcont_mG : ∀ k : Fin M, Continuous (contMult (m k) G) :=
    fun k ↦ continuous_contMult_of_bdd (hm k) (hmb k) hG_fourier_int
  have hmeas_vecG : AEStronglyMeasurable
      (fun y : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) G y‖ ^ 2)) volume := by
    have hcont_v : Continuous fun y : Fin d → ℝ ↦
        Real.sqrt (∑ k : Fin M, ‖contMult (m k) G y‖ ^ 2) := by
      have := hcont_mG; fun_prop
    exact hcont_v.aestronglyMeasurable
  rw [hvec_dil, eLpNorm_comp_smul_pi hp0 hpt hQpos hmeas_vecG]
  have hG_lp : eLpNorm G p volume =
      ENNReal.ofReal ((Q : ℝ) ^ ((d : ℝ) / p.toReal)) * eLpNorm F p volume := by
    have hG_eq : G = fun y ↦ F ((Q : ℝ)⁻¹ • y) := by
      ext y; change F (fun i ↦ y i / (Q : ℝ)) = F ((Q : ℝ)⁻¹ • y)
      congr 1; ext i; simp [Pi.smul_apply, div_eq_inv_mul]
    rw [hG_eq, eLpNorm_comp_smul_pi hp0 hpt (inv_pos.mpr hQpos) hF_cont.aestronglyMeasurable]
    congr 2
    rw [Real.inv_rpow hQpos.le, ← Real.rpow_neg hQpos.le]
    congr 1; ring
  calc ENNReal.ofReal ((Q : ℝ) ^ (-(d : ℝ) / p.toReal)) *
          eLpNorm (fun y : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) G y‖ ^ 2))
            p volume
      ≤ ENNReal.ofReal ((Q : ℝ) ^ (-(d : ℝ) / p.toReal)) * (A * eLpNorm G p volume) := by gcongr
    _ = (A : ℝ≥0∞) * (ENNReal.ofReal ((Q : ℝ) ^ (-(d : ℝ) / p.toReal)) *
          ENNReal.ofReal ((Q : ℝ) ^ ((d : ℝ) / p.toReal))) * eLpNorm F p volume := by
        rw [hG_lp]; ring
    _ = A * eLpNorm F p volume := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hQpos.le _),
          ← Real.rpow_add hQpos, neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one,
          mul_one]

private lemma synthesis_lp_le {d : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {C₁ C₂' : ℝ} (hC₁_ge : stdKernel1DL1 ≤ C₁) {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂_ge : 2 * C₂ ≤ C₂')
    (hC₂_left : ∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D (u - (n : ℝ))‖ₑ ≤ ENNReal.ofReal C₂)
    {fr : (Fin d → ℤ) → ℂ} (hfr : (Function.support fr).Finite) :
    ∫⁻ x : Fin d → ℝ,
        ‖∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ^ p ≤
      ENNReal.ofReal (C₂' ^ d) ^ (p - 1) * ENNReal.ofReal (C₁ ^ d) *
        ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p := by
  have hp_pos : 0 < p := by linarith
  have hpt_F : ∀ x : Fin d → ℝ,
      ‖∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ^ p ≤
        ENNReal.ofReal (C₂' ^ d) ^ (p - 1) *
          ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ := fun x ↦ by
    have htri : ‖∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ≤
        ∑' a : Fin d → ℤ, ‖fr a‖ₑ * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ := by
      have h1 : ‖∑ a ∈ hfr.toFinset, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ≤
          ∑ a ∈ hfr.toFinset, ‖fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ :=
        eNorm_sum_le _ _
      refine h1.trans ?_
      simp_rw [eNorm_mul]
      exact CompleteLattice.summable.sum_le_tsum hfr.toFinset fun _ _ ↦ bot_le
    refine (ENNReal.rpow_le_rpow htri hp_pos.le).trans ?_
    have hcount :
        (∑' a : Fin d → ℤ, ‖fr a‖ₑ * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ) =
        ∫⁻ a : Fin d → ℤ, ‖fr a‖ₑ * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ∂Measure.count :=
      (lintegral_count _).symm
    rw [hcount]
    have hm1 : AEMeasurable (fun a : Fin d → ℤ ↦ ‖fr a‖ₑ) Measure.count :=
      Measurable.of_discrete.aemeasurable
    have hm2 : AEMeasurable (fun a : Fin d → ℤ ↦
        ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ) Measure.count :=
      Measurable.of_discrete.aemeasurable
    refine (lintegral_mul_rpow_le hm1 hm2 hp1).trans ?_
    rw [lintegral_count, lintegral_count]
    have hts : ∑' a : Fin d → ℤ, ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ≤
        ENNReal.ofReal (C₂' ^ d) :=
      (tsum_enorm_stdKernel2_le hC₂0 hC₂_left x).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) hC₂_ge d))
    gcongr
  refine (lintegral_mono hpt_F).trans ?_
  have hmeas_term : ∀ a : Fin d → ℤ,
      AEMeasurable (fun x : Fin d → ℝ ↦
        ‖fr a‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ) volume := fun a ↦
    (measurable_const.mul
      (continuous_stdKernel2_sub (fun i ↦ (a i : ℝ))).measurable.eNorm).aemeasurable
  rw [lintegral_const_mul'' _ (AEMeasurable.tsum hmeas_term), mul_assoc]
  have hswap : ∫⁻ x : Fin d → ℝ,
        ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ≤
      ENNReal.ofReal (C₁ ^ d) * ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p := by
    rw [lintegral_tsum hmeas_term]
    have hterm : ∀ a : Fin d → ℤ,
        ∫⁻ x : Fin d → ℝ, ‖fr a‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ x i - (a i : ℝ))‖ₑ ≤
        ENNReal.ofReal (C₁ ^ d) * ‖fr a‖ₑ ^ p := fun a ↦ by
      rw [lintegral_const_mul _
        (continuous_stdKernel2_sub (fun i ↦ (a i : ℝ))).measurable.eNorm,
        lintegral_enorm_stdKernel2_sub_right (fun i ↦ (a i : ℝ)), mul_comm]
      have hle := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ stdKernel1DL1_nonneg hC₁_ge d)
      gcongr
    refine (Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable).trans ?_
    rw [ENNReal.tsum_mul_left]
  gcongr

private lemma sampling_lp_le {d M : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {C₁ C₂' : ℝ} (hC₁_ge : stdKernel1DL1 ≤ C₁) {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂_ge : 2 * C₂ ≤ C₂')
    (hC₂_right : ∀ u : ℝ, ∑' n : ℤ, ‖stdKernel1D ((n : ℝ) - u)‖ₑ ≤ ENNReal.ofReal C₂)
    {mQ : Fin M → (Fin d → ℝ) → ℂ} {F : (Fin d → ℝ) → ℂ}
    (hmQ_meas : ∀ k : Fin M, AEStronglyMeasurable (mQ k) volume)
    (hmQ_bdd : ∀ k : Fin M, ∃ B : ℝ, ∀ ζ, ‖mQ k ζ‖ ≤ B)
    (hmQ_supp : ∀ k : Fin M, ∀ ζ, ζ ∉ symmCube d (1 / 2) → mQ k ζ = 0)
    (hF_fourier_int : Integrable (contFourier F) volume) :
    ∑' b : Fin d → ℤ,
        ‖Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F (fun i ↦ (b i : ℝ))‖ ^ 2)‖ₑ ^ p ≤
      ENNReal.ofReal (C₁ ^ d) ^ (p - 1) * ENNReal.ofReal (C₂' ^ d) *
        ∫⁻ u : Fin d → ℝ, ‖Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F u‖ ^ 2)‖ₑ ^ p := by
  have hp_pos : 0 < p := by linarith
  let V : (Fin d → ℝ) → ℝ := fun u ↦ Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F u‖ ^ 2)
  have hcont_mQF : ∀ k : Fin M, Continuous (contMult (mQ k) F) :=
    fun k ↦ continuous_contMult_of_bdd (hmQ_meas k) (hmQ_bdd k) hF_fourier_int
  have hV_cont : Continuous V := by
    change Continuous fun u : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F u‖ ^ 2)
    have := hcont_mQF; fun_prop
  have hV_bdd : ∃ MV : ℝ, ∀ u : Fin d → ℝ, V u ≤ MV := by
    have hk_bdd : ∀ k : Fin M, ∃ Bk : ℝ,
        ∀ u : Fin d → ℝ, ‖contMult (mQ k) F u‖ ≤ Bk := fun k ↦ by
      obtain ⟨B, hB⟩ := hmQ_bdd k
      refine ⟨max B 0 * ∫ ζ : Fin d → ℝ, ‖contFourier F ζ‖, fun u ↦ ?_⟩
      change ‖∫ ζ : Fin d → ℝ, mQ k ζ * contFourier F ζ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (u i : ℂ) * (ζ i : ℂ))‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      have hint_lhs : Integrable (fun ζ : Fin d → ℝ ↦
          ‖mQ k ζ * contFourier F ζ * Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (u i : ℂ) * (ζ i : ℂ))‖) volume := by
        refine (hF_fourier_int.norm.const_mul (max B 0)).mono' ?_ (ae_of_all _ fun ζ ↦ ?_)
        · have h1 : Continuous fun ζ : Fin d → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (u i : ℂ) * (ζ i : ℂ)) := by fun_prop
          exact (((hmQ_meas k).mul hF_fourier_int.aestronglyMeasurable).mul
            h1.aestronglyMeasurable).norm
        · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
            norm_exp_two_pi_I_real u ζ, mul_one]
          exact mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _)
      refine integral_mono hint_lhs (hF_fourier_int.norm.const_mul _) fun ζ ↦ ?_
      rw [norm_mul, norm_mul, norm_exp_two_pi_I_real u ζ, mul_one]
      exact mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _)
    choose Bk hBk using hk_bdd
    refine ⟨Real.sqrt (∑ k : Fin M, (max (Bk k) 0) ^ 2), fun u ↦ Real.sqrt_le_sqrt ?_⟩
    refine Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (norm_nonneg _) ((hBk k u).trans (le_max_left _ _)) 2
  obtain ⟨MV, hMV⟩ := hV_bdd
  have hpt : ∀ b : Fin d → ℤ,
      ‖V (fun i ↦ (b i : ℝ))‖ₑ ≤
        ∫⁻ u : Fin d → ℝ, ‖V u‖ₑ * ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ := fun b ↦ by
    have hrep_b : ∀ k : Fin M, contMult (mQ k) F (fun i ↦ (b i : ℝ)) =
        ∫ u : Fin d → ℝ, contMult (mQ k) F u *
          stdKernel2 d ((fun i ↦ (b i : ℝ)) - u) := fun k ↦ by
      obtain ⟨B, hB⟩ := hmQ_bdd k
      have hint_mk : Integrable (fun ζ : Fin d → ℝ ↦ mQ k ζ * contFourier F ζ) volume := by
        refine (hF_fourier_int.norm.const_mul (max B 0)).mono'
          ((hmQ_meas k).mul hF_fourier_int.aestronglyMeasurable) (ae_of_all _ fun ζ ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _)
      have hsupp_mk : ∀ ζ, ζ ∉ symmCube d (1 / 2) → mQ k ζ * contFourier F ζ = 0 :=
        fun ζ hζ ↦ by rw [hmQ_supp k ζ hζ, zero_mul]
      have hrepr := contFourierInv_reproduce_half hint_mk hsupp_mk (fun i ↦ (b i : ℝ))
      have hsub : ∫ y : Fin d → ℝ,
            contMult (mQ k) F ((fun i ↦ (b i : ℝ)) - y) * stdKernel2 d y =
          ∫ u : Fin d → ℝ,
            contMult (mQ k) F u * stdKernel2 d ((fun i ↦ (b i : ℝ)) - u) := by
        have h := MeasureTheory.integral_sub_left_eq_self
          (fun u : Fin d → ℝ ↦ contMult (mQ k) F u * stdKernel2 d ((fun i ↦ (b i : ℝ)) - u))
          volume (fun i ↦ (b i : ℝ))
        simpa [sub_sub_cancel] using h
      exact hrepr.trans hsub
    have hint_V : Integrable (fun u : Fin d → ℝ ↦
        V u * ‖stdKernel2 d ((fun i ↦ (b i : ℝ)) - u)‖) volume := by
      have hK_int : Integrable (fun u : Fin d → ℝ ↦
          ‖stdKernel2 d ((fun i ↦ (b i : ℝ)) - u)‖) volume :=
        (integrable_stdKernel2 d).norm.comp_sub_left (fun i ↦ (b i : ℝ))
      refine (hK_int.const_mul (max MV 0)).mono'
        (hV_cont.aestronglyMeasurable.mul hK_int.aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right ((hMV u).trans (le_max_left _ _)) (norm_nonneg _)
    have hint_k : ∀ k : Fin M, Integrable (fun u : Fin d → ℝ ↦
        contMult (mQ k) F u * stdKernel2 d ((fun i ↦ (b i : ℝ)) - u)) volume := fun k ↦ by
      refine hint_V.mono' ?_ (ae_of_all _ fun u ↦ ?_)
      · exact ((hcont_mQF k).mul
          (continuous_stdKernel2_const_sub (fun i ↦ (b i : ℝ)))).aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsq : ‖contMult (mQ k) F u‖ ^ 2 ≤ ∑ j : Fin M, ‖contMult (mQ j) F u‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ ‖contMult (mQ j) F u‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
        calc ‖contMult (mQ k) F u‖ = Real.sqrt (‖contMult (mQ k) F u‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ V u := Real.sqrt_le_sqrt hsq
    have hreal_le := sqrt_sum_sq_le_integral hint_k hrep_b hint_V
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_V
      (ae_of_all _ fun u ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    refine lintegral_mono fun u ↦ ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ofReal_norm, ofReal_norm]
    rfl
  have h1 : ∀ b : Fin d → ℤ,
      ‖V (fun i ↦ (b i : ℝ))‖ₑ ^ p ≤
        ENNReal.ofReal (C₁ ^ d) ^ (p - 1) *
          ∫⁻ u : Fin d → ℝ, ‖V u‖ₑ ^ p *
            ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ := fun b ↦ by
    refine (ENNReal.rpow_le_rpow (hpt b) hp_pos.le).trans ?_
    have hK_meas : AEMeasurable
        (fun u : Fin d → ℝ ↦ ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ) volume :=
      (continuous_stdKernel2_const_sub (fun i ↦ (b i : ℝ))).measurable.eNorm.aemeasurable
    refine (lintegral_mul_rpow_le hV_cont.measurable.eNorm.aemeasurable hK_meas hp1).trans ?_
    have hK_eq : ∫⁻ u : Fin d → ℝ, ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ =
        ENNReal.ofReal (stdKernel1DL1 ^ d) := lintegral_enorm_stdKernel2 (fun i ↦ (b i : ℝ))
    rw [hK_eq]
    have hC1_le : ENNReal.ofReal (stdKernel1DL1 ^ d) ≤ ENNReal.ofReal (C₁ ^ d) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ stdKernel1DL1_nonneg hC₁_ge d)
    gcongr
  refine (Summable.tsum_le_tsum h1 CompleteLattice.summable CompleteLattice.summable).trans ?_
  have hmeas_b : ∀ b : Fin d → ℤ, AEMeasurable (fun u : Fin d → ℝ ↦
      ‖V u‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ) volume := fun b ↦
    ((hV_cont.measurable.eNorm.pow_const p).mul
      (continuous_stdKernel2_const_sub (fun i ↦ (b i : ℝ))).measurable.eNorm).aemeasurable
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum hmeas_b, mul_assoc]
  have hpull : ∀ u : Fin d → ℝ,
      (∑' b : Fin d → ℤ, ‖V u‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ) ≤
        ENNReal.ofReal (C₂' ^ d) * ‖V u‖ₑ ^ p := fun u ↦ by
    rw [ENNReal.tsum_mul_left, mul_comm]
    have hts : ∑' b : Fin d → ℤ, ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ ≤
        ENNReal.ofReal (C₂' ^ d) :=
      (tsum_enorm_stdKernel2_sub_le hC₂0 hC₂_right u).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) hC₂_ge d))
    gcongr
  have hint_pull : ∫⁻ u : Fin d → ℝ,
        ∑' b : Fin d → ℤ, ‖V u‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ ≤
      ENNReal.ofReal (C₂' ^ d) * ∫⁻ u : Fin d → ℝ, ‖V u‖ₑ ^ p := by
    calc ∫⁻ u : Fin d → ℝ,
            ∑' b : Fin d → ℤ, ‖V u‖ₑ ^ p * ‖stdKernel2 d (fun i ↦ (b i : ℝ) - u i)‖ₑ
        ≤ ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (C₂' ^ d) * ‖V u‖ₑ ^ p := lintegral_mono hpull
      _ = ENNReal.ofReal (C₂' ^ d) * ∫⁻ u : Fin d → ℝ, ‖V u‖ₑ ^ p :=
          lintegral_const_mul _ (hV_cont.measurable.eNorm.pow_const p)
  gcongr

/-- **Magyar–Stein–Wainger periodic sampling theorem** (Hilbert-valued, sharp open cube).
Same statement as `exists_periodic_sampling_hilbert_le`, allowing support in the full open cube
`(-1/(2Q), 1/(2Q))^d`. -/
public theorem exists_periodic_sampling_hilbert_open_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ {Q : ℕ}, 0 < Q →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
        (∀ k : Fin M, AEStronglyMeasurable (m k) volume) →
        (∀ k : Fin M, ∃ B : ℝ, ∀ ξ, ‖m k ξ‖ ≤ B) →
        (∀ k : Fin M, ∀ ξ, (∃ i : Fin d, 1 / (2 * (Q : ℝ)) ≤ |ξ i|) → m k ξ = 0) →
        (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x : Fin d → ℝ ↦
              Real.sqrt (∑ k : Fin M, ‖contMult (m k) F x‖ ^ 2)) p volume ≤
            A * eLpNorm F p volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (fun n : Fin d → ℤ ↦
              Real.sqrt (∑ k : Fin M, ‖discMult (periodize Q (m k)) f n‖ ^ 2))
            p Measure.count ≤ (C * A : ℝ≥0) * eLpNorm f p Measure.count := by
  obtain ⟨C₂, hC₂0, hC₂_left, hC₂_right⟩ := exists_stdKernel1D_tsum_bound
  let C₁ : ℝ := max stdKernel1DL1 1
  let C₂' : ℝ := max (2 * C₂) 1
  have hC₁0 : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  have hC₂'0 : 0 ≤ C₂' := le_trans zero_le_one (le_max_right _ _)
  let Cnn : ℝ≥0 := ⟨(C₁ * C₂') ^ d, pow_nonneg (mul_nonneg hC₁0 hC₂'0) d⟩
  refine ⟨Cnn, fun {p} hp1 hpt {Q} hQ {M} {m} {A} hm hmb hsupp hcont {f} hf ↦ ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpR1 : 1 ≤ p.toReal := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hpt hp1
  have hpRpos : 0 < p.toReal := by linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
  have hQneZ : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne'
  have hC_alg :
      ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₂' ^ d) *
        ((A : ℝ≥0∞) ^ p.toReal *
          (ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d))) =
      ((Cnn * A : ℝ≥0) : ℝ≥0∞) ^ p.toReal := by
    have hC1_pow : ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d) =
        ENNReal.ofReal (C₁ ^ d) ^ p.toReal := by
      calc ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d)
          = ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) *
              ENNReal.ofReal (C₁ ^ d) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = ENNReal.ofReal (C₁ ^ d) ^ ((p.toReal - 1) + 1) :=
              (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (C₁ ^ d))
                (p.toReal - 1) 1 (by linarith) zero_le_one).symm
        _ = ENNReal.ofReal (C₁ ^ d) ^ p.toReal := by ring_nf
    have hC2_pow : ENNReal.ofReal (C₂' ^ d) * ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1) =
        ENNReal.ofReal (C₂' ^ d) ^ p.toReal := by
      calc ENNReal.ofReal (C₂' ^ d) * ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1)
          = ENNReal.ofReal (C₂' ^ d) ^ (1 : ℝ) *
              ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1) := by rw [ENNReal.rpow_one]
        _ = ENNReal.ofReal (C₂' ^ d) ^ (1 + (p.toReal - 1)) :=
              (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (C₂' ^ d))
                1 (p.toReal - 1) zero_le_one (by linarith)).symm
        _ = ENNReal.ofReal (C₂' ^ d) ^ p.toReal := by ring_nf
    have hCnn_eq : (Cnn : ℝ≥0∞) = ENNReal.ofReal (C₁ ^ d) * ENNReal.ofReal (C₂' ^ d) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hC₁0 d), ← mul_pow, ← ENNReal.ofReal_coe_nnreal]
      rfl
    calc ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₂' ^ d) *
            ((A : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d)))
        = (ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d)) *
            (ENNReal.ofReal (C₂' ^ d) * ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1)) *
            (A : ℝ≥0∞) ^ p.toReal := by ring
      _ = ENNReal.ofReal (C₁ ^ d) ^ p.toReal * ENNReal.ofReal (C₂' ^ d) ^ p.toReal *
            (A : ℝ≥0∞) ^ p.toReal := by rw [hC1_pow, hC2_pow]
      _ = (ENNReal.ofReal (C₁ ^ d) * ENNReal.ofReal (C₂' ^ d) *
            (A : ℝ≥0∞)) ^ p.toReal := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpRpos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hpRpos.le]
      _ = ((Cnn * A : ℝ≥0) : ℝ≥0∞) ^ p.toReal := by rw [← hCnn_eq, ENNReal.coe_mul]
  have hres : ∀ r : Fin d → Fin Q,
      ∑' b : Fin d → ℤ,
        ‖Real.sqrt (∑ k : Fin M,
          ‖discMult (periodize Q (m k)) f
            (fun i ↦ (Q : ℤ) * b i + (r i : ℤ))‖ ^ 2)‖ₑ ^ p.toReal ≤
      ((Cnn * A : ℝ≥0) : ℝ≥0∞) ^ p.toReal *
        ∑' a : Fin d → ℤ, ‖f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ))‖ₑ ^ p.toReal := fun r ↦ by
    let fr : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r i : ℤ))
    have hfr_fin : (Function.support fr).Finite := by
      have hinj : Function.Injective (fun a : Fin d → ℤ ↦
          fun i ↦ (Q : ℤ) * a i + (r i : ℤ)) := by
        intro a₁ a₂ h; ext i; exact mul_left_cancel₀ hQneZ (by linarith [congr_fun h i])
      exact hf.preimage hinj.injOn
    let Sr : Finset (Fin d → ℤ) := hfr_fin.toFinset
    let F : (Fin d → ℝ) → ℂ := fun x ↦
      ∑ a ∈ Sr, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))
    let mQ : Fin M → (Fin d → ℝ) → ℂ := fun k ζ ↦ m k (fun i ↦ ζ i / (Q : ℝ))
    have hmQ_meas : ∀ k : Fin M, AEStronglyMeasurable (mQ k) volume := fun k ↦ by
      have h := (hm k).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hQ0))
      refine h.congr (ae_of_all _ fun ζ ↦ ?_)
      change m k ((Q : ℝ)⁻¹ • ζ) = m k (fun i ↦ ζ i / (Q : ℝ))
      congr 1; ext i; simp [Pi.smul_apply, div_eq_inv_mul]
    have hmQ_bdd : ∀ k : Fin M, ∃ B : ℝ, ∀ ζ, ‖mQ k ζ‖ ≤ B := fun k ↦ by
      obtain ⟨B, hB⟩ := hmb k; exact ⟨B, fun ζ ↦ hB _⟩
    have hmQ_supp : ∀ k : Fin M, ∀ ζ, ζ ∉ symmCube d (1 / 2) → mQ k ζ = 0 := fun k ζ hζ ↦ by
      apply hsupp k
      have hex : ∃ i : Fin d, ¬(-(1 / 2 : ℝ) ≤ ζ i ∧ ζ i ≤ 1 / 2) := by
        by_contra hall; push Not at hall; exact hζ fun i _ ↦ hall i
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have habs : 1 / 2 ≤ |ζ i| := by
        rcases le_or_gt (ζ i) 0 with hle | hgt
        · rw [abs_of_nonpos hle]; by_contra h; apply hi; exact ⟨by linarith, by linarith⟩
        · rw [abs_of_pos hgt]; by_contra h; apply hi; exact ⟨by linarith, by linarith⟩
      rw [abs_div, abs_of_pos hQpos, show 1 / (2 * (Q : ℝ)) = (1 / 2) / (Q : ℝ) by ring]
      exact div_le_div_of_nonneg_right habs hQpos.le
    have hF_cont : Continuous F := by
      have hterm : ∀ a : Fin d → ℤ, Continuous fun x : Fin d → ℝ ↦
          fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ)) :=
        fun a ↦ continuous_const.mul (continuous_stdKernel2_sub (fun i ↦ (a i : ℝ)))
      change Continuous fun x : Fin d → ℝ ↦
        ∑ a ∈ Sr, fr a * stdKernel2 d (fun i ↦ x i - (a i : ℝ))
      fun_prop
    have hF_int : Integrable F volume :=
      integrable_finsetSum Sr fun a _ ↦
        ((integrable_stdKernel2 d).comp_sub_right (fun i ↦ (a i : ℝ))).const_mul (fr a)
    have hF_fourier_int : Integrable (contFourier F) volume :=
      synthesis_integrable_fourier hfr_fin
    have hmatch : ∀ (k : Fin M) (b : Fin d → ℤ),
        discMult (periodize Q (m k)) f (fun i ↦ (Q : ℤ) * b i + (r i : ℤ)) =
          contMult (mQ k) F (fun i ↦ (b i : ℝ)) := fun k b ↦ by
      rw [discMult_periodize_residue_open hQ (hm k) (hmb k) (hsupp k) hf r b]
      change ∫ ζ : Fin d → ℝ, m k (fun i ↦ ζ i / (Q : ℝ)) * discFourier fr ζ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) =
        ∫ ζ : Fin d → ℝ, mQ k ζ * contFourier F ζ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((b i : ℝ) : ℂ) * (ζ i : ℂ))
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      dsimp only
      rw [synthesis_fourier hfr_fin]
      by_cases hmem : ζ ∈ symmCube d (1 / 2)
      · rw [contFourier_stdKernel2_eq_one hmem, mul_one]; simp [mQ]
      · have h0 : m k (fun i ↦ ζ i / (Q : ℝ)) = 0 := hmQ_supp k ζ hmem
        simp [mQ, h0]
    have hcont_mQ := contMult_dilated_bound hp0 hpt hQ hm hmb hcont hF_cont hF_int hF_fourier_int
    have hV_cont : Continuous fun u : Fin d → ℝ ↦
        Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F u‖ ^ 2) := by
      have h1 : ∀ k : Fin M, Continuous (contMult (mQ k) F) :=
        fun k ↦ continuous_contMult_of_bdd (hmQ_meas k) (hmQ_bdd k) hF_fourier_int
      fun_prop
    have hV_lp : ∫⁻ u : Fin d → ℝ,
          ‖Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F u‖ ^ 2)‖ₑ ^ p.toReal ≤
        (A : ℝ≥0∞) ^ p.toReal * ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ ^ p.toReal := by
      have hpow := ENNReal.rpow_le_rpow hcont_mQ hpRpos.le
      rw [eLpNorm_eq_eLpNorm' hp0 hpt hV_cont.aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' hp0 hpt hF_cont.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
        ENNReal.mul_rpow_of_nonneg _ _ hpRpos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hpRpos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
      exact hpow
    have hsamp_lp := sampling_lp_le (C₁ := C₁) (C₂' := C₂') hpR1 (le_max_left _ _) hC₂0
      (le_max_left _ _) hC₂_right hmQ_meas hmQ_bdd hmQ_supp hF_fourier_int
    have hsynth_lp := synthesis_lp_le (C₁ := C₁) (C₂' := C₂') hpR1 (le_max_left _ _) hC₂0
      (le_max_left _ _) hC₂_left hfr_fin
    simp_rw [hmatch]
    calc ∑' b : Fin d → ℤ,
            ‖Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F (fun i ↦ (b i : ℝ))‖ ^ 2)‖ₑ ^ p.toReal
        ≤ ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₂' ^ d) *
            ∫⁻ u : Fin d → ℝ,
              ‖Real.sqrt (∑ k : Fin M, ‖contMult (mQ k) F u‖ ^ 2)‖ₑ ^ p.toReal := hsamp_lp
      _ ≤ ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₂' ^ d) *
            ((A : ℝ≥0∞) ^ p.toReal * ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ ^ p.toReal) := by gcongr
      _ ≤ ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₂' ^ d) *
            ((A : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d) *
                ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p.toReal)) := by gcongr
      _ = (ENNReal.ofReal (C₁ ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₂' ^ d) *
            ((A : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal (C₂' ^ d) ^ (p.toReal - 1) * ENNReal.ofReal (C₁ ^ d)))) *
            ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p.toReal := by ring
      _ = ((Cnn * A : ℝ≥0) : ℝ≥0∞) ^ p.toReal *
            ∑' a : Fin d → ℤ, ‖fr a‖ₑ ^ p.toReal := by rw [hC_alg]
  let splitEquiv : (Fin d → Fin Q) × (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun ⟨r, b⟩ i ↦ (Q : ℤ) * b i + (r i : ℤ)
      invFun := fun n ↦
        (fun i ↦ ⟨(n i % (Q : ℤ)).toNat, by
          have h0 : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg (n i) hQneZ
          have hlt : n i % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos (n i) (by exact_mod_cast hQ)
          omega⟩,
         fun i ↦ n i / (Q : ℤ))
      left_inv := fun ⟨r, b⟩ ↦ by
        ext i
        · have hmod : ((Q : ℤ) * b i + (r i : ℤ)) % (Q : ℤ) = (r i : ℤ) := by
            rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by positivity)
              (by exact_mod_cast (r i).isLt)]
          simp [hmod]
        · have hdiv : ((Q : ℤ) * b i + (r i : ℤ)) / (Q : ℤ) = b i := by
            rw [Int.mul_add_ediv_left _ _ hQneZ,
              Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (r i).isLt), add_zero]
          exact hdiv
      right_inv := fun n ↦ by
        ext i
        have h0 : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg (n i) hQneZ
        simp only [Int.toNat_of_nonneg h0]
        exact Int.mul_ediv_add_emod (n i) (Q : ℤ) }
  have hsum_all :
      ∑' n : Fin d → ℤ,
        ‖Real.sqrt (∑ k : Fin M, ‖discMult (periodize Q (m k)) f n‖ ^ 2)‖ₑ ^ p.toReal ≤
      ((Cnn * A : ℝ≥0) : ℝ≥0∞) ^ p.toReal *
        ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal := by
    rw [← splitEquiv.tsum_eq, ← splitEquiv.tsum_eq, tsum_prod', tsum_prod',
      tsum_fintype, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ hres r
  rw [eLpNorm_count_eq_tsum_rpow _ hp0 hpt, eLpNorm_count_eq_tsum_rpow _ hp0 hpt]
  calc (∑' n : Fin d → ℤ,
          ‖Real.sqrt (∑ k : Fin M, ‖discMult (periodize Q (m k)) f n‖ ^ 2)‖ₑ ^ p.toReal) ^
            (1 / p.toReal)
      ≤ (((Cnn * A : ℝ≥0) : ℝ≥0∞) ^ p.toReal *
          ∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hsum_all (by positivity)
    _ = ((Cnn * A : ℝ≥0) : ℝ≥0∞) *
          (∑' n : Fin d → ℤ, ‖f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hpRpos.ne', ENNReal.rpow_one]

/-- **Magyar–Stein–Wainger periodic sampling theorem** (Hilbert-valued).
If `m : Fin M → (Fin d → ℝ) → ℂ` are bounded measurable multipliers supported in
`[-1/(4Q), 1/(4Q)]^d` whose continuous $\ell^2(\mathrm{Fin}\,M)$-valued multiplier operator has
$L^p(\mathbb{R}^d)$ norm at most `A` ($1 \le p < \infty$), then the $Q^{-1}$-periodized discrete
vector multiplier has $\ell^p(\mathbb{Z}^d)$ norm at most `C * A`, where `C` depends only on `d`
(independent of `p`, `Q ≥ 1`, `M`, `A`, `m`, and `f`). -/
public theorem exists_periodic_sampling_hilbert_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ {Q : ℕ}, 0 < Q →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
        (∀ k : Fin M, AEStronglyMeasurable (m k) volume) →
        (∀ k : Fin M, ∃ B : ℝ, ∀ ξ, ‖m k ξ‖ ≤ B) →
        (∀ k : Fin M, ∀ ξ, ξ ∉ symmCube d (1 / (4 * (Q : ℝ))) → m k ξ = 0) →
        (∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x : Fin d → ℝ ↦
              Real.sqrt (∑ k : Fin M, ‖contMult (m k) F x‖ ^ 2)) p volume ≤
            A * eLpNorm F p volume) →
        ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
          eLpNorm (fun n : Fin d → ℤ ↦
              Real.sqrt (∑ k : Fin M, ‖discMult (periodize Q (m k)) f n‖ ^ 2))
            p Measure.count ≤ (C * A : ℝ≥0) * eLpNorm f p Measure.count := by
  obtain ⟨C, hC⟩ := exists_periodic_sampling_hilbert_open_le d
  refine ⟨C, fun {p} hp1 hpt {Q} hQ {M} {m} {A} hm hmb hsupp hcont {f} hf ↦
    hC hp1 hpt hQ hm hmb (fun k ξ ⟨i, hi⟩ ↦ hsupp k ξ fun hmem ↦ ?_) hcont hf⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hle : |ξ i| ≤ 1 / (4 * (Q : ℝ)) := abs_le.mpr (hmem i (Set.mem_univ i))
  have hlt : 1 / (4 * (Q : ℝ)) < 1 / (2 * (Q : ℝ)) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  linarith

end MeasureTheory.IonescuWainger
