/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.EvansKrylovInterior
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC2

import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartCalculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# `L^s` (`s > n`) Global `C²` A Priori Estimate for Monge–Ampère

This module extends the global `C²` a priori estimate and uniform ellipticity bounds for convex
solutions of the Monge–Ampère equation (`mongeAmpereDet u = g`) from uniform `L^∞` bounds on
`D² g` to `L^s(Ω)` (`s > n`) bounds on `iteratedFDeriv ℝ 2 g`, while keeping
`‖iteratedFDeriv ℝ 1 g‖` in `L^∞(Ω)`.

## Main results

* `TauCeti.PDE.mongeAmpere_interior_c2_le_boundary_lp`: ABP interior `C²` reduction to boundary
  `C²` bounds with an `L^s` (`s > n`) right-hand side.
* `TauCeti.PDE.exists_mongeAmpere_c2_bound_lp`: global `C²` a priori bound and uniform ellipticity
  for the Hessian and cofactor matrices under `L^s` (`s > n`) bounds on `iteratedFDeriv ℝ 2 g`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_iff mongeAmpereCofactor
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Matrix RealInnerProductSpace

namespace TauCeti.PDE

/-! ## Section 1: `L^s` (`s > n`) Bounds for `∇²(log g)` and ABP `C²` Reduction -/

section LpBoundsAndABP

/-- Pointwise lower bound on `∂_{vv}(log g)` at a single point `x ∈ Ω` using `‖D g x‖ ≤ K_g1`
and the pointwise Hessian norm `‖iteratedFDeriv ℝ 2 g x‖`. -/
lemma fderiv_fderiv_log_ge_pointwise {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} {c_g K_g1 : ℝ}
    (hc_g : 0 < c_g) (_hKg1 : 0 ≤ K_g1) (hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x)
    (hg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + (K_g1 / c_g) ^ 2) * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v := by
  have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_low x hx)
  have hlog1 : ∀ y ∈ Ω, fderiv ℝ (fun z ↦ Real.log (g z)) y = (g y)⁻¹ • fderiv ℝ g y :=
    fun y hy ↦ by
      have hgd :=
        ((hg_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
      have hgp' : g y ≠ 0 := (lt_of_lt_of_le hc_g (hg_low y hy)).ne'
      exact ((Real.hasDerivAt_log hgp').comp_hasFDerivAt y hgd).fderiv
  have hev : fderiv ℝ (fun y ↦ Real.log (g y)) =ᶠ[𝓝 x] fun y ↦ (g y)⁻¹ • fderiv ℝ g y := by
    filter_upwards [hΩ_open.mem_nhds hx] with y hy; exact hlog1 y hy
  rw [hev.fderiv_eq (𝕜 := ℝ)]
  have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
  have hinv_d : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
    have h := (hasDerivAt_inv hgp.ne').comp_hasFDerivAt x hgd
    refine h.congr_fderiv ?_
    ext w; simp [smul_apply, smul_eq_mul]
  have hdg_d := (((hg_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
    (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hsmul := hinv_d.smul hdg_d
  have hfun_eq : (fun y ↦ (g y)⁻¹ • fderiv ℝ g y) = (fun y ↦ (g y)⁻¹) • fderiv ℝ g := rfl
  rw [hfun_eq, hsmul.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hg1_norm : ‖fderiv ℝ g x‖ ≤ K_g1 := by
    rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hg1 x hx
  have h1 : |fderiv ℝ (fderiv ℝ g) x v v| ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by
    calc |fderiv ℝ (fderiv ℝ g) x v v|
        ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖v‖ := abs_fderiv_fderiv_le
      _ = ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2 := by ring
  have h2 : |fderiv ℝ g x v| ≤ K_g1 * ‖v‖ :=
    calc |fderiv ℝ g x v| ≤ ‖fderiv ℝ g x‖ * ‖v‖ :=
          by simpa only [Real.norm_eq_abs] using (fderiv ℝ g x).le_opNorm v
      _ ≤ K_g1 * ‖v‖ := mul_le_mul_of_nonneg_right hg1_norm (norm_nonneg _)
  have ht1 : -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) * ‖v‖ ^ 2 ≤
      (g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v := by
    have hab : |(g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v| ≤
        (c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) * ‖v‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hgp)]
      calc (g x)⁻¹ * |fderiv ℝ (fderiv ℝ g) x v v|
          ≤ c_g⁻¹ * (‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ ^ 2) :=
              mul_le_mul (inv_anti₀ hc_g (hg_low x hx)) h1 (abs_nonneg _) (inv_nonneg.2 hc_g.le)
        _ = (c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) * ‖v‖ ^ 2 := by ring
    linarith only [(abs_le.1 hab).1]
  have ht2 : -((K_g1 / c_g) ^ 2) * ‖v‖ ^ 2 ≤
      -((g x ^ 2)⁻¹ * (fderiv ℝ g x v) * (fderiv ℝ g x v)) := by
    have hsq : (fderiv ℝ g x v) ^ 2 ≤ (K_g1 * ‖v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hgx_sq : c_g ^ 2 ≤ g x ^ 2 := pow_le_pow_left₀ hc_g.le (hg_low x hx) 2
    have hbound : (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2 ≤ (K_g1 / c_g) ^ 2 * ‖v‖ ^ 2 :=
      calc (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2
          ≤ (c_g ^ 2)⁻¹ * (K_g1 * ‖v‖) ^ 2 :=
              mul_le_mul (inv_anti₀ (pow_pos hc_g 2) hgx_sq) hsq (sq_nonneg _) (by positivity)
        _ = (K_g1 / c_g) ^ 2 * ‖v‖ ^ 2 := by ring
    have hsqeq : (fderiv ℝ g x v) * (fderiv ℝ g x v) = (fderiv ℝ g x v) ^ 2 := by ring
    linarith only [hbound, hsqeq]
  have hlin : -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + (K_g1 / c_g) ^ 2) * ‖v‖ ^ 2 =
      -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) * ‖v‖ ^ 2 + -((K_g1 / c_g) ^ 2) * ‖v‖ ^ 2 := by ring
  linarith only [ht1, ht2, hlin]

private lemma volume_subset_closedBall_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hS : S ⊆ closedBall c R) :
    volume S ≤ ENNReal.ofReal ((2 * R) ^ n) := by
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Icc (c i - R) (c i + R)
  have hsub : S ⊆ WithLp.ofLp ⁻¹' box := fun y hy i _ ↦ by
    have hd : |y i - c i| ≤ R :=
      calc |y i - c i| = ‖(y - c) i‖ := by simp
        _ ≤ ‖y - c‖ := PiLp.norm_apply_le (y - c) i
        _ = dist y c := (dist_eq_norm y c).symm
        _ ≤ R := mem_closedBall.1 (hS hy)
    exact ⟨by linarith [(abs_le.1 hd).1], by linarith [(abs_le.1 hd).2]⟩
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  calc volume S ≤ volume (WithLp.ofLp ⁻¹' box : Set (EuclideanSpace ℝ (Fin n))) := measure_mono hsub
    _ = volume box := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
          hbox_meas.nullMeasurableSet
    _ = ENNReal.ofReal ((2 * R) ^ n) := by
        dsimp only [box]
        rw [volume_pi_pi]
        have hterm : ∀ i : Fin n, volume (Icc (c i - R) (c i + R)) = ENNReal.ofReal (2 * R) :=
          fun i ↦ by rw [Real.volume_Icc]; congr 1; ring
        simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.ofReal_pow (by positivity)]

/-- `Lⁿ` bound on `c_g⁻¹ * ‖D²g‖ + (K_g1 / c_g)²` over a measurable subset `S ⊆ Ω` contained in
`closedBall c R`. -/
lemma eLpNorm_log_hessian_rhs_le {n : ℕ} (hn : 0 < n)
    {s : ℝ≥0∞} (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiffOn ℝ 2 g Ω)
    {c : EuclideanSpace ℝ (Fin n)} {c_g K_g1 K_g2Lp R : ℝ}
    (hc_g : 0 < c_g) (_hKg1 : 0 ≤ K_g1) (hKg2Lp : 0 ≤ K_g2Lp)
    (hR : 0 < R) (hS_ball : S ⊆ closedBall c R)
    (hg2Lp : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2Lp) :
    let α_s : ℝ := 1 - (n : ℝ) / s.toReal
    eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + (K_g1 / c_g) ^ 2)
      (Fintype.card (Fin n)) (volume.restrict S) ≤
      ENNReal.ofReal (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R)) := by
  intro α_s
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict S
  have hcard : (Fintype.card (Fin n) : ℝ≥0∞) ≠ 0 := by simp [hn.ne']
  have htop : (Fintype.card (Fin n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1le : (1 : ℝ≥0∞) ≤ (Fintype.card (Fin n) : ℝ≥0∞) := by
    rw [Fintype.card_fin]; exact_mod_cast hn
  have hns : (Fintype.card (Fin n) : ℝ≥0∞) ≤ s := by
    rw [Fintype.card_fin]; exact hs.le
  have hs_real : (n : ℝ) < s.toReal := by
    simpa [ENNReal.toReal_natCast] using ENNReal.toReal_strict_mono hs_top hs
  have hs_pos : 0 < s.toReal := lt_of_le_of_lt (Nat.cast_nonneg n) hs_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hα_pos : 0 < α_s := by
    dsimp [α_s]
    rw [sub_pos, div_lt_one hs_pos]
    exact hs_real
  have hvol_S : μ Set.univ ≤ ENNReal.ofReal ((2 * R) ^ n) := by
    rw [Measure.restrict_apply_univ]
    exact volume_subset_closedBall_le hR.le hS_ball
  have hD2_cont : ContinuousOn (fun x ↦ iteratedFDeriv ℝ 2 g x) Ω :=
    (hg_cd.continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ hz).symm
  have hD2_asm : AEStronglyMeasurable (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖) μ :=
    (hD2_cont.norm.mono hS_sub).aestronglyMeasurable hS_meas
  have hterm1_asm : AEStronglyMeasurable (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) μ :=
    aestronglyMeasurable_const.mul hD2_asm
  have hsum := eLpNorm_add_le (f := fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖)
    (g := fun _ ↦ (K_g1 / c_g) ^ 2) (μ := μ) h1le
  have hexp_eq : 1 / ((Fintype.card (Fin n) : ℝ≥0∞).toReal) - 1 / s.toReal =
      α_s / (n : ℝ) := by
    rw [Fintype.card_fin, ENNReal.toReal_natCast]
    dsimp [α_s]; field_simp [hn_pos.ne', hs_pos.ne']
  have hpow_nonneg : 0 ≤ α_s / (n : ℝ) := div_nonneg hα_pos.le hn_pos.le
  have hterm1 : eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖)
      (Fintype.card (Fin n)) μ ≤ ENNReal.ofReal (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s) := by
    have hsmul : eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) (Fintype.card (Fin n)) μ =
        ENNReal.ofReal c_g⁻¹ * eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖)
          (Fintype.card (Fin n)) μ := by
      have heq : (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) =
          c_g⁻¹ • (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖) := rfl
      rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hc_g.le)]
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hns hD2_asm
    rw [hexp_eq] at hcomp
    have hLs : eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖) s μ ≤ ENNReal.ofReal K_g2Lp := by
      calc eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖) s μ
          ≤ eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖) s (volume.restrict Ω) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono hS_sub le_rfl)
        _ = eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) :=
            eLpNorm_norm _ (hD2_cont.aestronglyMeasurable hΩ.measurableSet)
        _ ≤ ENNReal.ofReal K_g2Lp := hg2Lp
    have hrpow_vol : μ Set.univ ^ (α_s / (n : ℝ)) ≤ ENNReal.ofReal ((2 * R) ^ α_s) := by
      calc μ Set.univ ^ (α_s / (n : ℝ))
          ≤ (ENNReal.ofReal ((2 * R) ^ n)) ^ (α_s / (n : ℝ)) := by gcongr
        _ = ENNReal.ofReal (((2 * R) ^ n) ^ (α_s / (n : ℝ))) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hpow_nonneg
        _ = ENNReal.ofReal ((2 * R) ^ α_s) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; field_simp [hn_pos.ne']
    rw [hsmul]
    calc ENNReal.ofReal c_g⁻¹ * eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖)
            (Fintype.card (Fin n)) μ
        ≤ ENNReal.ofReal c_g⁻¹ * (eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ 2 g x‖) s μ *
            μ Set.univ ^ (α_s / (n : ℝ))) := by gcongr
      _ ≤ ENNReal.ofReal c_g⁻¹ * (ENNReal.ofReal K_g2Lp * ENNReal.ofReal ((2 * R) ^ α_s)) := by
            gcongr
      _ = ENNReal.ofReal (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s) := by
            rw [← ENNReal.ofReal_mul hKg2Lp, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_g.le),
              mul_assoc]
  have hterm2 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ (K_g1 / c_g) ^ 2)
      (Fintype.card (Fin n)) μ ≤ ENNReal.ofReal ((K_g1 / c_g) ^ 2 * (2 * R)) := by
    rw [eLpNorm_const' ((K_g1 / c_g) ^ 2) hcard htop,
      Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.toReal_natCast, Fintype.card_fin]
    calc ENNReal.ofReal ((K_g1 / c_g) ^ 2) * μ Set.univ ^ (1 / (n : ℝ))
        ≤ ENNReal.ofReal ((K_g1 / c_g) ^ 2) *
            (ENNReal.ofReal ((2 * R) ^ n)) ^ (1 / (n : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((K_g1 / c_g) ^ 2) *
            ENNReal.ofReal (((2 * R) ^ n) ^ (1 / (n : ℝ))) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ = ENNReal.ofReal ((K_g1 / c_g) ^ 2) * ENNReal.ofReal (2 * R) := by
            congr 2; rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
      _ = ENNReal.ofReal ((K_g1 / c_g) ^ 2 * (2 * R)) := (ENNReal.ofReal_mul (sq_nonneg _)).symm
  calc eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖ + (K_g1 / c_g) ^ 2)
          (Fintype.card (Fin n)) μ
      ≤ eLpNorm (fun x ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g x‖) (Fintype.card (Fin n)) μ +
          eLpNorm (fun _ ↦ (K_g1 / c_g) ^ 2) (Fintype.card (Fin n)) μ := hsum
    _ ≤ ENNReal.ofReal (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s) +
          ENNReal.ofReal ((K_g1 / c_g) ^ 2 * (2 * R)) := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **ABP interior `C²` reduction to boundary `C²` with `L^s` (`s > n`) right-hand side**:
for a `C⁴` convex solution of `mongeAmpereDet u = g` (`0 < c_g ≤ g ≤ C_g`,
`‖D g‖ ≤ K_g1`, `‖D² g‖_{L^s(Ω)} ≤ K_g2Lp`) on bounded open `Ω ⊆ closedBall 0 R`, any
continuous extension `H_vv` of `∂_{vv} u` (`‖v‖ = 1`) to `closure Ω` is bounded above by its
boundary maximum plus an explicit ABP `L^s` constant. -/
theorem mongeAmpere_interior_c2_le_boundary_lp {n : ℕ} (hn : 0 < n)
    {s : ℝ≥0∞} (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {R c_g C_g K_g1 K_g2Lp M_bdry : ℝ}
    (hR : 0 < R) (hR_sub : closure Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {u g H_vv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 4 u Ω)
    (hg_cd : ContDiffOn ℝ 2 g Ω) (hc_g : 0 < c_g) (hCg : c_g ≤ C_g)
    (hg_bnd : ∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g)
    (hKg1 : 0 ≤ K_g1) (hKg2Lp : 0 ≤ K_g2Lp)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g1)
    (hg2Lp : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2Lp)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (hH_cont : ContinuousOn H_vv (closure Ω))
    (hH_eq : ∀ x ∈ Ω, H_vv x = fderiv ℝ (fderiv ℝ u) x v v)
    (hH_bdry : ∀ x ∈ frontier Ω, H_vv x ≤ M_bdry) :
    let α_s : ℝ := 1 - (n : ℝ) / s.toReal
    let C_abp : ℝ := (2 * R) / ((n : ℝ) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹)
    ∀ x ∈ Ω, H_vv x ≤ M_bdry + C_abp * C_g ^ (n : ℝ)⁻¹ *
      (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R)) := by
  intro α_s C_abp x hx
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  have hH_cd : ContDiffOn ℝ 2 H_vv Ω := by
    have hu2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
      (hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 2)
        hΩ_open (by norm_num)
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ v)
    exact (ev.contDiff.contDiffOn.comp hu2 (mapsTo_univ _ _)).congr
      fun y hy ↦ hH_eq y hy
  let a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ (mongeAmpereHessian u y)⁻¹
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2)
  have ha_pd : ∀ y ∈ upperContactSet H_vv Ω, (a y).PosDef := fun y hy ↦ by
    have hyΩ : y ∈ Ω := upperContactSet_subset hy
    have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
      (hu_cd.of_le (by norm_num)) hyΩ
    have hdet_ne : (mongeAmpereHessian u y).det ≠ 0 := by
      rw [det_mongeAmpereHessian, hdet y hyΩ]
      exact (lt_of_lt_of_le hc_g (hg_bnd y hyΩ).1).ne'
    exact (hpsd.posDef_iff_det_ne_zero.2 hdet_ne).inv
  have hf_pde : ∀ y ∈ upperContactSet H_vv Ω, f y ≤ ∑ i : Fin n, ∑ j : Fin n,
      a y i j * fderiv ℝ (fderiv ℝ H_vv) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun y hy ↦ by
    have hyΩ : y ∈ Ω := upperContactSet_subset hy
    have hev : fderiv ℝ (fderiv ℝ H_vv) y =
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ u) z v v)) y := by
      have h1 : H_vv =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (fderiv ℝ u) z v v := by
        filter_upwards [hΩ_open.mem_nhds hyΩ] with z hz; exact hH_eq z hz
      exact h1.fderiv.fderiv_eq (𝕜 := ℝ)
    rw [hev]
    have hconc := mongeAmpere_second_deriv_log_det_ge hΩ_open hu_conv hu_cd hg_cd
      (fun z hz ↦ lt_of_lt_of_le hc_g (hg_bnd z hz).1) hdet hyΩ v
    have hlb := fderiv_fderiv_log_ge_pointwise hΩ_open hc_g hKg1 hg_cd
      (fun z hz ↦ (hg_bnd z hz).1) hg1 hyΩ v
    rw [hv, one_pow, mul_one] at hlb
    exact hlb.trans hconc
  let φ_g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ C_g ^ (n : ℝ)⁻¹ * (c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2)
  have hD2g_cont : ContinuousOn (fun y ↦ iteratedFDeriv ℝ 2 g y) Ω :=
    (hg_cd.continuousOn_iteratedFDerivWithin le_rfl hΩ_open.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ_open hz).symm
  have hD2u_cont : ContinuousOn (fun y ↦ mongeAmpereHessian u y) Ω := by
    have hu2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
      (hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 2)
        hΩ_open (by norm_num)
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
    simp_rw [mongeAmpereHessian_apply]
    exact ev.continuous.comp_continuousOn hu2.continuousOn
  have ha_det_cont : ContinuousOn (fun y ↦ (a y).det) Ω := by
    have heq : EqOn (fun y ↦ (a y).det) (fun y ↦ (g y)⁻¹) Ω := fun y hy ↦ by
      dsimp [a]
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_mongeAmpereHessian, hdet y hy]
    exact ((hg_cd.continuousOn.inv₀ fun y hy ↦
      (lt_of_lt_of_le hc_g (hg_bnd y hy).1).ne').congr heq)
  let Γ : Set (EuclideanSpace ℝ (Fin n)) := upperContactSet H_vv Ω
  have hΓ_meas : MeasurableSet Γ :=
    measurableSet_upperContactSet hΩ_open (hH_cd.of_le (by norm_num))
  have hΓ_sub : Γ ⊆ Ω := fun _ hy ↦ upperContactSet_subset hy
  have hq_cont : ContinuousOn
      (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹) Ω := by
    have hf_cont : ContinuousOn f Ω :=
      ((hD2g_cont.norm.const_mul c_g⁻¹).add continuousOn_const).neg
    have hneg_cont : ContinuousOn (fun y ↦ (f y)⁻) Ω :=
      continuous_negPart.comp_continuousOn hf_cont
    have hdet_rpow_cont : ContinuousOn
        (fun y ↦ (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹) Ω :=
      ha_det_cont.rpow_const fun y hy ↦ Or.inl <| by
        dsimp [a]
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_mongeAmpereHessian, hdet y hy]
        exact (inv_pos.2 (lt_of_lt_of_le hc_g (hg_bnd y hy).1)).ne'
    exact hneg_cont.div hdet_rpow_cont fun y hy ↦ by
      have hpos : 0 < (a y).det := by
        dsimp [a]
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_mongeAmpereHessian, hdet y hy]
        exact inv_pos.2 (lt_of_lt_of_le hc_g (hg_bnd y hy).1)
      exact (Real.rpow_pos_of_pos hpos _).ne'
  have hq_asm : AEStronglyMeasurable
      (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
      (volume.restrict Γ) :=
    (hq_cont.mono hΓ_sub).aestronglyMeasurable hΓ_meas
  have hq_le : ∀ y ∈ Γ,
      ‖(f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹‖ ≤ ‖φ_g y‖ := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hΓ_sub hy
    have hnonneg_base : 0 ≤ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2 := by positivity
    have hneg_eq : (f y)⁻ = c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2 := by
      dsimp [f, negPart_def]
      rw [show -(c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2) =
        -((c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2)) from rfl, neg_neg]
      exact max_eq_left hnonneg_base
    have hdet_a : (a y).det = (g y)⁻¹ := by
      dsimp [a]
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_mongeAmpereHessian, hdet y hyΩ]
    have hgp : 0 < g y := lt_of_lt_of_le hc_g (hg_bnd y hyΩ).1
    have hdet_rpow : ((a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)⁻¹ = (g y) ^ (n : ℝ)⁻¹ := by
      rw [hdet_a, Fintype.card_fin, Real.inv_rpow hgp.le, inv_inv]
    have hrpow_le : (g y) ^ (n : ℝ)⁻¹ ≤ C_g ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow hgp.le (hg_bnd y hyΩ).2 (by positivity)
    have hval_nn : 0 ≤ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹ :=
      div_nonneg (negPart_nonneg _) (Real.rpow_nonneg (ha_pd y hy).det_pos.le _)
    rw [Real.norm_of_nonneg hval_nn, Real.norm_of_nonneg (by dsimp [φ_g]; positivity),
      div_eq_mul_inv, hdet_rpow, hneg_eq]
    dsimp [φ_g]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hrpow_le hnonneg_base
  have hlp_base := eLpNorm_log_hessian_rhs_le hn hs hs_top hΩ_open hΩ_open.measurableSet
    Subset.rfl hg_cd hc_g hKg1 hKg2Lp hR (subset_closure.trans hR_sub) hg2Lp
  have hlp_φ : eLpNorm φ_g (Fintype.card (Fin n)) (volume.restrict Ω) ≤
      ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ *
        (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R))) := by
    have heq : φ_g = C_g ^ (n : ℝ)⁻¹ •
        (fun y ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2) := rfl
    rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hCg_pos.le _)]
    calc ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹) *
            eLpNorm (fun y ↦ c_g⁻¹ * ‖iteratedFDeriv ℝ 2 g y‖ + (K_g1 / c_g) ^ 2)
              (Fintype.card (Fin n)) (volume.restrict Ω)
        ≤ ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹) * ENNReal.ofReal
            (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R)) := by gcongr
      _ = ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ *
            (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R))) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hCg_pos.le _)).symm
  have hlp_q : eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
      (Fintype.card (Fin n)) (volume.restrict Γ) ≤
      ENNReal.ofReal (C_g ^ (n : ℝ)⁻¹ *
        (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R))) := by
    have hmono : eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
        (Fintype.card (Fin n)) (volume.restrict Γ) ≤
        eLpNorm φ_g (Fintype.card (Fin n)) (volume.restrict Γ) := by
      refine eLpNorm_mono_ae hq_asm ?_
      filter_upwards [ae_restrict_mem hΓ_meas] with y hy
      exact hq_le y hy
    exact hmono.trans ((eLpNorm_mono_measure _ (Measure.restrict_mono hΓ_sub le_rfl)).trans hlp_φ)
  have hmem_q : MemLp (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
      (Fintype.card (Fin n)) (volume.restrict Γ) :=
    hlp_q.trans_lt ENNReal.ofReal_lt_top
  have habp := le_add_mul_eLpNorm_negPart_div_det_rpow hΩ_bdd hΩ_open hH_cont hH_cd
    ha_pd hf_pde hmem_q hH_bdry hx
  have hdiam_le : Metric.diam Ω ≤ 2 * R := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
    have hy' : ‖y‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR_sub (subset_closure hy)
    have hz' : ‖z‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR_sub (subset_closure hz)
    calc dist y z ≤ dist y 0 + dist 0 z := dist_triangle y 0 z
      _ = ‖y‖ + ‖z‖ := by rw [dist_zero_right, dist_zero_left]
      _ ≤ R + R := add_le_add hy' hz'
      _ = 2 * R := by ring
  have hvol1_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
      measure_ball_lt_top.ne
  have hdenom_pos : 0 < (n : ℝ) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹ :=
    mul_pos (Nat.cast_pos.2 hn) (Real.rpow_pos_of_pos hvol1_pos _)
  have hdiam_ratio : Metric.diam Ω / ((Fintype.card (Fin n) : ℝ) *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (Fintype.card (Fin n) : ℝ)⁻¹) ≤
      C_abp := by
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right hdiam_le hdenom_pos.le
  have htoReal : (eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
      (Fintype.card (Fin n)) (volume.restrict Γ)).toReal ≤
      C_g ^ (n : ℝ)⁻¹ * (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hlp_q
  have hmul : Metric.diam Ω / ((Fintype.card (Fin n) : ℝ) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (Fintype.card (Fin n) : ℝ)⁻¹) *
      (eLpNorm (fun y ↦ (f y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
        (Fintype.card (Fin n)) (volume.restrict Γ)).toReal ≤
      C_abp * (C_g ^ (n : ℝ)⁻¹ *
        (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R))) :=
    mul_le_mul hdiam_ratio htoReal ENNReal.toReal_nonneg (div_nonneg (by positivity) hdenom_pos.le)
  linarith

end LpBoundsAndABP

/-! ## Section 2: Global `C²` A Priori Bound with `L^s` (`s > n`) RHS -/

section GlobalC2Lp

open scoped Gradient

private lemma defining_function_bounds_lp {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 4 Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (c_ρ M_ρ R : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 4 ρ W ∧ 0 < c_ρ ∧ c_ρ ≤ M_ρ ∧
      0 < R ∧ closure Ω ⊆ closedBall 0 R ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) ∧
      (∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) := by
  rw [isUniformlyConvexDomainOfClass_iff] at hΩ
  obtain ⟨hn, hΩ_open, hΩ_bdd, hΩ_ne, _, W, ρ, c_ρ, hW_open, hW_cl, _, hρ_cd4,
    hc_ρ, hΩ_eq, hfr_ρ, hρ_lo⟩ := hΩ
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨R0, hR0⟩ := hcl_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : closure Ω ⊆ closedBall 0 R :=
    hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hcont_m : ∀ m ≤ 4, ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ m ρ x‖) (closure Ω) := fun m hm ↦
    ((hρ_cd4.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hW_open.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen m hW_open hz).symm).norm.mono hW_cl
  have hex_m : ∀ m ≤ 4, ∃ M : ℝ, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M := fun m hm ↦ by
    obtain ⟨x_m, _, hmax⟩ := hcl_comp.exists_isMaxOn (hΩ_ne.mono subset_closure) (hcont_m m hm)
    exact ⟨‖iteratedFDeriv ℝ m ρ x_m‖, fun x hx ↦ hmax hx⟩
  obtain ⟨M0, hM0⟩ := hex_m 0 (by norm_num)
  obtain ⟨M1, hM1⟩ := hex_m 1 (by norm_num)
  obtain ⟨M2, hM2⟩ := hex_m 2 (by norm_num)
  obtain ⟨M3, hM3⟩ := hex_m 3 (by norm_num)
  obtain ⟨M4, hM4⟩ := hex_m 4 le_rfl
  let M_ρ : ℝ := max c_ρ (max M0 (max M1 (max M2 (max M3 M4))))
  have hMρ_all : ∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ := fun m hm x hx ↦ by
    interval_cases m
    · exact (hM0 x hx).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hM1 x hx).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _))
    · exact (hM2 x hx).trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _))
    · exact (hM3 x hx).trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    · exact (hM4 x hx).trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  exact ⟨W, ρ, c_ρ, M_ρ, R, hW_open, hW_cl, hρ_cd4, hc_ρ, le_max_left _ _, hR_pos, hR_sub, hΩ_eq,
    hfr_ρ, hρ_lo, hMρ_all⟩

/-- **Global `C²` a priori bound and uniform ellipticity with `L^s` (`s > n`) RHS** on a
uniformly convex `C⁴` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`): extends
`MongeAmpereC2.exists_mongeAmpere_c2_bound_of_g_bounds` from `‖D² g‖_∞` to
`eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2Lp`. -/
theorem exists_mongeAmpere_c2_bound_lp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {s : ℝ≥0∞} (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {c_g C_g K_g1 K_g2Lp Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg1 : 0 ≤ K_g1) (hKg2Lp : 0 ≤ K_g2Lp) (hMφ : 0 ≤ Mφ) :
    ∃ (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g1) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2Lp →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂) ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U := by
  have hn : 0 < n := hΩ.dim_pos
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  obtain ⟨_, ρ, c_ρ, M_ρ, R, _, hW_cl, hρ_cd4, hc_ρ, hM_ρ, hR_pos, hR_sub,
    _, hfr_ρ, hρ_lo, hρ_bdd⟩ := defining_function_bounds_lp hΩ
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΩ_conv : Convex ℝ Ω := hΩ.convex
  let K_log1 : ℝ := K_g1 / c_g
  have hKlog1_nn : 0 ≤ K_log1 := div_nonneg hKg1 hc_g.le
  obtain ⟨M_bdry, hMbdry_pos, hbdry_c2⟩ :=
    exists_mongeAmpere_boundary_c2_bound hΩ hc_g hCg hKlog1_nn hMφ
  let α_s : ℝ := 1 - (n : ℝ) / s.toReal
  let C_abp : ℝ := (2 * R) / ((n : ℝ) *
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ (n : ℝ)⁻¹)
  let M0 : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * M_ρ
  let M1 : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * max M_ρ 0
  let M2_raw : ℝ := M_bdry + C_abp * C_g ^ (n : ℝ)⁻¹ *
    (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R))
  let M₂ : ℝ := max (max M0 M1) (max M2_raw (max c_g 1))
  have hM2_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hcg_le : c_g ≤ M₂ ^ n := by
    have h1 : (1 : ℝ) ≤ M₂ := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : c_g ≤ M₂ := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    calc c_g ≤ M₂ := h2
      _ = M₂ ^ 1 := (pow_one M₂).symm
      _ ≤ M₂ ^ n := pow_le_pow_right₀ h1 hn
  let lam_H : ℝ := c_g / M₂ ^ (n - 1)
  let lam_U : ℝ := c_g / M₂
  have hlamH_pos : 0 < lam_H := div_pos hc_g (pow_pos hM2_pos (n - 1))
  have hlamU_pos : 0 < lam_U := div_pos hc_g hM2_pos
  have hMpow_eq : M₂ * M₂ ^ (n - 1) = M₂ ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hlamH_le : lam_H ≤ M₂ :=
    (div_le_iff₀ (pow_pos hM2_pos (n - 1))).2 (by rw [hMpow_eq]; exact hcg_le)
  have hlamU_le : lam_U ≤ M₂ ^ (n - 1) :=
    (div_le_iff₀ hM2_pos).2 (by rw [mul_comm, hMpow_eq]; exact hcg_le)
  refine ⟨M₂, lam_H, M₂, lam_U, M₂ ^ (n - 1), hM2_pos, hlamH_pos, hlamH_le, hlamU_pos,
    hlamU_le, ?_⟩
  intro u φ g D1u D2u hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet
    hg1 hg2Lp hφ_cont hφ_cd hφ_bdd hbdry
  have hMρ_nn : 0 ≤ M_ρ := (lt_of_lt_of_le hc_ρ hM_ρ).le
  have hφ_cl0 : ∀ x ∈ closure Ω, |φ x| ≤ Mφ := fun x hx ↦ by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine le_of_tendsto ((hφ_cont.norm x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
      (Eventually.of_forall fun k ↦ by
        simpa [iteratedFDeriv_zero_eq_comp] using hφ_bdd 0 (by norm_num) (seq k) (hseq k))
  have hρ_cl0 : ∀ x ∈ closure Ω, |ρ x| ≤ M_ρ := fun x hx ↦ by
    simpa [iteratedFDeriv_zero_eq_comp] using hρ_bdd 0 (by norm_num) x hx
  have hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ φ) x v v| ≤ Mφ * ‖v‖ ^ 2 := fun x hx v ↦
    calc |fderiv ℝ (fderiv ℝ φ) x v v|
        ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ * ‖v‖ := abs_fderiv_fderiv_le
      _ ≤ Mφ * ‖v‖ * ‖v‖ := by have := hφ_bdd 2 (by norm_num) x hx; gcongr
      _ = Mφ * ‖v‖ ^ 2 := by ring
  have hlog_g1 : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_log1 := fun x hx ↦ by
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_bnd x hx).1
    have hcomp : fderiv ℝ (fun y ↦ Real.log (g y)) x = (g x)⁻¹ • fderiv ℝ g x :=
      ((Real.hasDerivAt_log hgp.ne').comp_hasFDerivAt x hgd).fderiv
    have hg1_norm : ‖fderiv ℝ g x‖ ≤ K_g1 := by
      rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hg1 x hx
    rw [hcomp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgp)]
    calc (g x)⁻¹ * ‖fderiv ℝ g x‖ ≤ c_g⁻¹ * K_g1 :=
          mul_le_mul (inv_anti₀ hc_g (hg_bnd x hx).1) hg1_norm (norm_nonneg _)
            (inv_nonneg.2 hc_g.le)
      _ = K_log1 := by dsimp [K_log1]; ring
  have hc0 : ∀ x ∈ Ω, |u x| ≤ M0 := fun x hx ↦
    mongeAmpere_c0_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
      (fun z hz ↦ (hfr_ρ z hz).1) hρ_cl0 hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hφ_cl0
      hMφ hφ_hess hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun z hz ↦ hbdry hz)
      hCg_pos.le (fun z hz ↦ by rw [hdet z hz]; exact (hg_bnd z hz).2) x (subset_closure hx)
  have hc1 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M1 :=
    mongeAmpere_c1_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
      (fun z hz ↦ (hfr_ρ z hz).1)
      (fun z hz ↦ by
        rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hρ_bdd 1 (by norm_num) z (subset_closure hz))
      hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hMφ
      (fun z hz ↦ by
        rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hφ_bdd 1 (by norm_num) z hz)
      hMφ hφ_hess hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun z hz ↦ hbdry hz)
      hCg_pos.le (fun z hz ↦ by rw [hdet z hz]; exact (hg_bnd z hz).2)
  have hc2_dir : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ u) x v v ≤ M2_raw * ‖v‖ ^ 2 := fun x hx v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hvn), inv_mul_cancel₀ hvn.ne']
      let H_ww : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ D2u y w w
      have hH_cont : ContinuousOn H_ww (closure Ω) :=
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ w)).continuous
          |>.comp_continuousOn hD2u_c
      have hle := mongeAmpere_interior_c2_le_boundary_lp hn hs hs_top hΩ_open hΩ_bdd hR_pos hR_sub
        hu_conv hu_cd hg_cd hc_g hCg hg_bnd hKg1 hKg2Lp hdet hg1 hg2Lp hw_norm hH_cont
        (fun z hz ↦ by dsimp [H_ww]; rw [hD2u_eq z hz])
        (fun z hz ↦ by
          simpa [H_ww, hw_norm] using hbdry_c2 hu_cont (hu_cd.of_le (by norm_num)) hu_conv hD1u_c
            hD1u_eq hD2u_c hD2u_eq (hg_cd.of_le (by norm_num)) hg_bnd hdet hlog_g1 hφ_cont hφ_cd
            hφ_bdd hbdry z hz w)
        x hx
      dsimp [H_ww] at hle
      rw [hD2u_eq x hx] at hle
      simp only [w, map_smul, smul_apply, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      have hsimp : ‖v‖⁻¹ * (‖v‖⁻¹ * fderiv ℝ (fderiv ℝ u) x v v) * ‖v‖ ^ 2 =
          fderiv ℝ (fderiv ℝ u) x v v := by field_simp [hvn.ne']
      linarith only [hmul, hsimp]
  have hM2raw_nn : 0 ≤ M2_raw := by
    have hvol1_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
        measure_ball_lt_top.ne
    have hCabp_nn : 0 ≤ C_abp := by dsimp [C_abp]; positivity
    have hCg_nn : 0 ≤ C_g ^ (n : ℝ)⁻¹ := Real.rpow_nonneg hCg_pos.le _
    have h2R_nn : 0 ≤ (2 * R) ^ α_s := Real.rpow_nonneg (by positivity) _
    have hextra : 0 ≤ C_abp * C_g ^ (n : ℝ)⁻¹ *
        (c_g⁻¹ * K_g2Lp * (2 * R) ^ α_s + (K_g1 / c_g) ^ 2 * (2 * R)) := by positivity
    dsimp [M2_raw]; linarith
  have hhess_le : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂ := fun x hx ↦ by
    have hM_le : M2_raw ≤ M₂ := le_trans (le_max_left _ _) (le_max_right _ _)
    refine ContinuousMultilinearMap.opNorm_le_bound hM2_pos.le fun m ↦ ?_
    have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm_eq, iteratedFDeriv_two_apply]
    have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ u) x a b = fderiv ℝ (fderiv ℝ u) x b a := fun a b ↦
      (((hu_cd.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).contDiffAt
        (hΩ_open.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)).eq a b
    have hpsd : ∀ a, 0 ≤ fderiv ℝ (fderiv ℝ u) x a a := fun a ↦ by
      rw [← dotProduct_mongeAmpereHessian_mulVec]
      have hpd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
        (hu_cd.of_le (by norm_num)) hx
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpd).2 (WithLp.ofLp a)
    have habs := psd_bilinear_abs_le (fderiv ℝ (fderiv ℝ u) x) hM2raw_nn hsymm hpsd
      (hc2_dir x hx) (m 0) (m 1)
    simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc |fderiv ℝ (fderiv ℝ u) x (m 0) (m 1)| ≤ M2_raw * ‖m 0‖ * ‖m 1‖ := habs
      _ ≤ M₂ * ‖m 0‖ * ‖m 1‖ := by gcongr
      _ = M₂ * (‖m 0‖ * ‖m 1‖) := by ring
  have hiter : ∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂ := fun m hm x hx ↦ by
    interval_cases m
    · have h0 : ‖iteratedFDeriv ℝ 0 u x‖ = |u x| := by simp [iteratedFDeriv_zero_eq_comp]
      rw [h0]; exact (hc0 x hx).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · have h1 : ‖iteratedFDeriv ℝ 1 u x‖ = ‖fderiv ℝ u x‖ := by
        rw [norm_fderiv_eq_iteratedFDeriv_one]
      rw [h1]; exact (hc1 x hx).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hhess_le x hx
  have hell := uniformlyEllipticOn_hessian_and_cofactor_of_bounds hn hc_g hM2_pos hcg_le
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
      (hu_cd.of_le (by norm_num)) hx)
    (fun x hx ↦ by rw [hdet x hx]; exact (hg_bnd x hx).1)
    hhess_le
  exact ⟨hiter, hell.1, hell.2⟩

end GlobalC2Lp

end TauCeti.PDE

end
