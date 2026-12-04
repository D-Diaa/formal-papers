/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.NewtonianField
public import PaperLib.Analysis.PDE.LandauDiffusion.Defs
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Splitting Bounds for the Landau–Coulomb Diffusion Matrix

Foundational $L^p \cap L^1 \to L^\infty$ splitting estimates for the $d$-dimensional
Landau–Coulomb diffusion matrix `PDE.landauMatrix` (building on the canonical Newtonian force
kernel `KineticTransport.newtonianForceKernel` and field `KineticTransport.newtonianField`),
in Lean under standard Lean axioms:

1. **Splitting bounds (`L^p ∩ L^1 → L^∞`)**:
   * `PDE.norm_toEuclideanLin_landauMatrix_le` and `PDE.abs_landauMatrix_apply_le`:
     for `3 ≤ d` and `p > d / 2`,
     `‖A[u](x) ξ‖ ≤ C₀ ‖u‖_{L^p}^{p(d - 2)/(d(p - 1))} ‖u‖_{L^1}^{(2p - d)/(d(p - 1))} ‖ξ‖`.
   (The matching splitting estimate for the Newtonian/Coulomb field
   `KineticTransport.newtonianField` is supplied directly by
   `KineticTransport.norm_newtonianField_le_Lp_mul_Lq`.)
2. **Non-vacuity and sharpness**: strict positivity and nonvanishing witness on the radial
   Gaussian `TauCeti.PDE.wholeSpaceGaussian 1 1` for both `PDE.landauMatrix` and
   `KineticTransport.newtonianField`, and a sharpness counterexample showing `C₀` cannot be chosen
   uniformly in `p > d / 2` as `p ↓ d / 2`.

## Main declarations

* `PDE.norm_toEuclideanLin_landauMatrix_le`, `PDE.abs_landauMatrix_apply_le`
* `PDE.landauDiffusion_wholeSpaceGaussian_witness`,
  `PDE.not_exists_uniform_landauMatrix_splitting_const`
-/

public section

noncomputable section

namespace PDE

open KineticTransport MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Splitting $L^p \cap L^1 \to L^\infty$ Bounds (`\label{thm:ld-splitting-bounds}`) -/

section SplittingBounds

private lemma holderConjugate_div_sub_one {p : ℝ} (hp1 : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩; field_simp [hp0.ne', hpm1.ne']; ring

private lemma neg_cast_lt_sub_mul_div {d : ℕ} {k p : ℝ} (hp1 : 1 < p)
    (hmul : ((d : ℝ) - k) * p < (d : ℝ) * (p - 1)) :
    -(d : ℝ) < (k - (d : ℝ)) * (p / (p - 1)) := by
  have hpm1 : 0 < p - 1 := by linarith
  rw [neg_lt]
  calc -((k - (d : ℝ)) * (p / (p - 1))) = ((d : ℝ) - k) * p / (p - 1) := by ring
    _ < (d : ℝ) * (p - 1) / (p - 1) := div_lt_div_of_pos_right hmul hpm1
    _ = d := mul_div_cancel_right₀ _ hpm1.ne'

private lemma aestronglyMeasurable_abs_mul_norm_sub_rpow {d : ℕ} (s : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu1 : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ |u y| * ‖x - y‖ ^ s) volume :=
  hu1.aestronglyMeasurable.norm.mul
    ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ s).aestronglyMeasurable)

private lemma memLp_norm_sub_rpow_ball {d : ℕ} {s p : ℝ} (hp1 : 1 < p)
    (hsq : -(d : ℝ) < s * (p / (p - 1))) (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ s)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (ball x R)) := by
  set q : ℝ := p / (p - 1)
  have hpm1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := div_pos (by linarith) hpm1
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ s)
      (volume.restrict (ball x R)) :=
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ s).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖‖x - y‖ ^ s‖ ^ q) =
      fun y ↦ ‖x - y‖ ^ (s * q) := funext fun y ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  rw [heq]
  exact TauCeti.integrableOn_norm_sub_rpow_ball (by simpa [finrank_euclideanSpace_fin] using hsq) x

private lemma integrable_abs_mul_norm_sub_rpow {d : ℕ} {s p : ℝ} (hs0 : s ≤ 0) (hp1 : 1 < p)
    (hsq : -(d : ℝ) < s * (p / (p - 1))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu1 : Integrable u) (hup : MemLp u (ENNReal.ofReal p) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ |u y| * ‖x - y‖ ^ s) volume := by
  have hpq : p.HolderConjugate (p / (p - 1)) := holderConjugate_div_sub_one hp1
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 :=
    hpq.ennrealOfReal
  have h_in : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ |u y| * ‖x - y‖ ^ s)
      (ball x 1) volume :=
    ((hup.restrict (ball x 1)).norm).integrable_mul (memLp_norm_sub_rpow_ball hp1 hsq x 1)
  have h_out : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ |u y| * ‖x - y‖ ^ s)
      (ball x 1)ᶜ volume := by
    refine hu1.norm.integrableOn.mono'
      (aestronglyMeasurable_abs_mul_norm_sub_rpow s hu1 x).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hge : 1 ≤ ‖x - y‖ := by
      simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hrpow : ‖x - y‖ ^ s ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hge hs0
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    calc |u y| * ‖x - y‖ ^ s ≤ |u y| * 1 := mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
      _ = ‖u y‖ := by rw [mul_one, Real.norm_eq_abs]
  rw [← integrableOn_univ, ← union_compl_self (ball x 1)]
  exact h_in.union h_out

private lemma lpNorm_eq_integral_abs_rpow {d : ℕ} {p : ℝ} (hp0 : 0 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume) :
    (eLpNorm u (ENNReal.ofReal p) volume).toReal = (∫ y, |u y| ^ p) ^ (1 / p) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hp0.le, one_div]
  simp_rw [Real.norm_eq_abs]

private lemma integrable_abs_rpow_of_memLp {d : ℕ} {p : ℝ} (hp0 : 0 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hup : MemLp u (ENNReal.ofReal p) volume) :
    Integrable (fun y ↦ |u y| ^ p) volume := by
  have hint := (integrable_norm_rpow_iff hup.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mpr hup
  rw [ENNReal.toReal_ofReal hp0.le] at hint
  simpa [Real.norm_eq_abs] using hint

private lemma ae_eq_zero_of_eLpNorm_toReal_or_integral_abs_eq_zero {d : ℕ} {p : ℝ} (hp0 : 0 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu1 : Integrable u)
    (hup : MemLp u (ENNReal.ofReal p) volume)
    (hzero : (eLpNorm u (ENNReal.ofReal p) volume).toReal = 0 ∨ ∫ y, |u y| = 0) :
    u =ᵐ[volume] 0 := by
  rcases hzero with hp_zero | h1_zero
  · rw [toReal_eLpNorm] at hp_zero
    exact (lpNorm_eq_zero hup (ENNReal.ofReal_pos.mpr hp0).ne').mp hp_zero
  · have habs := (integral_eq_zero_iff_of_nonneg (fun y ↦ abs_nonneg (u y)) hu1.abs).mp h1_zero
    exact habs.mono fun y hy ↦ abs_eq_zero.mp hy

private lemma integral_abs_mul_norm_sub_rpow_le {d : ℕ} (hd : 1 ≤ d) {s p : ℝ} (hs0 : s ≤ 0)
    (hp1 : 1 < p) (hsq : -(d : ℝ) < s * (p / (p - 1))) :
    ∃ K > 0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable u → MemLp u (ENNReal.ofReal p) volume →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ y, |u y| * ‖x - y‖ ^ s ≤
          K * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^ (-p * s / ((d : ℝ) * (p - 1))) *
            (∫ y, |u y|) ^ (1 + p * s / ((d : ℝ) * (p - 1))) := by
  set q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq0 : 0 < q := div_pos hp0 hpm1
  have hpq : p.HolderConjugate q := holderConjugate_div_sub_one hp1
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := TauCeti.volume_real_unitBall_pos d
  have hdsq_pos : 0 < (d : ℝ) + s * q := by linarith
  set C_ball : ℝ := ((d : ℝ) * ω / ((d : ℝ) + s * q)) ^ (1 / q)
  have hC_pos : 0 < C_ball := Real.rpow_pos_of_pos (div_pos (mul_pos hd_pos hω_pos) hdsq_pos) _
  refine ⟨C_ball + 1, by linarith, fun u hu1 hup x ↦ ?_⟩
  set Np : ℝ := (eLpNorm u (ENNReal.ofReal p) volume).toReal
  set N1 : ℝ := ∫ y, |u y|
  have hNp_nn : 0 ≤ Np := ENNReal.toReal_nonneg
  have hN1_nn : 0 ≤ N1 := integral_nonneg fun y ↦ abs_nonneg (u y)
  have hint : Integrable (fun y ↦ |u y| * ‖x - y‖ ^ s) volume :=
    integrable_abs_mul_norm_sub_rpow hs0 hp1 hsq hu1 hup x
  rcases hNp_nn.eq_or_lt with hNp0 | hNp_pos
  · have hae := ae_eq_zero_of_eLpNorm_toReal_or_integral_abs_eq_zero hp0 hu1 hup (Or.inl hNp0.symm)
    rw [integral_eq_zero_of_ae (hae.mono fun y hy ↦ by simp [hy])]
    positivity
  rcases hN1_nn.eq_or_lt with hN10 | hN1_pos
  · have hae := ae_eq_zero_of_eLpNorm_toReal_or_integral_abs_eq_zero hp0 hu1 hup (Or.inr hN10.symm)
    rw [integral_eq_zero_of_ae (hae.mono fun y hy ↦ by simp [hy])]
    positivity
  set R : ℝ := (N1 / Np) ^ (p / ((d : ℝ) * (p - 1)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hN1_pos hNp_pos) _
  have h_in : ∫ y in ball x R, |u y| * ‖x - y‖ ^ s ≤ C_ball * (N1 * R ^ s) := by
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((hup.restrict (ball x R)).norm) (memLp_norm_sub_rpow_ball hp1 hsq x R)
    have hLp_bd : (∫ y in ball x R, |u y| ^ p) ^ (1 / p) ≤ Np := by
      dsimp only [Np]
      rw [lpNorm_eq_integral_abs_rpow hp0 hup.aestronglyMeasurable]
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (setIntegral_le_integral (integrable_abs_rpow_of_memLp hp0 hup)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
    have hLq_eq : (∫ y in ball x R, (‖x - y‖ ^ s) ^ q) ^ (1 / q) =
        C_ball * R ^ ((d : ℝ) / q + s) := by
      have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖x - y‖ ^ s) ^ q) =
          fun y ↦ ‖x - y‖ ^ (s * q) :=
        funext fun y ↦ (Real.rpow_mul (norm_nonneg _) _ _).symm
      rw [hcongr, TauCeti.integral_norm_sub_rpow_ball
        (by simpa [finrank_euclideanSpace_fin] using hsq) hR_pos.le x, finrank_euclideanSpace_fin,
        show (d : ℝ) * ω * (R ^ ((d : ℝ) + s * q) / ((d : ℝ) + s * q)) =
          ((d : ℝ) * ω / ((d : ℝ) + s * q)) * R ^ ((d : ℝ) + s * q) by ring,
        Real.mul_rpow (div_nonneg (mul_nonneg hd_pos.le hω_pos.le) hdsq_pos.le)
          (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le]
      congr 2
      field_simp [hq0.ne']
    have hscale : Np * R ^ ((d : ℝ) / q + s) = N1 * R ^ s := by
      have hdq : (d : ℝ) / q = (d : ℝ) * (p - 1) / p := by
        dsimp [q]; field_simp [hp0.ne', hpm1.ne']
      have hpow_d : R ^ ((d : ℝ) / q) = N1 / Np := by
        rw [hdq]; dsimp [R]
        rw [← Real.rpow_mul (div_pos hN1_pos hNp_pos).le,
          show p / ((d : ℝ) * (p - 1)) * ((d : ℝ) * (p - 1) / p) = 1 by
            field_simp [hp0.ne', hd_pos.ne', hpm1.ne'], Real.rpow_one]
      rw [Real.rpow_add hR_pos, hpow_d]
      field_simp [hNp_pos.ne']
    calc ∫ y in ball x R, |u y| * ‖x - y‖ ^ s
        ≤ (∫ y in ball x R, |u y| ^ p) ^ (1 / p) *
            (∫ y in ball x R, (‖x - y‖ ^ s) ^ q) ^ (1 / q) := hholder
      _ ≤ Np * (C_ball * R ^ ((d : ℝ) / q + s)) := by
          rw [hLq_eq]
          exact mul_le_mul_of_nonneg_right hLp_bd
            (mul_nonneg hC_pos.le (Real.rpow_nonneg hR_pos.le _))
      _ = C_ball * (N1 * R ^ s) := by rw [← hscale]; ring
  have h_out : ∫ y in (ball x R)ᶜ, |u y| * ‖x - y‖ ^ s ≤ N1 * R ^ s := by
    have hset : ∫ y in (ball x R)ᶜ, |u y| * ‖x - y‖ ^ s ≤
        ∫ y in (ball x R)ᶜ, R ^ s * |u y| := by
      refine integral_mono_ae hint.integrableOn (hu1.abs.const_mul (R ^ s)).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      have hge : R ≤ ‖x - y‖ := by
        simpa [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hy
      calc |u y| * ‖x - y‖ ^ s ≤ |u y| * R ^ s :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR_pos hge hs0) (abs_nonneg _)
        _ = R ^ s * |u y| := by ring
    calc ∫ y in (ball x R)ᶜ, |u y| * ‖x - y‖ ^ s
        ≤ R ^ s * ∫ y in (ball x R)ᶜ, |u y| := hset.trans_eq (integral_const_mul _ _)
      _ ≤ R ^ s * N1 := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hu1.abs (ae_of_all _ fun _ ↦ abs_nonneg _))
          (Real.rpow_nonneg hR_pos.le _)
      _ = N1 * R ^ s := by ring
  have hNR : N1 * R ^ s =
      Np ^ (-p * s / ((d : ℝ) * (p - 1))) * N1 ^ (1 + p * s / ((d : ℝ) * (p - 1))) := by
    have hRs : R ^ s = N1 ^ (p * s / ((d : ℝ) * (p - 1))) *
        Np ^ (-p * s / ((d : ℝ) * (p - 1))) := by
      dsimp [R]
      rw [← Real.rpow_mul (div_pos hN1_pos hNp_pos).le, Real.div_rpow hN1_pos.le hNp_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hNp_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    calc N1 * R ^ s = (N1 * N1 ^ (p * s / ((d : ℝ) * (p - 1)))) *
          Np ^ (-p * s / ((d : ℝ) * (p - 1))) := by rw [hRs]; ring
      _ = Np ^ (-p * s / ((d : ℝ) * (p - 1))) *
          N1 ^ (1 + p * s / ((d : ℝ) * (p - 1))) := by
          rw [Real.rpow_add hN1_pos, Real.rpow_one]; ring
  calc ∫ y, |u y| * ‖x - y‖ ^ s
      = (∫ y in ball x R, |u y| * ‖x - y‖ ^ s) +
          (∫ y in (ball x R)ᶜ, |u y| * ‖x - y‖ ^ s) :=
        (integral_add_compl (s := ball x R) measurableSet_ball hint).symm
    _ ≤ C_ball * (N1 * R ^ s) + N1 * R ^ s := add_le_add h_in h_out
    _ = (C_ball + 1) * Np ^ (-p * s / ((d : ℝ) * (p - 1))) *
          N1 ^ (1 + p * s / ((d : ℝ) * (p - 1))) := by rw [mul_assoc, ← hNR]; ring

/-- **Splitting $L^p \cap L^1 \to L^\infty$ operator bound for `landauMatrix`**
(`\label{thm:ld-splitting-bounds}`(a)): for `d ≥ 3` and `p > d / 2`, there exists `C₀ > 0`
depending only on `d` and `p` such that for every `u ∈ L¹(ℝ^d) ∩ L^p(ℝ^d)` and all `x, ξ ∈ ℝ^d`,
`‖A[u](x) ξ‖ ≤ C₀ ‖u‖_{L^p}^{p(d - 2)/(d(p - 1))} ‖u‖_{L^1}^{(2p - d)/(d(p - 1))} ‖ξ‖`. -/
theorem norm_toEuclideanLin_landauMatrix_le {d : ℕ} (hd : 3 ≤ d) {p : ℝ}
    (hp : (d : ℝ) / 2 < p) :
    ∃ C₀ > 0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable u → MemLp u (ENNReal.ofReal p) volume →
      ∀ x ξ : EuclideanSpace ℝ (Fin d),
        ‖(landauMatrix d u x).toEuclideanLin ξ‖ ≤
          C₀ * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
              (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) *
            (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1))) * ‖ξ‖ := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hp1 : 1 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hsq : -(d : ℝ) < (2 - (d : ℝ)) * (p / (p - 1)) := neg_cast_lt_sub_mul_div hp1 (by linarith)
  obtain ⟨K, hK_pos, hK⟩ := integral_abs_mul_norm_sub_rpow_le (by omega : 1 ≤ d)
    (by linarith : 2 - (d : ℝ) ≤ 0) hp1 hsq
  have hc_pos : 0 < landauConst d := landauConst_pos (by omega)
  refine ⟨landauConst d * K, mul_pos hc_pos hK_pos, fun u hu1 hup x ξ ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin d) := (landauMatrix d u x).toEuclideanLin ξ
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · rw [hv0, norm_zero]; positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hint_entries := integrable_mul_landauKernel_of_memLp hd hp hu1 hup x
  have hint_rpow := integrable_abs_mul_norm_sub_rpow (by linarith : 2 - (d : ℝ) ≤ 0) hp1 hsq
    hu1 hup x
  have hsq_le : ‖v‖ ^ 2 ≤ (‖v‖ * (landauConst d * ‖ξ‖)) *
      ∫ y, |u y| * ‖x - y‖ ^ (2 - (d : ℝ)) := by
    rw [← real_inner_self_eq_norm_sq, inner_landauMatrix_toEuclideanLin_apply hint_entries,
      ← integral_const_mul]
    have hint_quad :
        Integrable (fun y ↦ u y * inner ℝ v ((landauKernel d (x - y)).toEuclideanLin ξ)) := by
      have hquad_eq :
          (fun y ↦ u y * inner ℝ v ((landauKernel d (x - y)).toEuclideanLin ξ)) =
          fun y ↦ ∑ i : Fin d, ∑ j : Fin d, (u y * landauKernel d (x - y) i j) * (ξ j * v i) := by
        funext y
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint_entries i j).mul_const _
    refine integral_mono hint_quad (hint_rpow.const_mul _) fun y ↦ ?_
    calc u y * inner ℝ v ((landauKernel d (x - y)).toEuclideanLin ξ)
        ≤ |u y| * |inner ℝ v ((landauKernel d (x - y)).toEuclideanLin ξ)| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |u y| * (‖v‖ * ‖(landauKernel d (x - y)).toEuclideanLin ξ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |u y| * (‖v‖ * (landauConst d * ‖x - y‖ ^ (2 - (d : ℝ)) * ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_landauKernel_toEuclideanLin_le (by omega) _ _)
              (norm_nonneg _)) (abs_nonneg _)
      _ = ‖v‖ * (landauConst d * ‖ξ‖) * (|u y| * ‖x - y‖ ^ (2 - (d : ℝ))) := by ring
  have hv_le_int : ‖v‖ ≤ landauConst d * (∫ y, |u y| * ‖x - y‖ ^ (2 - (d : ℝ))) * ‖ξ‖ :=
    le_of_mul_le_mul_left (by calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq ‖v‖).symm
      _ ≤ ‖v‖ * (landauConst d * (∫ y, |u y| * ‖x - y‖ ^ (2 - (d : ℝ))) * ‖ξ‖) := by
          linarith [hsq_le]) hv_pos
  have hK_u := hK u hu1 hup x
  rw [show -p * (2 - (d : ℝ)) / ((d : ℝ) * (p - 1)) = p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1)) by
      ring,
    show 1 + p * (2 - (d : ℝ)) / ((d : ℝ) * (p - 1)) = (2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1)) by
      field_simp [hd0, hpm1.ne']; ring] at hK_u
  calc ‖v‖ ≤ landauConst d * (∫ y, |u y| * ‖x - y‖ ^ (2 - (d : ℝ))) * ‖ξ‖ := hv_le_int
    _ ≤ landauConst d * (K * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
          (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) *
          (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1)))) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_u hc_pos.le) (norm_nonneg _)
    _ = (landauConst d * K) * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
          (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) *
          (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1))) * ‖ξ‖ := by ring

/-- Entrywise splitting $L^p \cap L^1 \to L^\infty$ bound for `landauMatrix`:
for `d ≥ 3` and `p > d / 2`, there exists `C₀ > 0` depending only on `d` and `p` such that
`|A_{ij}[u](x)| ≤ C₀ ‖u‖_{L^p}^{p(d - 2)/(d(p - 1))} ‖u‖_{L^1}^{(2p - d)/(d(p - 1))}`
for every `u ∈ L¹(ℝ^d) ∩ L^p(ℝ^d)`, `x ∈ ℝ^d`, and `i, j : Fin d`. -/
theorem abs_landauMatrix_apply_le {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : (d : ℝ) / 2 < p) :
    ∃ C₀ > 0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable u → MemLp u (ENNReal.ofReal p) volume →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
        |landauMatrix d u x i j| ≤
          C₀ * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
              (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) *
            (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_toEuclideanLin_landauMatrix_le hd hp
  refine ⟨C₀, hC₀_pos, fun u hu1 hup x i j ↦ ?_⟩
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hej : ‖ej‖ = 1 := by simp [ej]
  rw [show landauMatrix d u x i j = inner ℝ ei ((landauMatrix d u x).toEuclideanLin ej) by
    simp [ei, ej, PiLp.inner_apply, Matrix.toLpLin_apply]]
  calc |inner ℝ ei ((landauMatrix d u x).toEuclideanLin ej)|
      ≤ ‖ei‖ * ‖(landauMatrix d u x).toEuclideanLin ej‖ := abs_real_inner_le_norm _ _
    _ ≤ C₀ * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
          (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) *
          (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1))) := by
        simpa [hei, hej] using hC₀ u hu1 hup x ej

end SplittingBounds

/-! ### 2. Non-Vacuity Witness and Sharpness Counterexample -/

section Witnesses

private lemma integrable_wholeSpaceGaussian (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (wholeSpaceGaussian (d := d) 1 b) volume :=
  (memWeightedL1_wholeSpaceGaussian 0 1 hb).integrable le_rfl

private lemma memLp_wholeSpaceGaussian (d : ℕ) {p : ℝ} (hp : 0 < p) :
    MemLp (wholeSpaceGaussian (d := d) 1 1) (ENNReal.ofReal p) volume := by
  have hcont : Continuous (wholeSpaceGaussian (d := d) 1 1) :=
    (contDiff_wholeSpaceGaussian 1 1).continuous
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖wholeSpaceGaussian 1 1 y‖ ^ p) =
      wholeSpaceGaussian 1 p := funext fun y ↦ by
    rw [wholeSpaceGaussian_apply, wholeSpaceGaussian_apply, one_mul, one_mul,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_mul]
    congr 1; ring
  exact heq ▸ integrable_wholeSpaceGaussian d hp

private lemma norm_sq_add_sub_single {d : ℕ} (i₀ : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ‖EuclideanSpace.single i₀ (1 : ℝ) + z‖ ^ 2 -
      ‖EuclideanSpace.single i₀ (1 : ℝ) - z‖ ^ 2 = 4 * z i₀ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul]
  ring

private lemma gaussian_landauMatrix_pos {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : (d : ℝ) / 2 < p)
    (hu1 : Integrable (wholeSpaceGaussian (d := d) 1 1) volume)
    (hup : MemLp (wholeSpaceGaussian (d := d) 1 1) (ENNReal.ofReal p) volume) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    0 < ‖(landauMatrix d (wholeSpaceGaussian 1 1) 0).toEuclideanLin e₀‖ := by
  intro i₀ e₀
  let u : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
  have hu_nn : ∀ y, 0 ≤ u y := wholeSpaceGaussian_nonneg zero_le_one 1
  have hint_A := integrable_mul_landauKernel_of_memLp hd hp hu1 hup 0
  have hinner_pos : 0 < inner ℝ e₀ ((landauMatrix d u 0).toEuclideanLin e₀) := by
    rw [inner_landauMatrix_toEuclideanLin hint_A]
    let g := fun y ↦ u y * inner ℝ e₀ ((landauKernel d (0 - y)).toEuclideanLin e₀)
    have hg_int : Integrable g volume := by
      have hg_eq : g = fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
          (u y * landauKernel d (0 - y) i j) * (e₀ j * e₀ i) := funext fun y ↦ by
        dsimp only [g]
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hg_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint_A i j).mul_const _
    let i₁ : Fin d := ⟨1, by omega⟩
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
    have hi01 : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
    have hg_pos : ∀ y ∈ ball e₁ (1 / 2), 0 < g y := fun y hy ↦ by
      have hdist : ‖y - e₁‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hy
      have hy_coord : |y i₁ - 1| < 1 / 2 := by
        rw [← show e₁ i₁ = 1 by simp [e₁], ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (y - e₁) i₁).trans_lt hdist
      have hy_i₁ : 1 / 2 < y i₁ := by linarith [(abs_lt.mp hy_coord).1]
      have hy_pos : 0 < ‖0 - y‖ := by
        rw [zero_sub, norm_neg]
        exact lt_of_lt_of_le (by linarith) ((le_abs_self (y i₁)).trans (PiLp.norm_apply_le y i₁))
      have hquad_pos : 0 < ‖e₀‖ ^ 2 - (inner ℝ (0 - y) e₀) ^ 2 / ‖0 - y‖ ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hy_pos), show ‖e₀‖ = 1 by simp [e₀], one_pow,
          one_mul]
        have hcoord_sum : (inner ℝ (0 - y) e₀) ^ 2 + (y i₁) ^ 2 ≤ ‖0 - y‖ ^ 2 := by
          rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, EuclideanSpace.norm_sq_eq]
          have hsum_ge := Finset.add_le_sum (s := Finset.univ)
            (f := fun i : Fin d ↦ ‖(0 - y) i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i₀) (Finset.mem_univ i₁) hi01.symm
          simp only [Real.norm_eq_abs, sq_abs, zero_sub, PiLp.neg_apply, neg_sq] at hsum_ge ⊢
          linarith
        nlinarith [sq_pos_of_pos (by linarith : 0 < y i₁)]
      dsimp only [g, u]
      rw [wholeSpaceGaussian_apply, one_mul, inner_landauKernel_toEuclideanLin]
      exact mul_pos (Real.exp_pos _)
        (mul_pos (mul_pos (landauConst_pos (by omega)) (Real.rpow_pos_of_pos hy_pos _)) hquad_pos)
    exact (integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (hu_nn y) (inner_landauKernel_nonneg (by omega) _ _)) hg_int).mpr
      ((measure_ball_pos volume e₁ (by norm_num)).trans_le
        (measure_mono fun y hy ↦ (hg_pos y hy).ne'))
  have hle := abs_real_inner_le_norm e₀ ((landauMatrix d u 0).toEuclideanLin e₀)
  rw [show ‖e₀‖ = 1 by simp [e₀], one_mul] at hle
  exact lt_of_lt_of_le hinner_pos ((le_abs_self _).trans hle)

private lemma gaussian_newtonianField_pos {d : ℕ} (hd : 3 ≤ d)
    (hu1 : Integrable (wholeSpaceGaussian (d := d) 1 1) volume) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    0 < ‖newtonianField d (wholeSpaceGaussian 1 1) e₀‖ := by
  intro i₀ e₀
  let u : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
  have hu_bd : ∀ y, |u y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (wholeSpaceGaussian_nonneg zero_le_one 1 y),
      wholeSpaceGaussian_apply, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  have hint_E : Integrable (fun y ↦ u y • newtonianForceKernel d (e₀ - y)) volume :=
    integrable_smul_newtonianForceKernel (by omega) hu1 hu_bd e₀
  have hinner_eq : inner ℝ e₀ (newtonianField d u e₀) =
      ∫ y, u y * inner ℝ e₀ (newtonianForceKernel d (e₀ - y)) := by
    rw [newtonianField_def]
    change (innerSL ℝ e₀) (∫ y, u y • newtonianForceKernel d (e₀ - y)) = _
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ e₀) hint_E]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [innerSL_apply_apply, real_inner_smul_right])
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ u (e₀ - z) * inner ℝ e₀ (newtonianForceKernel d z)
  have hf_int : Integrable f volume := by
    have hint_inner :
        Integrable (fun y ↦ u y * inner ℝ e₀ (newtonianForceKernel d (e₀ - y))) := by
      simpa only [innerSL_apply_apply, real_inner_smul_right] using
        (innerSL ℝ e₀).integrable_comp hint_E
    exact (show (fun y ↦ u y * inner ℝ e₀ (newtonianForceKernel d (e₀ - y))) ∘ (fun z ↦ e₀ - z) =
      f from funext fun z ↦ by simp [f]) ▸
      (Measure.measurePreserving_sub_left volume e₀).integrable_comp_of_integrable hint_inner
  have hf_neg_int := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf_int
  have hf_symm : ∫ z, f z = (1 / 2 : ℝ) * ∫ z, (f z + f (-z)) := by
    have hneg : ∫ z, f (-z) = ∫ z, f z := integral_neg_eq_self f volume
    have hadd : ∫ z, (f z + f (-z)) = (∫ z, f z) + ∫ z, f (-z) := integral_add hf_int hf_neg_int
    exact (by rw [hadd, hneg]; ring : (1 / 2 : ℝ) * ∫ z, (f z + f (-z)) = ∫ z, f z).symm
  have hpair_eq (z : EuclideanSpace ℝ (Fin d)) :
      f z + f (-z) = (u (e₀ - z) - u (e₀ + z)) * inner ℝ e₀ (newtonianForceKernel d z) := by
    dsimp only [f]; rw [newtonianForceKernel_neg, inner_neg_right, sub_neg_eq_add]; ring
  have hker_eq (z : EuclideanSpace ℝ (Fin d)) :
      inner ℝ e₀ (newtonianForceKernel d z) =
        ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          (‖z‖ ^ (-(d : ℝ)) * z i₀) := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, newtonianForceKernel_def,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hc_pos : 0 < ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ :=
    inv_pos.mpr (mul_pos (by positivity) (TauCeti.volume_real_unitBall_pos d))
  have hpair_pos_core (z : EuclideanSpace ℝ (Fin d)) (hz : 0 < z i₀) :
      0 < u (e₀ - z) - u (e₀ + z) := by
    have hdiff_sq := norm_sq_add_sub_single i₀ z
    have hnorm_gt : ‖e₀ - z‖ ^ 2 < ‖e₀ + z‖ ^ 2 := by dsimp [e₀]; linarith
    dsimp only [u]
    rw [wholeSpaceGaussian_apply, wholeSpaceGaussian_apply, one_mul, one_mul, sub_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hpair_nn : ∀ z, 0 ≤ f z + f (-z) := fun z ↦ by
    rw [hpair_eq]
    have hdiff_sq := norm_sq_add_sub_single i₀ z
    rcases lt_trichotomy (z i₀) 0 with hlt | heq0 | hgt
    · have hnorm_lt : ‖e₀ + z‖ ^ 2 < ‖e₀ - z‖ ^ 2 := by dsimp [e₀]; linarith
      have hu_neg : u (e₀ - z) - u (e₀ + z) < 0 := by
        dsimp only [u]
        rw [wholeSpaceGaussian_apply, wholeSpaceGaussian_apply, one_mul, one_mul, sub_neg]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hker_nonpos : inner ℝ e₀ (newtonianForceKernel d z) ≤ 0 := by
        rw [hker_eq]; exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le
          (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg z) _) hlt.le)
      exact mul_nonneg_of_nonpos_of_nonpos hu_neg.le hker_nonpos
    · simp [hker_eq, heq0]
    · have hker_nonneg : 0 ≤ inner ℝ e₀ (newtonianForceKernel d z) := by
        rw [hker_eq]
        exact mul_nonneg hc_pos.le (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) hgt.le)
      exact mul_nonneg (hpair_pos_core z hgt).le hker_nonneg
  have hpair_pos : ∀ z ∈ ball e₀ (1 / 2), 0 < f z + f (-z) := fun z hz ↦ by
    rw [hpair_eq]
    have hdist : ‖z - e₀‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hz
    have hz_coord : |z i₀ - 1| < 1 / 2 := by
      have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
      rw [← he₀_i₀, ← PiLp.sub_apply]; exact (PiLp.norm_apply_le (z - e₀) i₀).trans_lt hdist
    have hz_i₀ : 1 / 2 < z i₀ := by linarith [(abs_lt.mp hz_coord).1]
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith)
      ((le_abs_self (z i₀)).trans (PiLp.norm_apply_le z i₀))
    have hker_pos : 0 < inner ℝ e₀ (newtonianForceKernel d z) := by
      rw [hker_eq]
      exact mul_pos hc_pos (mul_pos (Real.rpow_pos_of_pos hz_pos _) (by linarith))
    exact mul_pos (hpair_pos_core z (by linarith)) hker_pos
  have hinner_E_pos : 0 < inner ℝ e₀ (newtonianField d u e₀) := by
    rw [hinner_eq, ← integral_sub_left_eq_self
      (fun y ↦ u y * inner ℝ e₀ (newtonianForceKernel d (e₀ - y))) volume e₀]
    simp_rw [sub_sub_cancel]; change 0 < ∫ z, f z; rw [hf_symm]
    exact mul_pos (by norm_num) ((integral_pos_iff_support_of_nonneg hpair_nn
      (hf_int.add hf_neg_int)).mpr ((measure_ball_pos volume e₀ (by norm_num)).trans_le
        (measure_mono fun z hz ↦ (hpair_pos z hz).ne')))
  have hle := abs_real_inner_le_norm e₀ (newtonianField d u e₀)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀_norm, one_mul] at hle
  exact lt_of_lt_of_le hinner_E_pos ((le_abs_self _).trans hle)

/-- **Non-vacuity witness for the splitting bounds**: in dimension `d ≥ 3` and for every `p > d`,
the radial Gaussian `u = wholeSpaceGaussian 1 1` belongs to `L¹(ℝ^d) ∩ L^p(ℝ^d)` with strictly
positive `L¹` and `L^p` norms, and both `landauMatrix d u 0` and
`KineticTransport.newtonianField d u e₀` are strictly nonvanishing (`‖A[u](0) e₀‖ > 0` and
`‖E_d[u](e₀)‖ > 0`). -/
theorem landauDiffusion_wholeSpaceGaussian_witness {d : ℕ} (hd : 3 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
    let i₀ : Fin d := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    Integrable u volume ∧ MemLp u (ENNReal.ofReal p) volume ∧
      0 < (eLpNorm u (ENNReal.ofReal p) volume).toReal ∧ 0 < ∫ y, |u y| ∧
      0 < ‖(landauMatrix d u 0).toEuclideanLin e₀‖ ∧ 0 < ‖newtonianField d u e₀‖ := by
  intro u i₀ e₀
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  have hu1 : Integrable u volume := integrable_wholeSpaceGaussian d zero_lt_one
  have hup : MemLp u (ENNReal.ofReal p) volume := memLp_wholeSpaceGaussian d hp0
  have hu_nn : ∀ y, 0 ≤ u y := wholeSpaceGaussian_nonneg zero_le_one 1
  have hN1_pos : 0 < ∫ y, |u y| := by
    rw [show (fun y ↦ |u y|) = u from funext fun y ↦ abs_of_nonneg (hu_nn y),
      integral_wholeSpaceGaussian 1 zero_lt_one, one_mul, div_one]
    exact Real.rpow_pos_of_pos Real.pi_pos _
  have hNp_pos : 0 < (eLpNorm u (ENNReal.ofReal p) volume).toReal := by
    rw [lpNorm_eq_integral_abs_rpow hp0 hup.aestronglyMeasurable,
      show (fun y ↦ |u y| ^ p) = wholeSpaceGaussian 1 p from funext fun y ↦ by
        rw [abs_of_nonneg (hu_nn y)]; dsimp only [u]
        rw [wholeSpaceGaussian_apply, wholeSpaceGaussian_apply, one_mul, one_mul, ← Real.exp_mul]
        congr 1; ring,
      integral_wholeSpaceGaussian 1 hp0, one_mul]
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos hp0) _) _
  exact ⟨hu1, hup, hNp_pos, hN1_pos,
    gaussian_landauMatrix_pos hd (by linarith : (d : ℝ) / 2 < p) hu1 hup,
    gaussian_newtonianField_pos hd hu1⟩

private lemma integral_indicator_ball_norm_rpow {d : ℕ} {s : ℝ} (hs : -(d : ℝ) < s) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun y ↦ ‖y‖ ^ s) y =
      (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d : ℝ) + s) := by
  rw [integral_indicator measurableSet_ball,
    TauCeti.integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; exact hs) zero_le_one,
    finrank_euclideanSpace_fin, Real.one_rpow]
  ring

/-- **Sharpness counterexample (`p ↓ d / 2`)**: the splitting constant `C₀` in
`norm_toEuclideanLin_landauMatrix_le` cannot be chosen independent of `p > d / 2`. Tested on the
radial profile `u_δ(y) = ‖y‖^{-2 + δ} 1_{B_1}(y)` at `p = (d + δ) / 2`, the trace
`Tr(A[u_δ](0)) = δ⁻¹` outgrows `‖u_δ‖_{L^p}^{θ₁} ‖u_δ‖_{L^1}^{θ₂} = O(δ^{-2/3})` as `δ ↓ 0`. -/
theorem not_exists_uniform_landauMatrix_splitting_const {d : ℕ} (hd : 3 ≤ d) :
    ¬∃ C₀ : ℝ, ∀ p : ℝ, (d : ℝ) / 2 < p →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        Integrable u → MemLp u (ENNReal.ofReal p) volume →
        ∀ x ξ : EuclideanSpace ℝ (Fin d),
          ‖(landauMatrix d u x).toEuclideanLin ξ‖ ≤
            C₀ * (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
                (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) *
              (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1))) * ‖ξ‖ := by
  rintro ⟨C₀, hC₀⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := TauCeti.volume_real_unitBall_pos d
  set M : ℝ := max 1 (2 * (d : ℝ) * ω)
  set N : ℝ := max 1 ((d : ℝ) * ω / ((d : ℝ) - 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  set C₁ : ℝ := max C₀ 0 * M ^ ((2 : ℝ) / 3) * N
  set t : ℝ := min (1 / 2) (1 / (2 * ((d : ℝ) * C₁ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_small : (d : ℝ) * C₁ * t < 1 := by
    have hden : 0 < (d : ℝ) * C₁ + 1 := by positivity
    calc (d : ℝ) * C₁ * t ≤ (d : ℝ) * C₁ * (1 / (2 * ((d : ℝ) * C₁ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ ((d : ℝ) * C₁ + 1) * (1 / (2 * ((d : ℝ) * C₁ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hden.ne']
      _ < 1 := by norm_num
  set δ : ℝ := t ^ 3
  have hδ_pos : 0 < δ := pow_pos ht_pos 3
  have hδ_le_one : δ ≤ 1 := (pow_le_pow_left₀ ht_pos.le (min_le_left _ _) 3).trans (by norm_num)
  set p : ℝ := ((d : ℝ) + δ) / 2
  have hp : (d : ℝ) / 2 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have h2pd : 0 < 2 * p - (d : ℝ) := by dsimp [p]; linarith
  let u : EuclideanSpace ℝ (Fin d) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y ↦ ‖y‖ ^ (-2 + δ)
  have hu_meas : Measurable u :=
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-2 + δ)).indicator
      measurableSet_ball
  have hu_nn : ∀ y, 0 ≤ u y := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
      simp [u, hy, Real.rpow_nonneg (norm_nonneg y)]
  have hu1 : Integrable u volume := (integrable_indicator_iff measurableSet_ball).mpr
    (TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith))
  have h1_int : ∫ y, |u y| = (d : ℝ) * ω / ((d : ℝ) - 2 + δ) := by
    rw [show (fun y ↦ |u y|) = u from funext fun y ↦ abs_of_nonneg (hu_nn y),
      show u = _ from rfl, integral_indicator_ball_norm_rpow (by linarith)]
    dsimp only [ω]; ring_nf
  have hup_exp_ge : δ / 2 ≤ (d : ℝ) + (-2 + δ) * p := by
    rw [show (d : ℝ) + (-2 + δ) * p = δ * (((d : ℝ) - 2) + δ) / 2 by dsimp [p]; ring]
    nlinarith [hδ_pos]
  have hup_exp_pos : 0 < (d : ℝ) + (-2 + δ) * p := by linarith
  have hup_eq : (fun y ↦ ‖u y‖ ^ p) =
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y ↦ ‖y‖ ^ ((-2 + δ) * p) := by
    funext y; by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · simp [u, hy, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
        ← Real.rpow_mul (norm_nonneg y)]
    · simp [u, hy, Real.zero_rpow hp0.ne']
  have hup : MemLp u (ENNReal.ofReal p) volume := by
    rw [← integrable_norm_rpow_iff hu_meas.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, hup_eq,
      integrable_indicator_iff measurableSet_ball]
    exact TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
  have hp_int : ∫ y, |u y| ^ p = (d : ℝ) * ω / ((d : ℝ) + (-2 + δ) * p) := by
    rw [show (fun y ↦ |u y| ^ p) = fun y ↦ ‖u y‖ ^ p by simp [Real.norm_eq_abs],
      hup_eq, integral_indicator_ball_norm_rpow (by linarith)]
  have hNp_pow_le : (eLpNorm u (ENNReal.ofReal p) volume).toReal ^
      (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) ≤ M ^ ((2 : ℝ) / 3) * t ^ (-2 : ℝ) := by
    rw [lpNorm_eq_integral_abs_rpow hp0 hu_meas.aestronglyMeasurable,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hp_int,
      show (1 / p) * (p * ((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) =
        ((d : ℝ) - 2) / ((d : ℝ) * (p - 1)) by field_simp [hp0.ne', hd_pos.ne', hpm1.ne']]
    have hbase_le : (d : ℝ) * ω / ((d : ℝ) + (-2 + δ) * p) ≤ M / δ :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hup_exp_ge).trans
        ((by ring : (d : ℝ) * ω / (δ / 2) = 2 * (d : ℝ) * ω / δ).le.trans_eq rfl |>.trans
          (div_le_div_of_nonneg_right (le_max_right _ _) hδ_pos.le))
    have hexp_le : ((d : ℝ) - 2) / ((d : ℝ) * (p - 1)) ≤ (2 : ℝ) / 3 := by
      rw [div_le_div_iff₀ (mul_pos hd_pos hpm1) (by norm_num)]
      have hpm1_ge : ((d : ℝ) - 2) / 2 < p - 1 := by dsimp [p]; linarith
      nlinarith [show 3 * ((d : ℝ) - 2) ≤ 2 * (d : ℝ) * (((d : ℝ) - 2) / 2) by nlinarith [hd3],
        mul_lt_mul_of_pos_left hpm1_ge (by positivity : 0 < 2 * (d : ℝ))]
    calc ((d : ℝ) * ω / ((d : ℝ) + (-2 + δ) * p)) ^ (((d : ℝ) - 2) / ((d : ℝ) * (p - 1)))
        ≤ (M / δ) ^ (((d : ℝ) - 2) / ((d : ℝ) * (p - 1))) :=
          Real.rpow_le_rpow (div_nonneg (mul_nonneg hd_pos.le hω_pos.le) hup_exp_pos.le)
            hbase_le (by positivity)
      _ ≤ (M / δ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le ((le_div_iff₀ hδ_pos).mpr (by linarith [hM1, hδ_le_one]))
            hexp_le
      _ = M ^ ((2 : ℝ) / 3) * t ^ (-2 : ℝ) := by
          rw [Real.div_rpow (by linarith) hδ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hδ_pos.le]
          dsimp [δ]; rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht_pos.le]; congr 2; norm_num
  have hN1_pow_le : (∫ y, |u y|) ^ ((2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1))) ≤ N := by
    rw [h1_int]
    have hbase_le : (d : ℝ) * ω / ((d : ℝ) - 2 + δ) ≤ N :=
      (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)).trans
        (le_max_right _ _)
    have hexp_le : (2 * p - (d : ℝ)) / ((d : ℝ) * (p - 1)) ≤ 1 := by
      rw [div_le_one (mul_pos hd_pos hpm1)]; nlinarith [hd3]
    exact (Real.rpow_le_rpow (by positivity) hbase_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp_le).trans_eq (Real.rpow_one _))
  have htrace_eq : (landauMatrix d u 0).trace = δ⁻¹ := by
    rw [trace_landauMatrix hd (integrable_mul_landauKernel_of_memLp hd hp hu1 hup 0)]
    let g := (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator fun y ↦ ‖y‖ ^ (-(d : ℝ) + δ)
    have heq : (fun y ↦ u y * TauCeti.newtonianKernel d (0 - y)) =
        fun y ↦ ((d : ℝ) * ((d : ℝ) - 2) * ω)⁻¹ * g y := funext fun y ↦ by
      simp only [g, zero_sub, TauCeti.newtonianKernel_def, norm_neg]
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · simp only [u, Set.indicator_of_mem hy]
        rcases eq_or_ne y 0 with rfl | hy0
        · simp [Real.zero_rpow (by linarith : (-2 + δ) ≠ 0),
            Real.zero_rpow (by linarith : (2 - (d : ℝ)) ≠ 0),
            Real.zero_rpow (by linarith : (-(d : ℝ) + δ) ≠ 0)]
        · rw [mul_left_comm, show ‖y‖ ^ (-2 + δ) * ‖y‖ ^ (2 - (d : ℝ)) = ‖y‖ ^ (-(d : ℝ) + δ) by
            rw [← Real.rpow_add (norm_pos_iff.mpr hy0)]; congr 1; ring]
      · simp [u, hy]
    rw [heq, integral_const_mul, show g = _ from rfl,
      integral_indicator_ball_norm_rpow (by linarith), show (d : ℝ) + (-(d : ℝ) + δ) = δ by ring]
    have hω_ne : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := hω_pos.ne'
    dsimp only [ω]; field_simp [hd_pos.ne', hd2_pos.ne', hω_ne, hδ_pos.ne']
  have htrace_le : (landauMatrix d u 0).trace ≤ (d : ℝ) * C₁ * t ^ (-2 : ℝ) := by
    have hterm (i : Fin d) : landauMatrix d u 0 i i ≤ C₁ * t ^ (-2 : ℝ) := by
      let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      have hei : ‖ei‖ = 1 := by simp [ei]
      rw [show landauMatrix d u 0 i i = inner ℝ ei ((landauMatrix d u 0).toEuclideanLin ei) by
        simp [ei, PiLp.inner_apply, Matrix.toLpLin_apply]]
      have hlin := hC₀ p hp u hu1 hup 0 ei
      calc inner ℝ ei ((landauMatrix d u 0).toEuclideanLin ei)
          ≤ max C₀ 0 * (M ^ ((2 : ℝ) / 3) * t ^ (-2 : ℝ)) * N :=
            (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
              (by simpa [hei] using hlin)).trans (mul_le_mul (mul_le_mul (le_max_left _ _)
                hNp_pow_le (by positivity) (le_max_right _ _)) hN1_pow_le
                (by positivity) (by positivity))
        _ = C₁ * t ^ (-2 : ℝ) := by simp only [C₁]; ring
    calc (landauMatrix d u 0).trace = ∑ i : Fin d, landauMatrix d u 0 i i := rfl
      _ ≤ (d : ℝ) * C₁ * t ^ (-2 : ℝ) := by
          simpa [mul_assoc] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hmul := mul_le_mul_of_nonneg_left (htrace_eq ▸ htrace_le) (pow_nonneg ht_pos.le 3)
  have ht_pow : t ^ 3 * t ^ (-2 : ℝ) = t := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht_pos]; norm_num
  have hleft : t ^ 3 * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_pos.ne'
  have hright : t ^ 3 * ((d : ℝ) * C₁ * t ^ (-2 : ℝ)) = (d : ℝ) * C₁ * t := by
    rw [mul_left_comm, ht_pow]
  linarith

end Witnesses

end PDE
