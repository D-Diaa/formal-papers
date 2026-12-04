/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.ExteriorFlux
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Truncation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Tight Brenier Quantitative Estimate on Bounded Open Sets

This module establishes the spectral Hilbert–Schmidt eigenvalue bound for symmetric positive
unit-determinant operators, the `L¹` Alexandrov trace-perimeter inequality, and the tight
coordinate-sum Brenier Fraenkel-asymmetry bound on bounded open sets of unit-ball volume in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`).

## Main declarations

* `PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_le_of_isOpen_subset_ball`:
  sharp `√δ_F + δ_F` upper bound on `fraenkelAsymmetry volume F` for a bounded open set
  `F ⊆ ball 0 R` of unit-ball volume and finite perimeter.
-/

public section

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Convolution Gradient Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Hilbert–Schmidt eigenvalue bound for SPD unit-determinant operators -/

private lemma sq_sub_one_le_two_mul_sub_log_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (t - 1) ^ 2 ≤ 2 * (t - 1 - Real.log t) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun s ↦ 2 * (s - 1 - Real.log s) - (s - 1) ^ 2
  have hderiv : ∀ s ∈ Ioo 0 1, HasDerivAt g (-2 * (s - 1) ^ 2 / s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 - Real.log x) (1 - s⁻¹) s :=
      ((hasDerivAt_id s).sub_const 1).sub (Real.hasDerivAt_log hs.1.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (s - 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const 1).fun_pow 2
    convert (h1.const_mul 2).sub h2 using 1
    field_simp [hs.1.ne']; ring
  have hanti : AntitoneOn g (Icc t 1) := antitoneOn_of_deriv_nonpos (convex_Icc t 1)
    (((((continuousOn_id.sub continuousOn_const).sub
      (Real.continuousOn_log.mono fun x (hx : x ∈ Icc t 1) ↦
        (ht0.trans_le hx.1).ne')).const_mul 2).sub
      ((continuousOn_id.sub continuousOn_const).pow 2)))
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hderiv x ⟨ht0.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨ht0.trans hx.1, hx.2⟩).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (ht0.trans hx.1).le)
  have hle := hanti (left_mem_Icc.2 ht1) (right_mem_Icc.2 ht1) ht1
  dsimp [g] at hle; norm_num at hle; linarith

private lemma sq_sub_one_le_four_mul_add_two_mul_sq {t : ℝ} (ht : 0 < t) :
    (t - 1) ^ 2 ≤ 4 * (t - 1 - Real.log t) + 2 * (t - 1 - Real.log t) ^ 2 := by
  rcases le_or_gt t 1 with ht1 | h1t
  · have h1 := sq_sub_one_le_two_mul_sub_log_of_le_one ht ht1
    have h2 : 0 ≤ t - 1 - Real.log t := sub_nonneg.2 (Real.log_le_sub_one_of_pos ht)
    nlinarith [sq_nonneg (t - 1 - Real.log t)]
  let h : ℝ → ℝ := fun s ↦ s - 1 - Real.log s
  let F : ℝ → ℝ := fun s ↦ 4 * h s + 2 * (h s) ^ 2 - (s - 1) ^ 2
  have hderiv : ∀ s ∈ Ioi (1 : ℝ),
      HasDerivAt F (2 * ((s - 1) / s) * (s - 2 * Real.log s)) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hh : HasDerivAt h (1 - s⁻¹) s :=
      ((hasDerivAt_id s).sub_const 1).sub (Real.hasDerivAt_log hs0)
    have hsq : HasDerivAt (fun x ↦ (h x) ^ 2) (2 * h s * (1 - s⁻¹)) s := by
      simpa [mul_assoc] using hh.fun_pow 2
    have hp : HasDerivAt (fun x ↦ (x - 1) ^ 2) (2 * (s - 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const 1).fun_pow 2
    convert ((hh.const_mul 4).add (hsq.const_mul 2)).sub hp using 1
    dsimp [h]; field_simp [hs0]; ring
  have hmono : MonotoneOn F (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (by
      have hc : ContinuousOn h (Ici 1) := (continuousOn_id.sub continuousOn_const).sub
        (Real.continuousOn_log.mono fun x (hx : x ∈ Ici 1) ↦ (zero_lt_one.trans_le hx).ne')
      exact ((hc.const_mul 4).add ((hc.pow 2).const_mul 2)).sub
        ((continuousOn_id.sub continuousOn_const).pow 2))
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hderiv x hx).deriv]
      have hx1 : 1 < x := mem_Ioi.1 hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hlog : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hx0)
      have hlog_eq : Real.log x = Real.log (x / 2) + Real.log 2 := by
        rw [Real.log_div hx0.ne' two_ne_zero]; ring
      have h2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hpos : 0 < x - 2 * Real.log x := by rw [hlog_eq]; linarith
      exact mul_nonneg (mul_nonneg zero_le_two (div_nonneg (by linarith) hx0.le)) hpos.le)
  have hle := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 h1t.le) h1t.le
  dsimp [F, h] at hle; norm_num at hle; linarith

private lemma sum_sq_sub_one_le_of_prod_eq_one {n : ℕ} {lam : Fin n → ℝ}
    (hpos : ∀ i, 0 < lam i) (hprod : ∏ i, lam i = 1) :
    ∑ i, (lam i - 1) ^ 2 ≤
      4 * ((∑ i, lam i) - (n : ℝ)) + 2 * ((∑ i, lam i) - (n : ℝ)) ^ 2 := by
  let h : Fin n → ℝ := fun i ↦ lam i - 1 - Real.log (lam i)
  have hh_nn : ∀ i, 0 ≤ h i := fun i ↦ sub_nonneg.2 (Real.log_le_sub_one_of_pos (hpos i))
  have hlog_sum : ∑ i, Real.log (lam i) = 0 := by
    rw [← Real.log_prod fun i _ ↦ (hpos i).ne', hprod, Real.log_one]
  have hh_sum : ∑ i, h i = (∑ i, lam i) - (n : ℝ) := by
    simp [h, Finset.sum_sub_distrib, hlog_sum]
  have hh_sq : ∑ i, (h i) ^ 2 ≤ (∑ i, h i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hh_nn j) (Finset.mem_univ i)) (hh_nn i)
  calc ∑ i, (lam i - 1) ^ 2
      ≤ ∑ i, (4 * h i + 2 * (h i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ sq_sub_one_le_four_mul_add_two_mul_sq (hpos i)
    _ = 4 * ∑ i, h i + 2 * ∑ i, (h i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * ((∑ i, lam i) - (n : ℝ)) + 2 * ((∑ i, lam i) - (n : ℝ)) ^ 2 := by
        rw [← hh_sum]; gcongr

private lemma sum_norm_apply_sub_id_basis_le {n : ℕ} {H : Euc n →L[ℝ] Euc n}
    (hpos : (H : Euc n →ₗ[ℝ] Euc n).IsPositive)
    (hdet : LinearMap.det (H : Euc n →ₗ[ℝ] Euc n) = 1) :
    ∑ i : Fin n, ‖(H - ContinuousLinearMap.id ℝ (Euc n))
        (EuclideanSpace.single i (1 : ℝ))‖ ≤
      Real.sqrt n * (2 * Real.sqrt (LinearMap.trace ℝ (Euc n) H - (n : ℝ)) +
        Real.sqrt 2 * (LinearMap.trace ℝ (Euc n) H - (n : ℝ))) := by
  have hn : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hsymm := hpos.isSymmetric
  let b := hsymm.eigenvectorBasis hn
  let lam := hsymm.eigenvalues hn
  have hprod : ∏ i, lam i = 1 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (hsymm.det_eq_prod_eigenvalues hn).symm.trans hdet
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ lt_of_le_of_ne (hpos.nonneg_eigenvalues hn i)
    fun h0 ↦ by linarith [Finset.prod_eq_zero (Finset.mem_univ i) h0.symm]
  have htr : LinearMap.trace ℝ (Euc n) H = ∑ i, lam i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.trace_eq_sum_eigenvalues hn
  set S : ℝ := LinearMap.trace ℝ (Euc n) H - (n : ℝ)
  have hS_nn : 0 ≤ S := by
    obtain ⟨hS, -⟩ := sum_abs_sub_one_le_sqrt_of_prod_eq_one hlam_pos hprod
    rwa [← htr] at hS
  let e : Fin n → Euc n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_sq : ∑ i : Fin n, ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖ ^ 2 =
      ∑ j : Fin n, (lam j - 1) ^ 2 := by
    have hpt : ∀ i : Fin n, ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖ ^ 2 =
        ∑ j : Fin n, (lam j - 1) ^ 2 * (b.repr (e i) j) ^ 2 := fun i ↦ by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sub_apply, ContinuousLinearMap.id_apply, map_sub,
        PiLp.sub_apply]
      have h1 := hsymm.eigenvectorBasis_apply_self_apply hn (e i) j
      simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at h1
      change (b.repr (H (e i)) j - b.repr (e i) j) ^ 2 = _
      rw [h1]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hcol : ∑ i : Fin n, (b.repr (e i) j) ^ 2 = 1 := by
      have h1 : ∀ i : Fin n, (b.repr (e i) j) ^ 2 = ‖(b j) i‖ ^ 2 := fun i ↦ by
        rw [b.repr_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left,
          Real.norm_eq_abs, sq_abs]
        simp
      simp_rw [h1, ← EuclideanSpace.norm_sq_eq]
      rw [b.orthonormal.1 j, one_pow]
    rw [hcol, mul_one]
  have hcs : (∑ i : Fin n, ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖) ^ 2 ≤
      (n : ℝ) * (4 * S + 2 * S ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
      fun i ↦ ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h1
    calc (∑ i : Fin n, ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n,
            ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖ ^ 2 := h1
      _ = (n : ℝ) * ∑ j : Fin n, (lam j - 1) ^ 2 := by rw [he_sq]
      _ ≤ (n : ℝ) * (4 * S + 2 * S ^ 2) := by
          gcongr; simpa [S, htr] using sum_sq_sub_one_le_of_prod_eq_one hlam_pos hprod
  have hsqrt_split : Real.sqrt (4 * S + 2 * S ^ 2) ≤ 2 * Real.sqrt S + Real.sqrt 2 * S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hsq2 : (Real.sqrt 2 * S) ^ 2 = 2 * S ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hsq4 : (2 * Real.sqrt S) ^ 2 = 4 * S := by
      rw [mul_pow, Real.sq_sqrt hS_nn]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg S) (mul_nonneg (Real.sqrt_nonneg 2) hS_nn)]
  calc ∑ i : Fin n, ‖(H - ContinuousLinearMap.id ℝ (Euc n)) (e i)‖
      ≤ Real.sqrt ((n : ℝ) * (4 * S + 2 * S ^ 2)) := Real.le_sqrt_of_sq_le hcs
    _ = Real.sqrt n * Real.sqrt (4 * S + 2 * S ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ ≤ Real.sqrt n * (2 * Real.sqrt S + Real.sqrt 2 * S) :=
        mul_le_mul_of_nonneg_left hsqrt_split (Real.sqrt_nonneg n)

/-! ### 2. Trace bound and tight coordinate-sum Brenier estimate on bounded open sets -/

private lemma bump_normed_zero_of_notMem {n : ℕ} (ρ : ContDiffBump (0 : Euc n)) {y : Euc n}
    (hy : y ∉ Metric.closedBall (0 : Euc n) ρ.rOut) : ρ.normed volume y = 0 :=
  Function.notMem_support.1 (by
    rw [ρ.support_normed_eq (μ := volume)]; exact fun h ↦ hy (ball_subset_closedBall h))

private lemma setIntegral_trace_fderiv_le_perimeter {n : ℕ} {F : Set (Euc n)} {x₀ : Euc n}
    {R : ℝ} (hR : 0 ≤ R) (hF_meas : NullMeasurableSet F volume)
    (hF_sub : F ⊆ Metric.ball x₀ R) (hperim : perimeter volume ⊤ F < ⊤)
    {Φ : Euc n → Euc n} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_norm : ∀ x, ‖Φ x‖ ≤ 1) :
    ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ Φ x : Euc n →ₗ[ℝ] Euc n) ≤
      (perimeter volume ⊤ F).toReal := by
  rw [setIntegral_trace_fderiv_eq_integral_inner_outerNormal_of_subset_ball hR hF_meas hF_sub
    hperim hΦ_cd]
  have hu : LocallyIntegrableOn (F.indicator (1 : Euc n → ℝ)) (⊤ : Opens (Euc n)) volume := by
    refine ((locallyIntegrable_const (1 : ℝ)).indicator
      (measurableSet_toMeasurable volume F)).congr ?_ |>.locallyIntegrableOn _
    filter_upwards [hF_meas.toMeasurable_ae_eq] with x hx
    change (toMeasurable volume F).indicator (1 : Euc n → ℝ) x =
      F.indicator (1 : Euc n → ℝ) x
    by_cases hxF : x ∈ F <;> simp [hxF, hx.2, mt hx.1]
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens (Euc n)) →
      ∃ U : Opens (Euc n), K ⊆ (U : Set (Euc n)) ∧
        totalVariationOn volume U (F.indicator 1) ≠ ⊤ :=
    fun K _ _ ↦ ⟨⊤, subset_univ K, by rw [← perimeter_def]; exact hperim.ne⟩
  have hlam_univ : variationMeasure volume ⊤ (F.indicator 1) univ = perimeter volume ⊤ F := by
    rw [perimeter_def]; exact variationMeasure_univ hu hfin
  set lam := variationMeasure volume ⊤ (F.indicator 1)
  have hlam_fin : IsFiniteMeasure lam := ⟨by rw [hlam_univ]; exact hperim⟩
  have hν_norm : ∀ᵐ y : (⊤ : Opens (Euc n)) ∂lam, ‖outerNormal volume ⊤ F y‖ = 1 :=
    ae_mem_reducedBoundary.mono fun _ hy ↦ norm_outerNormal hy
  have hν_int : Integrable (fun y : (⊤ : Opens (Euc n)) ↦ outerNormal volume ⊤ F y) lam :=
    integrableOn_univ.1 (integrableOn_outerNormal (measure_ne_top lam univ))
  have hint_inn :
      Integrable (fun y : (⊤ : Opens (Euc n)) ↦ ⟪Φ y, outerNormal volume ⊤ F y⟫) lam :=
    (integrable_const (1 : ℝ)).mono'
      ((hΦ_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable.inner
        hν_int.aestronglyMeasurable)
      (hν_norm.mono fun y hy1 ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [hy1, mul_one]; exact hΦ_norm y))
  refine (integral_mono_ae hint_inn (integrable_const 1) (hν_norm.mono fun y hy1 ↦
    (real_inner_le_norm _ _).trans (by rw [hy1, mul_one]; exact hΦ_norm y))).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def]; congr 1

private lemma setIntegral_trace_alexandrov_le_perimeter {n : ℕ} (hn : 1 ≤ n)
    {F : Set (Euc n)} (hF_open : IsOpen F) {R : ℝ} (hR : 0 ≤ R) (hF_sub : F ⊆ Metric.ball 0 R)
    (hF_perim : perimeter volume ⊤ F < ⊤)
    {v_real : Euc n → ℝ} (hv_cont : Continuous v_real)
    (hv_lip : ∀ x y, v_real x - v_real y ≤ ‖x - y‖) (hv_conv : ConvexOn ℝ univ v_real)
    {T : Euc n → Euc n} (hT_meas : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (hT_grad : ∀ᵐ z ∂volume, HasGradientAt v_real (T z) z)
    {S₀ : Set (Euc n)} (hS₀_ae : (univ : Set (Euc n)) =ᵐ[volume] S₀)
    {H : Euc n → Euc n →L[ℝ] Euc n} (hHm : Measurable H)
    {v : Euc n → EReal}
    (hS_prop : ∀ z ∈ S₀, subdifferential (innerₗ (Euc n)) v z = {T z} ∧
      (H z).IsPositive ∧
      ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (Euc n)) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖)
    (hdet_vol : ∀ᵐ x ∂volume, x ∈ F → (H x).det = 1) (hH_int : IntegrableOn H F volume) :
    ∫ x in F, LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n) ≤
      (perimeter volume ⊤ F).toReal := by
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_vol_lt : volume F < ⊤ := (measure_mono hF_sub).trans_lt measure_ball_lt_top
  let trH : Euc n → ℝ := fun x ↦ LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)
  have htrH_eq : trH = fun x ↦ TauCeti.traceCLM ℝ (Euc n) (H x) :=
    funext fun x ↦ (TauCeti.traceCLM_apply (H x)).symm
  have htrH_meas : Measurable trH :=
    htrH_eq ▸ (TauCeti.traceCLM ℝ (Euc n)).continuous.measurable.comp hHm
  have htrH_int : IntegrableOn trH F volume := by
    rw [htrH_eq]; exact (TauCeti.traceCLM ℝ (Euc n)).integrable_comp hH_int
  have htrH_nn : ∀ᵐ x ∂volume.restrict F, 0 ≤ trH x := by
    filter_upwards [ae_restrict_of_ae hS₀_ae,
      (ae_restrict_iff' hF_meas).2 hdet_vol] with x hxS hxd
    obtain ⟨hsub, -⟩ := opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one
      (hS_prop x (by simpa using hxS)).2.1 hxd
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hFc_ne : Fᶜ.Nonempty := ⟨(R + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ),
    fun hmem ↦ by
      have hb := mem_ball_zero_iff.1 (hF_sub hmem)
      rw [norm_smul, Real.norm_of_nonneg (by linarith), PiLp.norm_single, norm_one,
        mul_one] at hb
      linarith⟩
  let K : ℝ → Set (Euc n) := fun r ↦ {x ∈ F | r < Metric.infDist x Fᶜ}
  have hK_open : ∀ r, IsOpen (K r) := fun r ↦
    hF_open.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Fᶜ))
  have hK_sub : ∀ r, K r ⊆ F := fun _ _ hx ↦ hx.1
  let H_trunc : Euc n → (Euc n →L[ℝ] Euc n) := F.indicator H
  have hH_trunc_int : Integrable H_trunc volume := hH_int.integrable_indicator hF_meas
  let tr_trunc : Euc n → ℝ := F.indicator trH
  have htr_trunc_int : Integrable tr_trunc volume := htrH_int.integrable_indicator hF_meas
  have htr_trunc_nn : ∀ᵐ z ∂volume, 0 ≤ tr_trunc z := by
    rw [ae_iff]
    have hsub : {z | ¬ 0 ≤ tr_trunc z} ⊆ {z ∈ F | ¬ 0 ≤ trH z} := fun z hz ↦ by
      by_cases hzF : z ∈ F
      · exact ⟨hzF, by simpa [tr_trunc, hzF] using hz⟩
      · simp [tr_trunc, hzF] at hz
    have hnull : volume {z ∈ F | ¬ 0 ≤ trH z} = 0 := by
      have := htrH_nn; rw [ae_iff, Measure.restrict_apply₀' hF_meas.nullMeasurableSet] at this
      simpa [Set.inter_comm, Set.inter_def] using this
    exact measure_mono_null hsub hnull
  have hH_symm : ∀ᵐ z ∂volume,
      ((H_trunc z : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsSymmetric :=
    hS₀_ae.mono fun z hz ↦ by
      by_cases hF : z ∈ F
      · simp [H_trunc, hF, (hS_prop z (by simpa using hz)).2.1.isSymmetric]
      · simp [H_trunc, hF]
  have hK3_le : ∀ k : ℕ,
      ∫ z in K (3 / ((k : ℝ) + 1)), trH z ≤ (perimeter volume ⊤ F).toReal := fun k ↦ by
    set r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    let ρ : ContDiffBump (0 : Euc n) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let φ : Euc n → ℝ := ρ.normed volume
    let T_ρ : Euc n → Euc n := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
    obtain ⟨hT_cd, hT_bd, hT_pos⟩ :=
      mollify_gradient_eq_and_pos hv_cont hv_lip hv_conv hT_meas hT_norm hT_grad ρ
    let B_ρ : Euc n → (Euc n →L[ℝ] Euc n) :=
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc
    let trT : Euc n → ℝ :=
      fun x ↦ LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ρ x : Euc n →ₗ[ℝ] Euc n)
    let trB : Euc n → ℝ :=
      fun x ↦ LinearMap.trace ℝ (Euc n) (B_ρ x : Euc n →ₗ[ℝ] Euc n)
    have hK_ball : ∀ x ∈ K r, ∀ y ∈ Metric.closedBall (0 : Euc n) r, x - y ∈ F :=
      fun x hx y hy ↦ by
        by_contra hnot
        have hle := Metric.infDist_le_dist_of_mem (x := x) (show x - y ∈ Fᶜ from hnot)
        rw [dist_eq_norm, sub_sub_cancel] at hle
        exact not_lt_of_ge (hle.trans (mem_closedBall_zero_iff.1 hy)) hx.2
    have hB_le_T : ∀ x ∈ K r, trB x ≤ trT x := fun x hx ↦ by
      have hpos := mollify_fderiv_sub_conv_hessian_isPositive hT_meas hT_norm hS₀_ae hHm hS_prop
        hH_trunc_int ρ hT_pos (fun y hy ↦ indicator_of_mem (hK_ball x hx y hy) _) hH_symm
      rw [← ContinuousLinearMap.toLinearMap_sub] at hpos
      have hnorm := opNorm_le_trace_of_isPositive (A := fderiv ℝ T_ρ x - B_ρ x) hpos
      rw [ContinuousLinearMap.toLinearMap_sub, map_sub] at hnorm
      exact sub_nonneg.1 ((norm_nonneg _).trans hnorm)
    have htrT_cont : Continuous trT :=
      ((TauCeti.traceCLM ℝ (Euc n)).continuous.comp
        (hT_cd.continuous_fderiv (by simp))).congr
        fun x ↦ by simp [trT, T_ρ, φ, TauCeti.traceCLM_apply]
    have htrT_int : IntegrableOn trT F volume :=
      (htrT_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        (hF_sub.trans ball_subset_closedBall)
    have htrT_nn : ∀ x, 0 ≤ trT x := fun x ↦
      (norm_nonneg _).trans (opNorm_le_trace_of_isPositive (hT_pos x))
    have hT_perim : ∫ x in F, trT x ≤ (perimeter volume ⊤ F).toReal :=
      setIntegral_trace_fderiv_le_perimeter hR hF_meas.nullMeasurableSet hF_sub hF_perim
        (hT_cd.of_le (by simp)) hT_bd
    have hB_cont : Continuous B_ρ :=
      ((ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
        (ρ.contDiff_normed (μ := volume) (n := 0)) hH_trunc_int.locallyIntegrable).continuous
    have htrB_cont : Continuous trB :=
      ((TauCeti.traceCLM ℝ (Euc n)).continuous.comp hB_cont).congr fun x ↦ by
        simp [trB, TauCeti.traceCLM_apply]
    have htrB_int : IntegrableOn trB (K r) volume :=
      ((htrB_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        (hF_sub.trans ball_subset_closedBall)).mono_set (hK_sub r)
    have hB_le_perim : ∫ x in K r, trB x ≤ (perimeter volume ⊤ F).toReal := by
      calc ∫ x in K r, trB x
          ≤ ∫ x in K r, trT x := setIntegral_mono_on htrB_int (htrT_int.mono_set (hK_sub r))
              (hK_open r).measurableSet hB_le_T
        _ ≤ ∫ x in F, trT x := setIntegral_mono_set htrT_int (Eventually.of_forall htrT_nn)
              (Eventually.of_forall (hK_sub r))
        _ ≤ (perimeter volume ⊤ F).toReal := hT_perim
    obtain ⟨Cφ, hCφ⟩ :=
      (ρ.hasCompactSupport_normed (μ := volume)).isCompact.exists_bound_of_continuousOn
        (ρ.continuous_normed (μ := volume)).continuousOn
    have hφ_bd : ∀ w, |φ w| ≤ max Cφ 0 := fun w ↦ by
      by_cases hw : w ∈ tsupport φ
      · exact (hCφ w hw).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hw, abs_zero]; exact le_max_right _ _
    let f : Euc n × Euc n → ℝ := fun p ↦
      (K r).indicator (1 : Euc n → ℝ) p.1 * φ (p.1 - p.2) * tr_trunc p.2
    have hf_meas : AEStronglyMeasurable f (volume.prod volume) :=
      ((((measurable_one.indicator (hK_open r).measurableSet).comp measurable_fst).mul
        ((ρ.continuous_normed (μ := volume)).measurable.comp
          (measurable_fst.sub measurable_snd))).mul
          ((htrH_meas.indicator hF_meas).comp measurable_snd)).aestronglyMeasurable
    have hK_ind_int : Integrable ((K r).indicator (1 : Euc n → ℝ)) volume :=
      (integrableOn_const ((measure_mono (hK_sub r)).trans_lt hF_vol_lt).ne).integrable_indicator
        (hK_open r).measurableSet
    have hf_int : Integrable f (volume.prod volume) := by
      refine ((hK_ind_int.mul_prod htr_trunc_int.norm).const_mul (max Cφ 0)).mono' hf_meas
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [f]
      have h0 : 0 ≤ (K r).indicator (1 : Euc n → ℝ) p.1 :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) p.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
      have h1 := mul_le_mul_of_nonneg_left (hφ_bd (p.1 - p.2)) h0
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (tr_trunc p.2))
      simpa only [mul_assoc, mul_left_comm, mul_comm, Real.norm_eq_abs] using h2
    have hLHS_eq : ∫ x, ∫ z, f (x, z) = ∫ x in K r, trB x := by
      rw [← integral_indicator (hK_open r).measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K r
      · simp only [f, indicator_of_mem hx, Pi.one_apply, one_mul]
        have hexB := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.continuous_normed (μ := volume))
          hH_trunc_int.locallyIntegrable x
        have htrB_eq : trB x = ∫ y, φ y * tr_trunc (x - y) := by
          have h1 := ((TauCeti.traceCLM ℝ (Euc n)).integral_comp_comm hexB).symm
          dsimp only [trB]; rw [← TauCeti.traceCLM_apply]
          refine h1.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
          change TauCeti.traceCLM ℝ (Euc n) (φ y • H_trunc (x - y)) = _
          rw [map_smul, smul_eq_mul]
          by_cases hxy : x - y ∈ F <;>
            simp [H_trunc, tr_trunc, trH, TauCeti.traceCLM_apply, hxy]
        rw [htrB_eq, ← integral_sub_left_eq_self (fun z ↦ φ (x - z) * tr_trunc z) volume x]
        simp [sub_sub_cancel]
      · simp [f, hx]
    have hRHS_ge : ∫ z in K (3 * r), trH z ≤ ∫ z, ∫ x, f (x, z) := by
      have hfun : (fun z ↦ ∫ x, f (x, z)) =
          fun z ↦ (∫ x, (K r).indicator (1 : Euc n → ℝ) x * φ (x - z)) * tr_trunc z :=
        funext fun z ↦ by
          simp only [f]; rw [← integral_mul_const]
      rw [hfun]
      have hint_RHS : Integrable (fun z ↦
          (∫ x, (K r).indicator (1 : Euc n → ℝ) x * φ (x - z)) * tr_trunc z) volume := by
        simpa [hfun] using hf_int.integral_prod_right
      have hint_K3 : IntegrableOn trH (K (3 * r)) volume := htrH_int.mono_set (hK_sub (3 * r))
      rw [← integral_indicator (hK_open (3 * r)).measurableSet]
      refine integral_mono_ae (hint_K3.integrable_indicator (hK_open (3 * r)).measurableSet)
        hint_RHS ?_
      filter_upwards [htr_trunc_nn] with z hz_nn
      by_cases hz : z ∈ K (3 * r)
      · have hzF : z ∈ F := (hK_sub (3 * r)) hz
        rw [indicator_of_mem hz, show tr_trunc z = trH z from indicator_of_mem hzF _]
        have hball_Kr : ∀ x, x ∉ K r → φ (x - z) = 0 := fun x hxK ↦ by
          by_contra hne
          have hmem : x - z ∈ Metric.closedBall (0 : Euc n) r := by
            by_contra hnot
            exact hne (bump_normed_zero_of_notMem ρ hnot)
          have hxF : x ∈ F := by
            by_contra hnot
            have hle := Metric.infDist_le_dist_of_mem (x := z) (show x ∈ Fᶜ from hnot)
            rw [dist_comm, dist_eq_norm] at hle
            have h1 := mem_closedBall_zero_iff.1 hmem
            linarith [hz.2]
          have hinf : r < Metric.infDist x Fᶜ := by
            have hle2 : 2 * r ≤ Metric.infDist x Fᶜ :=
              (Metric.le_infDist hFc_ne).2 fun p hp ↦ by
                have htri := dist_triangle z x p
                have hzp : 3 * r < dist z p :=
                  lt_of_lt_of_le hz.2 (Metric.infDist_le_dist_of_mem hp)
                have hzx : dist z x ≤ r := by
                  rw [dist_comm, dist_eq_norm]; exact mem_closedBall_zero_iff.1 hmem
                linarith
            linarith
          exact hxK ⟨hxF, hinf⟩
        have hone : ∫ x, (K r).indicator (1 : Euc n → ℝ) x * φ (x - z) = 1 := by
          have h1 : (fun x ↦ (K r).indicator (1 : Euc n → ℝ) x * φ (x - z)) =
              fun x ↦ φ (x - z) := funext fun x ↦ by
            by_cases hxK : x ∈ K r
            · simp [hxK]
            · simp [hxK, hball_Kr x hxK]
          rw [h1, integral_sub_right_eq_self φ z, ρ.integral_normed]
        rw [hone, one_mul]
      · rw [indicator_of_notMem hz]
        refine mul_nonneg (integral_nonneg fun x ↦ mul_nonneg
          (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (ρ.nonneg_normed _)) hz_nn
    have hswap : ∫ z, ∫ x, f (x, z) = ∫ x, ∫ z, f (x, z) :=
      (integral_integral_swap (f := fun x z ↦ f (x, z)) hf_int).symm
    have h3r : 3 / ((k : ℝ) + 1) = 3 * r := by simp [r, div_eq_mul_inv]
    rw [h3r]
    exact hRHS_ge.trans (hswap ▸ hLHS_eq ▸ hB_le_perim)
  have hlim : Tendsto (fun k : ℕ ↦ ∫ z in K (3 / ((k : ℝ) + 1)), trH z) atTop
      (𝓝 (∫ z in F, trH z)) := by
    simp_rw [← integral_indicator (hK_open _).measurableSet]
    rw [← integral_indicator hF_meas]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖tr_trunc z‖)
      (fun k ↦ (htrH_meas.indicator (hK_open _).measurableSet).aestronglyMeasurable)
      htr_trunc_int.norm (fun k ↦ Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ K (3 / ((k : ℝ) + 1))
        · dsimp only [tr_trunc]
          rw [indicator_of_mem hz, indicator_of_mem ((hK_sub _) hz)]
        · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg _)
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ F
    · have hpos : 0 < Metric.infDist z Fᶜ / 3 := div_pos
        ((hF_open.isClosed_compl.notMem_iff_infDist_pos hFc_ne).1 (not_not.2 hz)) (by norm_num)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h3 : 3 / ((k : ℝ) + 1) < Metric.infDist z Fᶜ := by
        rw [show (3 : ℝ) / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) by ring]
        linarith
      rw [indicator_of_mem (show z ∈ K (3 / ((k : ℝ) + 1)) from ⟨hz, h3⟩),
        indicator_of_mem hz]
    · simp [hz, show ∀ k : ℕ, z ∉ K (3 / ((k : ℝ) + 1)) from fun k h ↦ hz h.1]
  exact le_of_tendsto hlim (Eventually.of_forall hK3_le)

private lemma mollify_hessian_basis_err_le {n : ℕ} {F K_ε : Set (Euc n)}
    (hF_meas : MeasurableSet F) (hK_sub : K_ε ⊆ F) (hK_meas : MeasurableSet K_ε)
    (ρ : ContDiffBump (0 : Euc n))
    (hK_ball : ∀ x ∈ K_ε, ∀ y ∈ Metric.closedBall 0 ρ.rOut, x - y ∈ F)
    {H : Euc n → Euc n →L[ℝ] Euc n} (hH_int : IntegrableOn H F volume)
    (hH_err_int : IntegrableOn (fun x ↦ ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖) F volume)
    {R₀ : ℝ} (hF_sub : F ⊆ Metric.ball 0 R₀) :
    let B_ε := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (F.indicator H)
    ∫ x in K_ε, ∑ i : Fin n,
        ‖(B_ε x - ContinuousLinearMap.id ℝ (Euc n)) (EuclideanSpace.single i (1 : ℝ))‖ ≤
      ∫ z in F, ∑ i : Fin n,
        ‖(H z - ContinuousLinearMap.id ℝ (Euc n)) (EuclideanSpace.single i (1 : ℝ))‖ := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  let e : Fin n → Euc n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let φ : Euc n → ℝ := ρ.normed volume
  let H_trunc : Euc n → (Euc n →L[ℝ] Euc n) := F.indicator H
  let B_ε : Euc n → (Euc n →L[ℝ] Euc n) :=
    φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc
  have hH_trunc_int : Integrable H_trunc volume := hH_int.integrable_indicator hF_meas
  let g_err : Euc n → ℝ := F.indicator fun z ↦ ∑ i : Fin n, ‖(H z - idE) (e i)‖
  have hg_err_eq : g_err = F.indicator fun z ↦ ∑ i : Fin n, ‖(H_trunc z - idE) (e i)‖ := by
    ext z; by_cases hz : z ∈ F <;> simp [g_err, H_trunc, hz]
  have hg_err_int : Integrable g_err volume := by
    refine (IntegrableOn.integrable_indicator (hH_err_int.const_mul (n : ℝ)) hF_meas).mono'
      (hg_err_eq ▸ (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        ((hH_trunc_int.aestronglyMeasurable.sub
          aestronglyMeasurable_const).apply_continuousLinearMap (e i)).norm).indicator hF_meas)
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ F
    · simp only [g_err, indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      calc ∑ i : Fin n, ‖(H z - idE) (e i)‖
          ≤ ∑ _i : Fin n, ‖H z - idE‖ := Finset.sum_le_sum fun i _ ↦
            ((H z - idE).le_opNorm (e i)).trans_eq (by simp [e])
        _ = (n : ℝ) * ‖H z - idE‖ := by simp
    · simp [g_err, hz]
  have hB_cont : Continuous B_ε :=
    ((ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
      (ρ.contDiff_normed (μ := volume) (n := 0)) hH_trunc_int.locallyIntegrable).continuous
  have hB_err_cont : Continuous (fun x ↦ ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.apply ℝ (Euc n) (e i)).continuous.comp
        (hB_cont.sub continuous_const)).norm
  let conv_g : Euc n → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_err
  have hconv_int : Integrable conv_g volume :=
    (ρ.integrable_normed (μ := volume)).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hg_err_int
  have hpt : ∀ x ∈ K_ε, ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖ ≤ conv_g x := fun x hxK ↦ by
    have hexB := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.continuous_normed (μ := volume))
      hH_trunc_int.locallyIntegrable x
    simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] at hexB
    have hdiff_int : Integrable (fun y ↦ φ y • (H_trunc (x - y) - idE)) volume :=
      (hexB.sub (ρ.integrable_normed.smul_const _)).congr
        (Eventually.of_forall fun y ↦ by dsimp only [φ, Pi.sub_apply]; rw [← smul_sub])
    have hdiff_eq : B_ε x - idE = ∫ y, φ y • (H_trunc (x - y) - idE) := by
      conv_lhs => rw [show idE = ∫ y, φ y • idE by
        rw [integral_smul_const, ρ.integral_normed, one_smul]]
      change (∫ y, φ y • H_trunc (x - y)) - ∫ y, φ y • idE = _
      rw [← integral_sub hexB (ρ.integrable_normed.smul_const _)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only [φ, Pi.sub_apply]; rw [← smul_sub])
    have hint_y : ∀ i : Fin n,
        Integrable (fun y ↦ φ y * ‖(H_trunc (x - y) - idE) (e i)‖) volume := fun i ↦
      ((ContinuousLinearMap.apply ℝ (Euc n) (e i)).integrable_comp hdiff_int).norm.congr
        (Eventually.of_forall fun y ↦ by
          dsimp only [φ]
          simp only [ContinuousLinearMap.apply_apply, smul_apply, norm_smul,
            Real.norm_of_nonneg (ρ.nonneg_normed y)])
    have hsum_i : ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖ ≤
        ∑ i : Fin n, ∫ y, φ y * ‖(H_trunc (x - y) - idE) (e i)‖ :=
      Finset.sum_le_sum fun i _ ↦ by
        have happ :=
          ((ContinuousLinearMap.apply ℝ (Euc n) (e i)).integral_comp_comm hdiff_int).symm
        dsimp only [ContinuousLinearMap.apply_apply] at happ
        rw [hdiff_eq, happ]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
          fun y ↦ ?_))
        simp [φ, norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed y)]
    refine hsum_i.trans ?_
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_y i]
    refine le_of_eq (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
    dsimp only [conv_g, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      H_trunc, g_err]
    rw [← Finset.mul_sum]
    by_cases hy : y ∈ Metric.closedBall (0 : Euc n) ρ.rOut
    · rw [indicator_of_mem (hK_ball x hxK y hy), indicator_of_mem (hK_ball x hxK y hy)]
    · simp [φ, bump_normed_zero_of_notMem ρ hy]
  have hint_K : IntegrableOn (fun x ↦ ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖) K_ε volume :=
    ((hB_err_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set
      (hF_sub.trans ball_subset_closedBall)).mono_set hK_sub
  calc ∫ x in K_ε, ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖
      ≤ ∫ x in K_ε, conv_g x := setIntegral_mono_on hint_K hconv_int.integrableOn hK_meas hpt
    _ ≤ ∫ x, conv_g x := setIntegral_le_integral hconv_int (Eventually.of_forall fun x ↦
        integral_nonneg fun y ↦ mul_nonneg (ρ.nonneg_normed y)
          (indicator_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) _))
    _ = (∫ y, φ y) * (∫ z, g_err z) :=
        integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed hg_err_int
    _ = ∫ z in F, ∑ i : Fin n, ‖(H z - idE) (e i)‖ := by
        rw [ρ.integral_normed, one_mul, integral_indicator hF_meas]

private lemma brenier_mollify_estimates {n : ℕ} (hn1 : 1 ≤ n)
    {F : Set (Euc n)} (hF_open : IsOpen F) {R : ℝ} (hR : 0 ≤ R) (hF_sub : F ⊆ Metric.ball 0 R)
    (hF_vol : volume F = volume (Metric.ball (0 : Euc n) 1))
    (hF_perim : perimeter volume ⊤ F < ⊤)
    {v_real : Euc n → ℝ} (hv_cont : Continuous v_real)
    (hv_lip : ∀ x y, v_real x - v_real y ≤ ‖x - y‖) (hv_conv : ConvexOn ℝ univ v_real)
    {T : Euc n → Euc n} (hT_meas : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (hT_grad_ae : ∀ᵐ z ∂volume, HasGradientAt v_real (T z) z)
    {S₀ : Set (Euc n)} (hS₀_ae : (univ : Set (Euc n)) =ᵐ[volume] S₀)
    {H : Euc n → Euc n →L[ℝ] Euc n} (hHm : Measurable H) {v : Euc n → EReal}
    (hS_prop : ∀ z ∈ S₀, subdifferential (innerₗ (Euc n)) v z = {T z} ∧ (H z).IsPositive ∧
      ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (Euc n)) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖)
    (hdet_vol : ∀ᵐ x ∂volume, x ∈ F → (H x).det = 1) (hH_int_F : IntegrableOn H F volume)
    (hH_err_int : IntegrableOn (fun x ↦ ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖) F volume)
    (hH_err_bound : ∫ x in F, ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
      Real.sqrt (((perimeter volume ⊤ F).toReal -
          (n : ℝ) * volume.real (Metric.ball (0 : Euc n) 1)) *
        (4 * (n : ℝ) * volume.real (Metric.ball (0 : Euc n) 1) +
          2 * ((perimeter volume ⊤ F).toReal -
            (n : ℝ) * volume.real (Metric.ball (0 : Euc n) 1)))))
    (hH_basis_le : ∫ z in F, ∑ i : Fin n,
        ‖(H z - ContinuousLinearMap.id ℝ (Euc n)) (EuclideanSpace.single i (1 : ℝ))‖ ≤
      Real.sqrt n * (2 * Real.sqrt (volume.real (Metric.ball (0 : Euc n) 1) *
          ((perimeter volume ⊤ F).toReal -
            (n : ℝ) * volume.real (Metric.ball (0 : Euc n) 1))) +
        Real.sqrt 2 * ((perimeter volume ⊤ F).toReal -
          (n : ℝ) * volume.real (Metric.ball (0 : Euc n) 1))))
    {ε : ℝ} (hε : 0 < ε) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
    let D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
    let K_ε : Set (Euc n) := {x ∈ F | ε < Metric.infDist x Fᶜ}
    let δ_vol : ℝ := volume.real (F \ K_ε)
    ∃ T_ε : Euc n → Euc n,
      ContDiff ℝ ∞ T_ε ∧ (∀ x, ‖T_ε x‖ ≤ 1) ∧
        (∀ x, (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n).IsPositive) ∧
        ((perimeter volume ⊤ F).toReal -
          ∫ x in F, LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n) ≤
            D + (n : ℝ) * δ_vol) ∧
        (∫ x in F,
            |LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n) - (n : ℝ)| ≤
          D + 2 * (n : ℝ) * δ_vol) ∧
        (∫ x in F, ‖fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n)‖ ≤
          Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) + D + ((n : ℝ) + 1) * δ_vol) ∧
        (∑ i : Fin n, ∫ x in F,
            ‖(fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n))
              (EuclideanSpace.single i (1 : ℝ))‖ ≤
          (n : ℝ) * (D + ((n : ℝ) + 1) * δ_vol) +
            Real.sqrt n * (2 * Real.sqrt (ωₙ * D) + Real.sqrt 2 * D)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
  let K_ε : Set (Euc n) := {x ∈ F | ε < Metric.infDist x Fᶜ}
  set δ_vol : ℝ := volume.real (F \ K_ε)
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_vol_lt : volume F < ⊤ := hF_vol ▸ measure_ball_lt_top
  have hF_real : volume.real F = ωₙ := by simp only [ωₙ, measureReal_def, hF_vol]
  have hK_ε_open : IsOpen K_ε :=
    hF_open.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Fᶜ))
  have hK_ε_meas : MeasurableSet K_ε := hK_ε_open.measurableSet
  have hK_ε_sub : K_ε ⊆ F := fun _ hx ↦ hx.1
  have hK_ε_ball : ∀ x ∈ K_ε, ∀ y ∈ Metric.closedBall (0 : Euc n) ε, x - y ∈ F :=
    fun x hx y hy ↦ by
      by_contra hnot
      have hle := Metric.infDist_le_dist_of_mem (x := x) (show x - y ∈ Fᶜ from hnot)
      rw [dist_eq_norm, sub_sub_cancel] at hle
      exact not_lt_of_ge (hle.trans (mem_closedBall_zero_iff.1 hy)) hx.2
  let ρ : ContDiffBump (0 : Euc n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let φ : Euc n → ℝ := ρ.normed volume
  let H_trunc : Euc n → (Euc n →L[ℝ] Euc n) := F.indicator H
  have hH_trunc_int : Integrable H_trunc volume := hH_int_F.integrable_indicator hF_meas
  let T_ε : Euc n → Euc n := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
  obtain ⟨hT_ε_cd, hT_ε_norm, hT_ε_pos⟩ :=
    mollify_gradient_eq_and_pos hv_cont hv_lip hv_conv hT_meas hT_norm hT_grad_ae ρ
  let B_ε : Euc n → (Euc n →L[ℝ] Euc n) :=
    φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H_trunc
  have hH_symm : ∀ᵐ z ∂volume,
      ((H_trunc z : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsSymmetric :=
    hS₀_ae.mono fun z hz ↦ by
      by_cases hF : z ∈ F
      · simp [H_trunc, hF, (hS_prop z (by simpa using hz)).2.1.isSymmetric]
      · simp [H_trunc, hF]
  have hB_pos_sub : ∀ x ∈ K_ε,
      ((fderiv ℝ T_ε x - B_ε x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsPositive :=
    fun x hxK ↦ by
      have h := mollify_fderiv_sub_conv_hessian_isPositive hT_meas hT_norm hS₀_ae hHm hS_prop
        hH_trunc_int ρ hT_ε_pos (fun y hy ↦ indicator_of_mem (hK_ε_ball x hxK y hy) _) hH_symm
      rwa [← ContinuousLinearMap.toLinearMap_sub] at h
  let trT : Euc n → ℝ :=
    fun x ↦ LinearMap.trace ℝ (Euc n) (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n)
  let trB : Euc n → ℝ :=
    fun x ↦ LinearMap.trace ℝ (Euc n) (B_ε x : Euc n →ₗ[ℝ] Euc n)
  have hint_F : ∀ f : Euc n → ℝ, Continuous f → IntegrableOn f F volume := fun f hf ↦
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      (hF_sub.trans ball_subset_closedBall)
  have htrT_cont : Continuous trT :=
    ((TauCeti.traceCLM ℝ (Euc n)).continuous.comp (hT_ε_cd.continuous_fderiv (by simp))).congr
      fun x ↦ by simp [trT, T_ε, φ, TauCeti.traceCLM_apply]
  have htrT_int : IntegrableOn trT F volume := hint_F trT htrT_cont
  have hfd_err_int : IntegrableOn (fun x ↦ ‖fderiv ℝ T_ε x - idE‖) F volume :=
    hint_F _ ((hT_ε_cd.continuous_fderiv (by simp)).sub continuous_const).norm
  have htr_abs_int : IntegrableOn (fun x ↦ |trT x - (n : ℝ)|) F volume :=
    hint_F _ (htrT_cont.sub continuous_const).abs
  have hgg_le : ∫ x in F, trT x ≤ (perimeter volume ⊤ F).toReal :=
    setIntegral_trace_fderiv_le_perimeter hR hF_meas.nullMeasurableSet hF_sub hF_perim
      (hT_ε_cd.of_le (by simp)) hT_ε_norm
  have htrT_nn : ∀ x, 0 ≤ trT x := fun x ↦
    (norm_nonneg _).trans (opNorm_le_trace_of_isPositive (hT_ε_pos x))
  have htrB_ge_n : ∀ x ∈ K_ε, (n : ℝ) ≤ trB x ∧ trB x ≤ trT x ∧
      ‖fderiv ℝ T_ε x - B_ε x‖ ≤ trT x - trB x := fun x hxK ↦ by
    have hnorm := opNorm_le_trace_of_isPositive (A := fderiv ℝ T_ε x - B_ε x) (hB_pos_sub x hxK)
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub] at hnorm
    have hexB := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.continuous_normed (μ := volume))
      hH_trunc_int.locallyIntegrable x
    have htrB_eq : trB x = ∫ y, φ y * TauCeti.traceCLM ℝ (Euc n) (H_trunc (x - y)) := by
      have h1 := ((TauCeti.traceCLM ℝ (Euc n)).integral_comp_comm hexB).symm
      dsimp only [trB]; rw [← TauCeti.traceCLM_apply]
      refine h1.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
      change TauCeti.traceCLM ℝ (Euc n) (φ y • H_trunc (x - y)) = _
      rw [map_smul, smul_eq_mul]
    have hge : ∀ᵐ y ∂volume,
        φ y * (n : ℝ) ≤ φ y * TauCeti.traceCLM ℝ (Euc n) (H_trunc (x - y)) := by
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hS₀_ae,
         (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hdet_vol]
        with y hyS hyd
      by_cases hy : y ∈ Metric.closedBall (0 : Euc n) ε
      · have hxF : x - y ∈ F := hK_ε_ball x hxK y hy
        obtain ⟨hsub, -⟩ := opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one
          (hS_prop _ (by simpa using hyS)).2.1 (hyd hxF)
        simp only [H_trunc, indicator_of_mem hxF, TauCeti.traceCLM_apply]
        exact mul_le_mul_of_nonneg_left (by linarith) (ρ.nonneg_normed y)
      · simp only [φ, bump_normed_zero_of_notMem ρ hy, zero_mul, le_refl]
    have htrB_int :
        Integrable (fun y ↦ φ y * TauCeti.traceCLM ℝ (Euc n) (H_trunc (x - y))) volume :=
      ((TauCeti.traceCLM ℝ (Euc n)).integrable_comp hexB).congr (Eventually.of_forall fun y ↦ by
        simp only [φ, ContinuousLinearMap.lsmul_apply, map_smul, smul_eq_mul])
    have htrB_ge : (n : ℝ) ≤ trB x := by
      rw [htrB_eq]
      refine le_trans ?_ (integral_mono_ae (ρ.integrable_normed.mul_const _) htrB_int hge)
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    exact ⟨htrB_ge, sub_nonneg.1 ((norm_nonneg _).trans hnorm), hnorm⟩
  have hFK_union : K_ε ∪ (F \ K_ε) = F := union_sdiff_cancel hK_ε_sub
  have hFK_disj : Disjoint K_ε (F \ K_ε) := disjoint_sdiff_self_right
  have hvol_split : volume.real K_ε + δ_vol = ωₙ := by
    rw [← measureReal_union hFK_disj (hF_meas.diff hK_ε_meas)
      ((measure_mono hK_ε_sub).trans_lt hF_vol_lt).ne
      ((measure_mono sdiff_subset).trans_lt hF_vol_lt).ne, hFK_union, hF_real]
  have hK_eq : volume.real K_ε = ωₙ - δ_vol := by linarith
  have hK_int_const : IntegrableOn (fun _ : Euc n ↦ (n : ℝ)) K_ε volume :=
    integrableOn_const ((measure_mono hK_ε_sub).trans_lt hF_vol_lt).ne
  have hdiff_int_const : ∀ C : ℝ, IntegrableOn (fun _ : Euc n ↦ C) (F \ K_ε) volume :=
    fun _ ↦ integrableOn_const ((measure_mono sdiff_subset).trans_lt hF_vol_lt).ne
  have htr_split := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
    (htrT_int.mono_set hK_ε_sub) (htrT_int.mono_set sdiff_subset)
  rw [hFK_union] at htr_split
  have h1 : (perimeter volume ⊤ F).toReal - ∫ x in F, trT x ≤ D + (n : ℝ) * δ_vol := by
    have hK_ge : (n : ℝ) * volume.real K_ε ≤ ∫ x in K_ε, trT x := by
      have h := setIntegral_mono_on hK_int_const (htrT_int.mono_set hK_ε_sub) hK_ε_meas
        fun x hx ↦ (htrB_ge_n x hx).1.trans (htrB_ge_n x hx).2.1
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    have hKF := setIntegral_mono_set htrT_int (Eventually.of_forall htrT_nn)
      (Eventually.of_forall hK_ε_sub)
    dsimp [D]; rw [hK_eq] at hK_ge; linarith
  have h2 : ∫ x in F, |trT x - (n : ℝ)| ≤ D + 2 * (n : ℝ) * δ_vol := by
    have hsplit := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
      (htr_abs_int.mono_set hK_ε_sub) (htr_abs_int.mono_set sdiff_subset)
    rw [hFK_union] at hsplit
    have hK_part : ∫ x in K_ε, |trT x - (n : ℝ)| =
        (∫ x in K_ε, trT x) - (n : ℝ) * volume.real K_ε := by
      rw [setIntegral_congr_fun hK_ε_meas fun x hx ↦ abs_of_nonneg
          (sub_nonneg.2 ((htrB_ge_n x hx).1.trans (htrB_ge_n x hx).2.1)),
        integral_sub (htrT_int.mono_set hK_ε_sub) hK_int_const, setIntegral_const, smul_eq_mul,
        mul_comm]
    have hdiff_part : ∫ x in F \ K_ε, |trT x - (n : ℝ)| ≤
        (∫ x in F \ K_ε, trT x) + (n : ℝ) * δ_vol :=
      (setIntegral_mono_on (htr_abs_int.mono_set sdiff_subset)
        ((htrT_int.mono_set sdiff_subset).add (hdiff_int_const (n : ℝ)))
        (hF_meas.diff hK_ε_meas) fun x _ ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg (htrT_nn x), abs_of_nonneg (Nat.cast_nonneg n)]; rfl)).trans_eq <| by
        change ∫ x in F \ K_ε, (trT x + (n : ℝ)) = _
        rw [integral_add (htrT_int.mono_set sdiff_subset) (hdiff_int_const (n : ℝ)),
          setIntegral_const, smul_eq_mul, mul_comm]
    rw [hsplit, hK_part]; dsimp [D]; rw [hK_eq]; linarith
  have hB_cont : Continuous B_ε :=
    ((ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
      (ρ.contDiff_normed (μ := volume) (n := 0)) hH_trunc_int.locallyIntegrable).continuous
  have hB_err_cont : Continuous (fun x ↦ ‖B_ε x - idE‖) := (hB_cont.sub continuous_const).norm
  have hB_err_le : ∫ x in K_ε, ‖B_ε x - idE‖ ≤
      Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) := by
    have hconv_g := hint_F (fun x ↦ ‖B_ε x - idE‖) hB_err_cont
    let g_op : Euc n → ℝ := F.indicator fun z ↦ ‖H z - idE‖
    have hg_op_int : Integrable g_op volume := hH_err_int.integrable_indicator hF_meas
    let conv_op : Euc n → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_op
    have hconv_op_int : Integrable conv_op volume :=
      (ρ.integrable_normed (μ := volume)).integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hg_op_int
    have hpt : ∀ x ∈ K_ε, ‖B_ε x - idE‖ ≤ conv_op x := fun x hxK ↦ by
      have hexB := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.continuous_normed (μ := volume))
        hH_trunc_int.locallyIntegrable x
      simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] at hexB
      have hdiff_eq : B_ε x - idE = ∫ y, φ y • (H_trunc (x - y) - idE) := by
        conv_lhs => rw [show idE = ∫ y, φ y • idE by
          rw [integral_smul_const, ρ.integral_normed, one_smul]]
        change (∫ y, φ y • H_trunc (x - y)) - ∫ y, φ y • idE = _
        rw [← integral_sub hexB (ρ.integrable_normed.smul_const _)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only [φ, Pi.sub_apply]; rw [← smul_sub])
      calc ‖B_ε x - idE‖
          = ‖∫ y, φ y • (H_trunc (x - y) - idE)‖ := by rw [hdiff_eq]
        _ ≤ ∫ y, ‖φ y • (H_trunc (x - y) - idE)‖ := norm_integral_le_integral_norm _
        _ = conv_op x := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only [conv_op, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
              H_trunc, g_op]
            by_cases hy : y ∈ Metric.closedBall (0 : Euc n) ρ.rOut
            · dsimp only [φ]
              rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed y),
                indicator_of_mem (hK_ε_ball x hxK y hy),
                indicator_of_mem (hK_ε_ball x hxK y hy)]
            · dsimp only [φ]
              rw [bump_normed_zero_of_notMem ρ hy, norm_smul, norm_zero, zero_mul, zero_mul]
    calc ∫ x in K_ε, ‖B_ε x - idE‖
        ≤ ∫ x in K_ε, conv_op x :=
          setIntegral_mono_on (hconv_g.mono_set hK_ε_sub) hconv_op_int.integrableOn hK_ε_meas hpt
      _ ≤ ∫ x, conv_op x := setIntegral_le_integral hconv_op_int (Eventually.of_forall fun x ↦
          integral_nonneg fun y ↦ mul_nonneg (ρ.nonneg_normed y)
            (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
      _ = (∫ y, φ y) * (∫ z, g_op z) :=
          integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed hg_op_int
      _ = ∫ z in F, ‖H z - idE‖ := by
          rw [ρ.integral_normed, one_mul, integral_indicator hF_meas]
      _ ≤ Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) := hH_err_bound
  have h3 : ∫ x in F, ‖fderiv ℝ T_ε x - idE‖ ≤
      Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) + D + ((n : ℝ) + 1) * δ_vol := by
    have hsplit := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
      (hfd_err_int.mono_set hK_ε_sub) (hfd_err_int.mono_set sdiff_subset)
    rw [hFK_union] at hsplit
    have hK_part : ∫ x in K_ε, ‖fderiv ℝ T_ε x - idE‖ ≤
        (∫ x in K_ε, trT x) - (n : ℝ) * volume.real K_ε + ∫ x in K_ε, ‖B_ε x - idE‖ := by
      have hi1 : IntegrableOn (fun x ↦ trT x - (n : ℝ)) K_ε volume :=
        (htrT_int.mono_set hK_ε_sub).sub hK_int_const
      have hi2 := (hint_F _ hB_err_cont).mono_set hK_ε_sub
      refine (setIntegral_mono_on (hfd_err_int.mono_set hK_ε_sub) (hi1.add hi2) hK_ε_meas
        fun x hx ↦ by
          obtain ⟨hnB, -, hnorm⟩ := htrB_ge_n x hx
          dsimp only [Pi.add_apply]
          exact (norm_sub_le_norm_sub_add_norm_sub _ (B_ε x) _).trans (by linarith)).trans_eq <|
        by
          change ∫ x in K_ε, ((trT x - (n : ℝ)) + ‖B_ε x - idE‖) = _
          rw [integral_add hi1 hi2, integral_sub (htrT_int.mono_set hK_ε_sub) hK_int_const,
            setIntegral_const, smul_eq_mul, mul_comm]
    have hdiff_part : ∫ x in F \ K_ε, ‖fderiv ℝ T_ε x - idE‖ ≤
        (∫ x in F \ K_ε, trT x) + δ_vol :=
      (setIntegral_mono_on (hfd_err_int.mono_set sdiff_subset)
        ((htrT_int.mono_set sdiff_subset).add (hdiff_int_const 1)) (hF_meas.diff hK_ε_meas)
        fun x _ ↦ (norm_sub_le _ _).trans (add_le_add (opNorm_le_trace_of_isPositive
          (hT_ε_pos x)) ContinuousLinearMap.norm_id_le)).trans_eq <| by
        change ∫ x in F \ K_ε, (trT x + 1) = _
        rw [integral_add (htrT_int.mono_set sdiff_subset) (hdiff_int_const 1),
          setIntegral_const, smul_eq_mul, mul_one]
    rw [hsplit]; dsimp [D] at hB_err_le ⊢; rw [hK_eq] at hK_part; linarith
  let e : Fin n → Euc n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hsum_fderiv : ∑ i : Fin n, ∫ x in F, ‖(fderiv ℝ T_ε x - idE) (e i)‖ ≤
      (n : ℝ) * (D + ((n : ℝ) + 1) * δ_vol) +
        Real.sqrt n * (2 * Real.sqrt (ωₙ * D) + Real.sqrt 2 * D) := by
    have hfd_int : ∀ i : Fin n, IntegrableOn
        (fun x ↦ ‖(fderiv ℝ T_ε x - idE) (e i)‖) F volume := fun i ↦
      hint_F _ (((ContinuousLinearMap.apply ℝ (Euc n) (e i)).continuous.comp
        ((hT_ε_cd.continuous_fderiv (by simp)).sub continuous_const)).norm)
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hfd_int i]
    have hsum_int : IntegrableOn (fun x ↦
        ∑ i : Fin n, ‖(fderiv ℝ T_ε x - idE) (e i)‖) F volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hfd_int i
    have hsplit := setIntegral_union hFK_disj (hF_meas.diff hK_ε_meas)
      (hsum_int.mono_set hK_ε_sub) (hsum_int.mono_set sdiff_subset)
    rw [hFK_union] at hsplit
    have hB_basis_le : ∫ x in K_ε, ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖ ≤
        Real.sqrt n * (2 * Real.sqrt (ωₙ * D) + Real.sqrt 2 * D) :=
      (mollify_hessian_basis_err_le hF_meas hK_ε_sub hK_ε_meas ρ hK_ε_ball hH_int_F hH_err_int
        hF_sub).trans hH_basis_le
    have hB_basis_cont : Continuous (fun x ↦ ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        ((ContinuousLinearMap.apply ℝ (Euc n) (e i)).continuous.comp
          (hB_cont.sub continuous_const)).norm
    have hK_part : ∫ x in K_ε, ∑ i : Fin n, ‖(fderiv ℝ T_ε x - idE) (e i)‖ ≤
        (n : ℝ) * ((∫ x in K_ε, trT x) - (n : ℝ) * volume.real K_ε) +
          ∫ x in K_ε, ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖ := by
      have hi1 : IntegrableOn (fun x ↦ (n : ℝ) * (trT x - (n : ℝ))) K_ε volume :=
        ((htrT_int.mono_set hK_ε_sub).sub hK_int_const).const_mul (n : ℝ)
      have hi2 := (hint_F _ hB_basis_cont).mono_set hK_ε_sub
      refine (setIntegral_mono_on (hsum_int.mono_set hK_ε_sub) (hi1.add hi2) hK_ε_meas
        fun x hx ↦ ?_).trans_eq <| by
        change ∫ x in K_ε, ((n : ℝ) * (trT x - (n : ℝ)) +
          ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖) = _
        rw [integral_add hi1 hi2, integral_const_mul,
          integral_sub (htrT_int.mono_set hK_ε_sub) hK_int_const, setIntegral_const, smul_eq_mul]
        ring
      obtain ⟨hnB, -, hnorm⟩ := htrB_ge_n x hx
      dsimp only [Pi.add_apply]
      have htri : ∑ i : Fin n, ‖(fderiv ℝ T_ε x - idE) (e i)‖ ≤
          ∑ i : Fin n, ‖(fderiv ℝ T_ε x - B_ε x) (e i)‖ +
            ∑ i : Fin n, ‖(B_ε x - idE) (e i)‖ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdecomp : (fderiv ℝ T_ε x - idE) (e i) =
            (fderiv ℝ T_ε x - B_ε x) (e i) + (B_ε x - idE) (e i) := by simp
        rw [hdecomp]; exact norm_add_le _ _
      have hP_sum : ∑ i : Fin n, ‖(fderiv ℝ T_ε x - B_ε x) (e i)‖ ≤
          (n : ℝ) * (trT x - (n : ℝ)) := by
        calc ∑ i : Fin n, ‖(fderiv ℝ T_ε x - B_ε x) (e i)‖
            ≤ ∑ _i : Fin n, ‖fderiv ℝ T_ε x - B_ε x‖ := Finset.sum_le_sum fun i _ ↦
              ((fderiv ℝ T_ε x - B_ε x).le_opNorm (e i)).trans_eq (by simp [e])
          _ = (n : ℝ) * ‖fderiv ℝ T_ε x - B_ε x‖ := by simp
          _ ≤ (n : ℝ) * (trT x - trB x) := mul_le_mul_of_nonneg_left hnorm hn_pos.le
          _ ≤ (n : ℝ) * (trT x - (n : ℝ)) := by gcongr
      linarith
    have hdiff_part : ∫ x in F \ K_ε, ∑ i : Fin n, ‖(fderiv ℝ T_ε x - idE) (e i)‖ ≤
        (n : ℝ) * ((∫ x in F \ K_ε, trT x) + δ_vol) := by
      have hi_rhs : IntegrableOn (fun x ↦ (n : ℝ) * (trT x + 1)) (F \ K_ε) volume :=
        ((htrT_int.mono_set sdiff_subset).add (hdiff_int_const 1)).const_mul (n : ℝ)
      refine (setIntegral_mono_on (hsum_int.mono_set sdiff_subset) hi_rhs (hF_meas.diff hK_ε_meas)
        fun x _ ↦ ?_).trans_eq <| by
        rw [integral_const_mul, integral_add (htrT_int.mono_set sdiff_subset) (hdiff_int_const 1),
          setIntegral_const, smul_eq_mul, mul_one]
      calc ∑ i : Fin n, ‖(fderiv ℝ T_ε x - idE) (e i)‖
          ≤ ∑ _i : Fin n, ‖fderiv ℝ T_ε x - idE‖ := Finset.sum_le_sum fun i _ ↦
            ((fderiv ℝ T_ε x - idE).le_opNorm (e i)).trans_eq (by simp [e])
        _ = (n : ℝ) * ‖fderiv ℝ T_ε x - idE‖ := by simp
        _ ≤ (n : ℝ) * (trT x + 1) := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (opNorm_le_trace_of_isPositive (hT_ε_pos x))
              ContinuousLinearMap.norm_id_le)) hn_pos.le
    rw [hsplit]
    have hcomb : (n : ℝ) * ((∫ x in K_ε, trT x) - (n : ℝ) * volume.real K_ε) +
        (n : ℝ) * ((∫ x in F \ K_ε, trT x) + δ_vol) ≤
        (n : ℝ) * (D + ((n : ℝ) + 1) * δ_vol) := by
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      dsimp [D]; rw [hK_eq]; linarith
    linarith
  exact ⟨T_ε, hT_ε_cd, hT_ε_norm, hT_ε_pos, h1, h2, h3, hsum_fderiv⟩

private lemma exists_median_brenier_disp_bound {n : ℕ} (hn : 2 ≤ n)
    {F : Set (Euc n)} (hF_open : IsOpen F) {R : ℝ} (hR : 0 ≤ R)
    (hF_sub : F ⊆ Metric.ball 0 R)
    (hF_vol : volume F = volume (Metric.ball (0 : Euc n) 1))
    (hF_perim : perimeter volume ⊤ F < ⊤)
    {T_ε : Euc n → Euc n} (hT_ε_cd : ContDiff ℝ ∞ T_ε) (hT_ε_norm : ∀ x, ‖T_ε x‖ ≤ 1)
    (hT_ε_pos : ∀ x, (fderiv ℝ T_ε x : Euc n →ₗ[ℝ] Euc n).IsPositive)
    {M : ℝ}
    (hsum_fderiv : ∑ i : Fin n, ∫ x in F,
        ‖(fderiv ℝ T_ε x - ContinuousLinearMap.id ℝ (Euc n))
          (EuclideanSpace.single i (1 : ℝ))‖ ≤ M) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
    let δ_F : ℝ := (perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1
    let γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
    ∃ x₀ : Euc n, ‖x₀‖ ≤ Real.sqrt n * (R + 1) ∧
      (n : ℝ) * ∫ x in F, ‖x - x₀ - T_ε x‖ ≤
        (1 / γ) * (2 * (n : ℝ) ^ 2 * (R + 1) * ωₙ * max δ_F 0 + 2 * M) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set δ_F : ℝ := (perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_bdd : Bornology.IsBounded F := isBounded_ball.subset hF_sub
  have hF_vol_pos : 0 < volume F := hF_vol ▸ Metric.measure_ball_pos volume 0 zero_lt_one
  have hF_real : volume.real F = ωₙ := by simp only [ωₙ, measureReal_def, hF_vol]
  let e : Fin n → Euc n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let g : Fin n → Euc n → ℝ := fun i x ↦ ⟪e i, x - T_ε x⟫
  have hg_cd : ∀ i : Fin n, ContDiff ℝ ∞ (g i) := fun i ↦
    (innerSL ℝ (e i)).contDiff.comp (contDiff_id.sub hT_ε_cd)
  have hg_bound : ∀ i : Fin n, ∀ x ∈ F, |g i x| ≤ R + 1 := fun i x hx ↦ by
    dsimp [g]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have he_norm : ‖e i‖ = 1 := by simp [e]
    rw [he_norm, one_mul]
    exact (norm_sub_le x (T_ε x)).trans
      (add_le_add (mem_ball_zero_iff.1 (hF_sub hx)).le (hT_ε_norm x))
  have hprod_ω : ωₙ ^ (n : ℝ)⁻¹ * ωₙ ^ (((n : ℝ) - 1) / (n : ℝ)) = ωₙ := by
    rw [← Real.rpow_add hω_pos]
    have : (n : ℝ)⁻¹ + ((n : ℝ) - 1) / (n : ℝ) = 1 := by field_simp [hn_pos.ne']; ring
    rw [this, Real.rpow_one]
  have hg_med : ∀ i : Fin n, ∃ c ∈ Icc (-(R + 1)) (R + 1),
      ∫ x in F, |g i x - c| ≤ (1 / γ) * (2 * (R + 1) * ωₙ * max δ_F 0 +
        (2 / ((n : ℝ) * ωₙ ^ (n : ℝ)⁻¹)) * ωₙ ^ (n : ℝ)⁻¹ *
          ∫ x in F, ‖fderiv ℝ (g i) x‖) := fun i ↦ by
    have hmed := exists_median_setIntegral_abs_sub_le_of_isBounded hn hF_meas.nullMeasurableSet
      hF_bdd hF_vol_pos hF_perim (hg_cd i) (by linarith : 0 ≤ R + 1) (hg_bound i)
    dsimp only at hmed
    rw [hF_real, mul_assoc (n : ℝ), hprod_ω] at hmed
    simpa only [ωₙ, δ_F, γ, max_comm] using hmed
  choose c hc_mem hc_le using hg_med
  let x₀ : Euc n := (WithLp.equiv 2 (Fin n → ℝ)).symm c
  have hx₀_norm : ‖x₀‖ ≤ Real.sqrt n * (R + 1) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg n) (by linarith))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x₀ i‖ ^ 2
        = ∑ i : Fin n, |c i| ^ 2 := by simp [x₀, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin n, (R + 1) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h1 : |c i| ≤ R + 1 := abs_le.2 (hc_mem i)
          nlinarith [abs_nonneg (c i)]
      _ = (n : ℝ) * (R + 1) ^ 2 := by simp
  have hg_fderiv_norm : ∀ i : Fin n, ∀ x : Euc n,
      ‖fderiv ℝ (g i) x‖ = ‖(fderiv ℝ T_ε x - idE) (e i)‖ := fun i x ↦ by
    have hfd : HasFDerivAt (g i) ((innerSL ℝ (e i)).comp (idE - fderiv ℝ T_ε x)) x :=
      (innerSL ℝ (e i)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hT_ε_cd.differentiable (by simp) x).hasFDerivAt)
    have hsymm_sub :
        ((idE - fderiv ℝ T_ε x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).IsSymmetric :=
      LinearMap.IsSymmetric.sub (fun _ _ ↦ rfl) (hT_ε_pos x).isSymmetric
    have hdual : fderiv ℝ (g i) x = innerSL ℝ ((idE - fderiv ℝ T_ε x) (e i)) := by
      rw [hfd.fderiv]; ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      exact (hsymm_sub (e i) v).symm
    rw [hdual, innerSL_apply_norm, ← neg_sub, neg_apply, norm_neg]
  have hint_F : ∀ f : Euc n → ℝ, Continuous f → IntegrableOn f F volume := fun f hf ↦
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      (hF_sub.trans ball_subset_closedBall)
  have hpt : ∀ x : Euc n, ‖x - x₀ - T_ε x‖ ≤ ∑ i : Fin n, |g i x - c i| := fun x ↦ by
    have hvec : x - x₀ - T_ε x = ∑ i : Fin n, (g i x - c i) • e i := by
      ext j
      have hsum : (∑ i : Fin n, (g i x - c i) • e i) j =
          ∑ i : Fin n, (g i x - c i) * e i j := by simp [Finset.sum_apply]
      have hcomp : ∀ i : Fin n, (g i x - c i) * e i j =
          if i = j then (x j - x₀ j - T_ε x j) else 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [g, e, x₀, EuclideanSpace.inner_single_left]; ring
        · simp [e, hij]
      rw [PiLp.sub_apply, PiLp.sub_apply, hsum]; simp [hcomp]
    rw [hvec]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, show ‖e i‖ = 1 by simp [e], mul_one]
  have hint_disp : IntegrableOn (fun x ↦ ‖x - x₀ - T_ε x‖) F volume :=
    hint_F _ ((continuous_id.sub continuous_const).sub hT_ε_cd.continuous).norm
  have hint_sum_g : IntegrableOn (fun x ↦ ∑ i : Fin n, |g i x - c i|) F volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      hint_F _ ((hg_cd i).continuous.sub continuous_const).abs
  have h1 := setIntegral_mono hint_disp hint_sum_g hpt
  rw [integral_finsetSum Finset.univ (f := fun i x ↦ |g i x - c i|) fun i _ ↦
    hint_F _ ((hg_cd i).continuous.sub continuous_const).abs] at h1
  have h2 : ∑ i : Fin n, ∫ x in F, |g i x - c i| ≤
      ∑ _i : Fin n, ((1 / γ) * (2 * (R + 1) * ωₙ * max δ_F 0)) +
        (1 / γ) * (2 / (n : ℝ)) * ∑ i : Fin n, ∫ x in F, ‖fderiv ℝ (g i) x‖ := by
    rw [Finset.mul_sum (a := (1 / γ) * (2 / (n : ℝ))), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ (hc_le i).trans_eq ?_
    have hω_rpow : ωₙ ^ (n : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
    field_simp [hn_pos.ne', hγ_pos.ne', hω_rpow]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h2
  have hrew : ∑ i : Fin n, ∫ x in F, ‖fderiv ℝ (g i) x‖ ≤ M := by
    simp_rw [hg_fderiv_norm]; exact hsum_fderiv
  have hdisp : ∫ x in F, ‖x - x₀ - T_ε x‖ ≤
      (1 / γ) * (2 * (n : ℝ) * (R + 1) * ωₙ * max δ_F 0 + (2 / (n : ℝ)) * M) := by
    refine h1.trans (h2.trans ?_)
    have h3 : (n : ℝ) * ((1 / γ) * (2 * (R + 1) * ωₙ * max δ_F 0)) =
        (1 / γ) * (2 * (n : ℝ) * (R + 1) * ωₙ * max δ_F 0) := by ring
    rw [h3, mul_assoc (1 / γ) (2 / (n : ℝ)), ← mul_add]
    gcongr
  refine ⟨x₀, hx₀_norm, (mul_le_mul_of_nonneg_left hdisp hn_pos.le).trans_eq ?_⟩
  dsimp only [δ_F, γ]; field_simp [hn_pos.ne', hγ_pos.ne', hω_pos.ne']

private lemma sqrt_sq_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b :=
  Real.sqrt_le_iff.2 ⟨add_nonneg ha hb, by nlinarith [mul_nonneg ha hb]⟩

private lemma brenier_alexandrov_basis_err_bound {n : ℕ} (hn1 : 1 ≤ n)
    {F : Set (Euc n)} (hF_open : IsOpen F) {R : ℝ} (hR : 0 ≤ R) (hF_sub : F ⊆ Metric.ball 0 R)
    (hF_vol : volume F = volume (Metric.ball (0 : Euc n) 1))
    (hF_perim : perimeter volume ⊤ F < ⊤)
    (hD_nonneg : 0 ≤ (perimeter volume ⊤ F).toReal -
      (n : ℝ) * volume.real (Metric.ball (0 : Euc n) 1))
    {v_real : Euc n → ℝ} (hv_cont : Continuous v_real)
    (hv_lip : ∀ x y, v_real x - v_real y ≤ ‖x - y‖) (hv_conv : ConvexOn ℝ univ v_real)
    {T : Euc n → Euc n} (hT_meas : Measurable T) (hT_norm : ∀ z, ‖T z‖ ≤ 1)
    (hT_grad_ae : ∀ᵐ z ∂volume, HasGradientAt v_real (T z) z)
    {S₀ : Set (Euc n)} (hS₀_ae : (univ : Set (Euc n)) =ᵐ[volume] S₀)
    {H : Euc n → Euc n →L[ℝ] Euc n} (hHm : Measurable H) {v : Euc n → EReal}
    (hS_prop : ∀ z ∈ S₀, subdifferential (innerₗ (Euc n)) v z = {T z} ∧ (H z).IsPositive ∧
      ∀ α > 0, ∀ᶠ z' in 𝓝 z, ∀ y' ∈ subdifferential (innerₗ (Euc n)) v z',
        ‖y' - T z - H z (z' - z)‖ ≤ α * ‖z' - z‖)
    (hdet_vol : ∀ᵐ x ∂volume, x ∈ F → (H x).det = 1) (hH_int_F : IntegrableOn H F volume)
    (hH_err_int : IntegrableOn (fun x ↦ ‖H x - ContinuousLinearMap.id ℝ (Euc n)‖) F volume) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
    let D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
    ∫ z in F, ∑ i : Fin n,
        ‖(H z - ContinuousLinearMap.id ℝ (Euc n)) (EuclideanSpace.single i (1 : ℝ))‖ ≤
      Real.sqrt n * (2 * Real.sqrt (ωₙ * D) + Real.sqrt 2 * D) := by
  let idE := ContinuousLinearMap.id ℝ (Euc n)
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_vol_lt : volume F < ⊤ := hF_vol ▸ measure_ball_lt_top
  have hF_real : volume.real F = ωₙ := by simp only [ωₙ, measureReal_def, hF_vol]
  let trH : Euc n → ℝ := fun x ↦ LinearMap.trace ℝ (Euc n) (H x : Euc n →ₗ[ℝ] Euc n)
  have htrH_eq : trH = fun x ↦ TauCeti.traceCLM ℝ (Euc n) (H x) :=
    funext fun x ↦ (TauCeti.traceCLM_apply (H x)).symm
  have htrH_int : IntegrableOn trH F volume := by
    rw [htrH_eq]; exact (TauCeti.traceCLM ℝ (Euc n)).integrable_comp hH_int_F
  have htrH_ge : ∀ᵐ x ∂volume.restrict F, (n : ℝ) ≤ trH x ∧
      ∑ i : Fin n, ‖(H x - idE) (EuclideanSpace.single i (1 : ℝ))‖ ≤
        Real.sqrt n * (2 * Real.sqrt (trH x - (n : ℝ)) + Real.sqrt 2 * (trH x - (n : ℝ))) := by
    filter_upwards [ae_restrict_of_ae hS₀_ae,
      (ae_restrict_iff' hF_meas).2 hdet_vol] with x hxS hxd
    have hpos := (hS_prop x (by simpa using hxS)).2.1
    obtain ⟨hsub, -⟩ := opNorm_sub_id_le_sqrt_of_isPositive_det_eq_one hpos hxd
    exact ⟨by linarith, sum_norm_apply_sub_id_basis_le hpos hxd⟩
  let S : Euc n → ℝ := fun x ↦ max (trH x - (n : ℝ)) 0
  have hS_int : IntegrableOn S F volume :=
    (htrH_int.sub (integrableOn_const (C := (n : ℝ)) hF_vol_lt.ne)).sup
      (integrableOn_const (C := (0 : ℝ)) hF_vol_lt.ne)
  have htr_le_perim : ∫ x in F, trH x ≤ (perimeter volume ⊤ F).toReal :=
    setIntegral_trace_alexandrov_le_perimeter hn1 hF_open hR hF_sub hF_perim hv_cont hv_lip hv_conv
      hT_meas hT_norm hT_grad_ae hS₀_ae hHm hS_prop hdet_vol hH_int_F
  have hS_le_D : ∫ x in F, S x ≤ D := by
    rw [integral_congr_ae (htrH_ge.mono fun x hx ↦ max_eq_left (sub_nonneg.2 hx.1)),
      integral_sub htrH_int (integrableOn_const (C := (n : ℝ)) hF_vol_lt.ne), setIntegral_const,
      smul_eq_mul, mul_comm (volume.real F), hF_real]
    dsimp [D]; linarith
  have hsqrt_S_int : IntegrableOn (fun x ↦ Real.sqrt (S x)) F volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) hF_vol_lt.ne).add hS_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hS_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [Real.sqrt_nonneg (S x), Real.sq_sqrt (le_max_right (trH x - (n : ℝ)) 0)]
  have hsqrt_S_le : ∫ x in F, Real.sqrt (S x) ≤ Real.sqrt (ωₙ * D) := by
    rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
    · have hS0 : ∫ x in F, S x = 0 := le_antisymm (hS_le_D.trans hD0.symm.le)
        (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ ↦ le_max_right _ _))
      have hae0 : ∀ᵐ x ∂volume.restrict F, S x = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
          hS_int).1 hS0
      rw [integral_congr_ae (hae0.mono fun x hx ↦ show Real.sqrt (S x) = 0 by simp [hx]),
        integral_zero, ← hD0, mul_zero, Real.sqrt_zero]
    · set c : ℝ := Real.sqrt (D / ωₙ)
      have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hD_pos hω_pos)
      have hc_sq : c ^ 2 = D / ωₙ := Real.sq_sqrt (div_pos hD_pos hω_pos).le
      have hpt : ∀ x, Real.sqrt (S x) ≤ S x / (2 * c) + c / 2 := fun x ↦ by
        have hsq : 0 ≤ (Real.sqrt (S x) - c) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt (le_max_right _ _)] at hsq
        rw [show S x / (2 * c) + c / 2 = (S x + c ^ 2) / (2 * c) by field_simp [hc_pos.ne'],
          le_div_iff₀ (by positivity)]
        linarith
      have hmono := setIntegral_mono hsqrt_S_int
        ((hS_int.div_const (2 * c)).add (integrableOn_const (C := c / 2) hF_vol_lt.ne)) hpt
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hS_int.div_const _) (integrableOn_const (C := c / 2) hF_vol_lt.ne),
        integral_div, setIntegral_const, smul_eq_mul, hF_real] at hmono
      have hrhs : (∫ x in F, S x) / (2 * c) + ωₙ * (c / 2) ≤ D / (2 * c) + ωₙ * (c / 2) := by
        gcongr
      have heq : D / (2 * c) + ωₙ * (c / 2) = Real.sqrt (ωₙ * D) := by
        have hc2 : D = ωₙ * c ^ 2 := by rw [hc_sq]; field_simp [hω_pos.ne']
        rw [hc2, show ωₙ * c ^ 2 / (2 * c) + ωₙ * (c / 2) = ωₙ * c by
          field_simp [hc_pos.ne']; ring, show ωₙ * (ωₙ * c ^ 2) = (ωₙ * c) ^ 2 by ring,
          Real.sqrt_sq (mul_nonneg hω_pos.le hc_pos.le)]
      exact (hmono.trans hrhs).trans_eq heq
  let e : Fin n → Euc n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hH_basis_int : IntegrableOn
      (fun x ↦ ∑ i : Fin n, ‖(H x - idE) (e i)‖) F volume := by
    refine (hH_err_int.const_mul (n : ℝ)).mono'
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        ((hH_int_F.aestronglyMeasurable.sub aestronglyMeasurable_const).apply_continuousLinearMap
          (e i)).norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc ∑ i : Fin n, ‖(H x - idE) (e i)‖
        ≤ ∑ _i : Fin n, ‖H x - idE‖ := Finset.sum_le_sum fun i _ ↦
          ((H x - idE).le_opNorm (e i)).trans_eq (by simp [e])
      _ = (n : ℝ) * ‖H x - idE‖ := by simp
  have hpt := integral_mono_ae hH_basis_int
    ((hsqrt_S_int.const_mul 2 |>.add (hS_int.const_mul (Real.sqrt 2))).const_mul (Real.sqrt n))
    (htrH_ge.mono fun z hz ↦ by simpa [S, max_eq_left (sub_nonneg.2 hz.1), e] using hz.2)
  dsimp only [Pi.add_apply] at hpt
  rw [integral_const_mul,
    integral_add (hsqrt_S_int.const_mul 2) (hS_int.const_mul (Real.sqrt 2)),
    integral_const_mul, integral_const_mul] at hpt
  exact hpt.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hsqrt_S_le zero_le_two)
      (mul_le_mul_of_nonneg_left hS_le_D (Real.sqrt_nonneg 2)))
    (Real.sqrt_nonneg n))

/-- Quantitative Fraenkel asymmetry bound for any bounded open set `F ⊆ Metric.ball 0 R` of
unit-ball volume and finite perimeter in dimension `n ≥ 2`. -/
theorem fraenkelAsymmetry_le_of_isOpen_subset_ball {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_open : IsOpen F)
    (hF_vol : volume F = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    {R : ℝ} (hR : 0 ≤ R) (hF_sub : F ⊆ Metric.ball 0 R)
    (hF_perim : perimeter volume ⊤ F < ⊤) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let δ_F : ℝ := (perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1
    let γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
    0 ≤ δ_F ∧
      fraenkelAsymmetry volume F ≤
        2 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_F) +
          ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
            (Real.sqrt 2 + 1) * (n : ℝ) +
            2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_F) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hE_nontriv : Nontrivial (Euc n) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn1)
  dsimp only
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set δ_F : ℝ := (perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hF_meas : MeasurableSet F := hF_open.measurableSet
  have hF_vol_pos : 0 < volume F := hF_vol ▸ Metric.measure_ball_pos volume 0 zero_lt_one
  have hF_vol_lt : volume F < ⊤ := hF_vol ▸ measure_ball_lt_top
  have hF_real : volume.real F = ωₙ := by simp only [ωₙ, measureReal_def, hF_vol]
  obtain ⟨hD_nonneg, v_real, T, S₀, H, v, hv_cont, hv_lip, hv_conv, hT_meas, hT_norm, hT_grad_ae,
      hS₀_ae, hHm, hS_prop, hdet_vol, hH_int_F, hH_err_int, hH_err_bound⟩ :=
    exists_brenier_alexandrov_hessian_bound hn1 hF_open (isBounded_ball.subset hF_sub) hF_vol
      hF_perim
  set D : ℝ := (perimeter volume ⊤ F).toReal - (n : ℝ) * ωₙ
  have hD_eq : D = (n : ℝ) * ωₙ * δ_F := by
    dsimp [D, δ_F]; field_simp [hn_pos.ne', hω_pos.ne']
  have hδ_nonneg : 0 ≤ δ_F := by
    rw [show δ_F = D / ((n : ℝ) * ωₙ) by rw [hD_eq]; field_simp [hn_pos.ne', hω_pos.ne']]
    exact div_nonneg hD_nonneg (mul_nonneg hn_pos.le hω_pos.le)
  refine ⟨hδ_nonneg, ?_⟩
  have hH_basis_le := brenier_alexandrov_basis_err_bound hn1 hF_open hR hF_sub hF_vol hF_perim
    hD_nonneg hv_cont hv_lip hv_conv hT_meas hT_norm hT_grad_ae hS₀_ae hHm hS_prop hdet_vol
    hH_int_F hH_err_int
  let e : Fin n → Euc n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hFc_ne : Fᶜ.Nonempty := ⟨(R + 1) • e ⟨0, hn1⟩, fun hmem ↦ by
    have hb := mem_ball_zero_iff.1 (hF_sub hmem)
    rw [norm_smul, Real.norm_of_nonneg (by linarith), PiLp.norm_single] at hb
    norm_num at hb⟩
  let K : ℕ → Set (Euc n) := fun k ↦ {x ∈ F | 1 / ((k : ℝ) + 1) < Metric.infDist x Fᶜ}
  have hK_open : ∀ k, IsOpen (K k) := fun k ↦
    hF_open.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Fᶜ))
  have hdiff_anti : Antitone (fun k ↦ F \ K k) := fun i j hij x hx ↦
    ⟨hx.1, fun hxj ↦ hx.2 ⟨hxj.1, lt_of_le_of_lt (by gcongr) hxj.2⟩⟩
  have hdiff_inter : (⋂ k, F \ K k) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      ((hF_open.isClosed_compl.notMem_iff_infDist_pos hFc_ne).1 (not_not.2 (hx 0).1))
    exact (hx k).2 ⟨(hx 0).1, hk⟩
  have hdiff_tendsto : Tendsto (fun k ↦ volume.real (F \ K k)) atTop (𝓝 0) := by
    have hm : Tendsto (fun k ↦ volume (F \ K k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hdiff_inter] using tendsto_measure_iInter_atTop
        (fun k ↦ (hF_meas.diff (hK_open k).measurableSet).nullMeasurableSet)
        hdiff_anti ⟨0, (measure_mono sdiff_subset).trans_lt hF_vol_lt |>.ne⟩
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  set B_main : ℝ :=
    ((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_F) +
      ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
        (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_F
  suffices hlim_ub : ∀ η > 0, fraenkelAsymmetry volume F ≤ 2 * B_main + η from
    le_of_forall_pos_le_add hlim_ub
  intro η hη
  set R' : ℝ := R + Real.sqrt n * (R + 1)
  have hR' : 0 ≤ R' := by positivity
  set C_err : ℝ :=
    (2 / γ) * (n : ℝ) * ((n : ℝ) + 1) + ((n : ℝ) + 1) + 3 * (R' + 1) * (n : ℝ)
  have hC_err_pos : 0 < C_err := by positivity
  obtain ⟨k, hk⟩ := ((hdiff_tendsto.const_mul (2 * C_err / ωₙ)).eventually
    (gt_mem_nhds (by simpa only [mul_zero] using hη))).exists
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  set δ_vol : ℝ := volume.real (F \ K k)
  obtain ⟨T_ε, hT_ε_cd, hT_ε_norm, hT_ε_pos, h1, h2, h3, hsum_fderiv⟩ :=
    brenier_mollify_estimates hn1 hF_open hR hF_sub hF_vol hF_perim hv_cont hv_lip hv_conv
      hT_meas hT_norm hT_grad_ae hS₀_ae hHm hS_prop hdet_vol hH_int_F hH_err_int hH_err_bound
      hH_basis_le (by positivity : 0 < ε)
  obtain ⟨x₀, hx₀_norm, hdisp_le⟩ := exists_median_brenier_disp_bound hn hF_open hR hF_sub
    hF_vol hF_perim hT_ε_cd hT_ε_norm hT_ε_pos hsum_fderiv
  have hF_sub_x₀ : F ⊆ Metric.ball x₀ R' := fun x hxF ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_le x x₀).trans_lt (add_lt_add_of_lt_of_le (mem_ball_zero_iff.1 (hF_sub hxF))
      hx₀_norm)
  have hflux := volume_sdiff_ball_le_of_contDiff_map hn1 hR' hF_meas.nullMeasurableSet hF_sub_x₀
    hF_perim hT_ε_cd hT_ε_norm
  have hsymm_eq : volume.real (symmDiff F (Metric.ball x₀ 1)) =
      2 * volume.real (F \ Metric.closedBall x₀ 1) := by
    have hball_vol : volume (Metric.ball x₀ 1) = volume F := by
      rw [hF_vol, show Metric.ball x₀ 1 = x₀ +ᵥ Metric.ball (0 : Euc n) 1 by simp, measure_vadd]
    have hdiff_eq : volume (Metric.ball x₀ 1 \ F) = volume (F \ Metric.ball x₀ 1) := by
      have hinter_fin : volume (F ∩ Metric.ball x₀ 1) ≠ ⊤ :=
        measure_ne_top_of_subset inter_subset_left hF_vol_lt.ne
      have h1' : volume (F ∩ Metric.ball x₀ 1) + volume (F \ Metric.ball x₀ 1) = volume F :=
        measure_inter_add_sdiff₀ F measurableSet_ball.nullMeasurableSet
      have h2' : volume (F ∩ Metric.ball x₀ 1) + volume (Metric.ball x₀ 1 \ F) =
          volume (Metric.ball x₀ 1) := by
        rw [inter_comm]; exact measure_inter_add_sdiff₀ _ hF_meas.nullMeasurableSet
      exact (ENNReal.add_right_inj hinter_fin).1 (by rw [h2', hball_vol, h1'])
    have hunion : volume (symmDiff F (Metric.ball x₀ 1)) =
        volume (F \ Metric.ball x₀ 1) + volume (Metric.ball x₀ 1 \ F) := by
      rw [symmDiff_def]
      exact measure_union₀ (measurableSet_ball.nullMeasurableSet.diff hF_meas.nullMeasurableSet)
        disjoint_sdiff_sdiff.aedisjoint
    have hae_ball : (F \ Metric.ball x₀ 1 : Set (Euc n)) =ᵐ[volume]
        F \ Metric.closedBall x₀ 1 := by
      rw [Filter.eventuallyEqSet_iff]
      have hnull : volume (Metric.closedBall x₀ 1 \ Metric.ball x₀ 1) = 0 := by
        rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume x₀ 1
      filter_upwards [compl_mem_ae_iff.2 hnull] with z hz
      by_cases hzF : z ∈ F
      · have hz_not : z ∉ Metric.closedBall x₀ 1 \ Metric.ball x₀ 1 := hz
        simp only [Set.mem_sdiff, hzF, true_and, not_and, not_not] at hz_not ⊢
        exact ⟨fun h hcb ↦ h (hz_not hcb), fun h hb ↦ h (ball_subset_closedBall hb)⟩
      · simp [hzF]
    rw [measureReal_def, hunion, hdiff_eq,
      ENNReal.toReal_add (measure_ne_top_of_subset sdiff_subset hF_vol_lt.ne)
        (measure_ne_top_of_subset sdiff_subset hF_vol_lt.ne),
      measure_congr hae_ball, ← measureReal_def, two_mul]
  have hα_le : fraenkelAsymmetry volume F ≤
      2 * volume.real (F \ Metric.closedBall x₀ 1) / ωₙ := by
    have hR_symm : symmetrizedRadius volume F = 1 := by
      rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega), hF_real]
      dsimp only [ωₙ]; rw [div_self hω_pos.ne', Real.one_rpow]
    have h1' := fraenkelAsymmetry_le_div hF_vol_pos.ne' hF_vol_lt.ne x₀
    rwa [hR_symm, hF_real, hsymm_eq] at h1'
  have hsqrt_D : Real.sqrt (D * (4 * (n : ℝ) * ωₙ + 2 * D)) ≤
      2 * (n : ℝ) * ωₙ * Real.sqrt δ_F + Real.sqrt 2 * (n : ℝ) * ωₙ * δ_F := by
    have hprod : D * (4 * (n : ℝ) * ωₙ + 2 * D) =
        (2 * (n : ℝ) * ωₙ * Real.sqrt δ_F) ^ 2 +
          (Real.sqrt 2 * (n : ℝ) * ωₙ * δ_F) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hδ_nonneg, Real.sq_sqrt zero_le_two, hD_eq]; ring
    rw [hprod]; exact sqrt_sq_add_sq_le (by positivity) (by positivity)
  have hdisp_simpl : (n : ℝ) * ∫ x in F, ‖x - x₀ - T_ε x‖ ≤
      ωₙ * ((4 * (n : ℝ) / γ) * Real.sqrt δ_F +
        ((2 * (n : ℝ) ^ 2 * (R + 2) +
          2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ) * δ_F) +
      (2 / γ) * (n : ℝ) * ((n : ℝ) + 1) * δ_vol := by
    have hωD : Real.sqrt (ωₙ * D) = Real.sqrt n * ωₙ * Real.sqrt δ_F := by
      rw [hD_eq, show ωₙ * ((n : ℝ) * ωₙ * δ_F) = (n : ℝ) * ωₙ ^ 2 * δ_F by ring,
        Real.sqrt_mul (mul_nonneg hn_pos.le (sq_nonneg ωₙ)), Real.sqrt_mul hn_pos.le,
        Real.sqrt_sq hω_pos.le]
    have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    change (n : ℝ) * ∫ x in F, ‖x - x₀ - T_ε x‖ ≤
      (1 / γ) * (2 * (n : ℝ) ^ 2 * (R + 1) * ωₙ * max δ_F 0 +
        2 * ((n : ℝ) * (D + ((n : ℝ) + 1) * δ_vol) +
          Real.sqrt n * (2 * Real.sqrt (ωₙ * D) + Real.sqrt 2 * D))) at hdisp_le
    rw [max_eq_left hδ_nonneg] at hdisp_le
    refine hdisp_le.trans_eq ?_
    rw [hωD, hn32, hD_eq]; ring_nf; rw [Real.sq_sqrt hn_pos.le]; ring
  have hflux_total : volume.real (F \ Metric.closedBall x₀ 1) ≤
      ωₙ * B_main + C_err * δ_vol := by
    have h4terms : volume.real (F \ Metric.closedBall x₀ 1) ≤
        (ωₙ * ((4 * (n : ℝ) / γ) * Real.sqrt δ_F +
          ((2 * (n : ℝ) ^ 2 * (R + 2) +
            2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ) * δ_F) +
          (2 / γ) * (n : ℝ) * ((n : ℝ) + 1) * δ_vol) +
        (2 * (n : ℝ) * ωₙ * Real.sqrt δ_F + Real.sqrt 2 * (n : ℝ) * ωₙ * δ_F + D +
          ((n : ℝ) + 1) * δ_vol) +
        (R' + 1) * (D + 2 * (n : ℝ) * δ_vol) + (R' + 1) * (D + (n : ℝ) * δ_vol) :=
      hflux.trans (add_le_add (add_le_add (add_le_add hdisp_simpl
        (h3.trans (add_le_add (add_le_add hsqrt_D le_rfl) le_rfl)))
        (mul_le_mul_of_nonneg_left h2 (by linarith only [hR'])))
        (mul_le_mul_of_nonneg_left h1 (by linarith only [hR'])))
    refine h4terms.trans_eq ?_; rw [hD_eq]; dsimp [B_main, C_err, R']; ring
  have hdiv_le : 2 * volume.real (F \ Metric.closedBall x₀ 1) / ωₙ ≤
      2 * B_main + 2 * C_err / ωₙ * δ_vol := by
    rw [div_le_iff₀ hω_pos]
    exact (mul_le_mul_of_nonneg_left hflux_total zero_le_two).trans_eq (by field_simp [hω_pos.ne'])
  exact hα_le.trans (hdiv_le.trans (add_le_add le_rfl hk.le))

end PaperLib.Geometry.MeasureTheory
