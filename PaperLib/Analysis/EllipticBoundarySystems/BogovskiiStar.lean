/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiFourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Multiplication

/-!
# Bogovskii Divergence Right-Inverse on Star-Shaped Domains

Combines the compact-interval antisymmetric Bogovskii kernel (`BogovskiiKernel`) with the weighted
Fourier--Sobolev estimate (`BogovskiiFourier`) and a smooth-kernel bound for the remainder term
`A(w, f)` to construct compatible continuous linear operators
`B₀ : L²(U) →L[ℝ] H¹₀(U; ℝ^d)` and `B_k : W^{k,2}_0(U) →L[ℝ] H^{k+1}_0(U; ℝ^d)` on any bounded
open domain `U ⊆ ℝ^d` (`0 < d`) that is star-shaped with respect to an open ball.

## Main declarations

* `TauCeti.PDE.exists_bogovskii_starShaped`: compatible `L²(U) → H¹₀(U; ℝ^d)` and
  `W^{k,2}_0(U) → H^{k+1}_0(U; ℝ^d)` Bogovskii divergence right-inverses on bounded star-shaped
  domains.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Interval NNReal
  Real RealInnerProductSpace SchwartzMap

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section StarSobolevBounds

variable {d : ℕ}

private def piLpVecOfCoord {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Fin d → X →L[ℝ] Y) : X →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦ T i u)
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add (T i) u v
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul (T i) c u }
    (∑ i : Fin d, ‖T i‖) fun u ↦ by
      refine le_of_sq_le_sq ?_
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg u))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow]
      have hsum_le : (∑ i : Fin d, ‖T i u‖ ^ 2) ≤ (∑ i : Fin d, ‖T i‖ ^ 2) * ‖u‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦
          (pow_le_pow_left₀ (norm_nonneg _) ((T i).le_opNorm u) 2).trans_eq (mul_pow _ _ 2)
      refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _

private lemma norm_wkp_bogovskiiT_le (hd : 0 < d) {U : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕ_supp : HasCompactSupport ϕ)
    (hϕ_ball : tsupport ϕ ⊆ ball x₀ r₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : 𝓓(U, ℝ),
        let Tf : 𝓓(U, ℝ) :=
          ⟨bogovskiiT ϕ f, contDiff_bogovskiiT hϕ.continuous hϕ_supp f.contDiff,
            HasCompactSupport.of_support_subset_isCompact
              (isCompact_segJoin f.hasCompactSupport hϕ_supp) (support_bogovskiiT_subset ϕ f),
            (tsupport_bogovskiiT_subset hϕ_supp f.hasCompactSupport).trans
              (segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hϕ_ball)⟩
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) (k + 1) Tf‖ ≤
          C * ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) k f‖ := by
  obtain ⟨CF, hCF_nn, hCF⟩ := fourier_estimate_bogovskiiT hd hϕ hϕ_supp k
  let C_up : ℝ := ∑ j ∈ Finset.range (k + 2), (d : ℝ) ^ j * (2 * π) ^ (2 * j)
  let C_lo : ℝ := (2 : ℝ) ^ (2 * k) * (1 + (d : ℝ) ^ k / (2 * π) ^ (2 * k))
  have hCup_nn : 0 ≤ C_up := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hClo_nn : 0 ≤ C_lo := by positivity
  refine ⟨Real.sqrt (C_up * CF * C_lo), Real.sqrt_nonneg _, fun f ↦ ?_⟩
  intro Tf
  have hsq :
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) (k + 1) Tf‖ ^ 2 ≤
        (Real.sqrt (C_up * CF * C_lo) *
          ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) k f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := wkp_norm_sq_le_fourier_weight (k + 1) Tf
    have h2 : ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * (k + 1)) *
          ‖𝓕 (toSchwartzC Tf.contDiff Tf.hasCompactSupport) ξ‖ ^ 2 ≤
        CF * ∫ ζ : EuclideanSpace ℝ (Fin d), (1 + ‖ζ‖) ^ (2 * k) *
          ‖𝓕 (toSchwartzC f.contDiff f.hasCompactSupport) ζ‖ ^ 2 :=
      hCF f.contDiff f.hasCompactSupport
    have h3 := fourier_weight_le_wkp_norm_sq k f
    calc ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) (k + 1) Tf‖ ^ 2
        ≤ C_up * ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * (k + 1)) *
            ‖𝓕 (toSchwartzC Tf.contDiff Tf.hasCompactSupport) ξ‖ ^ 2 := h1
      _ ≤ C_up * (CF * ∫ ζ : EuclideanSpace ℝ (Fin d), (1 + ‖ζ‖) ^ (2 * k) *
            ‖𝓕 (toSchwartzC f.contDiff f.hasCompactSupport) ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hCup_nn
      _ ≤ C_up * (CF * (C_lo *
            ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) k f‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCF_nn) hCup_nn
      _ = C_up * CF * C_lo *
            ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) k f‖ ^ 2 := by
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma norm_wkp_bogovskiiA_second_le {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (i : Fin d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : 𝓓(U, ℝ),
        let Af : 𝓓(U, ℝ) :=
          ⟨fun x ↦ bogovskiiA w f x i,
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
              (contDiff_bogovskiiA hw f.continuous f.hasCompactSupport),
            HasCompactSupport.of_support_subset_isCompact
              (isCompact_segJoin hw_supp f.hasCompactSupport)
              ((Function.support_comp_subset (rfl : (EuclideanSpace.proj (𝕜 := ℝ) i) 0 = 0) _).trans
                (support_bogovskiiA_subset w f)),
            (closure_minimal
              ((Function.support_comp_subset (rfl : (EuclideanSpace.proj (𝕜 := ℝ) i) 0 = 0) _).trans
                (support_bogovskiiA_subset w f))
              (isCompact_segJoin hw_supp f.hasCompactSupport).isClosed).trans
              (by
                rw [segJoin_comm]
                exact segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hw_ball)⟩
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) (k + 1) Af‖ ≤
          C * ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) k f‖ := by
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) * w ((1 + s) • p.1 - s • p.2) * (p.2 i - p.1 i)
  have hK_smooth : ContDiff ℝ ∞ K := by
    have hF : ContDiff ℝ ∞
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
          (1 + q.2) ^ (d - 1) * w ((1 + q.2) • q.1.1 - q.2 • q.1.2) * (q.1.2 i - q.1.1 i)) := by
      have haff : ContDiff ℝ ∞
          (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
            (1 + q.2) • q.1.1 - q.2 • q.1.2) :=
        ((contDiff_const.add contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).sub
          (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
      have hcoord : ContDiff ℝ ∞
          (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
            q.1.2 i - q.1.1 i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_fst)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.comp contDiff_fst))
      exact (((contDiff_const.add contDiff_snd).pow (d - 1)).mul (hw.comp haff)).mul hcoord
    exact contDiff_intervalIntegral_unit hF
  have hcl : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin d)))) := hbdd.isCompact_closure
  have hM_exists (j : ℕ) :
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ closure (U : Set (EuclideanSpace ℝ (Fin d))),
          ∀ y ∈ closure (U : Set (EuclideanSpace ℝ (Fin d))),
            ‖iteratedFDeriv ℝ j (fun x' ↦ K (x', y)) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hcl.prod hcl).exists_bound_of_continuousOn
      (hK_smooth.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    rw [hK_smooth.contDiffAt.iteratedFDeriv_prod_left j (by simp)]
    have hle := (iteratedFDeriv ℝ j K (x, y)).norm_compContinuous_linearIsometry_le
      (fun _ ↦ LinearIsometry.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    exact hle.trans ((hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _))
  choose M hM_nn hM_bd using hM_exists
  have hU_lt : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hbdd.measure_lt_top
  refine ⟨(∑ j ∈ Finset.range (k + 2), M j) * volume.real (U : Set (EuclideanSpace ℝ (Fin d))),
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ hM_nn j) ENNReal.toReal_nonneg, fun f ↦ ?_⟩
  intro Af
  have hAf_eq : (Af : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d), f y • K (x, y) := by
    funext x
    change bogovskiiA w f x i = ∫ y : EuclideanSpace ℝ (Fin d), f y * K (x, y)
    have hint_y (s : ℝ) :
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          f y • (w ((1 + s) • x - s • y) • (y - x))) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (f.hasCompactSupport.mono fun y hy hfy ↦ hy (by simp [hfy]))
    have hint_s : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ (d - 1) •
        ∫ y : EuclideanSpace ℝ (Fin d), f y • (w ((1 + s) • x - s • y) • (y - x))) volume 0 1 :=
      (continuous_bogovskiiA_slice hw.continuous f.continuous f.hasCompactSupport
        x).intervalIntegrable 0 1
    let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    change pr (bogovskiiA w f x) = _
    rw [bogovskiiA_apply, ← pr.intervalIntegral_comp_comm hint_s]
    have h1 : (∫ s in (0 : ℝ)..1,
          pr ((1 + s) ^ (d - 1) •
            ∫ y : EuclideanSpace ℝ (Fin d), f y • (w ((1 + s) • x - s • y) • (y - x)))) =
        ∫ s in Ioc (0 : ℝ) 1, ∫ y in tsupport (f : EuclideanSpace ℝ (Fin d) → ℝ),
          f y * ((1 + s) ^ (d - 1) * w ((1 + s) • x - s • y) * (y i - x i)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      congr 1; funext s
      rw [map_smul, smul_eq_mul, ← pr.integral_comp_comm (hint_y s),
        ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := tsupport (f : EuclideanSpace ℝ (Fin d) → ℝ)) (fun y hy ↦ by
            simp [image_eq_zero_of_notMem_tsupport hy])]
      congr 1; funext y
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (1 + s) ^ (d - 1) * (f y * (w ((1 + s) • x - s • y) * (y i - x i))) = _
      ring
    rw [h1]
    have hcont_sy : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        f p.2 * ((1 + p.1) ^ (d - 1) * w ((1 + p.1) • x - p.1 • p.2) * (p.2 i - x i))) := by
      have hcoord : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 i - x i) :=
        (pr.continuous.comp continuous_snd).sub continuous_const
      have hwc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          w ((1 + p.1) • x - p.1 • p.2)) :=
        hw.continuous.comp (by fun_prop)
      exact (f.continuous.comp continuous_snd).mul
        ((((continuous_const.add continuous_fst).pow (d - 1)).mul hwc).mul hcoord)
    have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        f p.2 * ((1 + p.1) ^ (d - 1) * w ((1 + p.1) • x - p.1 • p.2) * (p.2 i - x i)))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod
          (volume.restrict (tsupport (f : EuclideanSpace ℝ (Fin d) → ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcont_sy.continuousOn.integrableOn_compact
        (isCompact_Icc.prod f.hasCompactSupport)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    rw [integral_integral_swap hint_prod]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport hy])]
    congr 1; funext y
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have hAf_wkp := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn (mu := volume)
    (Omega := U) (p := 2) (k + 1)
    (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Omega := U) (p := 2) (k + 1) Af)
    (Af.contDiff.of_le (by simp)).contDiffOn
    (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 Af)
  have hf_l1 : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
        ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ≤
      Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) 0 f‖ := by
    have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa using hU_lt⟩
    let oneLp := Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
    let fLp := testFunctionLp (mu := volume) (Omega := U) 2 f
    have hinner : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
          ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ≤ ‖oneLp‖ * ‖fLp‖ := by
      have hfm : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
        (memLp_testFunction 2 f).norm
      have h2 : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
            ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ = ⟪oneLp, hfm.toLp _⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const 2
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ),
          hfm.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]; simp [RCLike.inner_apply]
      rw [h2]
      refine (le_abs_self _).trans ((abs_real_inner_le_norm oneLp (hfm.toLp _)).trans ?_)
      have hnorm_eq : ‖hfm.toLp _‖ = ‖fLp‖ := by
        rw [Lp.norm_toLp, norm_testFunctionLp, eLpNorm_norm _ f.continuous.aestronglyMeasurable]
      rw [hnorm_eq]
    have hone_norm : ‖oneLp‖ = Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hsq : ‖oneLp‖ ^ 2 = volume.real (U : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [← real_inner_self_eq_norm_sq oneLp, L2.inner_def]
        trans ∫ _y in (U : Set (EuclideanSpace ℝ (Fin d))), (1 : ℝ)
        · refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_const 2
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with y hy
          rw [hy]; simp
        · simp [Measure.real]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hf_norm : ‖fLp‖ =
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) 0 f‖ := by
      rw [← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 f), Wkp.value_ofTestFunctionₗ]
    rwa [hone_norm, hf_norm] at hinner
  have hnorm_zero_le_k :
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) 0 f‖ ≤
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) k f‖ := by
    have h1 := Wkp.norm_value_le k
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := U) (p := 2) k f)
    rw [Wkp.value_ofTestFunctionₗ] at h1
    rw [← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 f), Wkp.value_ofTestFunctionₗ]
    exact h1
  have hj_le (j : ℕ) :
      lpNorm (iteratedFDeriv ℝ j (Af : EuclideanSpace ℝ (Fin d) → ℝ)) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
        M j * volume.real (U : Set (EuclideanSpace ℝ (Fin d))) *
          ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) k f‖ := by
    let B : ℝ := M j * Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) *
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := U) (p := 2) 0 f‖
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (hM_nn j) (Real.sqrt_nonneg _)) (norm_nonneg _)
    have hpt (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) :
        ‖iteratedFDeriv ℝ j (Af : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ B := by
      rw [hAf_eq,
        iteratedFDeriv_integral_compact_smul f.continuous f.hasCompactSupport hK_smooth j x]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (U : Set (EuclideanSpace ℝ (Fin d)))) (fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (f.tsupport_subset hmem), zero_smul])]
      have hint_f : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
            ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖)
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
        (f.continuous.norm.integrable_of_hasCompactSupport f.hasCompactSupport.norm).integrableOn
      calc ‖∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
              f y • iteratedFDeriv ℝ j (fun x' ↦ K (x', y)) x‖
          ≤ ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
              M j * ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ := by
            refine norm_integral_le_of_norm_le (hint_f.const_mul (M j)) ?_
            refine (ae_restrict_iff' U.isOpen.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_)
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (hM_bd j x (subset_closure hx) y (subset_closure hy)) (norm_nonneg _)
        _ = M j * ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
              ‖(f : EuclideanSpace ℝ (Fin d) → ℝ) y‖ := integral_const_mul _ _
        _ ≤ B := by
            dsimp only [B]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hf_l1 (hM_nn j)
    have hlp : lpNorm (iteratedFDeriv ℝ j (Af : EuclideanSpace ℝ (Fin d) → ℝ)) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
        B * Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) := by
      have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hU_lt⟩
      have he : eLpNorm (iteratedFDeriv ℝ j (Af : EuclideanSpace ℝ (Fin d) → ℝ)) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
          ENNReal.ofReal B *
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))) univ) ^ (1 / (2 : ℝ)) := by
        rw [mul_comm]
        have h1 : (2 : ℝ≥0∞).toReal⁻¹ = 1 / (2 : ℝ) := by norm_num
        rw [← h1]
        exact eLpNorm_le_of_ae_bound
          (Af.contDiff.continuous_iteratedFDeriv (m := j) (by simp)).aestronglyMeasurable
          ((ae_restrict_iff' U.isOpen.measurableSet).2 (Eventually.of_forall hpt))
      have hfin : ENNReal.ofReal B *
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))) univ) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simpa using hU_lt.ne))
      have hto := ENNReal.toReal_mono hfin he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nn, Measure.restrict_apply_univ,
        ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hto
      exact hto
    calc lpNorm (iteratedFDeriv ℝ j (Af : EuclideanSpace ℝ (Fin d) → ℝ)) 2
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        ≤ B * Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) := hlp
      _ = M j * (Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d)))) *
            Real.sqrt (volume.real (U : Set (EuclideanSpace ℝ (Fin d))))) *
            ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) 0 f‖ := by
          dsimp only [B]; ring
      _ = M j * volume.real (U : Set (EuclideanSpace ℝ (Fin d))) *
            ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) 0 f‖ := by
          rw [Real.mul_self_sqrt measureReal_nonneg]
      _ ≤ M j * volume.real (U : Set (EuclideanSpace ℝ (Fin d))) *
            ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) k f‖ :=
          mul_le_mul_of_nonneg_left hnorm_zero_le_k (mul_nonneg (hM_nn j) measureReal_nonneg)
  calc ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) (k + 1) Af‖
      ≤ ∑ j ∈ Finset.range (k + 2),
          lpNorm (iteratedFDeriv ℝ j (Af : EuclideanSpace ℝ (Fin d) → ℝ)) 2
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
        hAf_wkp
    _ ≤ ∑ j ∈ Finset.range (k + 2),
          M j * volume.real (U : Set (EuclideanSpace ℝ (Fin d))) *
            ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) k f‖ :=
        Finset.sum_le_sum fun j _ ↦ hj_le j
    _ = (∑ j ∈ Finset.range (k + 2), M j) * volume.real (U : Set (EuclideanSpace ℝ (Fin d))) *
          ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) k f‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma norm_iteratedFDeriv_proj_le (i : Fin d) {R : ℝ} (hR : 1 ≤ R)
    (j : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x‖ ≤ R := by
  let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  change ‖iteratedFDeriv ℝ j pr x‖ ≤ R
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    exact (PiLp.norm_apply_le x i).trans hx
  | 1 =>
    rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [pr] using PiLp.norm_apply_le v i).trans hR
  | j + 2 =>
    have hzero : iteratedFDeriv ℝ (j + 2) pr x = 0 := by
      have hf1 : fderiv ℝ pr = fun _ ↦ pr := by
        funext y; exact pr.fderiv
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hf1]
      have hconst : iteratedFDeriv ℝ (j + 1)
          (fun _ : EuclideanSpace ℝ (Fin d) ↦ pr) x = 0 :=
        congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) pr) x
      simp [hconst]
    rw [hzero, norm_zero]
    linarith

private lemma wkp0CastLEL_ofTestFunctionₗ {U : Opens (EuclideanSpace ℝ (Fin d))} {k m : ℕ}
    (hkm : k ≤ m) (φ : 𝓓(U, ℝ)) :
    wkp0CastLEL (Ω := U) hkm
        (Wkp0.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) m φ) =
      Wkp0.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := U) (p := 2) k φ := by
  induction m with
  | zero =>
    obtain rfl := Nat.le_zero.mp hkm
    simp
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; simp
    · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)
      rw [wkp0CastLEL_succ hkm', ContinuousLinearMap.comp_apply,
        Wkp0.lowerOrderL_ofTestFunctionₗ, ih hkm']

private lemma sobolevDivH10L_ofTestFunction {U : Opens (EuclideanSpace ℝ (Fin d))}
    (Φ : 𝓓(U, EuclideanSpace ℝ (Fin d))) :
    sobolevDivH10L
        (WithLp.toLp 2 (fun i : Fin d ↦
          (⟨W1p.ofTestFunctionₗ volume U 2
              (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ),
            W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩ : W1p0 volume U 2))) =
      testFunctionLp (mu := volume) (Omega := U) 2 (TestFunction.divergenceCLM Φ) := by
  apply Lp.ext
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  have hcoord (i : Fin d) :
      ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL i (W1p.ofTestFunctionₗ volume U 2
            (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ)) x =
          lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Φ y i) x
            (EuclideanSpace.single i (1 : ℝ)) := by
    filter_upwards [w1pPartialDerivL_apply_ae i
        (W1p.ofTestFunctionₗ volume U 2
          (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ)),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2
        (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ)] with x hx hg
    rw [W1p.gradient_ofTestFunctionₗ] at hx
    have hφ_eq : ((TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ : 𝓓(U, ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ Φ y i := by
      funext y; simp
    rw [hx, hg, hφ_eq]
    have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Φ y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp Φ.contDiff).differentiable (by simp) x
    rw [hdiff.lineDeriv_eq_fderiv, inner_gradient_left]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin d ↦
      w1pPartialDerivL i (W1p.ofTestFunctionₗ volume U 2
        (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i) Φ))),
    ae_all_iff.2 hcoord,
    testFunctionLp_apply_ae (mu := volume) (Omega := U) 2 (TestFunction.divergenceCLM Φ)]
    with x hsum hc hdiv
  rw [hdiv, TestFunction.divergenceCLM_apply_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ).toBasis Φ x]
  simp only [sobolevH10VecInclL_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using hc i

private def bogovskiiTestVec {U : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (f : 𝓓(U, ℝ)) : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
  ⟨bogovskiiOp w f,
    by
      have hOp : bogovskiiOp w f = fun y ↦ bogovskiiA f w y - bogovskiiA w f y :=
        funext (bogovskiiOp_apply w f)
      rw [hOp]
      exact (contDiff_bogovskiiA f.contDiff hw.continuous hw_supp).sub
        (contDiff_bogovskiiA hw f.continuous f.hasCompactSupport),
    by
      have hOp : bogovskiiOp w f = fun y ↦ bogovskiiA f w y - bogovskiiA w f y :=
        funext (bogovskiiOp_apply w f)
      rw [hOp]
      exact (HasCompactSupport.of_support_subset_isCompact
          (isCompact_segJoin f.hasCompactSupport hw_supp) (support_bogovskiiA_subset f w)).sub
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_segJoin hw_supp f.hasCompactSupport) (support_bogovskiiA_subset w f)),
    by
      have hOp : bogovskiiOp w f = fun y ↦ bogovskiiA f w y - bogovskiiA w f y :=
        funext (bogovskiiOp_apply w f)
      rw [hOp]
      exact (tsupport_sub _ _).trans (union_subset
        ((tsupport_bogovskiiA_subset f.hasCompactSupport hw_supp).trans
          (segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hw_ball))
        ((tsupport_bogovskiiA_subset hw_supp f.hasCompactSupport).trans
          (by
            rw [segJoin_comm]
            exact segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hw_ball)))⟩

private def bogovskiiTestCoord {U : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (i : Fin d) : 𝓓(U, ℝ) →ₗ[ℝ] 𝓓(U, ℝ) where
  toFun f := TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i)
    (bogovskiiTestVec hstar hw hw_supp hw_ball f)
  map_add' f₁ f₂ := by
    ext x
    change bogovskiiOp w (fun y ↦ f₁ y + f₂ y) x i = bogovskiiOp w f₁ x i + bogovskiiOp w f₂ x i
    rw [bogovskiiOp_apply, bogovskiiOp_apply, bogovskiiOp_apply,
      bogovskiiA_add_left f₁.continuous f₂.continuous hw.continuous hw_supp x,
      bogovskiiA_add_right hw.continuous f₁.continuous f₁.hasCompactSupport
        f₂.continuous f₂.hasCompactSupport x]
    simp only [PiLp.sub_apply, PiLp.add_apply]; ring
  map_smul' c f := by
    ext x
    change bogovskiiOp w (fun y ↦ c * f y) x i = c * bogovskiiOp w f x i
    rw [bogovskiiOp_apply, bogovskiiOp_apply,
      bogovskiiA_smul_left c f w x, bogovskiiA_smul_right c w f x]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma norm_wkp_bogovskiiTestCoord_le (hd : 0 < d) {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (k : ℕ) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓓(U, ℝ),
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) (k + 1)
          (bogovskiiTestCoord hstar hw hw_supp hw_ball i f)‖ ≤
        C * ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) k f‖ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hU_norm : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left _ _)
  have hϕ₁ : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * w z) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul hw
  have hϕ₁_supp : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * w z) :=
    hw_supp.mul_left
  have hϕ₁_ball : tsupport (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * w z) ⊆ ball x₀ r₀ :=
    (tsupport_mul_subset_right (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
      (g := w)).trans hw_ball
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := norm_wkp_bogovskiiT_le hd hstar hϕ₁ hϕ₁_supp hϕ₁_ball k
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := norm_wkp_bogovskiiT_le hd hstar hw hw_supp hw_ball k
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    norm_wkp_bogovskiiA_second_le hbdd hstar hw hw_supp hw_ball i k
  refine ⟨C₁ + (2 : ℝ) ^ (k + 2) * R * C₂ + C₃, by positivity, fun f ↦ ?_⟩
  let T₁ : 𝓓(U, ℝ) :=
    ⟨bogovskiiT (fun z ↦ z i * w z) f, contDiff_bogovskiiT hϕ₁.continuous hϕ₁_supp f.contDiff,
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_segJoin f.hasCompactSupport hϕ₁_supp) (support_bogovskiiT_subset _ f),
      (tsupport_bogovskiiT_subset hϕ₁_supp f.hasCompactSupport).trans
        (segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hϕ₁_ball)⟩
  let T₂ : 𝓓(U, ℝ) :=
    ⟨bogovskiiT w f, contDiff_bogovskiiT hw.continuous hw_supp f.contDiff,
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_segJoin f.hasCompactSupport hw_supp) (support_bogovskiiT_subset w f),
      (tsupport_bogovskiiT_subset hw_supp f.hasCompactSupport).trans
        (segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hw_ball)⟩
  let Af : 𝓓(U, ℝ) :=
    ⟨fun x ↦ bogovskiiA w f x i,
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        (contDiff_bogovskiiA hw f.continuous f.hasCompactSupport),
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_segJoin hw_supp f.hasCompactSupport)
        ((Function.support_comp_subset (rfl : (EuclideanSpace.proj (𝕜 := ℝ) i) 0 = 0) _).trans
          (support_bogovskiiA_subset w f)),
      (closure_minimal
        ((Function.support_comp_subset (rfl : (EuclideanSpace.proj (𝕜 := ℝ) i) 0 = 0) _).trans
          (support_bogovskiiA_subset w f))
        (isCompact_segJoin hw_supp f.hasCompactSupport).isClosed).trans
        (by
          rw [segJoin_comm]
          exact segJoin_subset_of_isStarShapedWrtBall hstar f.tsupport_subset hw_ball)⟩
  let xT₂ : 𝓓(U, ℝ) :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff T₂
  have hdecomp : bogovskiiTestCoord hstar hw hw_supp hw_ball i f = T₁ - xT₂ - Af := by
    ext x
    have hxT₂ : xT₂ x = x i * T₂ x := by simp [xT₂, TestFunction.bilinLeftCLM_apply, mul_comm]
    rw [show (T₁ - xT₂ - Af) x = T₁ x - xT₂ x - Af x from rfl, hxT₂]
    change bogovskiiOp w f x i =
      bogovskiiT (fun z ↦ z i * w z) f x - x i * bogovskiiT w f x - bogovskiiA w f x i
    rw [bogovskiiOp_apply, PiLp.sub_apply,
      bogovskiiA_coord_eq_sub_bogovskiiT f.continuous hw.continuous hw_supp i x]
  have hxT₂_le :
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) (k + 1) xT₂‖ ≤
        (2 : ℝ) ^ (k + 2) * R *
          ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) (k + 1) T₂‖ :=
    Wkp.norm_ofTestFunctionₗ_bilinLeftCLM_le (k + 1) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      (fun j _ x hx ↦ norm_iteratedFDeriv_proj_le i hR_ge1 j (hU_norm x hx)) T₂
  rw [hdecomp, map_sub, map_sub]
  calc ‖Wkp.ofTestFunctionₗ (k + 1) T₁ - Wkp.ofTestFunctionₗ (k + 1) xT₂ -
          Wkp.ofTestFunctionₗ (k + 1) Af‖
      ≤ ‖Wkp.ofTestFunctionₗ (k + 1) T₁ - Wkp.ofTestFunctionₗ (k + 1) xT₂‖ +
          ‖Wkp.ofTestFunctionₗ (k + 1) Af‖ := norm_sub_le _ _
    _ ≤ ‖Wkp.ofTestFunctionₗ (k + 1) T₁‖ + ‖Wkp.ofTestFunctionₗ (k + 1) xT₂‖ +
          ‖Wkp.ofTestFunctionₗ (k + 1) Af‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ C₁ * ‖Wkp.ofTestFunctionₗ k f‖ +
          (2 : ℝ) ^ (k + 2) * R * (C₂ * ‖Wkp.ofTestFunctionₗ k f‖) +
          C₃ * ‖Wkp.ofTestFunctionₗ k f‖ := by
        refine add_le_add (add_le_add (hC₁ f) ?_) (hC₃ f)
        exact hxT₂_le.trans (mul_le_mul_of_nonneg_left (hC₂ f) (by positivity))
    _ = (C₁ + (2 : ℝ) ^ (k + 2) * R * C₂ + C₃) * ‖Wkp.ofTestFunctionₗ k f‖ := by ring

private def bogovskiiBkComp {U : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (k : ℕ) (i : Fin d) :
    Wkp0 volume U 2 k →L[ℝ] Wkp0 volume U 2 (k + 1) :=
  have : CompleteSpace (Wkp0 volume U 2 (k + 1)) :=
    (wkp0Submodule volume U 2 (k + 1)).isClosed.completeSpace_coe
  ((Wkp0.ofTestFunctionₗ (mu := volume) (Omega := U) (p := 2) (k + 1)).comp
    (bogovskiiTestCoord hstar hw hw_supp hw_ball i)).extendOfNorm (Wkp0.ofTestFunctionₗ k)

private lemma bogovskiiBkComp_ofTestFunctionₗ (hd : 0 < d) {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (k : ℕ) (i : Fin d) (f : 𝓓(U, ℝ)) :
    bogovskiiBkComp hstar hw hw_supp hw_ball k i (Wkp0.ofTestFunctionₗ k f) =
      Wkp0.ofTestFunctionₗ (k + 1) (bogovskiiTestCoord hstar hw hw_supp hw_ball i f) := by
  have : CompleteSpace (Wkp0 volume U 2 (k + 1)) :=
    (wkp0Submodule volume U 2 (k + 1)).isClosed.completeSpace_coe
  obtain ⟨C, _, hC⟩ := norm_wkp_bogovskiiTestCoord_le hd hbdd hstar hw hw_supp hw_ball k i
  exact LinearMap.extendOfNorm_eq (Wkp0.denseRange_ofTestFunctionₗ k) ⟨C, fun φ ↦ by
    rw [LinearMap.comp_apply, ← Submodule.norm_coe, ← Submodule.norm_coe,
      Wkp0.coe_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ]
    exact hC φ⟩ f

private def ofTestW1p0 (U : Opens (EuclideanSpace ℝ (Fin d))) : 𝓓(U, ℝ) →ₗ[ℝ] W1p0 volume U 2 :=
  (W1p.ofTestFunctionₗ volume U 2).codRestrict (w1p0Submodule volume U 2).toSubmodule
    W1p.ofTestFunctionₗ_mem_w1p0Submodule

private def bogovskiiB0Comp {U : Opens (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (i : Fin d) :
    Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] W1p0 volume U 2 :=
  ((ofTestW1p0 U).comp (bogovskiiTestCoord hstar hw hw_supp hw_ball i)).extendOfNorm
    (testFunctionLpₗ volume U 2)

private lemma bogovskiiB0Comp_testFunctionLp (hd : 0 < d) {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (i : Fin d) (f : 𝓓(U, ℝ)) :
    bogovskiiB0Comp hstar hw hw_supp hw_ball i (testFunctionLp 2 f) =
      ofTestW1p0 U (bogovskiiTestCoord hstar hw hw_supp hw_ball i f) := by
  obtain ⟨C, _, hC⟩ := norm_wkp_bogovskiiTestCoord_le hd hbdd hstar hw hw_supp hw_ball 0 i
  rw [← testFunctionLpₗ_apply (mu := volume) (Omega := U) (q := 2)]
  exact LinearMap.extendOfNorm_eq (denseRange_testFunctionLpₗ U) ⟨C, fun φ ↦ by
    have hφ := hC φ
    have h1 : ‖ofTestW1p0 U (bogovskiiTestCoord hstar hw hw_supp hw_ball i φ)‖ =
        ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := U) (p := 2) 1
          (bogovskiiTestCoord hstar hw hw_supp hw_ball i φ)‖ := by
      change ‖W1p.ofTestFunctionₗ volume U 2
        (bogovskiiTestCoord hstar hw hw_supp hw_ball i φ)‖ = _
      rw [Wkp.ofTestFunctionₗ_one]; rfl
    have h0 : ‖testFunctionLpₗ volume U 2 φ‖ =
        ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := U) (p := 2) 0 φ‖ := by
      rw [testFunctionLpₗ_apply, ← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 φ),
        Wkp.value_ofTestFunctionₗ]
    rw [LinearMap.comp_apply, h1, h0]; exact hφ⟩ f

private lemma bogovskii_compat (hd : 0 < d) {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_ball : tsupport w ⊆ ball x₀ r₀) (k : ℕ) (g : Wkp0 volume U 2 k) (i : Fin d) :
    (wkp0CastLEL (show 1 ≤ k + 1 by omega)
        (bogovskiiBkComp hstar hw hw_supp hw_ball k i g) : Wkp volume U 2 1) =
      (bogovskiiB0Comp hstar hw hw_supp hw_ball i (Wkp.value k (g : Wkp volume U 2 k)) :
        W1p volume U 2) := by
  let fL : Wkp0 volume U 2 k → Wkp volume U 2 1 := fun h ↦
    (wkp0CastLEL (show 1 ≤ k + 1 by omega)
      (bogovskiiBkComp hstar hw hw_supp hw_ball k i h) : Wkp volume U 2 1)
  let fR : Wkp0 volume U 2 k → Wkp volume U 2 1 := fun h ↦
    (bogovskiiB0Comp hstar hw hw_supp hw_ball i (Wkp.valueL k (h : Wkp volume U 2 k)) :
      W1p volume U 2)
  have hfL : Continuous fL :=
    (wkp0Submodule volume U 2 1).toSubmodule.subtypeL.continuous.comp
      ((wkp0CastLEL (Ω := U) (show 1 ≤ k + 1 by omega)).continuous.comp
        (bogovskiiBkComp hstar hw hw_supp hw_ball k i).continuous)
  have hfR : Continuous fR :=
    (w1p0Submodule volume U 2).toSubmodule.subtypeL.continuous.comp
      ((bogovskiiB0Comp hstar hw hw_supp hw_ball i).continuous.comp
        ((Wkp.valueL k).continuous.comp
          (wkp0Submodule volume U 2 k).toSubmodule.subtypeL.continuous))
  have hcompat : fL = fR := by
    refine (Wkp0.denseRange_ofTestFunctionₗ k).equalizer hfL hfR ?_
    funext f
    have hL : fL (Wkp0.ofTestFunctionₗ k f) =
        W1p.ofTestFunctionₗ volume U 2 (bogovskiiTestCoord hstar hw hw_supp hw_ball i f) := by
      dsimp only [fL]
      rw [bogovskiiBkComp_ofTestFunctionₗ hd hbdd hstar hw hw_supp hw_ball k i f,
        wkp0CastLEL_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ, Wkp.ofTestFunctionₗ_one]
      rfl
    have hR : fR (Wkp0.ofTestFunctionₗ k f) =
        W1p.ofTestFunctionₗ volume U 2 (bogovskiiTestCoord hstar hw hw_supp hw_ball i f) := by
      dsimp only [fR]
      rw [Wkp.valueL_apply, Wkp0.coe_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ,
        bogovskiiB0Comp_testFunctionLp hd hbdd hstar hw hw_supp hw_ball i f]
      rfl
    exact hL.trans hR.symm
  simpa only [fL, fR, Wkp.valueL_apply] using congrFun hcompat g

end StarSobolevBounds

/-! ### Main star-shaped Bogovskii existence theorem -/

/-- **Bogovskii divergence right-inverse on a bounded star-shaped domain**: on any bounded open
`U ⊆ ℝ^d` (`0 < d`) that is star-shaped with respect to an open ball `ball x₀ r₀`, there exist
continuous linear operators `B₀ : L²(U) →L[ℝ] H¹₀(U; ℝ^d)` and
`B_k : W^{k,2}_0(U) →L[ℝ] H^{k+1}_0(U; ℝ^d)` (`k : ℕ`) that are mutually compatible under
`wkp0CastLEL` and satisfy `div (B₀ g) = g` for every zero-mean `g ∈ L²(U)`. -/
theorem exists_bogovskii_starShaped {d : ℕ} (hd : 0 < d)
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀) :
    ∃ (B0 : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] SobolevH10Vec U)
      (Bk : ∀ k : ℕ, Wkp0 volume U 2 k →L[ℝ] SobolevH0kVec U (k + 1)),
      (∀ g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))),
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), (g : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 →
        sobolevDivH10L (B0 g) = g) ∧
      (∀ (k : ℕ) (g : Wkp0 volume U 2 k) (i : Fin d),
        (wkp0CastLEL (show 1 ≤ k + 1 by omega) (Bk k g i) : Wkp volume U 2 1) =
          (B0 (Wkp.value k (g : Wkp volume U 2 k)) i : W1p volume U 2)) := by
  let b : ContDiffBump x₀ := ⟨r₀ / 4, r₀ / 2, by linarith [hstar.pos], by linarith [hstar.pos]⟩
  let w : EuclideanSpace ℝ (Fin d) → ℝ := b.normed volume
  have hw : ContDiff ℝ ∞ w := b.contDiff_normed
  have hw_supp : HasCompactSupport w := b.hasCompactSupport_normed
  have hw_int : ∫ z : EuclideanSpace ℝ (Fin d), w z = 1 := b.integral_normed
  have hw_ball : tsupport w ⊆ ball x₀ r₀ := by
    rw [b.tsupport_normed_eq]
    exact closedBall_subset_ball (by change r₀ / 2 < r₀; linarith [hstar.pos])
  let w_test : 𝓓(U, ℝ) := ⟨w, hw, hw_supp, hw_ball.trans hstar.ball_subset⟩
  let B0 : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] SobolevH10Vec U :=
    piLpVecOfCoord (bogovskiiB0Comp hstar hw hw_supp hw_ball)
  let Bk (k : ℕ) : Wkp0 volume U 2 k →L[ℝ] SobolevH0kVec U (k + 1) :=
    piLpVecOfCoord (bogovskiiBkComp hstar hw hw_supp hw_ball k)
  refine ⟨B0, Bk, ?_, ?_⟩
  · have hU_lt : volume (U : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hbdd.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa using hU_lt⟩
    let oneLp := Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
    let intL : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
      innerSL ℝ oneLp
    have hintL_apply (g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
        intL g = ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
          (g : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)] with x hx
      rw [hx]; simp [RCLike.inner_apply]
    let RHS : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
      ContinuousLinearMap.id ℝ _ - intL.smulRight (testFunctionLp 2 w_test)
    have hdiv_all :
        (sobolevDivH10L.comp B0 :
          Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →
            Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) = RHS := by
      refine (denseRange_testFunctionLpₗ U).equalizer (sobolevDivH10L.comp B0).continuous
        RHS.continuous ?_
      funext f
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, testFunctionLpₗ_apply]
      have hB0f : B0 (testFunctionLp 2 f) =
          WithLp.toLp 2 (fun i : Fin d ↦
            (⟨W1p.ofTestFunctionₗ volume U 2
                (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) i)
                  (bogovskiiTestVec hstar hw hw_supp hw_ball f)),
              W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩ : W1p0 volume U 2)) := by
        apply PiLp.ext; intro i
        change bogovskiiB0Comp hstar hw hw_supp hw_ball i (testFunctionLp 2 f) = _
        rw [bogovskiiB0Comp_testFunctionLp hd hbdd hstar hw hw_supp hw_ball i f]
        rfl
      rw [hB0f, sobolevDivH10L_ofTestFunction]
      apply Lp.ext
      have hRHS_f : RHS (testFunctionLp 2 f) =
          testFunctionLp 2 f - (∫ z : EuclideanSpace ℝ (Fin d), f z) • testFunctionLp 2 w_test := by
        simp only [RHS, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, hintL_apply]
        congr 2
        rw [integral_congr_ae (testFunctionLp_apply_ae 2 f)]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (f.tsupport_subset hmem)
      rw [hRHS_f]
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := U) 2
          (TestFunction.divergenceCLM (bogovskiiTestVec hstar hw hw_supp hw_ball f)),
        Lp.coeFn_sub (testFunctionLp 2 f)
          ((∫ z : EuclideanSpace ℝ (Fin d), f z) • testFunctionLp 2 w_test),
        testFunctionLp_apply_ae (mu := volume) (Omega := U) 2 f,
        Lp.coeFn_smul (∫ z : EuclideanSpace ℝ (Fin d), f z) (testFunctionLp 2 w_test),
        testFunctionLp_apply_ae (mu := volume) (Omega := U) 2 w_test]
        with x hdiv hsub hf_ae hsmul hw_ae
      rw [hdiv, hsub, Pi.sub_apply, hf_ae, hsmul, Pi.smul_apply, hw_ae, smul_eq_mul,
        TestFunction.divergenceCLM_apply]
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (bogovskiiOp w f) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = _
      rw [trace_fderiv_bogovskiiOp hd hw hw_supp f.contDiff f.hasCompactSupport x, hw_int, mul_one,
        mul_comm (w x)]
      rfl
    intro g hg0
    have heq := congrFun hdiv_all g
    simp only [ContinuousLinearMap.comp_apply, RHS, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hintL_apply, hg0,
      zero_smul, sub_zero] at heq
    exact heq
  · intro k g i
    exact bogovskii_compat hd hbdd hstar hw hw_supp hw_ball k g i

end TauCeti.PDE
