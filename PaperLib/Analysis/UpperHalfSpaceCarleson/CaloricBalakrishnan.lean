module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.BalakrishnanEquiv
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricFractional

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Parabolic Balakrishnan Calculus: Caloricity, Scaling, and Exact Inversion

This module completes the parabolic Balakrishnan fractional calculus for `caloricBalakrishnanNeg`,
`caloricBalakrishnanPos`, and `caloricBalakrishnanOp` on caloric functions on `E × (0, ∞)`
(`\label{thm:uhc-caloric-trace}`(ii)):

1. **Caloricity preservation and spatial-gradient estimates**: `caloricBalakrishnanNeg β u`,
   `caloricBalakrishnanPos β u`, and `caloricBalakrishnanOp α u` preserve
   `IsCaloricOnUpperHalfSpace` and obey sharp pointwise spatial-gradient bounds.
2. **Exact parabolic dilation scaling**:
   `fderiv_caloricBalakrishnanOp_parabolicRescale` and
   `caloricBalakrishnanSeminorm_parabolicRescale`.
3. **Exact left/right inversion modulo constants**:
   `fderiv_caloricBalakrishnanOp_neg_caloricBalakrishnanOp` and
   `exists_eq_add_const_caloricBalakrishnanOp_neg_caloricBalakrishnanOp`.

## Main declarations

* `MeasureTheory.isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg`,
  `MeasureTheory.isCaloricOnUpperHalfSpace_caloricBalakrishnanPos`,
  `MeasureTheory.isCaloricOnUpperHalfSpace_caloricBalakrishnanOp`,
  `MeasureTheory.isCaloricOnUpperHalfSpace_caloricBalakrishnanOp_of_memCaloricBloch`.
* `MeasureTheory.hasFDerivAt_caloricBalakrishnanPos_spatial`,
  `MeasureTheory.norm_spatialGrad_caloricBalakrishnanPos_le`.
* `MeasureTheory.fderiv_caloricBalakrishnanOp_parabolicRescale`,
  `MeasureTheory.caloricBalakrishnanSeminorm_parabolicRescale`.
* `MeasureTheory.fderiv_caloricBalakrishnanOp_neg_caloricBalakrishnanOp`,
  `MeasureTheory.exists_eq_add_const_caloricBalakrishnanOp_neg_caloricBalakrishnanOp`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_cb {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

private lemma ennrpow_sq_half_cb (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma caloricBalakrishnanPos_eq_neg_timeDeriv {E : Type*} [Zero E] (β : ℝ)
    (u : E → ℝ → ℝ) :
    caloricBalakrishnanPos β u =
      caloricBalakrishnanNeg (2 - β) (fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)) := by
  ext x t
  rw [caloricBalakrishnanPos_def, caloricBalakrishnanNeg_def,
    show (2 - β) / 2 = 1 - β / 2 by ring, show 1 - β / 2 - 1 = -(β / 2) by ring]

/-! ### 1. Slice and Domination Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_spatial_slice_cb {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (fun y : E ↦ u y t) :=
  hu.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiffOn_time_slice_cb {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u) (x : E) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ u x s) (Ioi 0) :=
  hu.1.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hs ↦ hs

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_spatial_slice_eq_comp_inl_cb {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (x : E) {τ : ℝ} (hτ : 0 < τ) :
    fderiv ℝ (fun z : E ↦ u z τ) x =
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, τ))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ E ℝ)) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hd := (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
    (show WithLp.toLp 2 (x, τ) ∈ _ from hτ))).differentiableAt (by norm_num)
  have hmap : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (z, τ)) jx x := by
    have h1 := (jx.hasFDerivAt (x := x)).fun_add
      (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), τ)) x)
    rw [show (fun z : E ↦ jx z + WithLp.toLp 2 ((0 : E), τ)) = fun z ↦ WithLp.toLp 2 (z, τ)
      from funext fun z ↦ withLp_ext_cb (by simp [jx]) (by simp [jx])] at h1
    simpa using h1
  exact (hd.hasFDerivAt.comp x hmap).fderiv

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCaloricOnUpperHalfSpace_of_timeShift_rep_cb {v : E → ℝ → ℝ}
    (hrep : ∀ δ : ℝ, 0 < δ → ∃ w : E → ℝ → ℝ, IsCaloricOnUpperHalfSpace w ∧
      ∀ (x : E) {t : ℝ}, 0 < t → v x (t + δ) = w x t) :
    IsCaloricOnUpperHalfSpace v := by
  refine ⟨?_, fun x {t} ht ↦ ?_⟩
  · intro z₀ hz₀
    set δ : ℝ := z₀.snd / 2
    obtain ⟨w, hw, heq⟩ := hrep δ (half_pos hz₀)
    have hU : {z : WithLp 2 (E × ℝ) | δ < z.snd} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).mem_nhds
        (show δ < z₀.snd by dsimp [δ]; linarith [show 0 < z₀.snd from hz₀])
    have hev : toUpperHalfSpace v =ᶠ[𝓝 z₀]
        fun z ↦ toUpperHalfSpace w (z - WithLp.toLp 2 ((0 : E), δ)) := by
      filter_upwards [hU] with z hz
      have h1 := heq z.fst (sub_pos.mpr hz); rw [sub_add_cancel] at h1
      simpa [toUpperHalfSpace_apply] using h1
    exact (((hw.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show 0 < z₀.snd - δ by dsimp [δ]; linarith [show 0 < z₀.snd from hz₀]))).comp z₀
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hev).contDiffWithinAt
  · set δ : ℝ := t / 2
    obtain ⟨w, hw, heq⟩ := hrep δ (half_pos ht)
    have hdt : (fun s ↦ v x s) =ᶠ[𝓝 t] fun s ↦ w x (s - δ) := by
      filter_upwards [Ioi_mem_nhds (show δ < t by dsimp [δ]; linarith)] with s hs
      have h1 := heq x (sub_pos.mpr hs); rwa [sub_add_cancel] at h1
    have hdx : (fun y ↦ v y t) = fun y ↦ w y (t - δ) := by
      ext y; have h1 := heq y (show 0 < t - δ by dsimp [δ]; linarith); rwa [sub_add_cancel] at h1
    rw [hdt.deriv_eq, deriv_comp_sub_const (fun s ↦ w x s) δ t, hdx]
    exact hw.2 x (show 0 < t - δ by dsimp [δ]; linarith)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCaloricOnUpperHalfSpace_parabolicRescale_cb {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) {c : ℝ} (hc : 0 < c) :
    IsCaloricOnUpperHalfSpace (fun z s ↦ u (c • z) (c ^ 2 * s)) := by
  let Φ : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (((c • ContinuousLinearMap.id ℝ E).comp (WithLp.fstL 2 ℝ E ℝ)).prod
        ((c ^ 2 • ContinuousLinearMap.id ℝ ℝ).comp (WithLp.sndL 2 ℝ E ℝ)))
  have hcd : ContDiffOn ℝ 2 (toUpperHalfSpace (fun z s ↦ u (c • z) (c ^ 2 * s)))
      (upperHalfSpaceSet E) := by
    have heq : toUpperHalfSpace (fun z s ↦ u (c • z) (c ^ 2 * s)) = toUpperHalfSpace u ∘ Φ := by
      ext z; simp [Φ, toUpperHalfSpace_apply, smul_eq_mul]
    rw [heq]
    exact hu.1.comp Φ.contDiff.contDiffOn fun z hz ↦
      show 0 < c ^ 2 * z.snd from mul_pos (sq_pos_of_pos hc) hz
  refine ⟨hcd, fun y {s} hs ↦ ?_⟩
  have hd := (((contDiffOn_time_slice_cb hu (c • y)).contDiffAt
    (isOpen_Ioi.mem_nhds (mul_pos (sq_pos_of_pos hc) hs))).differentiableAt
    (by norm_num)).hasDerivAt
  have hdt : HasDerivAt (fun τ ↦ u (c • y) (c ^ 2 * τ))
      (deriv (fun σ ↦ u (c • y) σ) (c ^ 2 * s) * c ^ 2) s :=
    hd.comp s (by simpa using (hasDerivAt_id s).const_mul (c ^ 2))
  have hlap : Δ (fun z ↦ u (c • z) (c ^ 2 * s)) y =
      c ^ 2 * Δ (fun z ↦ u z (c ^ 2 * s)) (c • y) := by
    simpa [smul_eq_mul] using
      congrFun (TauCeti.laplacian_comp_smul_right c (fun z ↦ u z (c ^ 2 * s))) y
  rw [hdt.deriv, hu.2 (c • y) (mul_pos (sq_pos_of_pos hc) hs), hlap, mul_comm]

private lemma integrable_heatKernel_sub_mul_slice_cb {γ A : ℝ}
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * u y σ) volume := by
  set Kσ : ℝ≥0 := (A * σ ^ ((γ - 1) / 2)).toNNReal
  have hlipσ : LipschitzWith Kσ (fun y ↦ u y σ) :=
    lipschitzWith_of_nnNorm_fderiv_le
      ((contDiff_spatial_slice_cb hu hσ).differentiable (by norm_num)) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hgrad y hσ).trans (Real.le_coe_toNNReal _)
  have htr := integrable_heatKernel_mul_of_linearGrowth
    (f := fun z ↦ u (x - z) σ)
    (hlipσ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (A := |u 0 σ| + Kσ * ‖x‖) (B := Kσ) (fun z ↦ by
      have h := hlipσ.dist_le_mul (x - z) 0; rw [Real.dist_eq, dist_zero_right] at h
      have hnn : (0 : ℝ) ≤ Kσ := Kσ.coe_nonneg
      linarith [abs_sub_abs_le_abs_sub (u (x - z) σ) (u 0 σ),
        mul_le_mul_of_nonneg_left (norm_sub_le x z) hnn]) ht
  exact (((Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding
    (g := fun z ↦ TauCeti.heatKernel t z * u (x - z) σ)).mpr htr).congr
    (.of_forall fun y ↦ by simp)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_sub_shifted_caloric_le_cb {γ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (htime : ∀ (y : E) {τ : ℝ}, 0 < τ → |deriv (fun s ↦ u y s) τ| ≤ B * τ ^ (γ / 2 - 1))
    {t₀ t₁ σ s : ℝ} (ht₀ : 0 < t₀) (h1lo : t₀ ≤ 1) (h1hi : 1 ≤ t₁)
    (hσlo : t₀ ≤ σ) (hσhi : σ ≤ t₁) (hs : 0 < s) (y : E) :
    |u y (σ + s) - u 0 (1 + s)| ≤
      A * ‖y‖ * ((t₀ + s) ^ ((γ - 1) / 2) + (t₁ + s) ^ ((γ - 1) / 2)) +
      B * (t₁ - t₀) * ((t₀ + s) ^ (γ / 2 - 1) + (t₁ + s) ^ (γ / 2 - 1)) := by
  have hσs : 0 < σ + s := by linarith
  have hhoriz : |u y (σ + s) - u 0 (σ + s)| ≤
      A * ‖y‖ * ((t₀ + s) ^ ((γ - 1) / 2) + (t₁ + s) ^ ((γ - 1) / 2)) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun z : E ↦ u z (σ + s)) (s := univ) (C := A * (σ + s) ^ ((γ - 1) / 2))
      (fun z _ ↦ (contDiff_spatial_slice_cb hu hσs).differentiable (by norm_num) z)
      (fun z _ ↦ hgrad z hσs) convex_univ (mem_univ (0 : E)) (mem_univ y)
    rw [Real.norm_eq_abs, sub_zero] at hmvt
    have hpow : (σ + s) ^ ((γ - 1) / 2) ≤
        (t₀ + s) ^ ((γ - 1) / 2) + (t₁ + s) ^ ((γ - 1) / 2) := by
      rcases le_or_gt ((γ - 1) / 2) 0 with h | h
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
      · exact (Real.rpow_le_rpow hσs.le (by linarith) h.le).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _))
    calc |u y (σ + s) - u 0 (σ + s)| ≤ A * (σ + s) ^ ((γ - 1) / 2) * ‖y‖ := hmvt
      _ ≤ A * ((t₀ + s) ^ ((γ - 1) / 2) + (t₁ + s) ^ ((γ - 1) / 2)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (norm_nonneg _)
      _ = _ := by ring
  have hvert : |u 0 (σ + s) - u 0 (1 + s)| ≤
      B * (t₁ - t₀) * ((t₀ + s) ^ (γ / 2 - 1) + (t₁ + s) ^ (γ / 2 - 1)) := by
    set Mv := B * ((t₀ + s) ^ (γ / 2 - 1) + (t₁ + s) ^ (γ / 2 - 1))
    have hMv0 : 0 ≤ Mv := by positivity
    have hmem1 : 1 + s ∈ Icc (t₀ + s) (t₁ + s) := ⟨by linarith, by linarith⟩
    have hmem2 : σ + s ∈ Icc (t₀ + s) (t₁ + s) := ⟨by linarith, by linarith⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ : ℝ ↦ u 0 τ)
      (s := Icc (t₀ + s) (t₁ + s)) (C := Mv)
      (fun τ hτ ↦ (((contDiffOn_time_slice_cb hu 0).contDiffAt (isOpen_Ioi.mem_nhds
        (show (0 : ℝ) < τ by linarith [hτ.1]))).differentiableAt (by norm_num)))
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        refine (htime 0 (by linarith [hτ.1])).trans (mul_le_mul_of_nonneg_left ?_ hB)
        rcases le_or_gt (γ / 2 - 1) 0 with h | h
        · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hτ.1 h).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
        · exact (Real.rpow_le_rpow (by linarith [hτ.1]) hτ.2 h.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)))
      (convex_Icc _ _) hmem1 hmem2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have habs : |(σ + s) - (1 + s)| ≤ t₁ - t₀ := by
      rw [show σ + s - (1 + s) = σ - 1 by ring]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |u 0 (σ + s) - u 0 (1 + s)| ≤ Mv * |(σ + s) - (1 + s)| := hmvt
      _ ≤ Mv * (t₁ - t₀) := mul_le_mul_of_nonneg_left habs hMv0
      _ = _ := by dsimp [Mv]; ring
  exact (abs_sub_le (u y (σ + s)) (u 0 (σ + s)) (u 0 (1 + s))).trans (add_le_add hhoriz hvert)

private lemma integrableOn_add_rpow_sum_cb {a p t₀ t₁ : ℝ} (ha : 0 < a) (hp : p + a < 0)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    IntegrableOn (fun s : ℝ ↦ ((t₀ + s) ^ p + (t₁ + s) ^ p) * s ^ (a - 1)) (Ioi 0) volume := by
  have h1 := integrableOn_rpow_mul_add_rpow_Ioi (a := a) (b := -(p + a)) (t := t₀) ha (by linarith)
    ht₀
  have h2 := integrableOn_rpow_mul_add_rpow_Ioi (a := a) (b := -(p + a)) (t := t₁) ha (by linarith)
    ht₁
  refine (h1.add h2).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ ?_)
  dsimp only [Pi.add_apply]; rw [show -(a + -(p + a)) = p by ring]; ring

end Helpers

/-! ### 2. Caloricity Preservation and Spatial Gradient of `caloricBalakrishnanOp` -/

section CaloricBalakrishnanCaloricity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Caloricity of `caloricBalakrishnanNeg β u`**: for `β > 0`, `γ < 1 - β`, and caloric `u` with
`‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, `caloricBalakrishnanNeg β u` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg [Nontrivial E] {β γ A : ℝ}
    (hβ0 : 0 < β) (hγ : γ < 1 - β) (hA : 0 ≤ A) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) :
    IsCaloricOnUpperHalfSpace (caloricBalakrishnanNeg β u) := by
  obtain ⟨C_h, _, hhess⟩ := caloric_hessian_and_timeDeriv_le_of_grad_bound (E := E) γ
  set B : ℝ := (finrank ℝ E : ℝ) * C_h * A
  have hB : 0 ≤ B := by positivity
  refine isCaloricOnUpperHalfSpace_of_timeShift_rep_cb fun δ hδ ↦ ?_
  set g : E → ℝ := fun y ↦ caloricBalakrishnanNeg β u y δ
  set K_g : ℝ := (Real.Gamma ((1 - γ - β) / 2) / Real.Gamma ((1 - γ) / 2)) * A *
    δ ^ ((γ + β - 1) / 2)
  have hlip : LipschitzWith K_g.toNNReal g :=
    lipschitzWith_of_nnNorm_fderiv_le
      (fun y ↦ (hasFDerivAt_caloricBalakrishnanNeg_spatial hβ0 hγ hA hu hgrad y hδ
        ).2.differentiableAt) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (norm_spatialGrad_caloricBalakrishnanNeg_le hβ0 hγ hA hu hgrad y hδ).trans
        (Real.le_coe_toNNReal K_g)
  have hcal_he : IsCaloricOnUpperHalfSpace (heatExtension g) :=
    isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail
      hlip.continuous.aestronglyMeasurable fun {s} hs ↦
      integrable_heatKernel_mul_of_linearGrowth hlip.continuous.aestronglyMeasurable
        (A := |g 0|) (B := K_g.toNNReal) (fun y ↦ by
          have h1 := hlip.dist_le_mul y 0; rw [Real.dist_eq, dist_zero_right] at h1
          linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]) hs
  refine ⟨heatExtension g, hcal_he, fun x {t} ht ↦ ?_⟩
  set F : E × ℝ → ℝ := fun p ↦
    TauCeti.heatKernel t (x - p.1) * ((u p.1 (δ + p.2) - u 0 (1 + p.2)) * p.2 ^ (β / 2 - 1))
  set t₀ : ℝ := min 1 δ; set t₁ : ℝ := max 1 δ
  have ht₀ : 0 < t₀ := lt_min one_pos hδ
  have ht₁ : 0 < t₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM1 := integrableOn_add_rpow_sum_cb (a := β / 2) (p := (γ - 1) / 2) (by linarith)
    (by linarith) ht₀ ht₁
  have hM2 := integrableOn_add_rpow_sum_cb (a := β / 2) (p := γ / 2 - 1) (by linarith)
    (by linarith) ht₀ ht₁
  have hK0 : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y)) volume :=
    ((Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding (g := fun z ↦ TauCeti.heatKernel t z)).mpr
      (TauCeti.integrable_heatKernel ht)
  have hK1 : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * ‖y‖) volume := by
    have htr := integrable_heatKernel_mul_of_linearGrowth
      (f := fun z ↦ ‖x - z‖) (continuous_const.sub continuous_id).norm.aestronglyMeasurable
      (A := ‖x‖) (B := 1) (fun z ↦ by
        rw [abs_of_nonneg (norm_nonneg _), one_mul]; exact norm_sub_le x z) ht
    exact (((Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding (g := fun z ↦ TauCeti.heatKernel t z * ‖x - z‖)
      ).mpr htr).congr (.of_forall fun y ↦ by simp)
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi 0))) := by
    have hF_meas : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioi 0))) := by
      have hc : ContinuousOn F (univ ×ˢ Ioi 0) :=
        (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
          (continuous_const.sub continuous_fst)).continuousOn).mul
          (((hu.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_fst.prodMk (continuous_const.add continuous_snd))).continuousOn
              fun p hp ↦ show 0 < δ + p.2 by linarith [mem_Ioi.mp hp.2]).sub
            (hu.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_const.prodMk (continuous_const.add continuous_snd))).continuousOn
              fun p hp ↦ show 0 < 1 + p.2 by linarith [mem_Ioi.mp hp.2])).mul
            (continuousOn_snd.rpow_const fun p hp ↦ Or.inl (mem_Ioi.mp hp.2).ne'))
      rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
      exact hc.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
    have hdom := ((hK1.const_mul A).mul_prod hM1).add ((hK0.const_mul (B * (t₁ - t₀))).mul_prod hM2)
    refine hdom.mono' hF_meas ?_
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    have hs0 : 0 < p.2 := hp.2
    have hsub := abs_sub_shifted_caloric_le_cb hA hB hu hgrad
      (fun y {_} hτ ↦ (hhess hA hu hgrad y hτ).2) ht₀ (show t₀ ≤ 1 from min_le_left _ _)
      (show (1 : ℝ) ≤ t₁ from le_max_left _ _) (show t₀ ≤ δ from min_le_right _ _)
      (show δ ≤ t₁ from le_max_right _ _) hs0 p.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hs0.le _))
      (TauCeti.heatKernel_pos ht (x - p.1)).le).trans_eq ?_
    dsimp only [Pi.add_apply]; ring
  rw [heatExtension_def, caloricBalakrishnanNeg_def]
  have hlhs : ∫ y : E, TauCeti.heatKernel t (x - y) * g y =
      (Real.Gamma (β / 2))⁻¹ * ∫ y : E, ∫ s in Ioi (0 : ℝ), F (y, s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [g, F]
    rw [caloricBalakrishnanNeg_def, ← mul_assoc, mul_comm (TauCeti.heatKernel t (x - y)),
      mul_assoc, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := hs
  have hK_eq : ∫ y : E, TauCeti.heatKernel t (x - y) = 1 := by
    simpa [TauCeti.integral_heatKernel ht] using
      integral_sub_left_eq_self (TauCeti.heatKernel t) volume x
  have hsh := heatExtension_timeShift_eq_of_grad_bound hA hu hgrad (by linarith : 0 < δ + s) x ht
  rw [show t + (δ + s) = t + δ + s by ring, heatExtension_def] at hsh
  have hrew : (fun y : E ↦ F (y, s)) = fun y ↦
      (TauCeti.heatKernel t (x - y) * u y (δ + s) -
        TauCeti.heatKernel t (x - y) * u 0 (1 + s)) * s ^ (β / 2 - 1) := by
    ext y; dsimp [F]; ring
  rw [hrew, integral_mul_const,
    integral_sub (integrable_heatKernel_sub_mul_slice_cb hu hgrad x ht (by linarith))
      (hK0.mul_const _), integral_mul_const, hK_eq, one_mul, ← hsh]

/-- **Caloricity of `caloricBalakrishnanPos β u`**: for `β < 2`, `γ < 1 + β`, and caloric `u` with
`‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, `caloricBalakrishnanPos β u` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_caloricBalakrishnanPos [Nontrivial E] {β γ A : ℝ}
    (hβ2 : β < 2) (hγ : γ < 1 + β) (hA : 0 ≤ A) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) :
    IsCaloricOnUpperHalfSpace (caloricBalakrishnanPos β u) := by
  rw [caloricBalakrishnanPos_eq_neg_timeDeriv]
  obtain ⟨C, hC, hbd⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
  refine isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg (β := 2 - β) (γ := γ - 2) (A := C * A)
    (by linarith) (by linarith) (mul_nonneg hC.le hA)
    (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hu hgrad).neg fun y {τ} hτ ↦ ?_
  have hneg : (fun z ↦ -deriv (fun σ ↦ u z σ) τ) = -(fun z ↦ deriv (fun σ ↦ u z σ) τ) := rfl
  rw [hneg, fderiv_neg, norm_neg]; exact hbd hA hu hgrad y hτ

/-- **Spatial Fréchet derivative of `caloricBalakrishnanPos β u`**: for `β < 2`, `γ < 1 + β`, and
caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`,
`fderiv (caloricBalakrishnanPos β u · t) x =
  (Γ(1 - β/2))⁻¹ ∫ s^{-β/2} • fderiv (-(∂_t u) · (t + s)) x`. -/
theorem hasFDerivAt_caloricBalakrishnanPos_spatial [Nontrivial E] {β γ A : ℝ}
    (hβ2 : β < 2) (hγ : γ < 1 + β) (hA : 0 ≤ A) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦
        s ^ (-(β / 2)) • fderiv ℝ (fun z ↦ -(deriv (fun σ ↦ u z σ) (t + s))) x) (Ioi 0) volume ∧
      HasFDerivAt (fun y : E ↦ caloricBalakrishnanPos β u y t)
        ((Real.Gamma (1 - β / 2))⁻¹ • ∫ s in Ioi (0 : ℝ),
          s ^ (-(β / 2)) • fderiv ℝ (fun z ↦ -(deriv (fun σ ↦ u z σ) (t + s))) x) x := by
  obtain ⟨C, hC, hbd⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_cal : IsCaloricOnUpperHalfSpace w :=
    (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hu hgrad).neg
  have h := hasFDerivAt_caloricBalakrishnanNeg_spatial (β := 2 - β) (γ := γ - 2) (A := C * A)
    (by linarith) (by linarith) (mul_nonneg hC.le hA) hw_cal (fun y {τ} hτ ↦ by
      have hneg : (fun z ↦ w z τ) = -(fun z ↦ deriv (fun σ ↦ u z σ) τ) := rfl
      rw [hneg, fderiv_neg, norm_neg]; exact hbd hA hu hgrad y hτ) x ht
  rw [show (2 - β) / 2 = 1 - β / 2 by ring, show 1 - β / 2 - 1 = -(β / 2) by ring] at h
  simpa only [caloricBalakrishnanPos_eq_neg_timeDeriv, w] using h

/-- **Pointwise spatial-gradient bound for `caloricBalakrishnanPos β u`**: for `β < 2` and
`γ < 1 + β`, there is `C > 0` depending only on `(E, β, γ)` such that every caloric `u` with
`‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}` satisfies
`‖∇_x (caloricBalakrishnanPos β u)(x, t)‖ ≤ C * A * t^{(γ - β - 1)/2}`. -/
theorem norm_spatialGrad_caloricBalakrishnanPos_le [Nontrivial E] {β γ : ℝ}
    (hβ2 : β < 2) (hγ : γ < 1 + β) :
    ∃ C > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      (∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) →
      ∀ (x : E) {t : ℝ}, 0 < t →
        ‖fderiv ℝ (fun y ↦ caloricBalakrishnanPos β u y t) x‖ ≤ C * A * t ^ ((γ - β - 1) / 2) := by
  obtain ⟨C_d, hCd, hbd⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
  set K : ℝ := (Real.Gamma ((1 + β - γ) / 2) / Real.Gamma ((3 - γ) / 2)) * C_d
  have hK : 0 < K := by
    have h1 : 0 < Real.Gamma ((1 + β - γ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma ((3 - γ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine ⟨K, hK, fun {A} hA {u} hu hgrad x {t} ht ↦ ?_⟩
  rw [caloricBalakrishnanPos_eq_neg_timeDeriv]
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_cal : IsCaloricOnUpperHalfSpace w :=
    (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hu hgrad).neg
  have h := norm_spatialGrad_caloricBalakrishnanNeg_le (β := 2 - β) (γ := γ - 2) (A := C_d * A)
    (by linarith) (by linarith) (mul_nonneg hCd.le hA) hw_cal (fun y {τ} hτ ↦ by
      have hneg : (fun z ↦ w z τ) = -(fun z ↦ deriv (fun σ ↦ u z σ) τ) := rfl
      rw [hneg, fderiv_neg, norm_neg]; exact hbd hA hu hgrad y hτ) x ht
  refine h.trans_eq ?_
  rw [show (1 - (γ - 2) - (2 - β)) / 2 = (1 + β - γ) / 2 by ring,
    show (1 - (γ - 2)) / 2 = (3 - γ) / 2 by ring,
    show (γ - 2 + (2 - β) - 1) / 2 = (γ - β - 1) / 2 by ring]
  dsimp [K]; ring

/-- **Caloricity of `caloricBalakrishnanOp α u`**: for `α ∈ (-1, 1)`, `γ < 1 - α`, and caloric `u`
with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`, `caloricBalakrishnanOp α u` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_caloricBalakrishnanOp [Nontrivial E] {α γ A : ℝ}
    (hα_gt : -1 < α) (hγ : γ < 1 - α) (hA : 0 ≤ A) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) :
    IsCaloricOnUpperHalfSpace (caloricBalakrishnanOp α u) := by
  by_cases hpos : 0 < α
  · rw [caloricBalakrishnanOp_pos hpos]
    exact isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg hpos hγ hA hu hgrad
  · by_cases hneg : α < 0
    · rw [caloricBalakrishnanOp_neg hneg]
      exact isCaloricOnUpperHalfSpace_caloricBalakrishnanPos (by linarith) (by linarith) hA hu hgrad
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0; simpa using hu

/-- **Caloricity of `caloricBalakrishnanOp α u` on `CB(E × (0, ∞))`**: for `α ∈ (-1, 1)` and
`u ∈ CB`, `caloricBalakrishnanOp α u` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_caloricBalakrishnanOp_of_memCaloricBloch [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {u : E → ℝ → ℝ} (hu : MemCaloricBloch u) :
    IsCaloricOnUpperHalfSpace (caloricBalakrishnanOp α u) := by
  refine isCaloricOnUpperHalfSpace_caloricBalakrishnanOp (γ := 0)
    (A := (caloricBlochSeminorm u).toReal) hα_gt (by linarith) ENNReal.toReal_nonneg hu.1 ?_
  intro y τ hτ
  have h1 := (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp (le_caloricBlochSeminorm (u := u) y hτ)
  rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
  have hpow : τ ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt τ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]; congr 1; ring
  rw [hpow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hτ)).mpr (by linarith)

end CaloricBalakrishnanCaloricity

/-! ### 3. Parabolic Dilation Scaling of `caloricBalakrishnanOp` and Seminorm -/

section CaloricBalakrishnanScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact parabolic dilation scaling of `caloricBalakrishnanOp`**:
for `α ∈ (-1, 1)`, `γ < 1 - α`, `c > 0`, and caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`,
`fderiv (caloricBalakrishnanOp α (fun z s ↦ u (c • z) (c² * s)) · t) x =
  c ^ (1 - α) • fderiv (caloricBalakrishnanOp α u · (c² * t)) (c • x)`. -/
theorem fderiv_caloricBalakrishnanOp_parabolicRescale [Nontrivial E] {α γ A c : ℝ}
    (hα_gt : -1 < α) (hγ : γ < 1 - α) (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y ↦ caloricBalakrishnanOp α (fun z s ↦ u (c • z) (c ^ 2 * s)) y t) x =
      c ^ (1 - α) • fderiv ℝ (fun y ↦ caloricBalakrishnanOp α u y (c ^ 2 * t)) (c • x) := by
  by_cases hpos : 0 < α
  · rw [caloricBalakrishnanOp_pos hpos, caloricBalakrishnanOp_pos hpos]
    exact fderiv_caloricBalakrishnanNeg_parabolicRescale hpos hγ hA hc hu hgrad x ht
  · by_cases hneg : α < 0
    · rw [caloricBalakrishnanOp_neg hneg, caloricBalakrishnanOp_neg hneg,
        caloricBalakrishnanPos_eq_neg_timeDeriv, caloricBalakrishnanPos_eq_neg_timeDeriv]
      set w : E → ℝ → ℝ := fun z s ↦ -(deriv (fun σ ↦ u z σ) s)
      obtain ⟨C_d, hCd, hbd⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
      have hw_cal : IsCaloricOnUpperHalfSpace w :=
        (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hu hgrad).neg
      have hw_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
          ‖fderiv ℝ (fun z ↦ w z τ) y‖ ≤ (C_d * A) * τ ^ (((γ - 2) - 1) / 2) := fun y {τ} hτ ↦ by
        have h1 : (fun z ↦ w z τ) = -(fun z ↦ deriv (fun σ ↦ u z σ) τ) := rfl
        rw [h1, fderiv_neg, norm_neg]; exact hbd hA hu hgrad y hτ
      have hdt_eq (z : E) {s : ℝ} (hs : 0 < s) :
          -(deriv (fun σ ↦ u (c • z) (c ^ 2 * σ)) s) = c ^ 2 * w (c • z) (c ^ 2 * s) := by
        have hd := (((contDiffOn_time_slice_cb hu (c • z)).contDiffAt
          (isOpen_Ioi.mem_nhds (mul_pos (sq_pos_of_pos hc) hs))).differentiableAt
          (by norm_num)).hasDerivAt
        have hcomp : HasDerivAt (fun σ : ℝ ↦ u (c • z) (c ^ 2 * σ))
            (deriv (fun σ ↦ u (c • z) σ) (c ^ 2 * s) * c ^ 2) s :=
          hd.comp s (by simpa using (hasDerivAt_id s).const_mul (c ^ 2))
        rw [hcomp.deriv]; dsimp [w]; ring
      have hfun_eq : (fun y : E ↦ caloricBalakrishnanNeg (2 - -α)
            (fun z s ↦ -(deriv (fun σ ↦ u (c • z) (c ^ 2 * σ)) s)) y t) =
          fun y : E ↦ c ^ 2 * caloricBalakrishnanNeg (2 - -α)
            (fun z s ↦ w (c • z) (c ^ 2 * s)) y t := by
        ext y
        rw [caloricBalakrishnanNeg_def, caloricBalakrishnanNeg_def, ← mul_assoc,
          mul_comm (c ^ 2), mul_assoc]
        congr 1
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs0 : 0 < s := hs
        rw [hdt_eq y (by linarith), hdt_eq 0 (by linarith)]; ring
      rw [hfun_eq]
      have hwc_cal : IsCaloricOnUpperHalfSpace (fun z s ↦ w (c • z) (c ^ 2 * s)) :=
        isCaloricOnUpperHalfSpace_parabolicRescale_cb hw_cal hc
      have hwc_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
          ‖fderiv ℝ (fun z ↦ w (c • z) (c ^ 2 * τ)) y‖ ≤
            (c ^ (γ - 2) * (C_d * A)) * τ ^ (((γ - 2) - 1) / 2) := fun y {τ} hτ ↦ by
        have hd := ((contDiff_spatial_slice_cb hw_cal (mul_pos (sq_pos_of_pos hc) hτ)
          ).differentiable (by norm_num) (c • y)).hasFDerivAt
        have hfd : fderiv ℝ (fun z ↦ w (c • z) (c ^ 2 * τ)) y =
            c • fderiv ℝ (fun z ↦ w z (c ^ 2 * τ)) (c • y) := by
          simpa only [Function.comp_def, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.comp_id] using (hd.comp y ((hasFDerivAt_id y).const_smul c)).fderiv
        rw [hfd, norm_smul, Real.norm_of_nonneg hc.le]
        calc c * ‖fderiv ℝ (fun z ↦ w z (c ^ 2 * τ)) (c • y)‖
          _ ≤ c * (C_d * A * (c ^ 2 * τ) ^ (((γ - 2) - 1) / 2)) :=
              mul_le_mul_of_nonneg_left (hw_grad (c • y) (mul_pos (sq_pos_of_pos hc) hτ)) hc.le
          _ = (c ^ (γ - 2) * (C_d * A)) * τ ^ (((γ - 2) - 1) / 2) := by
              rw [Real.mul_rpow (sq_nonneg c) hτ.le, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
              have hcp : c * c ^ (((2 : ℕ) : ℝ) * (((γ - 2) - 1) / 2)) = c ^ (γ - 2) := by
                conv_lhs => arg 1; rw [← Real.rpow_one c]
                rw [← Real.rpow_add hc]; congr 1; push_cast; ring
              linear_combination (C_d * A * τ ^ (((γ - 2) - 1) / 2)) * hcp
      have hdiff_wc : DifferentiableAt ℝ
          (fun y ↦ caloricBalakrishnanNeg (2 - -α) (fun z s ↦ w (c • z) (c ^ 2 * s)) y t) x :=
        (hasFDerivAt_caloricBalakrishnanNeg_spatial (β := 2 - -α) (γ := γ - 2)
          (A := c ^ (γ - 2) * (C_d * A)) (by linarith) (by linarith) (by positivity) hwc_cal
          hwc_grad x ht).2.differentiableAt
      rw [fderiv_const_mul hdiff_wc,
        fderiv_caloricBalakrishnanNeg_parabolicRescale (β := 2 - -α) (γ := γ - 2) (A := C_d * A)
          (by linarith) (by linarith) (mul_nonneg hCd.le hA) hc hw_cal hw_grad x ht, smul_smul]
      congr 1; rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]; congr 1; push_cast; ring
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0
      simp only [caloricBalakrishnanOp_zero, sub_zero, Real.rpow_one]
      have hd := ((contDiff_spatial_slice_cb hu (mul_pos (sq_pos_of_pos hc) ht)
        ).differentiable (by norm_num) (c • x)).hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
        using (hd.comp x ((hasFDerivAt_id x).const_smul c)).fderiv

/-- **Exact parabolic scaling invariance of `caloricBalakrishnanSeminorm`**:
for `α ∈ (-1, 1)`, `γ < 1 - α`, `c > 0`, and caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}`,
`caloricBalakrishnanSeminorm α (fun y s ↦ u (c • y) (c² * s)) =
  caloricBalakrishnanSeminorm α u`. -/
theorem caloricBalakrishnanSeminorm_parabolicRescale [Nontrivial E] {α γ A c : ℝ}
    (hα_gt : -1 < α) (hγ : γ < 1 - α) (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) :
    caloricBalakrishnanSeminorm α (fun y s ↦ u (c • y) (c ^ 2 * s)) =
      caloricBalakrishnanSeminorm α u := by
  set v : E → ℝ → ℝ := caloricBalakrishnanOp α u
  set w : E → ℝ → ℝ := caloricBalakrishnanOp α (fun y s ↦ u (c • y) (c ^ 2 * s))
  have hv_cal : IsCaloricOnUpperHalfSpace v :=
    isCaloricOnUpperHalfSpace_caloricBalakrishnanOp hα_gt hγ hA hu hgrad
  have hgrad_eq (x : E) {t : ℝ} (ht : 0 < t) :
      spatialGradNormSq w x t =
        c ^ (-2 * α) * spatialGradNormSq (fun y s ↦ v (c • y) (c ^ 2 * s)) x t := by
    have hd := ((contDiff_spatial_slice_cb hv_cal (mul_pos (sq_pos_of_pos hc) ht)
      ).differentiable (by norm_num) (c • x)).hasFDerivAt
    have hvdil : spatialGradNormSq (fun y s ↦ v (c • y) (c ^ 2 * s)) x t =
        c ^ 2 * spatialGradNormSq v (c • x) (c ^ 2 * t) := by
      have hfd : fderiv ℝ (fun y ↦ v (c • y) (c ^ 2 * t)) x =
          c • fderiv ℝ (fun y ↦ v y (c ^ 2 * t)) (c • x) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_id] using (hd.comp x ((hasFDerivAt_id x).const_smul c)).fderiv
      rw [spatialGradNormSq_def, spatialGradNormSq_def, hfd, norm_smul,
        Real.norm_of_nonneg hc.le, mul_pow]
    rw [spatialGradNormSq_def, fderiv_caloricBalakrishnanOp_parabolicRescale hα_gt hγ hA hc hu
      hgrad x ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), mul_pow,
      ← spatialGradNormSq_def, hvdil, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast (c ^ (1 - α)) 2, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c 2,
      ← Real.rpow_add hc]
    congr 1; push_cast; ring
  have hsq : caloricCarlesonSeminorm α w ^ 2 =
      ENNReal.ofReal (c ^ (-2 * α)) *
        caloricCarlesonSeminorm α (fun y s ↦ v (c • y) (c ^ 2 * s)) ^ 2 := by
    rw [caloricCarlesonSeminorm_sq, caloricCarlesonSeminorm_sq, ENNReal.mul_iSup]
    refine iSup_congr fun x₀ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun r ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (c ^ (-2 * α))), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hgrad_eq x ht.1, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hsq
  simp only [ennrpow_sq_half_cb,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] at h1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) (by positivity),
    ← Real.rpow_mul hc.le, show -2 * α * (1 / 2 : ℝ) = -α by ring,
    caloricCarlesonSeminorm_parabolicRescale α v hc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← Real.rpow_add hc, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1
  exact h1

end CaloricBalakrishnanScaling

/-! ### 4. Exact Left and Right Inversion Modulo Additive Constants -/

section CaloricBalakrishnanInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Commutativity of `∂_t` and `∇_x` for a caloric function:
`HasDerivAt (fun τ ↦ fderiv ℝ (fun z ↦ w z τ) x v) (fderiv ℝ (fun z ↦ ∂_t w z τ₀) x v) τ₀`. -/
private lemma hasDerivAt_spatialGrad_eq_spatialGrad_timeDeriv
    {w : E → ℝ → ℝ} (hw : IsCaloricOnUpperHalfSpace w) (x : E) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (v : E) :
    HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (fun z ↦ w z τ) x v)
      (fderiv ℝ (fun z ↦ deriv (fun s ↦ w z s) τ₀) x v) τ₀ := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set e : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, τ₀)
  have hcd2 := hw.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds (show z₀ ∈ _ from hτ₀))
  have hd_fderiv : HasFDerivAt (fderiv ℝ (toUpperHalfSpace w))
      (fderiv ℝ (fderiv ℝ (toUpperHalfSpace w)) z₀) z₀ :=
    ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := ContDiffAt.isSymmSndFDerivAt hcd2 (by norm_num)
  have hline : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) e τ₀ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt τ₀ ((hasDerivAt_const τ₀ x).prodMk (hasDerivAt_id τ₀))
  have hcomp : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, τ)) (jx v))
      ((fderiv ℝ (fderiv ℝ (toUpperHalfSpace w)) z₀ e) (jx v)) τ₀ := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ (jx v)).hasFDerivAt.comp z₀ hd_fderiv
        ).comp_hasDerivAt τ₀ hline
  have htime_eq (y : E) :
      deriv (fun s ↦ w y s) τ₀ = fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ₀)) e := by
    have hd := (hw.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (y, τ₀) ∈ _ from hτ₀))).differentiableAt (by norm_num)
    have hl : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (y, s)) e τ₀ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt τ₀ ((hasDerivAt_const τ₀ y).prodMk (hasDerivAt_id τ₀))
    exact (hd.hasFDerivAt.comp_hasDerivAt τ₀ hl).deriv
  have htd_fd : fderiv ℝ (fun z ↦ deriv (fun s ↦ w z s) τ₀) x v =
      (fderiv ℝ (fderiv ℝ (toUpperHalfSpace w)) z₀ (jx v)) e := by
    rw [show (fun z ↦ deriv (fun s ↦ w z s) τ₀) =
      fun z ↦ fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (z, τ₀)) e from funext htime_eq]
    have hmap : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (z, τ₀)) jx x := by
      have h1 := (jx.hasFDerivAt (x := x)).fun_add
        (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), τ₀)) x)
      rw [show (fun z : E ↦ jx z + WithLp.toLp 2 ((0 : E), τ₀)) = fun z ↦ WithLp.toLp 2 (z, τ₀)
        from funext fun z ↦ withLp_ext_cb (by simp [jx]) (by simp [jx])] at h1
      simpa using h1
    simpa [Function.comp_def] using congrArg (fun L ↦ L v)
      (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z₀ hd_fderiv).comp x hmap).fderiv
  rw [htd_fd, hsymm (jx v) e]
  exact hcomp.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hτ₀) fun τ hτ ↦ by
    simpa [jx] using congrArg (fun L ↦ L v) (fderiv_spatial_slice_eq_comp_inl_cb hw x hτ))

private lemma setIntegral_shift_Ioi_cb (g : ℝ → ℝ) (s : ℝ) :
    ∫ r in Ioi (0 : ℝ), g (s + r) = ∫ ρ in Ioi s, g ρ := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun ρ ↦ (Ioi s).indicator g ρ) s]
  congr 1; ext r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr),
      indicator_of_mem (mem_Ioi.mpr (by linarith : s < s + r))]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) by simpa [mem_Ioi] using hr),
      indicator_of_notMem (show s + r ∉ Ioi s by simp [mem_Ioi]; linarith)]

/-- Core Fubini + Beta + FTC identity on spatial gradients. -/
private lemma doubleIntegral_beta_neg_timeDeriv_eq_spatialGrad [Nontrivial E] {β γ A : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hγ : γ < 1) (hA : 0 ≤ A)
    {w : E → ℝ → ℝ} (hw : IsCaloricOnUpperHalfSpace w)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ w z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    (Real.Gamma (β / 2) * Real.Gamma (1 - β / 2))⁻¹ •
      ∫ s in Ioi (0 : ℝ), s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ -(deriv (fun σ ↦ w z σ) (t + s + r))) x =
      fderiv ℝ (fun z ↦ w z t) x := by
  set w' : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ w y σ) τ)
  have hw'_cal : IsCaloricOnUpperHalfSpace w' :=
    (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hw hgrad).neg
  obtain ⟨C_d, hCd, hbd_d⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
  have hw'_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ w' z τ) y‖ ≤ (C_d * A) * τ ^ (((γ - 2) - 1) / 2) := fun y {τ} hτ ↦ by
    have hneg : (fun z ↦ w' z τ) = -(fun z ↦ deriv (fun σ ↦ w z σ) τ) := rfl
    rw [hneg, fderiv_neg, norm_neg]; exact hbd_d hA hw hgrad y hτ
  have hinner_int (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun r : ℝ ↦ r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ w' z (t + s + r)) x)
        (Ioi 0) volume :=
    (hasFDerivAt_caloricBalakrishnanNeg_spatial (β := β) (γ := γ - 2) (A := C_d * A)
      hβ0 (by linarith) (mul_nonneg hCd.le hA) hw'_cal hw'_grad x (by linarith)).1
  have houter_int :
      IntegrableOn (fun s : ℝ ↦ s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ w' z (t + s + r)) x) (Ioi 0) volume := by
    have hbn_cal := isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg (β := β) (γ := γ - 2)
      (A := C_d * A) hβ0 (by linarith) (mul_nonneg hCd.le hA) hw'_cal hw'_grad
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ w' z (t + s + r)) x) (volume.restrict (Ioi 0)) := by
      let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
        |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
      have h2 : ContinuousOn (fun s : ℝ ↦
          (fderiv ℝ (toUpperHalfSpace (caloricBalakrishnanNeg β w'))
            (WithLp.toLp 2 (x, t + s))).comp jx) (Ioi 0) :=
        ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous.comp_continuousOn
          ((hbn_cal.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)).comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
            fun s hs ↦ show 0 < t + s by linarith [mem_Ioi.mp hs])
      refine ((continuousOn_id.rpow_const fun s hs ↦
        Or.inl (mem_Ioi.mp hs).ne').aestronglyMeasurable measurableSet_Ioi).smul
        (((h2.aestronglyMeasurable measurableSet_Ioi).const_smul (Real.Gamma (β / 2))).congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hts : 0 < t + s := by linarith [mem_Ioi.mp hs]
      have hfd := (hasFDerivAt_caloricBalakrishnanNeg_spatial (β := β) (γ := γ - 2)
        (A := C_d * A) hβ0 (by linarith) (mul_nonneg hCd.le hA) hw'_cal hw'_grad x hts).2.fderiv
      change Real.Gamma (β / 2) •
        ((fderiv ℝ (toUpperHalfSpace (caloricBalakrishnanNeg β w'))
          (WithLp.toLp 2 (x, t + s))).comp jx) = _
      rw [← fderiv_spatial_slice_eq_comp_inl_cb hbn_cal x hts, hfd, smul_smul,
        mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne', one_smul]
    set K : ℝ := C_d * A * (Real.Gamma (β / 2) * Real.Gamma ((3 - γ - β) / 2) /
      Real.Gamma ((3 - γ) / 2))
    refine ((integrableOn_rpow_mul_add_rpow_Ioi (a := 1 - β / 2) (b := (1 - γ) / 2) (t := t)
      (by linarith) (by linarith) ht).const_mul K).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs; have hts : 0 < t + s := by linarith
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hfd := (hasFDerivAt_caloricBalakrishnanNeg_spatial (β := β) (γ := γ - 2) (A := C_d * A)
      hβ0 (by linarith) (mul_nonneg hCd.le hA) hw'_cal hw'_grad x hts).2.fderiv
    have hbn_bd := norm_spatialGrad_caloricBalakrishnanNeg_le (β := β) (γ := γ - 2) (A := C_d * A)
      hβ0 (by linarith) (mul_nonneg hCd.le hA) hw'_cal hw'_grad x hts
    rw [hfd, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)] at hbn_bd
    have hinner_bd : ‖∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ w' z (t + s + r)) x‖ ≤
        K * (t + s) ^ ((γ + β - 3) / 2) := by
      have hG : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hbn_bd hG.le
      rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul] at h1
      refine h1.trans_eq ?_
      rw [show (1 - (γ - 2) - β) / 2 = (3 - γ - β) / 2 by ring,
        show (1 - (γ - 2)) / 2 = (3 - γ) / 2 by ring,
        show (γ - 2 + β - 1) / 2 = (γ + β - 3) / 2 by ring]
      dsimp [K]; ring
    calc s ^ (-(β / 2)) * ‖∫ r in Ioi (0 : ℝ),
          r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ w' z (t + s + r)) x‖
      _ ≤ s ^ (-(β / 2)) * (K * (t + s) ^ ((γ + β - 3) / 2)) :=
          mul_le_mul_of_nonneg_left hinner_bd (Real.rpow_nonneg hs0.le _)
      _ = K * ((t + s) ^ (-((1 - β / 2) + (1 - γ) / 2)) * s ^ ((1 - β / 2) - 1)) := by
          rw [show -((1 - β / 2) + (1 - γ) / 2) = (γ + β - 3) / 2 by ring,
            show (1 - β / 2) - 1 = -(β / 2) by ring]; ring
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [ContinuousLinearMap.integral_apply houter_int v]
  have hcongr_v : ∫ s in Ioi (0 : ℝ),
        (s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
          r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ w' z (t + s + r)) x) v =
      ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        s ^ (-(β / 2)) * r ^ (β / 2 - 1) * fderiv ℝ (fun z ↦ w' z (t + s + r)) x v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply (hinner_int s hs) v, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp [mul_assoc]
  rw [hcongr_v]
  set g : ℝ → ℝ := fun τ ↦ fderiv ℝ (fun z ↦ w z τ) x v
  set f : ℝ → ℝ := fun τ ↦ fderiv ℝ (fun z ↦ w' z τ) x v
  have h1 : ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
        s ^ (-(β / 2)) * r ^ (β / 2 - 1) * f (t + s + r) =
      ∫ s in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ),
        (Ioi s).indicator (fun ρ ↦ s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1) * f (t + ρ)) ρ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsh := setIntegral_shift_Ioi_cb
      (fun ρ ↦ s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1) * f (t + ρ)) s
    have hsh' : ∫ r in Ioi (0 : ℝ), s ^ (-(β / 2)) * r ^ (β / 2 - 1) * f (t + s + r) =
        ∫ ρ in Ioi s, s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1) * f (t + ρ) := by
      rw [← hsh]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [add_sub_cancel_left, add_assoc]
    rw [hsh', integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi (mem_Ioi.mp hs).le)]
  rw [h1]
  set H : ℝ × ℝ → ℝ := fun p ↦
    (Ioi p.1).indicator (fun ρ ↦ p.1 ^ (-(β / 2)) * (ρ - p.1) ^ (β / 2 - 1) * f (t + ρ)) p.2
  have hf_cont : ContinuousOn f (Ioi 0) := by
    let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
      |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
    exact (((ContinuousLinearMap.apply ℝ ℝ (jx v)).continuous.comp_continuousOn
      (hw'_cal.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun _ hτ ↦ hτ).congr fun τ hτ ↦ by
      simpa [f, jx] using congrArg (fun L ↦ L v) (fderiv_spatial_slice_eq_comp_inl_cb hw'_cal x hτ)
  have hf_int : IntegrableOn (fun ρ : ℝ ↦ f (t + ρ)) (Ioi 0) volume := by
    refine ((integrableOn_rpow_mul_add_rpow_Ioi (a := 1) (b := (1 - γ) / 2) (t := t)
      one_pos (by linarith) ht).const_mul (C_d * A * ‖v‖)).mono'
      ((hf_cont.comp (continuousOn_const.add continuousOn_id)
        fun ρ hρ ↦ show 0 < t + ρ by linarith [mem_Ioi.mp hρ]).aestronglyMeasurable
        measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ ?_)
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hw'_grad x (by linarith [mem_Ioi.mp hρ])) (norm_nonneg v))).trans_eq ?_
    rw [show -((1 : ℝ) + (1 - γ) / 2) = ((γ - 2) - 1) / 2 by ring, sub_self, Real.rpow_zero,
      mul_one]; ring
  have hbeta_eval (ρ : ℝ) (hρ : 0 < ρ) :
      ∫ s in Ioo (0 : ℝ) ρ, s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1) =
        Real.Gamma (1 - β / 2) * Real.Gamma (β / 2) := by
    simpa [show (1 - β / 2) - 1 = -(β / 2) by ring, show (1 - β / 2) + β / 2 - 1 = 0 by ring,
      show (1 - β / 2) + β / 2 = 1 by ring] using
      integral_rpow_mul_sub_rpow_Ioo (a := 1 - β / 2) (b := β / 2) (ρ := ρ)
        (by linarith) (by linarith) hρ
  have hbeta_int (ρ : ℝ) (hρ : 0 < ρ) :
      IntegrableOn (fun s : ℝ ↦ s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1)) (Ioo 0 ρ) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hbeta_eval ρ hρ]
    exact mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hslice_eq (ρ : ℝ) (_ : 0 < ρ) :
      ∀ s ∈ Ioi (0 : ℝ), H (s, ρ) =
        (Ioo 0 ρ).indicator (fun s : ℝ ↦ s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1) * f (t + ρ)) s := by
    intro s hs; by_cases hlt : s < ρ
    · simp [H, hlt, mem_Ioo.mpr ⟨mem_Ioi.mp hs, hlt⟩]
    · simp [H, hlt, show ¬ s ∈ Ioo 0 ρ from fun h ↦ hlt h.2]
  have hH_int : Integrable H ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hH_meas : AEStronglyMeasurable H
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hH_eq : H = {p : ℝ × ℝ | p.1 < p.2}.indicator
          (fun p : ℝ × ℝ ↦ p.1 ^ (-(β / 2)) * (p.2 - p.1) ^ (β / 2 - 1) * f (t + p.2)) := by
        ext p; by_cases hp : p.1 < p.2 <;> simp [H, hp]
      rw [hH_eq, Measure.prod_restrict, aestronglyMeasurable_indicator_iff hset,
        Measure.restrict_restrict hset, inter_comm]
      have hbase_c : ContinuousOn (fun p : ℝ × ℝ ↦
          p.1 ^ (-(β / 2)) * (p.2 - p.1) ^ (β / 2 - 1) * f (t + p.2))
          ((Ioi 0 ×ˢ Ioi 0) ∩ {p : ℝ × ℝ | p.1 < p.2}) :=
        ((continuousOn_fst.rpow_const fun p (hp : p ∈ (Ioi 0 ×ˢ Ioi 0) ∩ {q : ℝ × ℝ | q.1 < q.2}) ↦
            Or.inl (mem_Ioi.mp hp.1.1).ne').mul
          ((continuousOn_snd.sub continuousOn_fst).rpow_const
            fun p (hp : p ∈ (Ioi 0 ×ˢ Ioi 0) ∩ {q : ℝ × ℝ | q.1 < q.2}) ↦
            Or.inl (sub_pos.mpr hp.2).ne')).mul
          (hf_cont.comp (continuousOn_const.add continuousOn_snd)
            fun p (hp : p ∈ (Ioi 0 ×ˢ Ioi 0) ∩ {q : ℝ × ℝ | q.1 < q.2}) ↦
            show 0 < t + p.2 by linarith [mem_Ioi.mp hp.1.2])
      exact hbase_c.aestronglyMeasurable ((measurableSet_Ioi.prod measurableSet_Ioi).inter hset)
    rw [integrable_prod_iff' hH_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ ?_, ?_⟩
    · have h1 : IntegrableOn
          ((Ioo 0 ρ).indicator (fun s : ℝ ↦ s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1) * f (t + ρ)))
          (Ioi 0) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        exact (hbeta_int ρ hρ).mul_const (f (t + ρ))
      exact h1.congr_fun (fun s hs ↦ (hslice_eq ρ hρ s hs).symm) measurableSet_Ioi
    · refine ((hf_int.norm).const_mul (Real.Gamma (1 - β / 2) * Real.Gamma (β / 2))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ0 : 0 < ρ := hρ
      have hnorm_eq : ∫ s in Ioi (0 : ℝ), ‖H (s, ρ)‖ =
          ∫ s in Ioo (0 : ℝ) ρ, (s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1)) * ‖f (t + ρ)‖ := by
        have h2 : ∫ s in Ioi (0 : ℝ), ‖H (s, ρ)‖ =
            ∫ s in Ioi (0 : ℝ), (Ioo 0 ρ).indicator
              (fun s : ℝ ↦ (s ^ (-(β / 2)) * (ρ - s) ^ (β / 2 - 1)) * ‖f (t + ρ)‖) s := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [hslice_eq ρ hρ0 s hs]
          by_cases hmem : s ∈ Ioo 0 ρ
          · simp only [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg hmem.1.le _),
              abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hmem.2).le _)]
          · simp [indicator_of_notMem hmem]
        rw [h2, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
      rw [hnorm_eq, integral_mul_const, hbeta_eval ρ hρ0]
  rw [integral_integral_swap hH_int]
  have hinner_eval : ∫ ρ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), H (s, ρ) =
      (Real.Gamma (1 - β / 2) * Real.Gamma (β / 2)) * ∫ ρ in Ioi (0 : ℝ), f (t + ρ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hslice_eq ρ hρ0 s hs,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self, integral_mul_const, hbeta_eval ρ hρ0]
  rw [hinner_eval, smul_eq_mul, ← mul_assoc, mul_comm (Real.Gamma (1 - β / 2)),
    inv_mul_cancel₀ (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'), one_mul]
  have hderiv (ρ : ℝ) (hρ : ρ ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s : ℝ ↦ -g (t + s)) (f (t + ρ)) ρ := by
    have htr : 0 < t + ρ := by linarith [mem_Ici.mp hρ]
    have hd : HasDerivAt (fun s : ℝ ↦ g (t + s))
        (fderiv ℝ (fun z ↦ deriv (fun s ↦ w z s) (t + ρ)) x v) ρ := by
      simpa [g, Function.comp_def] using
        (hasDerivAt_spatialGrad_eq_spatialGrad_timeDeriv hw x htr v).comp ρ
          (show HasDerivAt (fun s : ℝ ↦ t + s) 1 ρ by simpa using (hasDerivAt_id ρ).const_add t)
    have hneg : f (t + ρ) = -(fderiv ℝ (fun z ↦ deriv (fun s ↦ w z s) (t + ρ)) x v) := by
      have hw'_eq : (fun z ↦ w' z (t + ρ)) = -(fun z ↦ deriv (fun s ↦ w z s) (t + ρ)) := rfl
      simp [f, hw'_eq, fderiv_neg]
    rw [hneg]; exact hd.fun_neg
  have htend : Tendsto (fun ρ : ℝ ↦ -g (t + ρ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ρ : ℝ ↦ A * ‖v‖ * (t + ρ) ^ ((γ - 1) / 2)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      rw [norm_neg]
      calc ‖g (t + ρ)‖
        _ ≤ ‖fderiv ℝ (fun z ↦ w z (t + ρ)) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ A * (t + ρ) ^ ((γ - 1) / 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hgrad x (by linarith)) (norm_nonneg v)
        _ = A * ‖v‖ * (t + ρ) ^ ((γ - 1) / 2) := by ring
    · have hpow : Tendsto (fun ρ : ℝ ↦ (t + ρ) ^ ((γ - 1) / 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_neg] using
          (tendsto_rpow_neg_atTop (by linarith : 0 < -((γ - 1) / 2))).comp
            (tendsto_atTop_add_const_left atTop t tendsto_id)
      simpa using hpow.const_mul (A * ‖v‖)
  simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htend

/-- **Left inversion on spatial gradients for `caloricBalakrishnanNeg`**:
`∇_x (caloricBalakrishnanPos β (caloricBalakrishnanNeg β u)) = ∇_x u`. -/
theorem fderiv_caloricBalakrishnanPos_caloricBalakrishnanNeg [Nontrivial E] {β γ A : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hγ : γ < 1 - β) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y ↦ caloricBalakrishnanPos β (caloricBalakrishnanNeg β u) y t) x =
      fderiv ℝ (fun y ↦ u y t) x := by
  set v : E → ℝ → ℝ := caloricBalakrishnanNeg β u
  have hv_cal : IsCaloricOnUpperHalfSpace v :=
    isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg hβ0 hγ hA hu hgrad
  set K : ℝ := Real.Gamma ((1 - γ - β) / 2) / Real.Gamma ((1 - γ) / 2)
  have hK : 0 ≤ K := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hv_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ v z τ) y‖ ≤ (K * A) * τ ^ (((γ + β) - 1) / 2) := fun y {_} hτ ↦ by
    simpa [v, K, add_sub_assoc] using
      norm_spatialGrad_caloricBalakrishnanNeg_le hβ0 hγ hA hu hgrad y hτ
  rw [(hasFDerivAt_caloricBalakrishnanPos_spatial (β := β) (γ := γ + β) (A := K * A)
    hβ2 (by linarith) (mul_nonneg hK hA) hv_cal hv_grad x ht).2.fderiv]
  set u' : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hu'_cal : IsCaloricOnUpperHalfSpace u' :=
    (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hu hgrad).neg
  obtain ⟨C_d, hCd, hbd_d⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
  have hu'_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ u' z τ) y‖ ≤ (C_d * A) * τ ^ (((γ - 2) - 1) / 2) := fun y {τ} hτ ↦ by
    have hneg : (fun z ↦ u' z τ) = -(fun z ↦ deriv (fun σ ↦ u z σ) τ) := rfl
    rw [hneg, fderiv_neg, norm_neg]; exact hbd_d hA hu hgrad y hτ
  obtain ⟨C_h, _, hhess⟩ := caloric_hessian_and_timeDeriv_le_of_grad_bound (E := E) γ
  set B : ℝ := (finrank ℝ E : ℝ) * C_h * A
  have hB : 0 ≤ B := by positivity
  have hcomm_deriv (y : E) {τ : ℝ} (hτ : 0 < τ) :
      -(deriv (fun σ ↦ v y σ) τ) =
        caloricBalakrishnanNeg β u' y τ +
          (Real.Gamma (β / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), u' 0 (1 + r) * r ^ (β / 2 - 1) := by
    have hint_u' (a : E) {σ : ℝ} (hσ : 0 < σ) :
        IntegrableOn (fun r : ℝ ↦ u' a (σ + r) * r ^ (β / 2 - 1)) (Ioi 0) volume := by
      have hdom := (integrableOn_rpow_mul_add_rpow_Ioi (a := β / 2) (b := (2 - γ - β) / 2)
        (t := σ) (by linarith) (by linarith) hσ).const_mul B
      have hcont : ContinuousOn (fun r : ℝ ↦ u' a (σ + r) * r ^ (β / 2 - 1)) (Ioi 0) :=
        ((contDiffOn_time_slice_cb hu'_cal a).continuousOn.comp
          (continuousOn_const.add continuousOn_id)
          fun r hr ↦ show 0 < σ + r by linarith [mem_Ioi.mp hr]).mul
          (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      have hr0 : 0 < r := hr
      have hbd : |u' a (σ + r)| ≤ B * (σ + r) ^ (γ / 2 - 1) := by
        dsimp [u']; rw [abs_neg]; exact (hhess hA hu hgrad a (by linarith)).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      exact (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hr0.le _)).trans_eq
        (by rw [show -(β / 2 + (2 - γ - β) / 2) = γ / 2 - 1 by ring]; ring)
    have hdt_v : HasDerivAt (fun σ : ℝ ↦ v y σ)
        ((Real.Gamma (β / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          deriv (fun s ↦ u y s) (τ + r) * r ^ (β / 2 - 1)) τ := by
      set ε : ℝ := τ / 2
      have hε : 0 < ε := half_pos hτ
      set t₀ : ℝ := min 1 (τ / 2); set t₁ : ℝ := max 1 (3 * τ / 2)
      have ht₀ : 0 < t₀ := lt_min one_pos hε
      have ht₁ : 0 < t₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hF_meas (σ : ℝ) (hσ : σ ∈ ball τ ε) : AEStronglyMeasurable
          (fun r : ℝ ↦ (u y (σ + r) - u 0 (1 + r)) * r ^ (β / 2 - 1))
          (volume.restrict (Ioi 0)) := by
        rw [mem_ball, Real.dist_eq, abs_lt] at hσ
        have hσ_lo : τ / 2 < σ := by dsimp [ε] at hσ; linarith
        exact ((((contDiffOn_time_slice_cb hu y).continuousOn.comp
            (continuousOn_const.add continuousOn_id)
            fun r hr ↦ show 0 < σ + r by linarith [mem_Ioi.mp hr]).sub
          ((contDiffOn_time_slice_cb hu 0).continuousOn.comp
            (continuousOn_const.add continuousOn_id)
            fun r hr ↦ show 0 < 1 + r by linarith [mem_Ioi.mp hr])).mul
          (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')
          ).aestronglyMeasurable measurableSet_Ioi
      have hM1 := integrableOn_add_rpow_sum_cb (a := β / 2) (p := (γ - 1) / 2) (by linarith)
        (by linarith) ht₀ ht₁
      have hM2 := integrableOn_add_rpow_sum_cb (a := β / 2) (p := γ / 2 - 1) (by linarith)
        (by linarith) ht₀ ht₁
      have hF_int : IntegrableOn
          (fun r : ℝ ↦ (u y (τ + r) - u 0 (1 + r)) * r ^ (β / 2 - 1)) (Ioi 0) volume := by
        refine ((hM1.const_mul (A * ‖y‖)).add (hM2.const_mul (B * (t₁ - t₀)))).mono'
          (hF_meas τ (mem_ball_self hε))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
        have hr0 : 0 < r := hr
        have hsub := abs_sub_shifted_caloric_le_cb hA hB hu hgrad
          (fun z {_} hσ ↦ (hhess hA hu hgrad z hσ).2) (σ := τ) ht₀
          (show t₀ ≤ 1 from min_le_left _ _) (show (1 : ℝ) ≤ t₁ from le_max_left _ _)
          (show t₀ ≤ τ by linarith [min_le_right 1 (τ / 2)])
          (show τ ≤ t₁ by linarith [le_max_right 1 (3 * τ / 2)]) hr0 y
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
        refine (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hr0.le _)).trans_eq ?_
        dsimp only [Pi.add_apply]; ring
      have hF'_meas : AEStronglyMeasurable
          (fun r : ℝ ↦ deriv (fun s ↦ u y s) (τ + r) * r ^ (β / 2 - 1))
          (volume.restrict (Ioi 0)) :=
        (hint_u' y hτ).1.neg.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ by
          simp [u'])
      have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
        (F := fun σ r ↦ (u y (σ + r) - u 0 (1 + r)) * r ^ (β / 2 - 1))
        (F' := fun σ r ↦ deriv (fun s ↦ u y s) (σ + r) * r ^ (β / 2 - 1))
        (ball_mem_nhds τ hε) (eventually_of_mem (ball_mem_nhds τ hε) hF_meas) hF_int hF'_meas
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr σ hσ ↦ by
          have hr0 : 0 < r := hr
          rw [mem_ball, Real.dist_eq, abs_lt] at hσ
          have hσ_lo : τ / 2 < σ := by dsimp [ε] at hσ; linarith
          have hσ_hi : σ < 3 * τ / 2 := by dsimp [ε] at hσ; linarith
          have hσr : 0 < σ + r := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
          have hpow : (σ + r) ^ (γ / 2 - 1) ≤ (t₀ + r) ^ (γ / 2 - 1) + (t₁ + r) ^ (γ / 2 - 1) := by
            rcases le_or_gt (γ / 2 - 1) 0 with h | h
            · exact (Real.rpow_le_rpow_of_nonpos (by linarith)
                (by linarith [min_le_right 1 (τ / 2)]) h).trans
                (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
            · exact (Real.rpow_le_rpow hσr.le (by linarith [le_max_right 1 (3 * τ / 2)]) h.le).trans
                (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _))
          calc |deriv (fun s ↦ u y s) (σ + r)| * r ^ (β / 2 - 1)
            _ ≤ B * (σ + r) ^ (γ / 2 - 1) * r ^ (β / 2 - 1) :=
                mul_le_mul_of_nonneg_right (hhess hA hu hgrad y hσr).2 (Real.rpow_nonneg hr0.le _)
            _ ≤ B * ((t₀ + r) ^ (γ / 2 - 1) + (t₁ + r) ^ (γ / 2 - 1)) * r ^ (β / 2 - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB)
                  (Real.rpow_nonneg hr0.le _)
            _ = _ := by ring)
        (hM2.const_mul B) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr σ hσ ↦ by
          rw [mem_ball, Real.dist_eq, abs_lt] at hσ
          have hσ_lo : τ / 2 < σ := by dsimp [ε] at hσ; linarith
          have hd := (((contDiffOn_time_slice_cb hu y).contDiffAt (isOpen_Ioi.mem_nhds
            (show (0 : ℝ) < σ + r by linarith [mem_Ioi.mp hr]))).differentiableAt
            (by norm_num)).hasDerivAt
          have hcomp : HasDerivAt (fun s : ℝ ↦ u y (s + r)) (deriv (fun s ↦ u y s) (σ + r)) σ := by
            have h1 := hd.comp σ ((hasDerivAt_id σ).add_const r)
            simpa [Function.comp_def] using h1
          exact (hcomp.sub_const (u 0 (1 + r))).mul_const (r ^ (β / 2 - 1)))
      simpa [v, caloricBalakrishnanNeg_def] using hdiff.2.const_mul (Real.Gamma (β / 2))⁻¹
    have hsub_int : IntegrableOn (fun r : ℝ ↦ (u' y (τ + r) - u' 0 (1 + r)) * r ^ (β / 2 - 1))
        (Ioi 0) volume :=
      ((hint_u' y hτ).sub (hint_u' 0 one_pos)).congr_fun
        (fun r _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioi
    rw [caloricBalakrishnanNeg_def, ← mul_add, ← integral_add hsub_int (hint_u' 0 one_pos),
      hdt_v.deriv, ← mul_neg, ← integral_neg]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [u']; ring
  have hfd_comm (s : ℝ) (hs : 0 < s) :
      fderiv ℝ (fun z ↦ -(deriv (fun σ ↦ v z σ) (t + s))) x =
        (Real.Gamma (β / 2))⁻¹ • ∫ r in Ioi (0 : ℝ),
          r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u' z (t + s + r)) x := by
    have heq : (fun z : E ↦ -(deriv (fun σ ↦ v z σ) (t + s))) =
        fun z : E ↦ caloricBalakrishnanNeg β u' z (t + s) +
          (Real.Gamma (β / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), u' 0 (1 + r) * r ^ (β / 2 - 1) :=
      funext fun z ↦ hcomm_deriv z (by linarith)
    rw [heq, fderiv_add_const]
    exact (hasFDerivAt_caloricBalakrishnanNeg_spatial (β := β) (γ := γ - 2) (A := C_d * A)
      hβ0 (by linarith) (mul_nonneg hCd.le hA) hu'_cal hu'_grad x (by linarith)).2.fderiv
  have hcongr : ∫ s in Ioi (0 : ℝ),
        s ^ (-(β / 2)) • fderiv ℝ (fun z ↦ -(deriv (fun σ ↦ v z σ) (t + s))) x =
      (Real.Gamma (β / 2))⁻¹ • ∫ s in Ioi (0 : ℝ), s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u' z (t + s + r)) x := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hfd_comm s hs, smul_comm]
  rw [hcongr, smul_smul, ← mul_inv, mul_comm (Real.Gamma (1 - β / 2))]
  exact doubleIntegral_beta_neg_timeDeriv_eq_spatialGrad hβ0 hβ2 (by linarith) hA hu hgrad x ht

/-- **Right inversion on spatial gradients for `caloricBalakrishnanPos`**:
`∇_x (caloricBalakrishnanNeg β (caloricBalakrishnanPos β v)) = ∇_x v`. -/
theorem fderiv_caloricBalakrishnanNeg_caloricBalakrishnanPos [Nontrivial E] {β γ A : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hγ : γ < 1) (hA : 0 ≤ A)
    {v : E → ℝ → ℝ} (hv : IsCaloricOnUpperHalfSpace v)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ v z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y ↦ caloricBalakrishnanNeg β (caloricBalakrishnanPos β v) y t) x =
      fderiv ℝ (fun y ↦ v y t) x := by
  set u : E → ℝ → ℝ := caloricBalakrishnanPos β v
  have hu_cal : IsCaloricOnUpperHalfSpace u :=
    isCaloricOnUpperHalfSpace_caloricBalakrishnanPos hβ2 (by linarith) hA hv hgrad
  obtain ⟨K, hK, hbd_pos⟩ := norm_spatialGrad_caloricBalakrishnanPos_le (E := E) (γ := γ) hβ2
    (by linarith)
  have hu_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ (K * A) * τ ^ (((γ - β) - 1) / 2) :=
    fun y {_} hτ ↦ hbd_pos hA hv hgrad y hτ
  rw [(hasFDerivAt_caloricBalakrishnanNeg_spatial (β := β) (γ := γ - β) (A := K * A)
    hβ0 (by linarith) (mul_nonneg hK.le hA) hu_cal hu_grad x ht).2.fderiv]
  set v' : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ v y σ) τ)
  have hv'_cal : IsCaloricOnUpperHalfSpace v' :=
    (isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound hA hv hgrad).neg
  obtain ⟨C_d, hCd, hbd_d⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) γ
  have hv'_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ v' z τ) y‖ ≤ (C_d * A) * τ ^ (((γ - 2) - 1) / 2) := fun y {τ} hτ ↦ by
    have hneg : (fun z ↦ v' z τ) = -(fun z ↦ deriv (fun σ ↦ v z σ) τ) := rfl
    rw [hneg, fderiv_neg, norm_neg]; exact hbd_d hA hv hgrad y hτ
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ u z (t + r)) x =
      (Real.Gamma (1 - β / 2))⁻¹ • ∫ r in Ioi (0 : ℝ), r ^ (β / 2 - 1) • ∫ s in Ioi (0 : ℝ),
        s ^ (-(β / 2)) • fderiv ℝ (fun z ↦ v' z (t + r + s)) x := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [(hasFDerivAt_caloricBalakrishnanPos_spatial hβ2 (by linarith) hA hv hgrad x
      (show 0 < t + r by linarith [mem_Ioi.mp hr])).2.fderiv, smul_comm]
  rw [hcongr, smul_smul, ← mul_inv]
  have hswap : ∫ r in Ioi (0 : ℝ), r ^ (β / 2 - 1) • ∫ s in Ioi (0 : ℝ),
        s ^ (-(β / 2)) • fderiv ℝ (fun z ↦ v' z (t + r + s)) x =
      ∫ s in Ioi (0 : ℝ), s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
        r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ v' z (t + s + r)) x := by
    set F : ℝ × ℝ → E →L[ℝ] ℝ := fun p ↦
      (p.1 ^ (β / 2 - 1) * p.2 ^ (-(β / 2))) • fderiv ℝ (fun z ↦ v' z (t + p.1 + p.2)) x
    have hF_int : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
        |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
      have hF_cont : ContinuousOn F (Ioi 0 ×ˢ Ioi 0) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (β / 2 - 1) * p.2 ^ (-(β / 2)))
            (Ioi 0 ×ˢ Ioi 0) :=
          (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦
              Or.inl (mem_Ioi.mp hp.1).ne').mul
            (continuousOn_snd.rpow_const fun p (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦
              Or.inl (mem_Ioi.mp hp.2).ne')
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
            (fderiv ℝ (toUpperHalfSpace v') (WithLp.toLp 2 (x, t + p.1 + p.2))).comp jx)
            (Ioi 0 ×ˢ Ioi 0) :=
          ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous
            |>.comp_continuousOn
            ((hv'_cal.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
              (by norm_num)).comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
                (continuous_const.prodMk ((continuous_const.add continuous_fst).add
                  continuous_snd))).continuousOn
              fun p hp ↦ show 0 < t + p.1 + p.2 by linarith [mem_Ioi.mp hp.1, mem_Ioi.mp hp.2])
        exact (h1.smul h2).congr fun p hp ↦ by
          dsimp [F]
          rw [fderiv_spatial_slice_eq_comp_inl_cb hv'_cal x
            (by linarith [mem_Ioi.mp hp.1, mem_Ioi.mp hp.2])]
      have hF_meas : AEStronglyMeasurable F
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
        rw [Measure.prod_restrict]
        exact hF_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      rw [integrable_prod_iff hF_meas]
      have hslice_dom (r : ℝ) (hr : 0 < r) :
          IntegrableOn (fun s : ℝ ↦ (C_d * A * r ^ (β / 2 - 1)) *
            ((t + r + s) ^ (-((1 - β / 2) + (1 - γ + β) / 2)) * s ^ ((1 - β / 2) - 1)))
            (Ioi 0) volume :=
        (integrableOn_rpow_mul_add_rpow_Ioi (a := 1 - β / 2) (b := (1 - γ + β) / 2) (t := t + r)
          (by linarith) (by linarith) (by linarith)).const_mul _
      have hslice_bd (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s) :
          ‖F (r, s)‖ ≤ (C_d * A * r ^ (β / 2 - 1)) *
            ((t + r + s) ^ (-((1 - β / 2) + (1 - γ + β) / 2)) * s ^ ((1 - β / 2) - 1)) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
          (Real.rpow_nonneg hs.le _))]
        exact (mul_le_mul_of_nonneg_left (hv'_grad x (by linarith))
          (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hs.le _))).trans_eq
          (by rw [show -((1 - β / 2) + (1 - γ + β) / 2) = ((γ - 2) - 1) / 2 by ring,
            show (1 - β / 2) - 1 = -(β / 2) by ring]; ring)
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        (hslice_dom r hr).mono' ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hr, hs⟩).aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hslice_bd r hr s hs), ?_⟩
      set M : ℝ := C_d * A * (Real.Gamma (1 - β / 2) * Real.Gamma ((1 - γ + β) / 2) /
        Real.Gamma ((3 - γ) / 2))
      refine ((integrableOn_rpow_mul_add_rpow_Ioi (a := β / 2) (b := (1 - γ) / 2) (t := t)
        (by linarith) (by linarith) ht).const_mul M).mono' (hF_meas.norm.integral_prod_right')
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      have hr0 : 0 < r := hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hslice_dom r hr0)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hslice_bd r hr0 s hs)).trans_eq ?_
      rw [integral_const_mul, integral_rpow_mul_add_rpow_Ioi (a := 1 - β / 2)
        (b := (1 - γ + β) / 2) (t := t + r) (by linarith) (by linarith) (by linarith),
        show (1 - β / 2) + (1 - γ + β) / 2 = (3 - γ) / 2 by ring,
        show -((1 - γ + β) / 2) = -(β / 2 + (1 - γ) / 2) by ring]
      dsimp [M]; ring
    have h1 : ∫ r in Ioi (0 : ℝ), r ^ (β / 2 - 1) • ∫ s in Ioi (0 : ℝ),
          s ^ (-(β / 2)) • fderiv ℝ (fun z ↦ v' z (t + r + s)) x =
        ∫ r in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F (r, s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [F, mul_smul]
    have h2 : ∫ s in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F (r, s) =
        ∫ s in Ioi (0 : ℝ), s ^ (-(β / 2)) • ∫ r in Ioi (0 : ℝ),
          r ^ (β / 2 - 1) • fderiv ℝ (fun z ↦ v' z (t + s + r)) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp only [F, mul_smul]; rw [smul_comm, show t + r + s = t + s + r by ring]
    rw [h1, integral_integral_swap hF_int, h2]
  rw [hswap]
  exact doubleIntegral_beta_neg_timeDeriv_eq_spatialGrad hβ0 hβ2 hγ hA hv hgrad x ht

/-- **Unified exact left/right inversion on spatial gradients**:
for `α ∈ (-1, 1)` and caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}` where
`γ < min 1 (1 - α)`,
`fderiv (caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) · t) x = fderiv (u · t) x`. -/
theorem fderiv_caloricBalakrishnanOp_neg_caloricBalakrishnanOp [Nontrivial E] {α γ A : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) (hγ1 : γ < 1) (hγ2 : γ < 1 - α) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2))
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y ↦ caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) y t) x =
      fderiv ℝ (fun y ↦ u y t) x := by
  by_cases hpos : 0 < α
  · rw [caloricBalakrishnanOp_pos hpos, caloricBalakrishnanOp_neg (neg_lt_zero.mpr hpos), neg_neg]
    exact fderiv_caloricBalakrishnanPos_caloricBalakrishnanNeg hpos (by linarith) hγ2 hA hu hgrad
      x ht
  · by_cases hneg : α < 0
    · rw [caloricBalakrishnanOp_neg hneg, caloricBalakrishnanOp_pos (neg_pos.mpr hneg)]
      exact fderiv_caloricBalakrishnanNeg_caloricBalakrishnanPos (neg_pos.mpr hneg) (by linarith)
        hγ1 hA hu hgrad x ht
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0; simp

/-- **Exact inversion modulo an additive constant**:
for `α ∈ (-1, 1)` and caloric `u` with `‖∇_x u(y, τ)‖ ≤ A τ^{(γ - 1)/2}` (`γ < min 1 (1 - α)`),
there exists `c : ℝ` such that
`caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) x t = u x t + c` on `E × (0, ∞)`. -/
theorem exists_eq_add_const_caloricBalakrishnanOp_neg_caloricBalakrishnanOp [Nontrivial E]
    {α γ A : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) (hγ1 : γ < 1) (hγ2 : γ < 1 - α) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ → ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ ((γ - 1) / 2)) :
    ∃ c : ℝ, ∀ (x : E) {t : ℝ}, 0 < t →
      caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) x t = u x t + c := by
  have hcal_outer : IsCaloricOnUpperHalfSpace
      (caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u)) := by
    by_cases hpos : 0 < α
    · rw [caloricBalakrishnanOp_pos hpos, caloricBalakrishnanOp_neg (neg_lt_zero.mpr hpos), neg_neg]
      set K : ℝ := Real.Gamma ((1 - γ - α) / 2) / Real.Gamma ((1 - γ) / 2)
      refine isCaloricOnUpperHalfSpace_caloricBalakrishnanPos (γ := γ + α) (A := K * A)
        (by linarith) (by linarith)
        (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le) hA)
        (isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg hpos hγ2 hA hu hgrad) fun y {_} hτ ↦ by
          simpa [K, add_sub_assoc] using
            norm_spatialGrad_caloricBalakrishnanNeg_le hpos hγ2 hA hu hgrad y hτ
    · by_cases hneg : α < 0
      · rw [caloricBalakrishnanOp_neg hneg, caloricBalakrishnanOp_pos (neg_pos.mpr hneg)]
        obtain ⟨K, hK, hbd⟩ := norm_spatialGrad_caloricBalakrishnanPos_le (E := E) (β := -α)
          (γ := γ) (by linarith) (by linarith)
        exact isCaloricOnUpperHalfSpace_caloricBalakrishnanNeg (γ := γ - (-α)) (A := K * A)
          (neg_pos.mpr hneg) (by linarith) (mul_nonneg hK.le hA)
          (isCaloricOnUpperHalfSpace_caloricBalakrishnanPos (by linarith) (by linarith) hA hu hgrad)
          fun y {_} hτ ↦ hbd hA hu hgrad y hτ
      · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        subst h0; simpa using hu
  set w : E → ℝ → ℝ := fun x t ↦ caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) x t - u x t
  have hw_cal : IsCaloricOnUpperHalfSpace w := hcal_outer.sub hu
  have hw_fderiv0 (x : E) {t : ℝ} (ht : 0 < t) : fderiv ℝ (fun z ↦ w z t) x = 0 := by
    have h1 := ((contDiff_spatial_slice_cb hcal_outer ht).differentiable (by norm_num) x)
    have h2 := ((contDiff_spatial_slice_cb hu ht).differentiable (by norm_num) x)
    change fderiv ℝ (fun z ↦
      caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) z t - u z t) x = 0
    rw [fderiv_fun_sub h1 h2,
      fderiv_caloricBalakrishnanOp_neg_caloricBalakrishnanOp hα_gt hα_lt hγ1 hγ2 hA hu hgrad x ht,
      sub_self]
  have hw_spatial (t : ℝ) (ht : 0 < t) : ∀ x : E, w x t = w 0 t := fun x ↦
    is_const_of_fderiv_eq_zero ((contDiff_spatial_slice_cb hw_cal ht).differentiable (by norm_num))
      (fun y ↦ hw_fderiv0 y ht) x 0
  have hw_time : ∀ {t : ℝ}, 0 < t → w 0 t = w 0 1 := by
    have hcd_t := contDiffOn_time_slice_cb hw_cal 0
    have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ w 0 s) (Ioi (0 : ℝ)) := fun s hs ↦
      ((hcd_t.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt
        (by norm_num)).differentiableWithinAt
    have hdt0 : ∀ s ∈ Ioi (0 : ℝ), deriv (fun τ ↦ w 0 τ) s = 0 := fun s hs ↦ by
      rw [hw_cal.2 0 hs, TauCeti.laplacian_eq_traceL,
        show fderiv ℝ (fun z ↦ w z s) = fun _ ↦ (0 : E →L[ℝ] ℝ) from funext fun z ↦ hw_fderiv0 z hs,
        fderiv_const_apply, map_zero]
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hdt0 ht one_pos
  refine ⟨w 0 1, fun x {t} ht ↦ ?_⟩
  have h1 : w x t = w 0 1 := (hw_spatial t ht x).trans (hw_time ht)
  dsimp [w] at h1; linarith

end CaloricBalakrishnanInversion

end MeasureTheory
