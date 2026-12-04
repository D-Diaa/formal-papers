/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.HelmholtzLeray

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Space Rellich Equipartition, Stokes Commutator Identity, and Normal-Aligned $C^k$ Charts

This module develops the half-space variational identities and normal-aligned small-slope boundary
chart flattening used in the Liu–Liu–Pego Stokes pressure commutator estimate:

1. **Half-space Rellich equipartition via vertical dilation**:
   - `integral_tangential_gradient_sq_eq_half_of_harmonic`: exact equipartition
     `∫_H ‖(∇ q x).snd‖² = (1 / 2) * ‖∇ q‖²` for weakly harmonic `q ∈ W^{1,2}(H)`.
   - `integral_tangential_gradient_sq_le_half_of_mem_orthogonal`: shifted-harmonic equipartition
     `∫_H ‖(∇ w x).snd‖² ≤ (1 / 2) * ‖∇ w‖²` for `w ∈ (W^{1,2}_0(H))ᗮ`.
2. **Half-space Stokes pressure commutator identity**:
   - `wkpLineDerivL_tangential_mem_w1p0`: tangential weak derivatives preserve `W^{1,2}_0(H)`.
   - `halfSpace_inner_divGradSubLaplacian_gradient_eq`: exact identity
     `⟪Δ_H u - ∇_H(div_H u), ∇_H q⟫ = ∑_i ⟪Δ_H(u'_i), ∂_{b_i} q⟫ - ⟪∇_H(div_tan u'), ∇_H q⟫`
     for `u = (u₀, u') ∈ H^2 ∩ H^1_0(H)` and any `q ∈ W^{1,2}(H)`, specializing to
     `∑_i ⟪Δ_H(u'_i), ∂_{b_i} q⟫` when `q` is weakly harmonic on `H`.
3. **Normal-aligned small-slope $C^k$ boundary charts**:
   - `exists_normalAligned_smallSlope_chart`: at any boundary point of a bounded $C^{k,\gamma}$
     domain ($k \ge 2$) and for any prescribed slope tolerance `η_s > 0`, constructs an affine
     isometry `e` and global $C^k$ profile `ψ_loc` with `ψ_loc 0 = 0`, `∇ ψ_loc 0 = 0`,
     `∀ y, ‖∇ ψ_loc y‖ ≤ η_s`, global derivative bounds, and `Set.IsLipschitzChartWith`.

## Main declarations

* `TauCeti.PDE.integral_tangential_gradient_sq_eq_half_of_harmonic`
* `TauCeti.PDE.integral_tangential_gradient_sq_le_half_of_mem_orthogonal`
* `TauCeti.PDE.wkpLineDerivL_zero_comm`
* `TauCeti.PDE.wkpLineDerivL_tangential_mem_w1p0`
* `TauCeti.PDE.halfSpace_inner_divGradSubLaplacian_gradient_eq`
* `TauCeti.PDE.halfSpace_inner_divGradSubLaplacian_gradient_eq_of_harmonic`
* `TauCeti.PDE.exists_normalAligned_smallSlope_chart`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

/-! ### Section 1: Half-Space Rellich Equipartition via Vertical Dilation -/

section HalfSpaceRellich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def vertScaleCLE {s : ℝ} (hs : 0 < s) :
    WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (s * x.fst, x.snd)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mul_add]
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mul_left_comm] }
    { toFun := fun x ↦ WithLp.toLp 2 (s⁻¹ * x.fst, x.snd)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mul_add]
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [mul_left_comm] }
    (by
      ext x; apply WithLp.ofLp_injective 2; ext
      · change s * (s⁻¹ * x.fst) = x.fst; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      · rfl)
    (by
      ext x; apply WithLp.ofLp_injective 2; ext
      · change s⁻¹ * (s * x.fst) = x.fst; rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      · rfl)
  continuous_toFun := by
    change Continuous fun x : WithLp 2 (ℝ × E) ↦ WithLp.toLp 2 (s * x.fst, x.snd)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      ((continuous_const.mul (WithLp.fstL 2 ℝ ℝ E).continuous).prodMk
        (WithLp.sndL 2 ℝ ℝ E).continuous)
  continuous_invFun := by
    change Continuous fun x : WithLp 2 (ℝ × E) ↦ WithLp.toLp 2 (s⁻¹ * x.fst, x.snd)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      ((continuous_const.mul (WithLp.fstL 2 ℝ ℝ E).continuous).prodMk
        (WithLp.sndL 2 ℝ ℝ E).continuous)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma vertScaleCLE_apply {s : ℝ} (hs : 0 < s) (x : WithLp 2 (ℝ × E)) :
    vertScaleCLE hs x = WithLp.toLp 2 (s * x.fst, x.snd) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma det_vertScaleCLE {s : ℝ} (hs : 0 < s) :
    LinearMap.det (vertScaleCLE (E := E) hs).toLinearEquiv.toLinearMap = s := by
  let b := halfSpaceBasis (stdOrthonormalBasis ℝ E)
  let M : Matrix (Option (Fin (Module.finrank ℝ E))) (Option (Fin (Module.finrank ℝ E))) ℝ :=
    Matrix.diagonal fun o ↦ match o with | none => s | some _ => 1
  have hM : LinearMap.toMatrix b.toBasis b.toBasis
      (vertScaleCLE (E := E) hs).toLinearEquiv.toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    cases j with
    | none =>
      have hv : (vertScaleCLE (E := E) hs).toLinearEquiv.toLinearMap (b.toBasis none) =
          s • b none := by
        change vertScaleCLE hs (b none) = s • b none
        apply WithLp.ofLp_injective 2; ext <;> simp [b, vertScaleCLE_apply]
      rw [hv, inner_smul_right]
      cases i with
      | none => simp [M]
      | some m => simp [M]
    | some k =>
      have hv : (vertScaleCLE (E := E) hs).toLinearEquiv.toLinearMap (b.toBasis (some k)) =
          b (some k) := by
        change vertScaleCLE hs (b (some k)) = b (some k)
        apply WithLp.ofLp_injective 2; ext <;> simp [b, vertScaleCLE_apply]
      rw [hv]
      cases i with
      | none => simp [M]
      | some m =>
        simp only [M, b.inner_eq_ite, Matrix.diagonal_apply, Option.some.injEq]
  rw [← LinearMap.det_toMatrix b.toBasis, hM, Matrix.det_diagonal, Fintype.prod_option]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma adjoint_vertScaleCLE {s : ℝ} (hs : 0 < s) (g : WithLp 2 (ℝ × E)) :
    ContinuousLinearMap.adjoint
      ((vertScaleCLE (E := E) hs) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) g =
      WithLp.toLp 2 (s * g.fst, g.snd) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪g, vertScaleCLE hs w⟫_ℝ = ⟪WithLp.toLp 2 (s * g.fst, g.snd), w⟫_ℝ
  rw [vertScaleCLE_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  change s * w.fst * g.fst + ⟪g.snd, w.snd⟫_ℝ = w.fst * (s * g.fst) + ⟪g.snd, w.snd⟫_ℝ
  ring

private lemma map_volume_restrict_halfSpace_vertScaleCLE {s : ℝ} (hs : 0 < s) :
    (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))).map
      (vertScaleCLE hs) =
      ENNReal.ofReal s⁻¹ •
        volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Φ := vertScaleCLE (E := E) hs
  have hpre : Φ ⁻¹' H = H := by
    ext x; simp only [H, mem_preimage, SetLike.mem_coe, mem_normalHalfSpace]
    change 0 < s * x.fst ↔ 0 < x.fst
    exact ⟨fun h ↦ pos_of_mul_pos_right h hs.le, fun h ↦ mul_pos hs h⟩
  have hmap_vol : (volume : Measure (WithLp 2 (ℝ × E))).map Φ =
      ENNReal.ofReal s⁻¹ • (volume : Measure (WithLp 2 (ℝ × E))) := by
    ext t ht
    rw [Measure.map_apply Φ.continuous.measurable ht, smul_apply, smul_eq_mul]
    have himg : Φ ⁻¹' t = Φ.symm.toLinearEquiv.toLinearMap '' t := by
      ext x
      refine ⟨fun hx ↦ ⟨Φ x, hx, Φ.symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩; change Φ (Φ.symm y) ∈ t; rwa [Φ.apply_symm_apply]
    have hdet_symm : LinearMap.det Φ.symm.toLinearEquiv.toLinearMap = s⁻¹ := by
      have hmul : LinearMap.det Φ.toLinearEquiv.toLinearMap *
          LinearMap.det Φ.symm.toLinearEquiv.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : Φ.toLinearEquiv.toLinearMap.comp Φ.symm.toLinearEquiv.toLinearMap =
            LinearMap.id := LinearMap.ext fun z ↦ Φ.apply_symm_apply z
        rw [hcomp, LinearMap.det_id]
      rw [det_vertScaleCLE hs] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rw [himg, Measure.addHaar_image_linearMap, hdet_symm, abs_of_pos (inv_pos.mpr hs)]
  ext t ht
  rw [Measure.map_apply Φ.continuous.measurable ht,
    Measure.restrict_apply (Φ.continuous.measurable ht),
    smul_apply, Measure.restrict_apply ht, smul_eq_mul]
  have hinter : Φ ⁻¹' t ∩ H = Φ ⁻¹' (t ∩ H) := by rw [preimage_inter, hpre]
  rw [hinter,
    ← Measure.map_apply Φ.continuous.measurable (ht.inter (normalHalfSpace 0).isOpen.measurableSet),
    hmap_vol, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma halfSpaceVertScale_mapsTo {s : ℝ} (hs : 0 < s) :
    MapsTo (vertScaleCLE (E := E) hs)
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
  fun x hx ↦ by rw [SetLike.mem_coe, mem_normalHalfSpace] at hx ⊢; exact mul_pos hs hx

omit [MeasurableSpace E] [BorelSpace E] in
private lemma halfSpaceVertScale_det {s : ℝ} (hs : 0 < s) :
    ∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      s ≤ |(fderiv ℝ (vertScaleCLE (E := E) hs) x).det| :=
  fun x _ ↦ by
    rw [(vertScaleCLE (E := E) hs).fderiv]
    change s ≤ |LinearMap.det (vertScaleCLE (E := E) hs).toLinearEquiv.toLinearMap|
    rw [det_vertScaleCLE hs, abs_of_pos hs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma halfSpaceVertScale_norm_fderiv {s : ℝ} (hs : 0 < s) :
    ∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ‖fderiv ℝ (vertScaleCLE (E := E) hs) x‖ ≤
        ‖((vertScaleCLE (E := E) hs) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))‖ :=
  fun x _ ↦ by rw [(vertScaleCLE (E := E) hs).fderiv]

private def halfSpaceVertScaleL {s : ℝ} (hs : 0 < s) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 :=
  W1p.compL (mu := volume) (U := normalHalfSpace (E := E) 0) (V := normalHalfSpace (E := E) 0)
    (p := 2) (vertScaleCLE (E := E) hs) ENNReal.ofNat_ne_top
    (vertScaleCLE (E := E) hs).differentiable.differentiableOn
    (vertScaleCLE (E := E) hs).injective.injOn
    (halfSpaceVertScale_mapsTo hs) (halfSpaceVertScale_norm_fderiv hs) hs
    (halfSpaceVertScale_det hs)

private lemma value_halfSpaceVertScaleL_ae {s : ℝ} (hs : 0 < s)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    (W1p.value (halfSpaceVertScaleL hs w) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ W1p.value w (vertScaleCLE hs x) :=
  W1p.value_compL_ae (p := 2) (vertScaleCLE (E := E) hs) ENNReal.ofNat_ne_top
    (vertScaleCLE (E := E) hs).differentiable.differentiableOn
    (vertScaleCLE (E := E) hs).injective.injOn
    (halfSpaceVertScale_mapsTo hs) (halfSpaceVertScale_norm_fderiv hs) hs
    (halfSpaceVertScale_det hs) w

private lemma gradient_halfSpaceVertScaleL_ae {s : ℝ} (hs : 0 < s)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    (W1p.gradient (halfSpaceVertScaleL hs w) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ WithLp.toLp 2 (s * (W1p.gradient w (vertScaleCLE hs x)).fst,
        (W1p.gradient w (vertScaleCLE hs x)).snd) := by
  filter_upwards [W1p.gradient_compL_ae (p := 2) (vertScaleCLE (E := E) hs) ENNReal.ofNat_ne_top
    (vertScaleCLE (E := E) hs).differentiable.differentiableOn
    (vertScaleCLE (E := E) hs).injective.injOn
    (halfSpaceVertScale_mapsTo hs) (halfSpaceVertScale_norm_fderiv hs) hs
    (halfSpaceVertScale_det hs) w] with x hx
  have hx' : (W1p.gradient (halfSpaceVertScaleL hs w) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x =
      ContinuousLinearMap.adjoint (fderiv ℝ (vertScaleCLE (E := E) hs) x)
        (W1p.gradient w (vertScaleCLE hs x)) := hx
  rw [hx', (vertScaleCLE (E := E) hs).fderiv, adjoint_vertScaleCLE hs]

private lemma halfSpaceTrace_halfSpaceVertScaleL {s : ℝ} (hs : 0 < s)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (halfSpaceVertScaleL hs w) =
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let tr := W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
  have hsurj : Function.Surjective
      (W1p.restrictL (p := 2) (mu := volume) (le_top : H ≤ ⊤)) :=
    fun u ↦ ⟨W1p.extendByReflectionL 0 u, W1p.restrictL_extendByReflectionL 0 u⟩
  have hdense : DenseRange fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) ↦
      W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :=
    hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top)
      (W1p.restrictL le_top).continuous
  refine hdense.induction_on w
    (isClosed_eq (tr.continuous.comp (halfSpaceVertScaleL hs).continuous) tr.continuous)
    fun φ ↦ ?_
  let w_φ := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have htop_meas : (volume : Measure (WithLp 2 (ℝ × E))).restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hw_ae : (W1p.value w_φ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (H : Set _)]
      (φ : WithLp 2 (ℝ × E) → ℝ) := by
    have htop : (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] (φ : WithLp 2 (ℝ × E) → ℝ) :=
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) φ).filter_mono
        (le_of_eq (congrArg ae htop_meas.symm))
    exact (W1p.value_restrictL_ae (le_top : H ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans (ae_restrict_of_ae htop)
  have hqmp : QuasiMeasurePreserving (vertScaleCLE (E := E) hs)
      (volume.restrict (H : Set _)) (volume.restrict (H : Set _)) :=
    ⟨(vertScaleCLE hs).continuous.aemeasurable, Measure.absolutelyContinuous_of_le_smul
      (le_of_eq (map_volume_restrict_halfSpace_vertScaleCLE hs))⟩
  have hsc_ae : (W1p.value (halfSpaceVertScaleL hs w_φ) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (H : Set _)] fun x ↦ φ (vertScaleCLE hs x) := by
    filter_upwards [value_halfSpaceVertScaleL_ae hs w_φ, hqmp.ae_eq_comp hw_ae] with x h1 h2
    exact h1.trans h2
  have htr1 := W1p.halfSpaceTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top 0
    (φ.continuous.comp (vertScaleCLE hs).continuous).continuousOn hsc_ae
  have htr2 := W1p.halfSpaceTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top 0
    φ.continuous.continuousOn hw_ae
  refine Lp.ext ?_
  filter_upwards [htr1, htr2] with y h1 h2
  change W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (halfSpaceVertScaleL hs w_φ) y =
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w_φ y
  rw [h1, h2]; dsimp only [Function.comp_apply]
  have h0 : vertScaleCLE hs (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, y) := by
    apply WithLp.ofLp_injective 2; ext <;> simp [vertScaleCLE_apply]
  rw [h0]

private lemma norm_gradient_halfSpaceVertScaleL_sq {s : ℝ} (hs : 0 < s)
    (q : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ‖W1p.gradient (halfSpaceVertScaleL hs q)‖ ^ 2 =
      s * (∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          |(W1p.gradient q x).fst| ^ 2) +
        s⁻¹ * ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          ‖(W1p.gradient q x).snd‖ ^ 2 := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict H
  have hB_int : Integrable (fun x ↦ |(W1p.gradient q x).fst| ^ 2) μH := by
    have hfst : MemLp (fun x ↦ (W1p.gradient q x).fst) 2 μH :=
      ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient q) |> Lp.memLp).ae_eq
        ((WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient q))
    exact hfst.norm.integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hA_int : Integrable (fun x ↦ ‖(W1p.gradient q x).snd‖ ^ 2) μH := by
    have hsnd : MemLp (fun x ↦ (W1p.gradient q x).snd) 2 μH :=
      ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient q) |> Lp.memLp).ae_eq
        ((WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient q))
    exact hsnd.norm.integrable_sq
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (halfSpaceVertScaleL hs q))]
  let g : WithLp 2 (ℝ × E) → ℝ := fun z ↦
    s ^ 2 * |(W1p.gradient q z).fst| ^ 2 + ‖(W1p.gradient q z).snd‖ ^ 2
  have hcongr : ∫ x, ‖W1p.gradient (halfSpaceVertScaleL hs q) x‖ ^ 2 ∂μH =
      ∫ x, g (vertScaleCLE hs x) ∂μH := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_halfSpaceVertScaleL_ae hs q] with x hx
    rw [hx, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, abs_mul, abs_of_pos hs, mul_pow,
      g]
  have hg_aesm : AEStronglyMeasurable g (μH.map (vertScaleCLE hs)) := by
    rw [map_volume_restrict_halfSpace_vertScaleCLE hs]
    exact ((hB_int.const_mul (s ^ 2)).add hA_int).aestronglyMeasurable.mono_ac
      (Measure.absolutelyContinuous_of_le_smul le_rfl)
  rw [hcongr, ← integral_map (vertScaleCLE hs).continuous.aemeasurable hg_aesm,
    map_volume_restrict_halfSpace_vertScaleCLE hs, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), smul_eq_mul,
    integral_add (hB_int.const_mul (s ^ 2)) hA_int, integral_const_mul]
  dsimp only [μH, H]; field_simp [hs.ne']

/-- **Half-space Rellich equipartition for weakly harmonic `W^{1,2}(H)` functions**:
for any `q ∈ W^{1,2}(H)` on `H = normalHalfSpace 0` satisfying `⟪∇ q, ∇ ψ⟫ = 0` for all
`ψ ∈ W^{1,2}_0(H)`, the tangential gradient energy equals half the total gradient energy:
`∫_H ‖(∇ q x).snd‖² = (1 / 2) * ‖∇ q‖²`. -/
theorem integral_tangential_gradient_sq_eq_half_of_harmonic
    (q : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hharm : ∀ ψ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2,
      ⟪W1p.gradient q, W1p.gradient ψ⟫_ℝ = 0) :
    ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ‖(W1p.gradient q x).snd‖ ^ 2 =
      (1 / 2 : ℝ) * ‖W1p.gradient q‖ ^ 2 := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
  let B : ℝ := ∫ x, |(W1p.gradient q x).fst| ^ 2 ∂μH
  let A : ℝ := ∫ x, ‖(W1p.gradient q x).snd‖ ^ 2 ∂μH
  have hB_int : Integrable (fun x ↦ |(W1p.gradient q x).fst| ^ 2) μH := by
    have hfst : MemLp (fun x ↦ (W1p.gradient q x).fst) 2 μH :=
      ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient q) |> Lp.memLp).ae_eq
        ((WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient q))
    exact hfst.norm.integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hA_int : Integrable (fun x ↦ ‖(W1p.gradient q x).snd‖ ^ 2) μH := by
    have hsnd : MemLp (fun x ↦ (W1p.gradient q x).snd) 2 μH :=
      ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient q) |> Lp.memLp).ae_eq
        ((WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient q))
    exact hsnd.norm.integrable_sq
  have hBA_sum : ‖W1p.gradient q‖ ^ 2 = B + A := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient q), ← integral_add hB_int hA_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
  have hscale : ∀ {s : ℝ} (hs : 0 < s), B + A ≤ s * B + s⁻¹ * A := by
    intro s hs
    let qs := halfSpaceVertScaleL hs q
    have hdiff_mem : qs - q ∈ w1p0Submodule volume H 2 := by
      rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top,
        map_sub, sub_eq_zero]
      exact halfSpaceTrace_halfSpaceVertScaleL hs q
    have horth : ⟪W1p.gradient q, W1p.gradient (qs - q)⟫_ℝ = 0 := hharm _ hdiff_mem
    have hpyth : ‖W1p.gradient q‖ ^ 2 ≤ ‖W1p.gradient qs‖ ^ 2 := by
      have hsub : W1p.gradient qs = W1p.gradient q + W1p.gradient (qs - q) := by
        simp [← W1p.gradientL_apply, map_sub]
      rw [hsub, norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖W1p.gradient (qs - q)‖]
    rwa [hBA_sum, norm_gradient_halfSpaceVertScaleL_sq hs q] at hpyth
  have hB_eq_A : B = A := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have hB_pos : 0 < B := lt_of_le_of_lt (integral_nonneg fun _ ↦ sq_nonneg _) hlt
      let s : ℝ := (A + B) / (2 * B)
      have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
      have hs_pos : 0 < s := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hscale hs_pos) hs_pos.le
      have hrhs : s * (s * B + s⁻¹ * A) = s * s * B + A := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rw [hrhs] at hmul
      have h1ms : 0 < 1 - s := by
        dsimp only [s]; rw [sub_pos, div_lt_one (by positivity)]; linarith
      have hBs : 0 < B * s - A := by
        dsimp only [s]
        have : B * ((A + B) / (2 * B)) = (A + B) / 2 := by field_simp [hB_pos.ne']
        rw [this]; linarith
      nlinarith [mul_pos h1ms hBs]
    · by_contra! hlt
      let s : ℝ := 1 + (A - B) / (2 * (B + 1))
      have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
      have hs_gt1 : 1 < s := by
        dsimp only [s]; linarith [div_pos (sub_pos.mpr hlt) (by positivity : 0 < 2 * (B + 1))]
      have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
      have hmul := mul_le_mul_of_nonneg_left (hscale hs_pos) hs_pos.le
      have hrhs : s * (s * B + s⁻¹ * A) = s * s * B + A := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      rw [hrhs] at hmul
      have hsm1 : 0 < s - 1 := sub_pos.mpr hs_gt1
      have hBs_lt : B * s < A := by
        dsimp only [s]
        have hB1 : 0 < 2 * (B + 1) := by positivity
        have hle : B * ((A - B) / (2 * (B + 1))) ≤ (A - B) / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hB1 zero_lt_two]
          nlinarith
        linarith
      nlinarith [mul_pos hsm1 (sub_pos.mpr hBs_lt)]
  change A = (1 / 2 : ℝ) * ‖W1p.gradient q‖ ^ 2; rw [hBA_sum, hB_eq_A]; ring

/-- **Weighted shifted-harmonic half-space Rellich equipartition**: for any `R : ℝ` and any
`w ∈ W^{1,2}(H)` orthogonal to `W^{1,2}_0(H)` in the weighted inner product
`R^2 * ⟪W1p.value w, W1p.value ψ⟫ + ⟪W1p.gradient w, W1p.gradient ψ⟫ = 0`,
`∫_H ‖(∇ w x).snd‖² ≤ (1 / 2) * ‖∇ w‖²`. -/
theorem integral_tangential_gradient_sq_le_half_of_weighted_orthogonal (R : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (horth : ∀ ψ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2,
      R ^ 2 * ⟪W1p.value w, W1p.value ψ⟫_ℝ + ⟪W1p.gradient w, W1p.gradient ψ⟫_ℝ = 0) :
    ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ‖(W1p.gradient w x).snd‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2 := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
  let V : ℝ := R ^ 2 * ‖W1p.value w‖ ^ 2
  let B : ℝ := ∫ x, |(W1p.gradient w x).fst| ^ 2 ∂μH
  let A : ℝ := ∫ x, ‖(W1p.gradient w x).snd‖ ^ 2 ∂μH
  have hB_int : Integrable (fun x ↦ |(W1p.gradient w x).fst| ^ 2) μH := by
    have hfst : MemLp (fun x ↦ (W1p.gradient w x).fst) 2 μH :=
      ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient w) |> Lp.memLp).ae_eq
        ((WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient w))
    exact hfst.norm.integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hA_int : Integrable (fun x ↦ ‖(W1p.gradient w x).snd‖ ^ 2) μH := by
    have hsnd : MemLp (fun x ↦ (W1p.gradient w x).snd) 2 μH :=
      ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient w) |> Lp.memLp).ae_eq
        ((WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient w))
    exact hsnd.norm.integrable_sq
  have hBA_sum : ‖W1p.gradient w‖ ^ 2 = B + A := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient w), ← integral_add hB_int hA_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
  have hscale : ∀ {s : ℝ} (hs : 0 < s), V + (B + A) ≤ s⁻¹ * V + (s * B + s⁻¹ * A) := by
    intro s hs
    let ws := halfSpaceVertScaleL hs w
    have hdiff_mem : ws - w ∈ w1p0Submodule volume H 2 := by
      rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top,
        map_sub, sub_eq_zero]
      exact halfSpaceTrace_halfSpaceVertScaleL hs w
    have hpyth : R ^ 2 * ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 ≤
        R ^ 2 * ‖W1p.value ws‖ ^ 2 + ‖W1p.gradient ws‖ ^ 2 := by
      let ψ := ws - w
      have hws_eq : ws = w + ψ := by dsimp only [ψ]; abel
      have hval_add : W1p.value ws = W1p.value w + W1p.value ψ := by
        rw [hws_eq, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      have hgrad_add : W1p.gradient ws = W1p.gradient w + W1p.gradient ψ := by
        rw [hws_eq, ← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
      rw [hval_add, hgrad_add, norm_add_sq_real, norm_add_sq_real]
      have ho := horth ψ hdiff_mem
      have hnn : 0 ≤ R ^ 2 * ‖W1p.value ψ‖ ^ 2 + ‖W1p.gradient ψ‖ ^ 2 := by positivity
      linarith
    have hval_ws : R ^ 2 * ‖W1p.value ws‖ ^ 2 = s⁻¹ * V := by
      have hv_ws : ‖W1p.value ws‖ ^ 2 = s⁻¹ * ‖W1p.value w‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value ws)]
        let g : WithLp 2 (ℝ × E) → ℝ := fun z ↦ ‖W1p.value w z‖ ^ 2
        have hcongr : ∫ x, ‖W1p.value ws x‖ ^ 2 ∂μH = ∫ x, g (vertScaleCLE hs x) ∂μH := by
          refine integral_congr_ae ?_
          filter_upwards [value_halfSpaceVertScaleL_ae hs w] with x hx
          change ‖W1p.value ws x‖ ^ 2 = ‖W1p.value w (vertScaleCLE hs x)‖ ^ 2; rw [hx]
        have hg_aesm : AEStronglyMeasurable g (μH.map (vertScaleCLE hs)) := by
          rw [map_volume_restrict_halfSpace_vertScaleCLE hs]
          exact (Lp.memLp (W1p.value w)).norm.integrable_sq.aestronglyMeasurable.mono_ac
            (Measure.absolutelyContinuous_of_le_smul le_rfl)
        rw [hcongr, ← integral_map (vertScaleCLE hs).continuous.aemeasurable hg_aesm,
          map_volume_restrict_halfSpace_vertScaleCLE hs, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), smul_eq_mul,
          Lp.integral_norm_sq_eq_norm_sq (W1p.value w)]
      rw [hv_ws]; dsimp only [V]; ring
    rwa [hBA_sum, hval_ws, norm_gradient_halfSpaceVertScaleL_sq hs w] at hpyth
  have hA_le_B : A ≤ B := by
    by_contra! hlt
    let s : ℝ := 1 + (A - B) / (2 * (B + 1))
    have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
    have hs_gt1 : 1 < s := by
      dsimp only [s]; linarith [div_pos (sub_pos.mpr hlt) (by positivity : 0 < 2 * (B + 1))]
    have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
    have hmul := mul_le_mul_of_nonneg_left (hscale hs_pos) hs_pos.le
    have hrhs : s * (s⁻¹ * V + (s * B + s⁻¹ * A)) = V + s * s * B + A := by
      have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
      calc s * (s⁻¹ * V + (s * B + s⁻¹ * A))
          = (s * s⁻¹) * V + s * s * B + (s * s⁻¹) * A := by ring
        _ = V + s * s * B + A := by rw [hs1, one_mul, one_mul]
    rw [hrhs] at hmul
    have hsm1 : 0 < s - 1 := sub_pos.mpr hs_gt1
    have hBs_lt : B * s < V + A := by
      dsimp only [s]
      have hB1 : 0 < 2 * (B + 1) := by positivity
      have hle : B * ((A - B) / (2 * (B + 1))) ≤ (A - B) / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hB1 zero_lt_two]
        nlinarith
      linarith
    nlinarith [mul_pos hsm1 (sub_pos.mpr hBs_lt)]
  change A ≤ (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2; rw [hBA_sum]; linarith

/-- **Shifted-harmonic half-space Rellich equipartition**: for any `w ∈ (W^{1,2}_0(H))ᗮ`
(orthogonal in the `W^{1,2}(H)` inner product, i.e. `-Δ w + w = 0` weakly on `H`),
`∫_H ‖(∇ w x).snd‖² ≤ (1 / 2) * ‖∇ w‖²`. -/
theorem integral_tangential_gradient_sq_le_half_of_mem_orthogonal
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (horth : ∀ ψ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2, ⟪w, ψ⟫_ℝ = 0) :
    ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        ‖(W1p.gradient w x).snd‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2 :=
  integral_tangential_gradient_sq_le_half_of_weighted_orthogonal 1 w fun ψ hψ ↦ by
    have hadd := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w + ψ)
    have hsub := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w - ψ)
    have hva : W1p.value (w + ψ) = W1p.value w + W1p.value ψ := by
      rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    have hvs : W1p.value (w - ψ) = W1p.value w - W1p.value ψ := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    have hga : W1p.gradient (w + ψ) = W1p.gradient w + W1p.gradient ψ := by
      rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
    have hgs : W1p.gradient (w - ψ) = W1p.gradient w - W1p.gradient ψ := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    rw [hva, hga, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at hadd
    rw [hvs, hgs, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at hsub
    have ho := horth ψ hψ
    linarith [(one_pow 2 : (1 : ℝ) ^ 2 = 1)]

end HalfSpaceRellich

/-! ### Section 2: Half-Space Stokes Pressure Commutator Identity -/

section HalfSpaceStokesCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mixed directional derivatives `∂_{v₁} ∂_{v₂} u = ∂_{v₂} ∂_{v₁} u` commute in `L²(Ω)` for
every `u ∈ W^{2,2}(Ω)`. -/
theorem wkpLineDerivL_zero_comm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Opens F}
    (v₁ v₂ : F) (u : Wkp volume Ω 2 2) :
    wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ u) =
      wkpLineDerivL (Ω := Ω) 0 v₂ (wkpLineDerivL (Ω := Ω) 1 v₁ u) := by
  let μ := (volume : Measure F).restrict (Ω : Set F)
  have h12 : (Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ u)) :
      F → ℝ) =ᵐ[μ] fun x ↦ ⟪Wkp.iteratedGradient 1 u x v₁, v₂⟫_ℝ := by
    obtain ⟨d₂, hd₂, hgrad₂⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v₂
    have hveq : Wkp.value 1 (d₂ : Wkp volume Ω 2 1) = W1p.value d₂ := Wkp.value_one _
    have hd₂' : HasWeakLineDerivOn volume Ω (Wkp.value 2 u)
        (Wkp.value 1 (d₂ : Wkp volume Ω 2 1)) v₂ := hveq.symm ▸ hd₂
    have heq : (d₂ : Wkp volume Ω 2 1) = wkpLineDerivL (Ω := Ω) 1 v₂ u :=
      eq_wkpLineDerivL_of_hasWeakLineDerivOn (k := 1) hd₂'
    rw [← heq, Wkp.value_zero]
    exact (wkpLineDerivL_zero_ae v₁ (d₂ : Wkp volume Ω 2 1)).trans (hgrad₂ v₁)
  have h21 : (Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₂ (wkpLineDerivL (Ω := Ω) 1 v₁ u)) :
      F → ℝ) =ᵐ[μ] fun x ↦ ⟪Wkp.iteratedGradient 1 u x v₂, v₁⟫_ℝ := by
    obtain ⟨d₁, hd₁, hgrad₁⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v₁
    have hveq : Wkp.value 1 (d₁ : Wkp volume Ω 2 1) = W1p.value d₁ := Wkp.value_one _
    have hd₁' : HasWeakLineDerivOn volume Ω (Wkp.value 2 u)
        (Wkp.value 1 (d₁ : Wkp volume Ω 2 1)) v₁ := hveq.symm ▸ hd₁
    have heq : (d₁ : Wkp volume Ω 2 1) = wkpLineDerivL (Ω := Ω) 1 v₁ u :=
      eq_wkpLineDerivL_of_hasWeakLineDerivOn (k := 1) hd₁'
    rw [← heq, Wkp.value_zero]
    exact (wkpLineDerivL_zero_ae v₂ (d₁ : Wkp volume Ω 2 1)).trans (hgrad₁ v₂)
  exact Wkp.ext 0 (Lp.ext <| (h12.trans (Wkp.inner_iteratedGradient_one_apply_ae_eq u v₁ v₂)).trans
    h21.symm)

private lemma halfSpace_ibp_add
    (w z : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (ξ : WithLp 2 (ℝ × E)) :
    (∫ x in (normalHalfSpace (E := E) 0 : Set _), ⟪ξ, W1p.gradient w x⟫_ℝ * W1p.value z x) +
      (∫ x in (normalHalfSpace (E := E) 0 : Set _), W1p.value w x * ⟪ξ, W1p.gradient z x⟫_ℝ) =
      -ξ.fst * ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 z y := by
  let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) 0 : Set _)
  have hi1 : Integrable (fun x ↦ ⟪ξ, W1p.gradient w x⟫_ℝ * W1p.value z x) μH :=
    ((Lp.memLp ((innerSL ℝ ξ).compLpL 2 μH (W1p.gradient w))).integrable_mul
      (Lp.memLp (W1p.value z))).congr <| by
      filter_upwards [(innerSL ℝ ξ).coeFn_compLpL (W1p.gradient w)] with x hx
      dsimp only [μH]; rw [Pi.mul_apply, hx, innerSL_apply_apply]
  have hi2 : Integrable (fun x ↦ W1p.value w x * ⟪ξ, W1p.gradient z x⟫_ℝ) μH :=
    ((Lp.memLp (W1p.value w)).integrable_mul
      (Lp.memLp ((innerSL ℝ ξ).compLpL 2 μH (W1p.gradient z)))).congr <| by
      filter_upwards [(innerSL ℝ ξ).coeFn_compLpL (W1p.gradient z)] with x hx
      dsimp only [μH]; rw [Pi.mul_apply, hx, innerSL_apply_apply]
  have h := setIntegral_halfSpace_product_ibp 0 w z ξ
  dsimp only [μH] at hi1 hi2
  rw [integral_add hi1 hi2] at h
  simpa only [neg_mul] using h

private lemma halfSpace_test_deriv_ae
    (θ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (ξ : WithLp 2 (ℝ × E)) :
    let H := normalHalfSpace (E := E) 0
    (fun x ↦ ⟪ξ, W1p.gradient (W1p.restrictL (le_top : H ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 θ)) x⟫_ℝ) =ᵐ[volume.restrict (H : Set _)]
    (W1p.value (W1p.restrictL (le_top : H ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 (∂_{ξ} θ))) : WithLp 2 (ℝ × E) → ℝ) := by
  intro H
  have hg1 := (W1p.gradient_restrictL_ae (le_top : H ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 θ)).trans
    (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) θ))
  have hv1 := (W1p.value_restrictL_ae (le_top : H ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 (∂_{ξ} θ))).trans
    (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (∂_{ξ} θ)))
  filter_upwards [hg1, hv1] with x hx1 hx2
  have hdiff : DifferentiableAt ℝ (θ : _ → ℝ) x :=
    (θ.contDiff.differentiable (by simp)).differentiableAt
  rw [hx1, hx2, real_inner_comm, inner_gradient_left, TestFunction.lineDerivOp_apply,
    hdiff.lineDeriv_eq_fderiv]

private lemma halfSpace_test_deriv_fn_ae
    (θ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (ξ : WithLp 2 (ℝ × E)) :
    let H := normalHalfSpace (E := E) 0
    (fun x ↦ ⟪ξ, W1p.gradient (W1p.restrictL (le_top : H ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 θ)) x⟫_ℝ) =ᵐ[volume.restrict (H : Set _)]
    fun x ↦ (∂_{ξ} θ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) x := by
  intro H
  have hv := (W1p.value_restrictL_ae (le_top : H ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 (∂_{ξ} θ))).trans
    (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (∂_{ξ} θ)))
  exact (halfSpace_test_deriv_ae θ ξ).trans hv

private lemma real_tangential_ibp_zero {a b c d e f g f' tr : ℝ}
    (hgg : a + b = -tr) (h1 : a = c) (h2 : c + d = 0) (h3 : d = e)
    (h4 : e + f = 0) (h5 : b = g) (h6 : g + f' = 0) (hsym : f = f') :
    tr = 0 := by
  linarith

private lemma halfSpace_tangential_trace_orth_test
    (τ : E) {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (χ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let H := normalHalfSpace (E := E) 0
    let du : W1p volume H 2 :=
      Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (WithLp.toLp 2 ((0 : ℝ), τ)) u)
    let ψ_χ : W1p volume H 2 := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 χ)
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 du y *
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 ψ_χ y = 0 := by
  intro H du ψ_χ
  let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
  let v : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  let u1 : W1p volume H 2 := Wkp.firstOrder 1 u
  let du₀ : W1p volume H 2 := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 e₀ u)
  let ψ_t : W1p volume H 2 :=
    W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (∂_{e₀} χ))
  let ψ_v : W1p volume H 2 :=
    W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (∂_{v} χ))
  have htr_u : W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 u1 = 0 :=
    (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top 0 u1).mp hu0
  have hibp_tan : ∀ (w z : W1p volume H 2),
      (∫ x in (H : Set _), ⟪v, W1p.gradient w x⟫_ℝ * W1p.value z x) +
        ∫ x in (H : Set _), W1p.value w x * ⟪v, W1p.gradient z x⟫_ℝ = 0 := fun w z ↦ by
    have h := halfSpace_ibp_add w z v
    have hv0 : v.fst = 0 := rfl
    rwa [hv0, neg_zero, zero_mul] at h
  have hval_ld : ∀ (ξ : WithLp 2 (ℝ × E)),
      (W1p.value (Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 ξ u)) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] fun x ↦ ⟪ξ, W1p.gradient u1 x⟫_ℝ := fun ξ ↦ by
    rw [Wkp.firstOrder_zero, ← Wkp.value_one]
    filter_upwards [value_wkpLineDerivL_eq_inner_grad_ae 1 ξ u] with x hx
    rw [hx, real_inner_comm]
  have hgrad_ld : ∀ (w : W1p volume H 2) (ξ : WithLp 2 (ℝ × E)),
      (fun x ↦ ⟪ξ, W1p.gradient w x⟫_ℝ) =ᵐ[μH]
        (Wkp.value 0 (wkpLineDerivL (Ω := H) 0 ξ (w : Wkp volume H 2 1)) :
          WithLp 2 (ℝ × E) → ℝ) := fun w ξ ↦ by
    filter_upwards [wkpLineDerivL_zero_ae (Ω := H) ξ (w : Wkp volume H 2 1)] with x hx
    rw [Wkp.value_zero, hx, real_inner_comm]
  have hgg_du := halfSpace_ibp_add du ψ_χ e₀
  have he0_fst : e₀.fst = 1 := rfl
  rw [he0_fst, neg_one_mul] at hgg_du
  have hc1 : ∫ x in (H : Set _), ⟪e₀, W1p.gradient du x⟫_ℝ * W1p.value ψ_χ x =
      ∫ x in (H : Set _), ⟪v, W1p.gradient du₀ x⟫_ℝ * W1p.value ψ_χ x := by
    have h_ld_eq : wkpLineDerivL (Ω := H) 0 e₀ (du : Wkp volume H 2 1) =
        wkpLineDerivL (Ω := H) 0 v (du₀ : Wkp volume H 2 1) := by
      rw [show (du : Wkp volume H 2 1) = wkpLineDerivL (Ω := H) 1 v u from Wkp.firstOrder_zero _,
        show (du₀ : Wkp volume H 2 1) = wkpLineDerivL (Ω := H) 1 e₀ u from Wkp.firstOrder_zero _,
        wkpLineDerivL_zero_comm e₀ v u]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ld du e₀, hgrad_ld du₀ v] with x hx1 hx2
    rw [hx1, h_ld_eq, ← hx2]
  have hc2 := hibp_tan du₀ ψ_χ
  have hc3 : ∫ x in (H : Set _), W1p.value du₀ x * ⟪v, W1p.gradient ψ_χ x⟫_ℝ =
      ∫ x in (H : Set _), ⟪e₀, W1p.gradient u1 x⟫_ℝ * W1p.value ψ_v x := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ld e₀, halfSpace_test_deriv_ae χ v] with x hx1 hx2
    rw [hx1, hx2]
  have hc4 := halfSpace_ibp_add u1 ψ_v e₀
  have htr0 : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u1 y *
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 ψ_v y = 0 := by
    rw [htr_u]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  rw [he0_fst, htr0, mul_zero] at hc4
  have hc5 : ∫ x in (H : Set _), W1p.value du x * ⟪e₀, W1p.gradient ψ_χ x⟫_ℝ =
      ∫ x in (H : Set _), ⟪v, W1p.gradient u1 x⟫_ℝ * W1p.value ψ_t x := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ld v, halfSpace_test_deriv_ae χ e₀] with x hx1 hx2
    rw [hx1, hx2]
  have hc6 := hibp_tan u1 ψ_t
  have hcomm_χ : (∂_{e₀} (∂_{v} χ) : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) =
      ∂_{v} (∂_{e₀} χ) :=
    TestFunction.lineDerivOp_comm χ e₀ v
  have hsum_eq : ∫ x in (H : Set _), W1p.value u1 x * ⟪e₀, W1p.gradient ψ_v x⟫_ℝ =
      ∫ x in (H : Set _), W1p.value u1 x * ⟪v, W1p.gradient ψ_t x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [halfSpace_test_deriv_fn_ae (∂_{v} χ) e₀,
      halfSpace_test_deriv_fn_ae (∂_{e₀} χ) v] with x hx1 hx2
    have hpt : (∂_{e₀} (∂_{v} χ) : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) x =
        (∂_{v} (∂_{e₀} χ) : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) x :=
      congrArg (fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) ↦ φ x) hcomm_χ
    change W1p.value u1 x * ⟪e₀, W1p.gradient ψ_v x⟫_ℝ =
      W1p.value u1 x * ⟪v, W1p.gradient ψ_t x⟫_ℝ
    rw [hx1, hx2, hpt]
  exact real_tangential_ibp_zero hgg_du hc1 hc2 hc3 hc4 hc5 hc6 hsum_eq

/-- Tangential weak derivatives preserve zero half-space Dirichlet trace on `W^{2,2}(H)`. -/
theorem wkpLineDerivL_tangential_mem_w1p0 (τ : E)
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) 1 (WithLp.toLp 2 ((0 : ℝ), τ)) u :
      W1p volume (normalHalfSpace (E := E) 0) 2) ∈
      w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let v : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  let du : W1p volume H 2 := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 v u)
  have hdu_eq : du = (wkpLineDerivL (Ω := H) 1 v u : W1p volume H 2) := Wkp.firstOrder_zero _
  suffices hdu_mem : du ∈ w1p0Submodule volume H 2 from hdu_eq ▸ hdu_mem
  rw [W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top 0 du]
  have hsurj : Function.Surjective
      (W1p.restrictL (p := 2) (mu := volume) (le_top : H ≤ ⊤)) :=
    fun q ↦ ⟨W1p.extendByReflectionL 0 q, W1p.restrictL_extendByReflectionL 0 q⟩
  have hdense : DenseRange fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) ↦
      W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :=
    hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top)
      (W1p.restrictL le_top).continuous
  let Ltr : W1p volume H 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 du)).comp
      (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0)
  have hLtr_eq : ∀ q : W1p volume H 2,
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 du y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 q y = Ltr q := fun q ↦ by
    simp only [Ltr, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
      RCLike.inner_apply, conj_trivial]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
  have horth_tr : ∀ ψ : W1p volume H 2,
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 du y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 ψ y = 0 := fun ψ ↦ by
    rw [hLtr_eq]
    refine hdense.induction_on ψ (isClosed_eq Ltr.continuous continuous_const) fun χ ↦ ?_
    rw [← hLtr_eq]
    exact halfSpace_tangential_trace_orth_test τ hu0 χ
  have hself := horth_tr du
  have hnorm0 : ‖W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 du‖ ^ 2 = 0 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine Eq.trans ?_ hself
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, sq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Mixed derivative swap on `H` for any `w ∈ W^{1,2}_0(Ω)` and any `q ∈ W^{1,2}(Ω)`:
`⟪∂_{ξ₁} w, ∂_{ξ₂} q⟫_{L²(Ω)} = ⟪∂_{ξ₂} w, ∂_{ξ₁} q⟫_{L²(Ω)}`. -/
private lemma open_inner_lineDeriv_swap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Opens F}
    {w : W1p volume Ω 2} (hw : w ∈ w1p0Submodule volume Ω 2)
    (q : W1p volume Ω 2) (ξ₁ ξ₂ : F) :
    ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 ξ₁ (w : Wkp volume Ω 2 1)),
      (innerSL ℝ ξ₂).compLpL 2 (volume.restrict (Ω : Set F)) (W1p.gradient q)⟫_ℝ =
    ⟪Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 ξ₂ (w : Wkp volume Ω 2 1)),
      (innerSL ℝ ξ₁).compLpL 2 (volume.restrict (Ω : Set F)) (W1p.gradient q)⟫_ℝ := by
  let μ := (volume : Measure F).restrict (Ω : Set F)
  let q₁ := (innerSL ℝ ξ₁).compLpL 2 μ (W1p.gradient q)
  let q₂ := (innerSL ℝ ξ₂).compLpL 2 μ (W1p.gradient q)
  let toWkp1 : W1p volume Ω 2 →L[ℝ] Wkp volume Ω 2 1 := ContinuousLinearMap.id ℝ (W1p volume Ω 2)
  let L₁ : W1p volume Ω 2 →L[ℝ] ℝ :=
    ((innerSL ℝ q₂).comp (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 0)).comp
      ((wkpLineDerivL (Ω := Ω) 0 ξ₁).comp toWkp1)
  let L₂ : W1p volume Ω 2 →L[ℝ] ℝ :=
    ((innerSL ℝ q₁).comp (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 0)).comp
      ((wkpLineDerivL (Ω := Ω) 0 ξ₂).comp toWkp1)
  have hsub : (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) ⊆ {z | L₁ z = L₂ z} :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq L₁.continuous L₂.continuous) fun χ ↦ by
      simp only [Set.mem_ofPred_eq, L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      let φ := W1p.ofTestFunctionₗ volume Ω 2 χ
      have hibp : ∀ (η₁ η₂ : F),
          ⟪(innerSL ℝ η₂).compLpL 2 μ (W1p.gradient q),
            Wkp.valueL 0 (wkpLineDerivL (Ω := Ω) 0 η₁ (toWkp1 φ))⟫_ℝ =
          -∫ x, (∂_{η₂} (∂_{η₁} χ) : 𝓓(Ω, ℝ)) x • W1p.value q x ∂volume := by
        intro η₁ η₂
        rw [Wkp.valueL_apply]
        have hφ_grad : (W1p.gradient φ : _ → _) =ᵐ[μ] _root_.gradient (χ : _ → ℝ) := by
          rw [show φ = W1p.ofTestFunctionₗ volume Ω 2 χ from rfl, W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae 2 χ
        have hld_ae : (Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 η₁ (toWkp1 φ)) :
            _ → ℝ) =ᵐ[μ] fun x ↦ (∂_{η₁} χ : 𝓓(Ω, ℝ)) x := by
          filter_upwards [wkpLineDerivL_zero_ae (Ω := Ω) η₁ (toWkp1 φ),
            hφ_grad] with x hx1 hx2
          have hdiff : DifferentiableAt ℝ (χ : _ → ℝ) x :=
            (χ.contDiff.differentiable (by simp)).differentiableAt
          have hg_eq : W1p.gradient (toWkp1 φ : W1p volume Ω 2) = W1p.gradient φ := rfl
          rw [Wkp.value_zero, hx1, hg_eq, hx2, TestFunction.lineDerivOp_apply,
            hdiff.lineDeriv_eq_fderiv, ← inner_gradient_left]
        have h1 : ⟪(innerSL ℝ η₂).compLpL 2 μ (W1p.gradient q),
              Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 η₁ (toWkp1 φ))⟫_ℝ =
            ∫ x, (∂_{η₁} χ : 𝓓(Ω, ℝ)) x • ⟪W1p.gradient q x, η₂⟫_ℝ ∂volume := by
          rw [L2.inner_def]
          have hcongr : ∫ x, ⟪((innerSL ℝ η₂).compLpL 2 μ (W1p.gradient q)) x,
                Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 η₁ (toWkp1 φ)) x⟫_ℝ ∂μ =
              ∫ x, (∂_{η₁} χ : 𝓓(Ω, ℝ)) x • ⟪W1p.gradient q x, η₂⟫_ℝ ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [(innerSL ℝ η₂).coeFn_compLpL (W1p.gradient q), hld_ae] with x hx1 hx2
            rw [hx1, hx2, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
              real_inner_comm]
          rw [hcongr]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((∂_{η₁} χ).tsupport_subset hm)]
        have hq_ld : HasWeakLineDerivOn volume Ω (W1p.value q)
            (fun x ↦ ⟪W1p.gradient q x, η₂⟫_ℝ) η₂ := by
          simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn q).hasWeakLineDerivOn η₂
        have h2 := hq_ld.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{η₁} χ)
        simp_rw [← TestFunction.lineDerivOp_apply] at h2
        linarith [h1, h2]
      change ⟪q₂, Wkp.valueL 0 (wkpLineDerivL (Ω := Ω) 0 ξ₁ (toWkp1 φ))⟫_ℝ =
        ⟪q₁, Wkp.valueL 0 (wkpLineDerivL (Ω := Ω) 0 ξ₂ (toWkp1 φ))⟫_ℝ
      dsimp only [q₁, q₂]
      rw [hibp ξ₁ ξ₂, hibp ξ₂ ξ₁, TestFunction.lineDerivOp_comm χ ξ₁ ξ₂]
  have heq := hsub hw
  simp only [Set.mem_ofPred_eq, L₁, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at heq
  dsimp only [q₁, q₂, toWkp1, ContinuousLinearMap.id_apply] at heq
  rw [Wkp.valueL_apply, Wkp.valueL_apply] at heq
  exact (real_inner_comm _ _).trans (heq.trans (real_inner_comm _ _))

/-- Normal component cancellation on `H`: for `u₀ ∈ W^{2,2}(H)` with zero Dirichlet trace and any
`q ∈ W^{1,2}(H)`, `⟪Δ_H u₀, ∂_{e none} q⟫ = ⟪∇_H (∂_{e none} u₀), ∇_H q⟫`. -/
theorem halfSpace_inner_laplacian_normal_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    (hu₀ : Wkp.firstOrder 1 u₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (q : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e := halfSpaceBasis b
    ⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
        (wkpLineDerivL (Ω := H) 1 (e o) u₀)),
      (innerSL ℝ (e none)).compLpL 2 μH (W1p.gradient q)⟫_ℝ =
      ⟪W1p.gradient (Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e none) u₀)),
        W1p.gradient q⟫_ℝ := by
  intro H μH e
  let du₀ : W1p volume H 2 :=
    Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e none) u₀)
  have hdu₀_eq : (du₀ : Wkp volume H 2 1) = wkpLineDerivL (Ω := H) 1 (e none) u₀ :=
    Wkp.firstOrder_zero _
  have hrhs : ⟪W1p.gradient du₀, W1p.gradient q⟫_ℝ =
      ∑ o : Option ι, ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
          (wkpLineDerivL (Ω := H) 1 (e none) u₀)),
        (innerSL ℝ (e o)).compLpL 2 μH (W1p.gradient q)⟫_ℝ := by
    let g₁ : Lp (WithLp 2 (ℝ × E)) 2 μH := W1p.gradient du₀
    let g₂ : Lp (WithLp 2 (ℝ × E)) 2 μH := W1p.gradient q
    have hpt : ∀ x, ⟪g₁ x, g₂ x⟫_ℝ = ∑ o : Option ι, ⟪g₁ x, e o⟫_ℝ * ⟪g₂ x, e o⟫_ℝ := fun x ↦ by
      conv_lhs => rw [← e.sum_repr (g₁ x)]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, e.repr_apply_apply,
        real_inner_comm (e o) (g₁ x), real_inner_comm (e o) (g₂ x)]
    have hterm : ∀ o : Option ι,
        ⟪Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
            (wkpLineDerivL (Ω := H) 1 (e none) u₀)),
          (innerSL ℝ (e o)).compLpL 2 μH g₂⟫_ℝ =
        ∫ x, ⟪g₁ x, e o⟫_ℝ * ⟪g₂ x, e o⟫_ℝ ∂μH := fun o ↦ by
      rw [L2.inner_def]
      have hdu_ld := wkpLineDerivL_zero_ae (Ω := H) (e o) (du₀ : Wkp volume H 2 1)
      rw [hdu₀_eq] at hdu_ld
      refine integral_congr_ae ?_
      filter_upwards [hdu_ld, (innerSL ℝ (e o)).coeFn_compLpL g₂] with x hx1 hx2
      rw [Wkp.value_zero, hx1, ← hdu₀_eq, hx2, innerSL_apply_apply, RCLike.inner_apply,
        conj_trivial, real_inner_comm (e o) (g₂ x), mul_comm]
    have hint : ∀ o : Option ι, Integrable (fun x ↦ ⟪g₁ x, e o⟫_ℝ * ⟪g₂ x, e o⟫_ℝ) μH := fun o ↦
      (((Lp.memLp ((innerSL ℝ (e o)).compLpL 2 μH g₁)).integrable_mul
        (Lp.memLp ((innerSL ℝ (e o)).compLpL 2 μH g₂)))).congr <| by
        filter_upwards [(innerSL ℝ (e o)).coeFn_compLpL g₁,
          (innerSL ℝ (e o)).coeFn_compLpL g₂] with x hx1 hx2
        rw [Pi.mul_apply, hx1, hx2, innerSL_apply_apply, innerSL_apply_apply,
          real_inner_comm (e o) (g₁ x), real_inner_comm (e o) (g₂ x)]
    rw [L2.inner_def, integral_congr_ae (Eventually.of_forall hpt),
      integral_finsetSum Finset.univ fun o _ ↦ hint o]
    exact Finset.sum_congr rfl fun o _ ↦ (hterm o).symm
  rw [sum_inner, hrhs]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  cases o with
  | none => rfl
  | some i =>
    have hei : e (some i) = WithLp.toLp 2 ((0 : ℝ), b i) := halfSpaceBasis_some b i
    let wi : W1p volume H 2 :=
      Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e (some i)) u₀)
    have hwi_eq : (wi : Wkp volume H 2 1) = wkpLineDerivL (Ω := H) 1 (e (some i)) u₀ :=
      Wkp.firstOrder_zero _
    have hmem : wi ∈ w1p0Submodule volume H 2 := by
      have hm := wkpLineDerivL_tangential_mem_w1p0 (b i) hu₀
      dsimp only [wi, H]
      rw [Wkp.firstOrder_zero, hei]
      exact hm
    rw [← hwi_eq, open_inner_lineDeriv_swap hmem q (e (some i)) (e none), hwi_eq,
      wkpLineDerivL_zero_comm (e none) (e (some i)) u₀]

/-- **Half-space Stokes pressure commutator identity** (general `q ∈ W^{1,2}(H)`): for
`u = (u₀, u') ∈ H² ∩ H¹₀(H; ℝ × E)`, the normal component `u₀` cancels identically from
`⟪Δ_H u - ∇_H(div_H u), ∇_H q⟫`:
`⟪Δ_H u₀, ∂_t q⟫ + ∑_i ⟪Δ_H(u'_i), ∂_{b_i} q⟫ - ⟪∇_H(∂_t u₀ + ∑_i ∂_{b_i}(u'_i)), ∇_H q⟫`
`= ∑_i ⟪Δ_H(u'_i), ∂_{b_i} q⟫ - ⟪∇_H(∑_i ∂_{b_i}(u'_i)), ∇_H q⟫`,
where `∑_i ∂_{b_i}(u'_i) ∈ W^{1,2}_0(H)`. -/
theorem halfSpace_inner_divGradSubLaplacian_gradient_eq
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    {u' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    (hu₀ : Wkp.firstOrder 1 u₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hu' : ∀ i : ι, Wkp.firstOrder 1 (u' i) ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (q : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e := halfSpaceBasis b
    let du₀ : W1p volume H 2 :=
      Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e none) u₀)
    let div_tan : W1p volume H 2 :=
      ∑ i : ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e (some i)) (u' i))
    (div_tan ∈ w1p0Submodule volume H 2) ∧
    (⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
          (wkpLineDerivL (Ω := H) 1 (e o) u₀)),
        (innerSL ℝ (e none)).compLpL 2 μH (W1p.gradient q)⟫_ℝ +
      ∑ i : ι, ⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
            (wkpLineDerivL (Ω := H) 1 (e o) (u' i))),
          (innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient q)⟫_ℝ -
      ⟪W1p.gradient (du₀ + div_tan), W1p.gradient q⟫_ℝ =
      (∑ i : ι, ⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
            (wkpLineDerivL (Ω := H) 1 (e o) (u' i))),
          (innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient q)⟫_ℝ) -
        ⟪W1p.gradient div_tan, W1p.gradient q⟫_ℝ) := by
  intro H μH e du₀ div_tan
  refine ⟨Submodule.sum_mem _ fun i _ ↦ ?_, ?_⟩
  · have hm := wkpLineDerivL_tangential_mem_w1p0 (b i) (hu' i)
    dsimp only [H]
    rw [Wkp.firstOrder_zero, halfSpaceBasis_some b i]
    exact hm
  · have hgrad_add : W1p.gradient (du₀ + div_tan) =
        W1p.gradient du₀ + W1p.gradient div_tan := by
      rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
    rw [halfSpace_inner_laplacian_normal_eq b hu₀ q, hgrad_add, inner_add_left]
    ring

/-- **Half-space Stokes pressure commutator identity for weakly harmonic `q`** (and general
`w ∈ (W^{1,2}_0(H))ᗮ` up to the `L²` scalar pairing): when `⟪∇_H ψ, ∇_H q⟫ = 0` for all
`ψ ∈ W^{1,2}_0(H)`, the half-space Stokes pairing reduces purely to `∑_i ⟪Δ_H(u'_i), ∂_{b_i} q⟫`
and satisfies the sharp `1 / √2` bound. -/
theorem halfSpace_inner_divGradSubLaplacian_gradient_eq_of_harmonic
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    {u' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 2}
    (hu₀ : Wkp.firstOrder 1 u₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    (hu' : ∀ i : ι, Wkp.firstOrder 1 (u' i) ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2)
    {q : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    (hq : ∀ ψ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2,
      ⟪W1p.gradient ψ, W1p.gradient q⟫_ℝ = 0) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let μH := (volume : Measure (WithLp 2 (ℝ × E))).restrict (H : Set _)
    let e := halfSpaceBasis b
    let du₀ : W1p volume H 2 :=
      Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e none) u₀)
    let div_tan : W1p volume H 2 :=
      ∑ i : ι, Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e (some i)) (u' i))
    ⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
          (wkpLineDerivL (Ω := H) 1 (e o) u₀)),
        (innerSL ℝ (e none)).compLpL 2 μH (W1p.gradient q)⟫_ℝ +
      ∑ i : ι, ⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
            (wkpLineDerivL (Ω := H) 1 (e o) (u' i))),
          (innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient q)⟫_ℝ -
      ⟪W1p.gradient (du₀ + div_tan), W1p.gradient q⟫_ℝ =
      ∑ i : ι, ⟪∑ o : Option ι, Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e o)
            (wkpLineDerivL (Ω := H) 1 (e o) (u' i))),
          (innerSL ℝ (e (some i))).compLpL 2 μH (W1p.gradient q)⟫_ℝ := by
  intro H μH e du₀ div_tan
  obtain ⟨hmem, heq⟩ := halfSpace_inner_divGradSubLaplacian_gradient_eq b hu₀ hu' q
  rw [heq, hq div_tan hmem, sub_zero]

end HalfSpaceStokesCommutator

/-! ### Section 3: Normal-Aligned Small-Slope $C^k$ Boundary Charts -/

section NormalAlignedSmallSlopeChart

private def reflectUnitEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u e : F) : F ≃ₗᵢ[ℝ] F := by
  by_cases h : u = e
  · exact LinearIsometryEquiv.refl ℝ F
  · let w : F := u - e
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    let f : F →ₗ[ℝ] F :=
      { toFun := fun x ↦ x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
        map_add' := fun _ _ ↦ by simp only [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun _ _ ↦ by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]; ring_nf }
    have hinv : ∀ x : F, f (f x) = x := fun x ↦ by
      change (x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w) -
          (2 * ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ / ‖w‖ ^ 2) • w = x
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        show 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) by field_simp [hw_ne]; ring,
        neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : F, ‖f x‖ = ‖x‖ := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      change ⟪x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = ⟪x, x⟫_ℝ
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq x,
        real_inner_self_eq_norm_sq w, real_inner_comm x w]
      simp only [conj_trivial]; field_simp [hw_ne]; ring
    exact { toLinearEquiv := LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
            norm_map' := hnorm }

private lemma reflectUnitEquiv_apply_left {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u e : F} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    reflectUnitEquiv u e u = e := by
  unfold reflectUnitEquiv; split_ifs with h
  · simp [h]
  · let w : F := u - e
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    have hww : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, he, real_inner_comm e u]; ring
    have hwu : ⟪w, u⟫_ℝ = 1 - ⟪u, e⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm e u]; ring
    have hden : 1 - ⟪u, e⟫_ℝ ≠ 0 := by linarith
    change u - (2 * ⟪w, u⟫_ℝ / ‖w‖ ^ 2) • (u - e) = e
    rw [show 2 * ⟪w, u⟫_ℝ / ‖w‖ ^ 2 = 1 by rw [hww, hwu]; field_simp [hden], one_smul,
      sub_sub_cancel]

private lemma euclideanSplitEquiv_single_last {d : ℕ} (hd : 0 < d) :
    euclideanSplitEquiv hd (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)) =
      WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ (PiLp.ext fun j ↦ ?_)
  · simp [fst_euclideanSplitEquiv, verticalCoord_apply_of_pos hd]
  · change ((euclideanSplitEquiv hd
        (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ))).snd) j =
      (0 : EuclideanSpace ℝ (Fin (d - 1))) j
    rw [snd_euclideanSplitEquiv, tangentialCoord_apply]
    simp only [PiLp.zero_apply, EuclideanSpace.single, PiLp.single_apply]
    split_ifs with h
    · exact absurd (congrArg Fin.val h) (by dsimp; omega)
    · rfl

/-- **Normal-aligned small-slope $C^k$ boundary chart**: at any boundary point `x₀ ∈ ∂Ω` of a
bounded $C^{k,\gamma}$ domain ($k \ge 2$) and for any prescribed slope tolerance `η_s > 0`, there
exist an affine isometry `e : ℝ^d ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ^{d-1})` centered at `x₀`, a global
$C^k$ profile `ψ_loc : ℝ^{d-1} → ℝ` with `ψ_loc 0 = 0`, `∇ ψ_loc 0 = 0`, and global slope bound
`∀ y, ‖∇ ψ_loc y‖ ≤ η_s`, together with cylinder radii `h_c, r_c > 0`, Lipschitz constant `K`,
and global derivative bound `L_fl` such that `Ω.IsLipschitzChartWith K e ψ_loc h_c r_c`. -/
theorem exists_normalAligned_smallSlope_chart {d k : ℕ} {γ : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {η_s : ℝ} (hη_s : 0 < η_s) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let b : OrthonormalBasis (Fin (d - 1)) ℝ E := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
      (ψ_loc : E → ℝ) (h_c r_c L_fl : ℝ) (K : ℝ≥0),
      e x₀ = 0 ∧ 0 < h_c ∧ 0 < r_c ∧ 0 ≤ L_fl ∧
      ψ_loc 0 = 0 ∧ _root_.gradient ψ_loc 0 = 0 ∧
      ContDiff ℝ (k : ℕ) ψ_loc ∧
      LipschitzWith K ψ_loc ∧
      (∀ y : E, ‖_root_.gradient ψ_loc y‖ ≤ η_s) ∧
      (∀ m, 1 ≤ m → m ≤ k → ∀ y : E, ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ L_fl) ∧
      IsBoundedContDiffVec b (k - 1) (fun y ↦ _root_.gradient ψ_loc y) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K e ψ_loc h_c r_c := by
  intro E b
  let F := EuclideanSpace ℝ (Fin d)
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨_, _, _, r₀, M₀, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM₀, _, hcharts⟩
  obtain ⟨C, hcent, h0_prof, hcd_prof, _, _, hmatch⟩ := hcharts x₀ hx₀
  have hk_ne : ((k : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  let g₀ : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ F (-C.center)).trans
      (C.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)
  have hg₀_x₀ : g₀ x₀ = 0 := by
    change euclideanSplitEquiv hd (C.rotation ((-C.center) +ᵥ x₀)) = 0
    rw [hcent, vadd_eq_add, neg_add_cancel, map_zero, map_zero]
  let f : F → ℝ := fun x ↦ (g₀ x).fst - C.profile (g₀ x).snd
  have hf_cd : ContDiff ℝ (k : ℕ) f := by
    have hg₀_cd : ContDiff ℝ (k : ℕ) (⇑g₀) := (contDiff_affineIsometryEquiv g₀).of_le (by simp)
    exact ((WithLp.fstL 2 ℝ ℝ E).contDiff.comp hg₀_cd).sub
      (hcd_prof.comp ((WithLp.sndL 2 ℝ ℝ E).contDiff.comp hg₀_cd))
  have hf_x₀ : f x₀ = 0 := by simp [f, hg₀_x₀, h0_prof]
  have hf_mem_iff : ∀ {x : F}, g₀ x ∈ normalCylinder ((2 * M₀ + 2) * r₀) r₀ →
      (x ∈ (Ω : Set F) ↔ 0 < f x) := fun {x} hcyl ↦ by
    have hsplit : (euclideanSplitEquiv hd).symm (g₀ x) = C.toCoord x := by
      change (euclideanSplitEquiv hd).symm
        (euclideanSplitEquiv hd (C.rotation ((-C.center) +ᵥ x))) = C.toCoord x
      rw [(euclideanSplitEquiv hd).symm_apply_apply, BoundaryGraphChart.toCoord_apply, vadd_eq_add]
      congr 1; ext j; simp [sub_eq_add_neg, add_comm]
    have hy_cyl : C.toCoord x ∈ boundaryCylinder d r₀ M₀ := by
      rw [← hsplit, mem_boundaryCylinder]
      rw [mem_normalCylinder] at hcyl
      simp only [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin hd, abs_lt]
      exact ⟨hcyl.2.2, hcyl.1, hcyl.2.1⟩
    have hmem : C.toCoord x ∈ C.toCoord '' (Ω : Set F) ∩ boundaryCylinder d r₀ M₀ ↔
        C.toCoord x ∈ {v | v ∈ boundaryCylinder d r₀ M₀ ∧
          C.profile (tangentialCoord v) < verticalCoord v} := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
    have htc_inj : Function.Injective C.toCoord := fun a b' hab ↦ by
      rw [← C.fromCoord_toCoord a, ← C.fromCoord_toCoord b', hab]
    have hΩ_iff : x ∈ (Ω : Set F) ↔ C.profile (g₀ x).snd < (g₀ x).fst := by
      rw [← htc_inj.mem_set_image]
      have h2 : C.toCoord x ∈ C.toCoord '' (Ω : Set F) ↔
          C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) :=
        ⟨fun hyΩ ↦ (hmem.mp ⟨hyΩ, hy_cyl⟩).2, fun hlt ↦ (hmem.mpr ⟨hy_cyl, hlt⟩).1⟩
      rw [h2, ← hsplit]
      simp only [euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin hd]
    change x ∈ (Ω : Set F) ↔ 0 < (g₀ x).fst - C.profile (g₀ x).snd
    rw [hΩ_iff, sub_pos]
  let v : F := _root_.gradient f x₀
  have hv_pos : 0 < ‖v‖ := by
    let w₁ : F := g₀.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]; simp
    have hray : ∀ t : ℝ, f (x₀ + t • w₁) = t := fun t ↦ by
      have hg_ray : g₀ (x₀ + t • w₁) = WithLp.toLp 2 (t, (0 : E)) := by
        apply g₀.symm.injective
        rw [g₀.symm_apply_apply]
        have h0 : g₀.symm 0 = x₀ := by rw [← hg₀_x₀, g₀.symm_apply_apply]
        have hvadd : WithLp.toLp 2 (t, (0 : E)) =
            t • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +ᵥ (0 : WithLp 2 (ℝ × E)) := by
          apply WithLp.ofLp_injective 2; ext <;> simp
        rw [hvadd, AffineIsometryEquiv.map_vadd, map_smul, h0, vadd_eq_add, add_comm]
      simp [f, hg_ray, h0_prof]
    have hdf : DifferentiableAt ℝ f x₀ :=
      (hf_cd.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).differentiableAt
    have hd1 : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • w₁)) (fderiv ℝ f x₀ w₁) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ x₀ + t • w₁) w₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w₁).const_add x₀
      have hdf' : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • w₁) := by
        simpa using hdf.hasFDerivAt
      exact hdf'.comp_hasDerivAt (0 : ℝ) hc
    have hd2 : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • w₁)) 1 0 := by
      simp_rw [hray]; exact hasDerivAt_id (0 : ℝ)
    have hval : ⟪v, w₁⟫_ℝ = 1 := by
      rw [inner_gradient_left]; exact hd1.unique hd2
    have hle : (1 : ℝ) ≤ ‖v‖ := by
      calc (1 : ℝ) = |⟪v, w₁⟫_ℝ| := by rw [hval, abs_one]
        _ ≤ ‖v‖ * ‖w₁‖ := abs_real_inner_le_norm v w₁
        _ = ‖v‖ := by rw [hw₁_norm, mul_one]
    exact zero_lt_one.trans_le hle
  let e₀ : F := EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simp [e₀, EuclideanSpace.single]
  let u₀ : F := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  let L_iso : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    (reflectUnitEquiv u₀ e₀).trans (euclideanSplitEquiv hd)
  have hL_u₀ : L_iso u₀ = WithLp.toLp 2 (1, (0 : E)) := by
    change euclideanSplitEquiv hd (reflectUnitEquiv u₀ e₀ u₀) = _
    rw [reflectUnitEquiv_apply_left hu₀_norm he₀_norm, euclideanSplitEquiv_single_last]
  let e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.constVAdd ℝ F (-x₀)).trans L_iso.toAffineIsometryEquiv
  have hex₀ : e x₀ = 0 := by simp [e]
  have he_symm_zero : e.symm 0 = x₀ := by rw [← hex₀, e.symm_apply_apply]
  have he_symm_form : (⇑e.symm : WithLp 2 (ℝ × E) → F) = fun w ↦ L_iso.symm w + x₀ :=
    funext fun w ↦ e.symm_apply_eq.2 (by simp [e, add_comm])
  let g : WithLp 2 (ℝ × E) → ℝ := fun z ↦ f (e.symm z)
  have hg_cd : ContDiff ℝ (k : ℕ) g :=
    hf_cd.comp ((contDiff_affineIsometryEquiv e.symm).of_le (by simp))
  have hg0 : g 0 = 0 := by simp [g, he_symm_zero, hf_x₀]
  have hg_fderiv0 : ∀ w : WithLp 2 (ℝ × E), fderiv ℝ g 0 w = ‖v‖ * w.fst := fun w ↦ by
    have hf0 : HasFDerivAt f (fderiv ℝ f x₀) (e.symm 0) := by
      rw [he_symm_zero]
      exact (hf_cd.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).differentiableAt
        |>.hasFDerivAt
    have he0 : HasFDerivAt e.symm (L_iso.symm : WithLp 2 (ℝ × E) →L[ℝ] F) 0 := by
      rw [he_symm_form]; exact L_iso.symm.toContinuousLinearMap.hasFDerivAt.add_const x₀
    change (fderiv ℝ (f ∘ ⇑e.symm) 0) w = ‖v‖ * w.fst
    rw [(hf0.comp 0 he0).fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
    change ⟪v, L_iso.symm w⟫_ℝ = ‖v‖ * w.fst
    conv_lhs => rw [show v = ‖v‖ • u₀ by simp [u₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
    rw [inner_smul_left, conj_trivial, ← L_iso.inner_map_map u₀ (L_iso.symm w),
      L_iso.apply_symm_apply, hL_u₀, WithLp.prod_inner_apply]
    simp only [inner_zero_left, add_zero, RCLike.inner_apply, conj_trivial, mul_one]; rfl
  let swapL : (E × ℝ) →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearEquiv.prodComm ℝ E ℝ).toContinuousLinearMap
  let gp : E × ℝ → ℝ := fun p ↦ g (swapL p)
  have hgp_cd : ContDiff ℝ (k : ℕ) gp := hg_cd.comp swapL.contDiff
  have hgp0 : gp (0, 0) = 0 := by
    change g (WithLp.toLp 2 ((0 : ℝ), (0 : E))) = 0
    rw [show WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 from WithLp.ofLp_injective 2 rfl, hg0]
  have hgp_fderiv0 : ∀ p : E × ℝ, fderiv ℝ gp (0, 0) p = ‖v‖ * p.2 := fun p ↦ by
    have hg0_at : HasFDerivAt g (fderiv ℝ g 0) (swapL (0, 0)) := by
      have hsw0 : swapL (0, 0) = 0 := by apply WithLp.ofLp_injective 2; rfl
      rw [hsw0]
      exact (hg_cd.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).differentiableAt
        |>.hasFDerivAt
    change (fderiv ℝ (g ∘ ⇑swapL) (0, 0)) p = ‖v‖ * p.2
    rw [(hg0_at.comp (0, 0) swapL.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hg_fderiv0]
    rfl
  have hinv_inr : (fderiv ℝ gp (0, 0) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    let eqv : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap
          ((‖v‖ : ℝ) • LinearMap.id) ((‖v‖⁻¹ : ℝ) • LinearMap.id)
          (LinearMap.ext fun t ↦ by
            simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
            rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul])
          (LinearMap.ext fun t ↦ by
            simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul])
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    refine ⟨eqv, ?_⟩
    exact ContinuousLinearMap.ext fun t ↦ by
      change (‖v‖ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) t = (fderiv ℝ gp (0, 0)) (0, t)
      rw [hgp_fderiv0, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  obtain ⟨U_imp, hU_imp_open, h0_U_imp, hψ_imp_cdOn⟩ :=
    hgp_cd.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (mem_univ (0, 0))
      hk_ne hinv_inr
  let hgp_at : ContDiffAt ℝ (k : ℕ) gp (0, 0) :=
    hgp_cd.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (mem_univ (0, 0)))
  let ψ_imp : E → ℝ := hgp_at.implicitFunction hk_ne hinv_inr
  have hψ_imp0 : ψ_imp 0 = 0 := hgp_at.implicitFunction_apply_self hk_ne hinv_inr
  have hψ_imp_fderiv0 : fderiv ℝ ψ_imp 0 = 0 := by
    have hsf := hgp_at.hasStrictFDerivAt_implicitFunction hk_ne hinv_inr
    rw [hsf.hasFDerivAt.fderiv]
    ext dy
    have hinl0 : (fderiv ℝ gp (0, 0) ∘L ContinuousLinearMap.inl ℝ E ℝ) dy = 0 := by
      simp [hgp_fderiv0]
    simp [hinl0]
  have hev_imp : ∀ᶠ y in 𝓝 (0 : E), gp (y, ψ_imp y) = 0 := by
    simpa only [hgp0] using hgp_at.eventually_apply_implicitFunction hk_ne hinv_inr
  have hg0_e_cont : Continuous fun z : WithLp 2 (ℝ × E) ↦ g₀ (e.symm z) :=
    g₀.continuous.comp e.symm.continuous
  have hg0_e_zero : g₀ (e.symm 0) = 0 := by rw [he_symm_zero, hg₀_x₀]
  have hcyl_nhds : (fun z : WithLp 2 (ℝ × E) ↦ g₀ (e.symm z)) ⁻¹'
      normalCylinder ((2 * M₀ + 2) * r₀) r₀ ∈ 𝓝 (0 : WithLp 2 (ℝ × E)) := by
    refine hg0_e_cont.continuousAt.preimage_mem_nhds ?_
    refine (isOpen_normalCylinder (E := E) ((2 * M₀ + 2) * r₀) r₀).mem_nhds ?_
    rw [hg0_e_zero, mem_normalCylinder]
    exact ⟨by change -((2 * M₀ + 2) * r₀) < (0 : ℝ); nlinarith,
      by change (0 : ℝ) < (2 * M₀ + 2) * r₀; positivity, by simpa using hr₀⟩
  let δ : ℝ := ‖v‖ / 2
  have hδ : 0 < δ := half_pos hv_pos
  have hDg_cont : ContinuousAt (fderiv ℝ g) 0 :=
    (hg_cd.continuous_fderiv (by exact_mod_cast (show k ≠ 0 by omega))).continuousAt
  have hball_nhds : ((fun z : WithLp 2 (ℝ × E) ↦ g₀ (e.symm z)) ⁻¹'
        normalCylinder ((2 * M₀ + 2) * r₀) r₀) ∩
      {z | ‖fderiv ℝ g z - fderiv ℝ g 0‖ < δ} ∈ 𝓝 (0 : WithLp 2 (ℝ × E)) :=
    Filter.inter_mem hcyl_nhds
      ((hDg_cont.sub continuousAt_const).norm.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by simpa using hδ)))
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  let h_c : ℝ := ρ / 4
  have hh_c : 0 < h_c := by positivity
  have hψ_contAt0 : ContinuousAt ψ_imp 0 :=
    (hψ_imp_cdOn.continuousOn.continuousAt (hU_imp_open.mem_nhds h0_U_imp))
  have hy_nhds : U_imp ∩ {y : E | gp (y, ψ_imp y) = 0} ∩
      {y : E | |ψ_imp y| < h_c} ∩ ball (0 : E) (ρ / 8) ∈ 𝓝 (0 : E) := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (hU_imp_open.mem_nhds h0_U_imp) hev_imp) ?_) (ball_mem_nhds 0 (by positivity))
    exact hψ_contAt0.abs.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [hψ_imp0, hh_c]))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hy_nhds
  have hcyl_ball : ∀ t ∈ Icc (-h_c) h_c, ∀ y ∈ ball (0 : E) r₁,
      WithLp.toLp 2 (t, y) ∈ ball (0 : WithLp 2 (ℝ × E)) ρ := fun t ht y hy ↦ by
    have hy8 : y ∈ ball (0 : E) (ρ / 8) := (hr₁_sub hy).2
    rw [mem_ball, dist_zero_right] at hy8 ⊢; dsimp only [h_c] at ht
    have hsq : ‖WithLp.toLp 2 (t, y)‖ ^ 2 < ρ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
      nlinarith [abs_le.mpr ht, sq_nonneg |t|, sq_nonneg ‖y‖, abs_nonneg t, norm_nonneg y]
    nlinarith [norm_nonneg (WithLp.toLp 2 (t, y))]
  let inlL : ℝ →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)
  have hline : ∀ (y : E) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, (0 : E))) t := fun y t ↦ by
    have h1 := (inlL.hasFDerivAt (x := t)).add_const (WithLp.toLp 2 ((0 : ℝ), y))
    have h2 : (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) =
        fun s ↦ inlL s + WithLp.toLp 2 ((0 : ℝ), y) := funext fun _ ↦ by
      apply WithLp.ofLp_injective 2; ext <;> simp [inlL]
    have h3 : inlL (1 : ℝ) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
      apply WithLp.ofLp_injective 2; ext <;> simp [inlL]
    rw [h2, ← h3]; exact h1.hasDerivAt
  have hdt_ge : ∀ z ∈ ball (0 : WithLp 2 (ℝ × E)) ρ,
      δ ≤ fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) := fun z hz ↦ by
    have hnorm1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp
    have hdiff : |fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) - ‖v‖| ≤ δ := by
      rw [show fderiv ℝ g z (WithLp.toLp 2 (1, (0 : E))) - ‖v‖ =
          (fderiv ℝ g z - fderiv ℝ g 0) (WithLp.toLp 2 (1, (0 : E))) by simp [hg_fderiv0],
        ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [hnorm1, mul_one]; exact (hρ_sub hz).2.le)
    dsimp only [δ] at hdiff ⊢; linarith [(abs_le.mp hdiff).1]
  have hstrict : ∀ {y : E}, y ∈ ball (0 : E) r₁ →
      StrictMonoOn (fun t ↦ g (WithLp.toLp 2 (t, y))) (Icc (-h_c) h_c) := by
    intro y hy t₁ ht₁ t₂ ht₂ hlt
    have hg_diff : ∀ z, DifferentiableAt ℝ g z := fun z ↦
      (hg_cd.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).differentiableAt
    have hφ_deriv : ∀ t ∈ Icc (-h_c) h_c,
        HasDerivAt (fun s ↦ g (WithLp.toLp 2 (s, y)) - δ * s)
          (fderiv ℝ g (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) - δ) t := fun t _ ↦ by
      convert ((hg_diff _).hasFDerivAt.comp_hasDerivAt t (hline y t)).sub
        ((hasDerivAt_id t).const_mul δ) using 1
      · rfl
      · ring
    have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Icc (-h_c) h_c)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hφ_deriv t (interior_subset ht)).deriv]
        exact sub_nonneg.mpr (hdt_ge _ (hcyl_ball t (interior_subset ht) y hy)))
    linarith [hφ_mono ht₁ ht₂ hlt.le, mul_pos hδ (sub_pos.mpr hlt)]
  -- First extend `ψ_imp` smoothly to `ψ_ext : E → ℝ` agreeing on `ball 0 (r₁ / 2)`.
  obtain ⟨χ₀, hχ₀_cd, _, hχ₀_one, hχ₀_cpt, hχ₀_ts⟩ :=
    (isCompact_closedBall (0 : E) (r₁ / 2)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by linarith : r₁ / 2 < r₁))
  let ψ_ext : E → ℝ := fun y ↦ χ₀ y * ψ_imp y
  have hψ_ext_cd : ContDiff ℝ (k : ℕ) ψ_ext := by
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ ball (0 : E) r₁
    · exact ((hχ₀_cd.of_le (by simp)).contDiffAt).mul
        (hψ_imp_cdOn.contDiffAt (hU_imp_open.mem_nhds (hr₁_sub hy).1.1.1))
    · have hnot : y ∉ tsupport χ₀ := fun hm ↦ hy (hχ₀_ts hm)
      have hev0 : ψ_ext =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hnot] with z hz
        simp [ψ_ext, image_eq_zero_of_notMem_tsupport hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hψ_ext_eq : ∀ y ∈ ball (0 : E) (r₁ / 2), ψ_ext y = ψ_imp y := fun y hy ↦ by
    have h1 : χ₀ y = 1 := interior_subset (hχ₀_one (ball_subset_closedBall hy))
    simp [ψ_ext, h1]
  have hψ_ext_flat : ∀ i ≤ 1, iteratedFDeriv ℝ i ψ_ext 0 = 0 := by
    have hev : ψ_ext =ᶠ[𝓝 (0 : E)] ψ_imp := by
      filter_upwards [ball_mem_nhds (0 : E) (half_pos hr₁)] with y hy
      exact hψ_ext_eq y hy
    intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · ext m; simp [iteratedFDeriv_zero_apply, hψ_ext_eq 0 (mem_ball_self (half_pos hr₁)), hψ_imp0]
    · rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero, hev.fderiv_eq, hψ_imp_fderiv0]
  -- Rescale a second unit-ball cutoff by `ε > 0` to enforce `‖∇ ψ_loc y‖ ≤ η_s` globally!
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_ts⟩ :=
    (isCompact_closedBall (0 : E) (1 / 2)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hχ_ts_cb : tsupport χ ⊆ closedBall (0 : E) 1 := hχ_ts.trans ball_subset_closedBall
  obtain ⟨C_flat, hC_flat⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul
    (r := 1) (hχ_cd.of_le (by simp)) hχ_ts_cb (hψ_ext_cd.of_le (by norm_cast)) hψ_ext_flat
  let ε : ℝ := min (min 1 (r₁ / 2)) (η_s / (max C_flat 0 + 1))
  have hε_pos : 0 < ε :=
    lt_min (lt_min one_pos (half_pos hr₁)) (by positivity)
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ler₁ : ε ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_slope : C_flat * ε ≤ η_s := by
    have hle : ε ≤ η_s / (max C_flat 0 + 1) := min_le_right _ _
    have hpos : 0 < max C_flat 0 + 1 := by positivity
    calc C_flat * ε ≤ (max C_flat 0 + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C_flat 0]) hε_pos.le
      _ ≤ (max C_flat 0 + 1) * (η_s / (max C_flat 0 + 1)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = η_s := by field_simp
  let ψ_loc : E → ℝ := fun y ↦ χ (ε⁻¹ • (y - 0)) • ψ_ext y
  have hχ_scale_cd : ContDiff ℝ (k : ℕ) (fun y : E ↦ χ (ε⁻¹ • (y - 0))) :=
    (hχ_cd.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
  have hψ_cd : ContDiff ℝ (k : ℕ) ψ_loc := hχ_scale_cd.smul hψ_ext_cd
  have hψ_cpt : HasCompactSupport ψ_loc := by
    have hts : tsupport (fun y : E ↦ χ (ε⁻¹ • (y - 0))) ⊆ closedBall 0 ε := by
      refine (tsupport_comp_subset_preimage χ
        ((continuous_id.sub continuous_const).const_smul ε⁻¹)).trans fun y hy ↦ ?_
      have h1 : ‖ε⁻¹ • (y - 0)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hχ_ts_cb hy)
      rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hε_pos.le,
        inv_mul_le_iff₀ hε_pos, mul_one] at h1
      exact mem_closedBall_zero_iff.2 h1
    exact (isCompact_closedBall (0 : E) ε).of_isClosed_subset (isClosed_tsupport ψ_loc)
      ((tsupport_smul_subset_left _ ψ_ext).trans hts)
  have hψ_eq : ∀ y ∈ ball (0 : E) (ε / 2), ψ_loc y = ψ_imp y := fun y hy ↦ by
    have hmem : ε⁻¹ • (y - 0) ∈ closedBall (0 : E) (1 / 2) := by
      rw [mem_closedBall_zero_iff, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hε_pos.le]
      rw [mem_ball_zero_iff] at hy
      rw [inv_mul_le_iff₀ hε_pos]; linarith
    have hχ1 : χ (ε⁻¹ • (y - 0)) = 1 := interior_subset (hχ_one hmem)
    rw [sub_zero] at hχ1
    have hy_r₁ : y ∈ ball (0 : E) (r₁ / 2) := by
      rw [mem_ball_zero_iff] at hy ⊢; linarith
    simp [ψ_loc, hχ1, hψ_ext_eq y hy_r₁]
  have hψ0 : ψ_loc 0 = 0 := by rw [hψ_eq 0 (mem_ball_self (half_pos hε_pos)), hψ_imp0]
  have hψ_grad0 : _root_.gradient ψ_loc 0 = 0 := by
    have hev : ψ_loc =ᶠ[𝓝 (0 : E)] ψ_imp := by
      filter_upwards [ball_mem_nhds (0 : E) (half_pos hε_pos)] with y hy
      exact hψ_eq y hy
    simp [_root_.gradient, hev.fderiv_eq, hψ_imp_fderiv0]
  have hslope : ∀ y : E, ‖_root_.gradient ψ_loc y‖ ≤ η_s := fun y ↦ by
    rw [show ‖_root_.gradient ψ_loc y‖ = ‖fderiv ℝ ψ_loc y‖ from
      LinearIsometryEquiv.norm_map _ _, ← norm_iteratedFDeriv_one]
    exact (hC_flat ε hε_pos hε_le1 1 le_rfl y).trans hε_slope
  have hψ_bd_ex : ∀ m ≤ k, ∃ B : ℝ, ∀ y : E, ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ B :=
    fun m hm ↦
      (hψ_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).bounded_above_of_compact_support
        (hψ_cpt.iteratedFDeriv m)
  choose Bψ hBψ using hψ_bd_ex
  let Bψ' : ℕ → ℝ := fun m ↦ if hm : m ≤ k then max (Bψ m hm) 0 else 0
  have hBψ'_nn : ∀ m, 0 ≤ Bψ' m := fun m ↦ by dsimp only [Bψ']; split_ifs <;> simp
  let L_fl : ℝ := ∑ m ∈ Finset.range (k + 1), Bψ' m
  have hL_fl_nn : 0 ≤ L_fl := Finset.sum_nonneg fun m _ ↦ hBψ'_nn m
  have hψ_bd : ∀ m, 1 ≤ m → m ≤ k → ∀ y : E, ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ L_fl :=
    fun m _ hm2 y ↦ by
      have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
      calc ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ Bψ' m := by
            simpa only [Bψ', dite_eq_left hm2] using (hBψ m hm2 y).trans (le_max_left _ _)
        _ ≤ L_fl := Finset.single_le_sum (fun j _ ↦ hBψ'_nn j) hmem
  have hlip : LipschitzWith L_fl.toNNReal ψ_loc := by
    refine LipschitzWith.of_dist_le_mul fun a b' ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_fl hL_fl_nn]
    have hd_all : ∀ y, DifferentiableAt ℝ ψ_loc y := fun y ↦
      (hψ_cd.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).differentiableAt
    have hfd : ∀ y, ‖fderiv ℝ ψ_loc y‖ ≤ L_fl := fun y ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hψ_bd 1 le_rfl (by omega) y
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hd_all y) (fun y _ ↦ hfd y)
        (mem_univ b') (mem_univ a)
  have hgrad_bcd : IsBoundedContDiffVec b (k - 1) (fun y ↦ _root_.gradient ψ_loc y) :=
    (isBoundedContDiffVec_iff b (k - 1) _).2 fun i ↦ by
      have heq : (fun y ↦ ⟪_root_.gradient ψ_loc y, b i⟫_ℝ) =
          fun y ↦ fderiv ℝ ψ_loc y (b i) := funext fun y ↦ inner_gradient_left
      rw [heq]
      have hdw_cd : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) (fun y ↦ fderiv ℝ ψ_loc y (b i)) := by
        have h1 : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) (fderiv ℝ ψ_loc) :=
          hψ_cd.fderiv_right (m := ((k - 1 : ℕ) : ℕ∞)) (by norm_cast; omega)
        exact h1.clm_apply contDiff_const
      exact IsBoundedContDiff.of_hasCompactSupport hdw_cd (hψ_cpt.fderiv_apply (𝕜 := ℝ) (b i))
  have hchart_Ω : (Ω : Set F).IsLipschitzChartWith L_fl.toNNReal e ψ_loc h_c (ε / 2) := by
    rw [Set.isLipschitzChartWith_iff]
    refine ⟨hh_c, half_pos hε_pos, hψ0, hlip, fun z hz ↦ ?_⟩
    rw [mem_normalCylinder] at hz
    have hzsnd : z.snd ∈ ball (0 : E) (ε / 2) := mem_ball_zero_iff.2 hz.2.2
    have hzsnd_r₁ : z.snd ∈ ball (0 : E) r₁ := by
      rw [mem_ball_zero_iff] at hzsnd ⊢; linarith
    have ht_Icc : z.fst ∈ Icc (-h_c) h_c := ⟨hz.1.le, hz.2.1.le⟩
    have hz_ball : z ∈ ball (0 : WithLp 2 (ℝ × E)) ρ := by
      have hpair : WithLp.toLp 2 (z.fst, z.snd) = z := WithLp.ofLp_injective 2 rfl
      rw [← hpair]; exact hcyl_ball z.fst ht_Icc z.snd hzsnd_r₁
    have hcyl_g0 : g₀ (e.symm z) ∈ normalCylinder ((2 * M₀ + 2) * r₀) r₀ := (hρ_sub hz_ball).1
    rw [hψ_eq z.snd hzsnd, hf_mem_iff hcyl_g0]
    have hψ_Icc : ψ_imp z.snd ∈ Icc (-h_c) h_c := by
      have habs : |ψ_imp z.snd| < h_c := (hr₁_sub hzsnd_r₁).1.2
      exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
    have hg_ψ0 : g (WithLp.toLp 2 (ψ_imp z.snd, z.snd)) = 0 := (hr₁_sub hzsnd_r₁).1.1.2
    change 0 < g z ↔ ψ_imp z.snd < z.fst
    have hpair : z = WithLp.toLp 2 (z.fst, z.snd) := (WithLp.ofLp_injective 2 rfl).symm
    rw [hpair, ← hg_ψ0]
    exact (hstrict hzsnd_r₁).lt_iff_lt hψ_Icc ht_Icc
  exact ⟨e, ψ_loc, h_c, ε / 2, L_fl, L_fl.toNNReal, hex₀, hh_c, half_pos hε_pos, hL_fl_nn,
    hψ0, hψ_grad0, hψ_cd, hlip, hslope, hψ_bd, hgrad_bcd, hchart_Ω⟩

end NormalAlignedSmallSlopeChart

end TauCeti.PDE

