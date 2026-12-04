/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.CollarTransfer

import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartReflection
import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension

/-!
# Orthogonal Collar Integral Pullback Identities

This module proves the Dirichlet-form, volume-integral, and boundary-trace pullback identities
along an `OrthogonalCollarChart` `C`, transferring the shifted Robin weak formulation on a smooth
bounded convex domain `Ω₀` to the flat Euclidean upper half-space `halfSpaceD`.

## Main declarations

* `TauCeti.image_collar_pos_eq`: image of the upper collar cylinder under `C.Φ` equals
  `C.domNbhd ⊓ Ω₀`.
* `TauCeti.collar_fderiv_adjoint_inv_cancel`: `(DΦ(z))* (DΦ⁻¹(Φ(z)))* = id`.
* `TauCeti.collar_boundary_point_eq_zero_fst`: boundary points in `C.domNbhd` map to `{0} × E`.
* `TauCeti.collar_dirichlet_pullback`: Dirichlet form pullback to `PDE.energyFormH1 C.A 0 0`.
* `TauCeti.collar_value_pullback`: weighted volume integral pullback with Jacobian `C.jacExt`.
* `TauCeti.collar_trace_pullback`: boundary trace inner product pullback to `halfSpaceTraceD`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap Module
open scoped Topology ContDiff InnerProductSpace NNReal ENNReal Matrix Distributions Gradient

namespace TauCeti

section CollarPullbackGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Image of the upper collar cylinder under `C.Φ` equals `C.domNbhd ⊓ Ω₀`. -/
theorem image_collar_pos_eq
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) :
    C.Φ '' (((⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩ ⊓
        normalHalfSpace (E := E) 0 : Opens _) : Set _)) =
      ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) := by
  ext x; constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨C.hmaps_cyl hz1, (C.hmem_iff z hz1).2 ((mem_normalHalfSpace 0 z).1 hz2)⟩
  · intro ⟨hx1, hx2⟩
    refine ⟨C.invMap x, ⟨C.hmaps_inv_cyl hx1, (mem_normalHalfSpace 0 _).2
      ((C.hmem_iff _ (C.hmaps_inv_cyl hx1)).1 ?_)⟩, C.hrightInv hx1⟩
    change (fun z ↦ C.e.symm (collarMap C.φ z)) (C.invMap x) ∈ (Ω₀ : Set _)
    rwa [C.hrightInv hx1]

/-- Adjoint chain-rule cancellation `(DΦ(z))* ((DΦ⁻¹(Φ(z)))* v) = v` on the collar
cylinder. -/
theorem collar_fderiv_adjoint_inv_cancel
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ normalCylinder (2 * C.δ) (2 * C.δ)) (v : WithLp 2 (ℝ × E)) :
    (fderiv ℝ C.Φ z).adjoint ((fderiv ℝ C.invMap (C.Φ z)).adjoint v) = v := by
  have hU : IsOpen (normalCylinder (E := E) (2 * C.δ) (2 * C.δ)) := isOpen_normalCylinder _ _
  have hΦ_d : DifferentiableAt ℝ C.Φ z :=
    ((contDiffOn_collar_cyl C).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hinv_d : DifferentiableAt ℝ C.invMap (C.Φ z) :=
    (C.hΦ_inv_cd.contDiffAt (C.domNbhd.isOpen.mem_nhds (C.hmaps_cyl hz))).differentiableAt
      (by simp)
  have hcomp : HasFDerivAt (C.invMap ∘ C.Φ)
      ((fderiv ℝ C.invMap (C.Φ z)).comp (fderiv ℝ C.Φ z)) z :=
    hinv_d.hasFDerivAt.comp z hΦ_d.hasFDerivAt
  have hid : HasFDerivAt (C.invMap ∘ C.Φ) (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ C.hleftInv hw)
  have hEq : (fderiv ℝ C.invMap (C.Φ z)).comp (fderiv ℝ C.Φ z) =
      ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) := hcomp.unique hid
  have hadj := congrArg ContinuousLinearMap.adjoint hEq
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hadj
  exact congrArg (fun L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) ↦ L v) hadj

/-- Every boundary point `x ∈ frontier Ω₀ ∩ C.domNbhd` satisfies `(C.invMap x).fst = 0` and
equals the graph image `C.e.symm (normalGraphEmbedding C.φ (C.invMap x).snd)`. -/
theorem collar_boundary_point_eq_zero_fst
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {x : WithLp 2 (ℝ × E)}
    (hx_fr : x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hx_V : x ∈ (C.domNbhd : Set _)) :
    (C.invMap x).fst = 0 ∧
      x = C.e.symm (normalGraphEmbedding C.φ (C.invMap x).snd) := by
  set z := C.invMap x
  have hz_cyl : z ∈ normalCylinder (2 * C.δ) (2 * C.δ) := C.hmaps_inv_cyl hx_V
  have hΦz : C.Φ z = x := C.hrightInv hx_V
  have hx_not_Ω : x ∉ (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
    have h := hx_fr.2; rwa [Ω₀.isOpen.interior_eq] at h
  have hle0 : z.fst ≤ 0 := by
    by_contra hlt; push Not at hlt
    exact hx_not_Ω (hΦz ▸ (C.hmem_iff z hz_cyl).2 hlt)
  have hge0 : 0 ≤ z.fst := by
    by_contra hlt; push Not at hlt
    have hW_open : IsOpen ((C.domNbhd : Set _) ∩
        C.invMap ⁻¹' {w : WithLp 2 (ℝ × E) | w.fst < 0}) := by
      have hopen_neg : IsOpen {w : WithLp 2 (ℝ × E) | w.fst < 0} :=
        isOpen_lt (WithLp.fstL 2 ℝ ℝ E).continuous continuous_const
      exact C.hΦ_inv_cd.continuousOn.isOpen_inter_preimage C.domNbhd.isOpen hopen_neg
    have hx_W : x ∈ (C.domNbhd : Set _) ∩
        C.invMap ⁻¹' {w : WithLp 2 (ℝ × E) | w.fst < 0} := ⟨hx_V, hlt⟩
    obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.1 hx_fr.1 _ hW_open hx_W
    have hy_cyl : C.invMap y ∈ normalCylinder (2 * C.δ) (2 * C.δ) := C.hmaps_inv_cyl hyW.1
    have hy_pos : 0 < (C.invMap y).fst := (C.hmem_iff _ hy_cyl).1 (by
      change (fun w ↦ C.e.symm (collarMap C.φ w)) (C.invMap y) ∈ (Ω₀ : Set _)
      rwa [C.hrightInv hyW.1])
    exact absurd hy_pos (not_lt_of_ge (le_of_lt hyW.2))
  have hz0 : z.fst = 0 := le_antisymm hle0 hge0
  refine ⟨hz0, ?_⟩
  rw [← hΦz]; change C.e.symm (collarMap C.φ z) = C.e.symm (normalGraphEmbedding C.φ z.snd)
  congr 1; apply WithLp.ofLp_injective; apply Prod.ext
  · change (collarMap C.φ z).fst = (normalGraphEmbedding C.φ z.snd).fst
    rw [normalGraphEmbedding_fst, collarMap_fst, hz0, add_zero]
  · change (collarMap C.φ z).snd = (normalGraphEmbedding C.φ z.snd).snd
    rw [normalGraphEmbedding_snd, collarMap_snd, hz0, zero_smul, sub_zero]

end CollarPullbackGeometry

section CollarPullbackIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gradient of a smooth function vanishes outside its topological support. -/
private theorem gradient_eq_zero_of_notMem_tsupport
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {χ : X → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) {x : X} (hx : x ∉ tsupport χ) :
    ∇ χ x = 0 := by
  have hev : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hfd0 : HasFDerivAt χ (0 : X →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  have hfd : fderiv ℝ χ x = 0 := hfd0.fderiv
  have := hχ_cd
  simp [gradient, hfd]

/-- **Dirichlet-form pullback identity** along an orthogonal collar chart `C`:
`∫_{Ω₀} ⟪∇u, ∇(E_Ω v)⟫ = PDE.energyFormH1 C.A 0 0 u_D (χ • v)`. -/
theorem collar_dirichlet_pullback
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ r_cut : ℝ}
    (hr₂_cut : r₂ < r_cut) (hrcut : r_cut < C.δ)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ)
    {Mχ : ℝ} (hMχ0 : 0 ≤ Mχ)
    (hχ_bd : ∀ y, |χ y| ≤ Mχ) (hχ_grad : ∀ y, ‖∇ χ y‖ ≤ Mχ)
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    {E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2}
    (hE_grad : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.gradient (E_Ω v) x =
          (fderiv ℝ C.invMap x).adjoint (eSplit.symm (W1p.gradient
            (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v)
            (eSplit (C.invMap x))))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.gradient (E_Ω v) x = 0))
    {u : W1p volume Ω₀ 2} {u_D : W1p volume (halfSpaceD (E := E)) 2}
    (hu_eq : ∀ᵐ x ∂volume.restrict
        (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder r_cut r_cut,
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.value u_D x = W1p.value u (C.Φ (eSplit.symm x)))
    (v : W1p volume (halfSpaceD (E := E)) 2) :
    ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient u x, W1p.gradient (E_Ω v) x⟫_ℝ =
      PDE.energyFormH1 C.A 0 0 u_D
        (W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v) := by
  let U_cyl : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩
  let U_cut : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder r_cut r_cut, isOpen_normalCylinder _ _⟩
  let U_cut_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨(eSplit (E := E)).symm ⁻¹' (U_cut : Set _),
      U_cut.isOpen.preimage (eSplit (E := E)).symm.continuous⟩
  let w_v : W1p volume (halfSpaceD (E := E)) 2 :=
    W1p.contDiffSMul χ hχ_cd hMχ0 (fun y _ ↦ hχ_bd y) (fun y _ ↦ hχ_grad y) v
  have hcut_sub_δ : (U_cut : Set (WithLp 2 (ℝ × E))) ⊆ normalCylinder C.δ C.δ :=
    fun z hz ↦ by
      have hm := mem_normalCylinder.1 hz
      exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩
  have hcut_sub_cyl : (U_cut : Set (WithLp 2 (ℝ × E))) ⊆ (U_cyl : Set _) := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩
  have hleft : ∀ z ∈ (U_cyl : Set _), C.invMap (C.Φ z) = z := fun z hz ↦ C.hleftInv hz
  have hts_sub_cut : tsupport χ ⊆ (U_cut_D : Set _) := fun x hx ↦ by
    have ⟨h1, h2⟩ := hχ_tsupp hx
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  have hK_sub_V : C.Φ '' ((eSplit (E := E)).symm '' tsupport χ) ⊆ (C.domNbhd : Set _) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact C.hmaps_cyl (hcut_sub_cyl (hts_sub_cut hx))
  have hwv_grad0 : ∀ᵐ x ∂volume.restrict ((halfSpaceD (E := E) : Set _) \
      ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)),
      W1p.gradient w_v x = 0 := by
    have hsm := W1p.gradient_contDiffSMul_ae hχ_cd hMχ0 (fun y _ ↦ hχ_bd y)
      (fun y _ ↦ hχ_grad y) v
    filter_upwards [hsm.filter_mono (ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)),
      ae_restrict_mem ((halfSpaceD (E := E)).isOpen.measurableSet.diff
        (U_cut_D ⊓ halfSpaceD (E := E)).isOpen.measurableSet)] with x hx ⟨hxH, hx_not⟩
    have hx_not_ts : x ∉ tsupport χ := fun hm ↦ hx_not ⟨hts_sub_cut hm, hxH⟩
    rw [hx, image_eq_zero_of_notMem_tsupport hx_not_ts,
      gradient_eq_zero_of_notMem_tsupport hχ_cd hx_not_ts, smul_zero, zero_smul, add_zero]
  -- Step 1: Identify `∇u_D` a.e. on `U_cut_D ⊓ halfSpaceD`.
  have hpre_cut : ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) =
      (eSplit (E := E)).symm.toAffineIsometryEquiv ⁻¹'
        ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _) := by
    ext x
    change eSplit.symm x ∈ (U_cut : Set _) ∧ x ∈ (halfSpaceD (E := E) : Set _) ↔ _
    rw [coe_halfSpaceD_eq_preimage_normalHalfSpace]; rfl
  have hle_cut_cyl :
      U_cut ⊓ normalHalfSpace (E := E) 0 ≤ U_cyl ⊓ normalHalfSpace (E := E) 0 :=
    fun z ⟨hz1, hz2⟩ ↦ ⟨hcut_sub_cyl hz1, hz2⟩
  let u_pull_cyl : W1p volume (U_cyl ⊓ normalHalfSpace (E := E) 0) 2 :=
    w1pCompLOfCov C.hΦ_cov (W1p.restrictL (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) u)
  let u_pull_cut : W1p volume (U_cut_D ⊓ halfSpaceD (E := E)) 2 :=
    W1p.compAffineIsometryEquivL (eSplit (E := E)).symm.toAffineIsometryEquiv hpre_cut
      (W1p.restrictL hle_cut_cyl u_pull_cyl)
  have hmp_cut_symm : MeasurePreserving (eSplit (E := E)).symm
      (volume.restrict ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _))
      (volume.restrict ((U_cut ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _)) := by
    have hpre' : ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) =
        (eSplit (E := E)).symm ⁻¹' ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _) := hpre_cut
    simpa only [← hpre'] using
      (eSplit (E := E)).symm.measurePreserving.restrict_preimage
        (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet
  have hres_eq : W1p.restrictL (inf_le_right : U_cut_D ⊓ halfSpaceD (E := E) ≤ _) u_D =
      u_pull_cut := by
    apply W1p.ext_value; apply Lp.ext
    have hcomp_val :
        (W1p.value (W1p.restrictL hle_cut_cyl u_pull_cyl) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)]
        fun z ↦ W1p.value u (C.Φ z) :=
      (W1p.value_restrictL_ae hle_cut_cyl u_pull_cyl).trans
        (((value_w1pCompLOfCov_ae C.hΦ_cov _).trans
          (ae_comp_collar_fwd C (W1p.value_restrictL_ae _ u))).filter_mono
            (ae_mono (Measure.restrict_mono hle_cut_cyl le_rfl)))
    have hiso := W1p.value_compAffineIsometryEquivL_ae
      (eSplit (E := E)).symm.toAffineIsometryEquiv hpre_cut
      (W1p.restrictL hle_cut_cyl u_pull_cyl)
    filter_upwards [W1p.value_restrictL_ae
        (inf_le_right : U_cut_D ⊓ halfSpaceD (E := E) ≤ _) u_D,
      hu_eq, hiso, hmp_cut_symm.quasiMeasurePreserving.ae_eq_comp hcomp_val] with x h1 h2 h3 h4
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, Function.comp_apply] at h3 h4
    rw [h1, h2, h3, h4]
  have huD_grad : ∀ᵐ x ∂volume.restrict ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _),
      W1p.gradient u_D x =
        eSplit ((fderiv ℝ C.Φ (eSplit.symm x)).adjoint
          (W1p.gradient u (C.Φ (eSplit.symm x)))) := by
    have hcomp_grad : (W1p.gradient (W1p.restrictL hle_cut_cyl u_pull_cyl) :
          WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
        =ᵐ[volume.restrict ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)]
        fun z ↦ (fderiv ℝ C.Φ z).adjoint (W1p.gradient u (C.Φ z)) := by
      filter_upwards [W1p.gradient_restrictL_ae hle_cut_cyl u_pull_cyl,
        (gradient_w1pCompLOfCov_ae C.hΦ_cov _).filter_mono
          (ae_mono (Measure.restrict_mono hle_cut_cyl le_rfl)),
        (ae_comp_collar_fwd C (W1p.gradient_restrictL_ae _ u)).filter_mono
          (ae_mono (Measure.restrict_mono hle_cut_cyl le_rfl))] with z h1 h2 h3
      simp only [OrthogonalCollarChart.Φ_apply] at h3 ⊢
      rw [h1, h2, h3]; rfl
    have hiso := W1p.gradient_compAffineIsometryEquivL_ae
      (eSplit (E := E)).symm.toAffineIsometryEquiv hpre_cut
      (W1p.restrictL hle_cut_cyl u_pull_cyl)
    filter_upwards [W1p.gradient_restrictL_ae
        (inf_le_right : U_cut_D ⊓ halfSpaceD (E := E) ≤ _) u_D,
      hiso, hmp_cut_symm.quasiMeasurePreserving.ae_eq_comp hcomp_grad] with x h1 h2 h3
    simp only [LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.symm_symm,
      Function.comp_apply] at h2 h3
    have hEq := congrArg (fun w ↦ (W1p.gradient w :
      EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → _) x) hres_eq
    exact h1.symm.trans (hEq.trans (h2.trans (congrArg eSplit h3)))
  -- Step 2: Shrink Ω₀ integral to `C.domNbhd ⊓ Ω₀`.
  have hstep1 : ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient u x, W1p.gradient (E_Ω v) x⟫_ℝ =
      ∫ x in ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        ⟪W1p.gradient u x, W1p.gradient (E_Ω v) x⟫_ℝ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω₀.isOpen.measurableSet.nullMeasurableSet
      (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) ?_
    have hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) \ ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) ⊆
        (C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _) :=
      fun x ⟨hxΩ, hxnot⟩ ↦ ⟨fun hm ↦ hxnot ⟨hK_sub_V hm, hxΩ⟩, hxΩ⟩
    have h0 : ∀ᵐ x ∂volume.restrict
        ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)),
        W1p.gradient (E_Ω v) x = 0 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (hE_grad v).2
    have hmeas_sd : MeasurableSet
        ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)) :=
      Ω₀.isOpen.measurableSet.diff (C.domNbhd ⊓ Ω₀).isOpen.measurableSet
    filter_upwards [(ae_restrict_iff' hmeas_sd).1 h0] with x hx hmem
    rw [hx hmem, inner_zero_right]
  -- Step 3: Change variables along `C.Φ` to `U_cyl ⊓ normalHalfSpace 0`.
  have hstep2 : ∫ x in ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        ⟪W1p.gradient u x, W1p.gradient (E_Ω v) x⟫_ℝ =
      ∫ z in ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| *
          ⟪W1p.gradient u (C.Φ z), W1p.gradient (E_Ω v) (C.Φ z)⟫_ℝ := by
    have himg : C.Φ '' ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) =
        ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) := image_collar_pos_eq C
    have hdiff : ∀ z ∈ ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _),
        HasFDerivWithinAt C.Φ (fderiv ℝ C.Φ z)
          ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) z := fun z hz ↦
      (C.hΦ_cov.differentiableOn.differentiableAt
        ((U_cyl ⊓ normalHalfSpace (E := E) 0).isOpen.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn C.Φ ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) :=
      C.hΦ_cov.injOn
    have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume
      (U_cyl ⊓ normalHalfSpace (E := E) 0).isOpen.measurableSet hdiff hinj
      (fun x ↦ ⟪W1p.gradient u x, W1p.gradient (E_Ω v) x⟫_ℝ)
    exact (congrArg (fun s : Set (WithLp 2 (ℝ × E)) ↦
      ∫ x in s, ⟪W1p.gradient u x, W1p.gradient (E_Ω v) x⟫_ℝ) himg.symm).trans
      (by simpa only [smul_eq_mul] using hchg)
  -- Step 4: Shrink `U_cyl ⊓ normalHalfSpace 0` to `U_cut ⊓ normalHalfSpace 0`.
  have hstep3 : ∫ z in ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| *
          ⟪W1p.gradient u (C.Φ z), W1p.gradient (E_Ω v) (C.Φ z)⟫_ℝ =
      ∫ z in ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| *
          ⟪W1p.gradient u (C.Φ z), W1p.gradient (E_Ω v) (C.Φ z)⟫_ℝ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.nullMeasurableSet hle_cut_cyl ?_
    have hgrad_pull := ae_comp_collar_fwd C (hE_grad v).1
    have heSplit_mem_H : ∀ z : WithLp 2 (ℝ × E),
        eSplit z ∈ (halfSpaceD (E := E) : Set _) ↔ z ∈ (normalHalfSpace (E := E) 0 : Set _) :=
      fun z ↦ by
        change z ∈ (eSplit (E := E)).toAffineIsometryEquiv ⁻¹'
          (halfSpaceD (E := E) : Set _) ↔ _
        rw [← coe_normalHalfSpace_eq_preimage_halfSpaceD]
    have hsdiff_sub : ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
        ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _) ⊆
        (eSplit (E := E)) ⁻¹' ((halfSpaceD (E := E) : Set _) \
          ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)) := by
      intro z ⟨⟨_, hzH⟩, hznot⟩
      refine ⟨(heSplit_mem_H z).2 hzH, fun hm ↦ ?_⟩
      apply hznot; refine ⟨?_, hzH⟩
      have h1 : eSplit.symm (eSplit z) ∈ (U_cut : Set _) := hm.1
      rwa [eSplit.symm_apply_apply] at h1
    have hmp_sdiff : MeasurePreserving (eSplit (E := E))
        (volume.restrict (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
          ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)))
        (volume.restrict ((eSplit (E := E)) ''
          (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
            ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)))) := by
      have hmeas : MeasurableSet ((eSplit (E := E)) ''
          (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
            ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _))) :=
        (eSplit (E := E)).toHomeomorph.measurableEmbedding.measurableSet_image.2
          ((U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.diff
            (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet)
      have hpre : (eSplit (E := E)) ⁻¹' ((eSplit (E := E)) ''
          (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
            ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _))) =
          ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
            ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _) :=
        Set.preimage_image_eq _ (eSplit (E := E)).injective
      simpa only [hpre] using (eSplit (E := E)).measurePreserving.restrict_preimage hmeas
    have hwv0_z : ∀ᵐ z ∂volume.restrict (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
        ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)),
        W1p.gradient w_v (eSplit z) = 0 := by
      have himg_sub : (eSplit (E := E)) '' (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
          ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)) ⊆
          (halfSpaceD (E := E) : Set _) \
            ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) := by
        rintro _ ⟨z, hz, rfl⟩; exact hsdiff_sub hz
      exact hmp_sdiff.quasiMeasurePreserving.ae_eq_comp
        (hwv_grad0.filter_mono (ae_mono (Measure.restrict_mono himg_sub le_rfl)))
    have h0 : ∀ᵐ z ∂volume.restrict (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
        ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)),
        |(fderiv ℝ C.Φ z).det| *
          ⟪W1p.gradient u (C.Φ z), W1p.gradient (E_Ω v) (C.Φ z)⟫_ℝ = 0 := by
      filter_upwards [hgrad_pull.filter_mono
          (ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)),
        hwv0_z, ae_restrict_mem ((U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.diff
          (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet)] with z hg hw ⟨⟨hzU, _⟩, _⟩
      rw [hg, hleft z hzU, hw, map_zero, map_zero, inner_zero_right, mul_zero]
    rwa [ae_restrict_iff' ((U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.diff
      (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet)] at h0
  -- Step 5: Rewrite integrand via `C.hA_pullback` and `collar_fderiv_adjoint_inv_cancel`,
  -- then transport via `eSplit` to `U_cut_D ⊓ halfSpaceD` and extend to `halfSpaceD`.
  have hmp_cut_fwd : MeasurePreserving (eSplit (E := E))
      (volume.restrict ((U_cut ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _))
      (volume.restrict ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)) := by
    have hpre_fwd : ((U_cut ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) =
        (eSplit (E := E)) ⁻¹' ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) := by
      ext z
      change z ∈ (U_cut : Set _) ∧ z ∈ (normalHalfSpace (E := E) 0 : Set _) ↔
        eSplit.symm (eSplit z) ∈ (U_cut : Set _) ∧
          z ∈ (eSplit (E := E)).toAffineIsometryEquiv ⁻¹' (halfSpaceD (E := E) : Set _)
      rw [eSplit.symm_apply_apply, ← coe_normalHalfSpace_eq_preimage_halfSpaceD]
    simpa only [← hpre_fwd] using
      (eSplit (E := E)).measurePreserving.restrict_preimage
        (U_cut_D ⊓ halfSpaceD (E := E)).isOpen.measurableSet
  have hstep4 : ∫ z in ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| *
          ⟪W1p.gradient u (C.Φ z), W1p.gradient (E_Ω v) (C.Φ z)⟫_ℝ =
      ∫ x in ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _),
        PDE.matrixBilinearForm (C.A x) (W1p.gradient w_v x) (W1p.gradient u_D x) := by
    refine (integral_congr_ae ?_).trans
      (hmp_cut_fwd.integral_comp (eSplit (E := E)).toHomeomorph.measurableEmbedding
        (fun x ↦ PDE.matrixBilinearForm (C.A x) (W1p.gradient w_v x) (W1p.gradient u_D x)))
    filter_upwards [(ae_comp_collar_fwd C (hE_grad v).1).filter_mono
        (ae_mono (Measure.restrict_mono hle_cut_cyl le_rfl)),
      hmp_cut_fwd.quasiMeasurePreserving.ae_eq_comp huD_grad,
      ae_restrict_mem (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet]
      with z hg hu ⟨hzcut, _⟩
    simp only [Function.comp_apply, eSplit.symm_apply_apply, PDE.matrixBilinearForm_apply] at hu ⊢
    have hApb : ∀ g₁ g₂ : WithLp 2 (ℝ × E),
        (WithLp.ofLp (eSplit ((fderiv ℝ C.Φ z).adjoint g₁))) ⬝ᵥ
          (C.A (eSplit z) *ᵥ WithLp.ofLp (eSplit ((fderiv ℝ C.Φ z).adjoint g₂))) =
          |(fderiv ℝ C.Φ z).det| * ⟪g₁, g₂⟫_ℝ :=
      fun g₁ g₂ ↦ C.hA_pullback z (hcut_sub_δ hzcut) g₁ g₂
    rw [real_inner_comm, ← hApb, hg, hleft z (hcut_sub_cyl hzcut),
      collar_fderiv_adjoint_inv_cancel C (hcut_sub_cyl hzcut),
      eSplit.apply_symm_apply, ← hu]
  have hstep5 : ∫ x in ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _),
        PDE.matrixBilinearForm (C.A x) (W1p.gradient w_v x) (W1p.gradient u_D x) =
      PDE.energyFormH1 C.A 0 0 u_D w_v := by
    rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (halfSpaceD (E := E)).isOpen.measurableSet.nullMeasurableSet
      (inf_le_right : U_cut_D ⊓ halfSpaceD (E := E) ≤ _) ?_).symm
    filter_upwards [(ae_restrict_iff' ((halfSpaceD (E := E)).isOpen.measurableSet.diff
      (U_cut_D ⊓ halfSpaceD (E := E)).isOpen.measurableSet)).1 hwv_grad0] with x hx hmem
    rw [hx hmem, map_zero, zero_apply]
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- **Volume-integral pullback identity** along an orthogonal collar chart `C`:
`∫_{Ω₀} f * (E_Ω v) = ∫_{halfSpaceD} C.jacExt * g * (χ * v)`. -/
theorem collar_value_pullback
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ r_cut : ℝ}
    (hr₂_cut : r₂ < r_cut) (hrcut : r_cut < C.δ)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    {E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2}
    (hE_val : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.value (E_Ω v) x =
          χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.value (E_Ω v) x = 0))
    {f : WithLp 2 (ℝ × E) → ℝ}
    {g : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hfg : ∀ᵐ x ∂volume.restrict
        (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder r_cut r_cut,
          (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
          halfSpaceD (E := E) : Opens _) : Set _)),
      g x = f (C.Φ (eSplit.symm x)))
    (v : W1p volume (halfSpaceD (E := E)) 2) :
    ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), f x * W1p.value (E_Ω v) x =
      ∫ x in (halfSpaceD (E := E) : Set _),
        C.jacExt x * g x * (χ x * W1p.value v x) := by
  let U_cyl : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩
  let U_cut : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder r_cut r_cut, isOpen_normalCylinder _ _⟩
  let U_cut_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨(eSplit (E := E)).symm ⁻¹' (U_cut : Set _),
      U_cut.isOpen.preimage (eSplit (E := E)).symm.continuous⟩
  have hcut_sub_δ : (U_cut : Set (WithLp 2 (ℝ × E))) ⊆ normalCylinder C.δ C.δ :=
    fun z hz ↦ by
      have hm := mem_normalCylinder.1 hz
      exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩
  have hcut_sub_cyl : (U_cut : Set (WithLp 2 (ℝ × E))) ⊆ (U_cyl : Set _) := fun z hz ↦ by
    have hm := mem_normalCylinder.1 hz; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith, by linarith, by linarith⟩
  have hleft : ∀ z ∈ (U_cyl : Set _), C.invMap (C.Φ z) = z := fun z hz ↦ C.hleftInv hz
  have hjac : ∀ z ∈ normalCylinder C.δ C.δ, C.jacExt (eSplit z) = |(fderiv ℝ C.Φ z).det| :=
    fun z hz ↦ C.hjac_eq z hz
  have hts_sub_cut : tsupport χ ⊆ (U_cut_D : Set _) := fun x hx ↦ by
    have ⟨h1, h2⟩ := hχ_tsupp hx
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  have hK_sub_V : C.Φ '' ((eSplit (E := E)).symm '' tsupport χ) ⊆ (C.domNbhd : Set _) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact C.hmaps_cyl (hcut_sub_cyl (hts_sub_cut hx))
  have hle_cut_cyl :
      U_cut ⊓ normalHalfSpace (E := E) 0 ≤ U_cyl ⊓ normalHalfSpace (E := E) 0 :=
    fun z ⟨hz1, hz2⟩ ↦ ⟨hcut_sub_cyl hz1, hz2⟩
  have hstep1 : ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), f x * W1p.value (E_Ω v) x =
      ∫ x in ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _), f x * W1p.value (E_Ω v) x := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω₀.isOpen.measurableSet.nullMeasurableSet
      (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) ?_
    have hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) \ ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) ⊆
        (C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _) :=
      fun x ⟨hxΩ, hxnot⟩ ↦ ⟨fun hm ↦ hxnot ⟨hK_sub_V hm, hxΩ⟩, hxΩ⟩
    have h0 : ∀ᵐ x ∂volume.restrict
        ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)),
        W1p.value (E_Ω v) x = 0 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (hE_val v).2
    have hmeas_sd : MeasurableSet
        ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)) :=
      Ω₀.isOpen.measurableSet.diff (C.domNbhd ⊓ Ω₀).isOpen.measurableSet
    filter_upwards [(ae_restrict_iff' hmeas_sd).1 h0] with x hx hmem
    rw [hx hmem, mul_zero]
  have hstep2 : ∫ x in ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _), f x * W1p.value (E_Ω v) x =
      ∫ z in ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| * (f (C.Φ z) * W1p.value (E_Ω v) (C.Φ z)) := by
    have himg : C.Φ '' ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) =
        ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) := image_collar_pos_eq C
    have hdiff : ∀ z ∈ ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _),
        HasFDerivWithinAt C.Φ (fderiv ℝ C.Φ z)
          ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) z := fun z hz ↦
      (C.hΦ_cov.differentiableOn.differentiableAt
        ((U_cyl ⊓ normalHalfSpace (E := E) 0).isOpen.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn C.Φ ((U_cyl ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) :=
      C.hΦ_cov.injOn
    have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume
      (U_cyl ⊓ normalHalfSpace (E := E) 0).isOpen.measurableSet hdiff hinj
      (fun x ↦ f x * W1p.value (E_Ω v) x)
    exact (congrArg (fun s : Set (WithLp 2 (ℝ × E)) ↦
      ∫ x in s, f x * W1p.value (E_Ω v) x) himg.symm).trans
      (by simpa only [smul_eq_mul] using hchg)
  have hstep3 : ∫ z in ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| * (f (C.Φ z) * W1p.value (E_Ω v) (C.Φ z)) =
      ∫ z in ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| * (f (C.Φ z) * W1p.value (E_Ω v) (C.Φ z)) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.nullMeasurableSet hle_cut_cyl ?_
    have hval_pull := ae_comp_collar_fwd C (hE_val v).1
    have h0 : ∀ᵐ z ∂volume.restrict (((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) \
        ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _)),
        |(fderiv ℝ C.Φ z).det| * (f (C.Φ z) * W1p.value (E_Ω v) (C.Φ z)) = 0 := by
      filter_upwards [hval_pull.filter_mono
          (ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl)),
        ae_restrict_mem ((U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.diff
          (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet)] with z hv ⟨⟨hzU, hzH⟩, hznot⟩
      have hnot_ts : eSplit z ∉ tsupport χ := fun hm ↦ by
        apply hznot; refine ⟨?_, hzH⟩
        have h1 : eSplit.symm (eSplit z) ∈ (U_cut : Set _) := hts_sub_cut hm
        rwa [eSplit.symm_apply_apply] at h1
      rw [hv, hleft z hzU, image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul, mul_zero,
        mul_zero]
    rwa [ae_restrict_iff' ((U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet.diff
      (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet)] at h0
  have hmp_cut_fwd : MeasurePreserving (eSplit (E := E))
      (volume.restrict ((U_cut ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _))
      (volume.restrict ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)) := by
    have hpre_fwd : ((U_cut ⊓ normalHalfSpace (E := E) 0 : Opens _) : Set _) =
        (eSplit (E := E)) ⁻¹' ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) := by
      ext z
      change z ∈ (U_cut : Set _) ∧ z ∈ (normalHalfSpace (E := E) 0 : Set _) ↔
        eSplit.symm (eSplit z) ∈ (U_cut : Set _) ∧
          z ∈ (eSplit (E := E)).toAffineIsometryEquiv ⁻¹' (halfSpaceD (E := E) : Set _)
      rw [eSplit.symm_apply_apply, ← coe_normalHalfSpace_eq_preimage_halfSpaceD]
    simpa only [← hpre_fwd] using
      (eSplit (E := E)).measurePreserving.restrict_preimage
        (U_cut_D ⊓ halfSpaceD (E := E)).isOpen.measurableSet
  have hstep4 : ∫ z in ((U_cut ⊓ normalHalfSpace 0 : Opens _) : Set _),
        |(fderiv ℝ C.Φ z).det| * (f (C.Φ z) * W1p.value (E_Ω v) (C.Φ z)) =
      ∫ x in ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _),
        C.jacExt x * g x * (χ x * W1p.value v x) := by
    refine (integral_congr_ae ?_).trans
      (hmp_cut_fwd.integral_comp (eSplit (E := E)).toHomeomorph.measurableEmbedding
        (fun x ↦ C.jacExt x * g x * (χ x * W1p.value v x)))
    filter_upwards [(ae_comp_collar_fwd C (hE_val v).1).filter_mono
        (ae_mono (Measure.restrict_mono hle_cut_cyl le_rfl)),
      hmp_cut_fwd.quasiMeasurePreserving.ae_eq_comp hfg,
      ae_restrict_mem (U_cut ⊓ normalHalfSpace 0).isOpen.measurableSet]
      with z hv hfgz ⟨hzcut, _⟩
    simp only [Function.comp_apply, eSplit.symm_apply_apply] at hfgz
    rw [hv, hleft z (hcut_sub_cyl hzcut), hfgz, ← hjac z (hcut_sub_δ hzcut), mul_assoc]
  have hstep5 : ∫ x in ((U_cut_D ⊓ halfSpaceD (E := E) : Opens _) : Set _),
        C.jacExt x * g x * (χ x * W1p.value v x) =
      ∫ x in (halfSpaceD (E := E) : Set _),
        C.jacExt x * g x * (χ x * W1p.value v x) := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (halfSpaceD (E := E)).isOpen.measurableSet.nullMeasurableSet
      (inf_le_right : U_cut_D ⊓ halfSpaceD (E := E) ≤ _) ?_).symm
    refine Filter.Eventually.of_forall fun x ⟨hxH, hxnot⟩ ↦ ?_
    have hnot_ts : x ∉ tsupport χ := fun hm ↦ hxnot ⟨hts_sub_cut hm, hxH⟩
    rw [image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul, mul_zero]
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- Continuous compactly supported representative for `E_Ω v` when `v` is a test function. -/
private theorem collar_testFun_push_rep
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ : ℝ}
    (hr₂_δ : r₂ < C.δ)
    {χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    {E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2}
    (hE_val : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.value (E_Ω v) x =
          χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.value (E_Ω v) x = 0))
    (φ_v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ)) :
    ∃ g_v : WithLp 2 (ℝ × E) → ℝ,
      Continuous g_v ∧
      (∀ x ∉ C.Φ '' ((eSplit (E := E)).symm '' tsupport χ), g_v x = 0) ∧
      (∀ x ∈ (C.domNbhd : Set _),
        g_v x = χ (eSplit (C.invMap x)) * φ_v (eSplit (C.invMap x))) ∧
      (W1p.value (E_Ω (W1p.restrictL (le_top (a := halfSpaceD (E := E)))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ_v))) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict Ω₀] g_v := by
  let U_cyl : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩
  let K_X : Set (WithLp 2 (ℝ × E)) := (eSplit (E := E)).symm '' tsupport χ
  have hK_X_sub : K_X ⊆ (U_cyl : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have ⟨h1, h2⟩ := hχ_tsupp hx; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  let K_Ω : Set (WithLp 2 (ℝ × E)) := C.Φ '' K_X
  have hK_Ω_cpt : IsCompact K_Ω :=
    (hχ_cpt.image (eSplit (E := E)).symm.continuous).image_of_continuousOn
      ((contDiffOn_collar_cyl C).continuousOn.mono hK_X_sub)
  have hK_Ω_sub : K_Ω ⊆ (C.domNbhd : Set _) := by
    rintro _ ⟨z, hz, rfl⟩; exact C.hmaps_cyl (hK_X_sub hz)
  let g_v : WithLp 2 (ℝ × E) → ℝ :=
    Set.indicator (C.domNbhd : Set _)
      (fun x ↦ χ (eSplit (C.invMap x)) * φ_v (eSplit (C.invMap x)))
  have hgv_zero_out : ∀ x ∉ K_Ω, g_v x = 0 := fun x hxK ↦ by
    dsimp only [g_v]
    by_cases hxV : x ∈ (C.domNbhd : Set _)
    · rw [Set.indicator_of_mem hxV]
      have hnot : eSplit (C.invMap x) ∉ tsupport χ := fun hm ↦
        hxK ⟨C.invMap x,
          ⟨eSplit (C.invMap x), hm, eSplit.symm_apply_apply _⟩, C.hrightInv hxV⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · exact Set.indicator_of_notMem hxV _
  have hgv_cont : Continuous g_v := continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hxV : x ∈ (C.domNbhd : Set _)
    · have hloc : ContinuousOn (fun y ↦ χ (eSplit (C.invMap y)) * φ_v (eSplit (C.invMap y)))
          (C.domNbhd : Set _) :=
        (hχ_cd.continuous.comp_continuousOn
            (eSplit.continuous.comp_continuousOn C.hΦ_inv_cd.continuousOn)).mul
          (φ_v.continuous.comp_continuousOn
            (eSplit.continuous.comp_continuousOn C.hΦ_inv_cd.continuousOn))
      exact (hloc.continuousAt (C.domNbhd.isOpen.mem_nhds hxV)).congr
        (Filter.eventually_of_mem (C.domNbhd.isOpen.mem_nhds hxV) fun y hy ↦ by
          dsimp only [g_v]; rw [Set.indicator_of_mem hy])
    · have hxK : x ∉ K_Ω := fun hm ↦ hxV (hK_Ω_sub hm)
      exact (continuous_const (y := (0 : ℝ))).continuousAt.congr
        (Filter.eventually_of_mem (hK_Ω_cpt.isClosed.isOpen_compl.mem_nhds hxK)
          fun y hy ↦ (hgv_zero_out y hy).symm)
  have hEv_ae_gv :
      (W1p.value (E_Ω (W1p.restrictL (le_top (a := halfSpaceD (E := E)))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ_v))) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict Ω₀] g_v := by
    let v := W1p.restrictL (le_top (a := halfSpaceD (E := E)))
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ_v)
    have hunion : (Ω₀ : Set (WithLp 2 (ℝ × E))) =
        ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) ∪ (K_Ωᶜ ∩ (Ω₀ : Set _)) := by
      ext x; constructor
      · intro hx; by_cases hm : x ∈ K_Ω
        · exact Or.inl ⟨hK_Ω_sub hm, hx⟩
        · exact Or.inr ⟨hm, hx⟩
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    have h1 : (W1p.value (E_Ω v) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _)] g_v := by
      have hv_ae : (W1p.value v : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
          =ᵐ[volume.restrict (halfSpaceD (E := E) : Set _)] φ_v :=
        W1p.value_restrictL_ofTestFunctionₗ_ae (le_top (a := halfSpaceD (E := E))) φ_v
      have hv_z := (measurePreserving_eSplit_halfSpaceD (E := E)).quasiMeasurePreserving.ae_eq_comp
        hv_ae
      have hv_x := ae_comp_collar_inv C
        (hv_z.filter_mono (ae_mono (Measure.restrict_mono inf_le_right le_rfl)))
      filter_upwards [(hE_val v).1, hv_x,
        ae_restrict_mem (C.domNbhd ⊓ Ω₀).isOpen.measurableSet] with x h1x h2x ⟨hxV, _⟩
      simp only [Function.comp_apply] at h2x
      dsimp only [g_v]; rw [h1x, h2x, Set.indicator_of_mem hxV]
    have h2 : (W1p.value (E_Ω v) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (K_Ωᶜ ∩ (Ω₀ : Set _))] g_v := by
      filter_upwards [(hE_val v).2,
        ae_restrict_mem (hK_Ω_cpt.isClosed.isOpen_compl.inter Ω₀.isOpen).measurableSet]
        with x hx ⟨hxK, _⟩
      rw [hx, hgv_zero_out x hxK]
    have h12 : (W1p.value (E_Ω v) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict
          (((C.domNbhd ⊓ Ω₀ : Opens _) : Set _) ∪ (K_Ωᶜ ∩ (Ω₀ : Set _)))] g_v :=
      (ae_restrict_union_iff _ _ _).2 ⟨h1, h2⟩
    rwa [← hunion] at h12
  exact ⟨g_v, hgv_cont, hgv_zero_out, fun x hx ↦ Set.indicator_of_mem hx _, hEv_ae_gv⟩

/-- Smooth compactly supported representative for `T u` when `u` is a test function. -/
private theorem collar_testFun_pull_rep
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ}
    {x₀ : WithLp 2 (ℝ × E)} (C : OrthogonalCollarChart Ω₀ ψ x₀) {r_cut₂ : ℝ}
    (hrcut₂ : r_cut₂ < C.δ)
    {η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_tsupp : tsupport η ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r_cut₂ ∧ ‖z.snd‖ ≤ r_cut₂})
    {T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2}
    (hT : ∀ u : W1p volume Ω₀ 2,
      (∀ᵐ x ∂volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _)),
        W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
      (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
        W1p.value (T u) x = 0))
    (φ_u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∃ φ_gu : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ),
      T (W1p.restrictL (le_top (a := Ω₀)) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_u)) =
        W1p.restrictL (le_top (a := halfSpaceD (E := E)))
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ_gu) ∧
      (∀ z ∈ normalCylinder (E := E) (2 * C.δ) (2 * C.δ),
        φ_gu (eSplit z) = η (eSplit z) * φ_u (C.Φ z)) := by
  let U_cyl : Opens (WithLp 2 (ℝ × E)) :=
    ⟨normalCylinder (2 * C.δ) (2 * C.δ), isOpen_normalCylinder _ _⟩
  let U_cyl_D : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨(eSplit (E := E)).symm ⁻¹' (U_cyl : Set _),
      U_cyl.isOpen.preimage (eSplit (E := E)).symm.continuous⟩
  have hts_η_cyl : tsupport η ⊆ (U_cyl_D : Set _) := fun x hx ↦ by
    have ⟨h1, h2⟩ := hη_tsupp hx; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  let g_u : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ :=
    Set.indicator (U_cyl_D : Set _) (fun x ↦ η x * φ_u (C.Φ (eSplit.symm x)))
  have hgu_zero_out : ∀ x ∉ tsupport η, g_u x = 0 := fun x hx ↦ by
    dsimp only [g_u]
    by_cases hxU : x ∈ (U_cyl_D : Set _)
    · rw [Set.indicator_of_mem hxU, image_eq_zero_of_notMem_tsupport hx, zero_mul]
    · exact Set.indicator_of_notMem hxU _
  have hgu_cd : ContDiff ℝ ∞ g_u := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hxU : x ∈ (U_cyl_D : Set _)
    · have hloc : ContDiffOn ℝ ∞
          (fun y ↦ η y * φ_u (C.Φ (eSplit.symm y))) (U_cyl_D : Set _) :=
        hη_cd.contDiffOn.mul
          (φ_u.contDiff.comp_contDiffOn
            ((contDiffOn_collar_cyl C).comp (eSplit (E := E)).symm.contDiff.contDiffOn
              (fun _ hy ↦ hy)))
      exact (hloc.contDiffAt (U_cyl_D.isOpen.mem_nhds hxU)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (U_cyl_D.isOpen.mem_nhds hxU) fun y hy ↦ by
          dsimp only [g_u]; exact Set.indicator_of_mem hy _)
    · have hx_not : x ∉ tsupport η := fun hm ↦ hxU (hts_η_cyl hm)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hx_not)
          fun y hy ↦ hgu_zero_out y hy)
  have hgu_cpt : HasCompactSupport g_u :=
    HasCompactSupport.of_support_subset_isCompact hη_cpt fun x hx ↦ by
      by_contra hnot; exact hx (hgu_zero_out x hnot)
  let φ_gu : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ) :=
    ⟨g_u, hgu_cd, hgu_cpt, subset_univ _⟩
  let u := W1p.restrictL (le_top (a := Ω₀)) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_u)
  have hTu_eq : T u = W1p.restrictL (le_top (a := halfSpaceD (E := E)))
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ_gu) := by
    apply W1p.ext_value; apply Lp.ext
    have hunion : (halfSpaceD (E := E) : Set _) =
        ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) ∪
          ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)) := by
      ext x; constructor
      · intro hx; by_cases hm : x ∈ tsupport η
        · exact Or.inl ⟨hts_η_cyl hm, hx⟩
        · exact Or.inr ⟨hm, hx⟩
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    have hmp_D : MeasurePreserving (eSplit (E := E)).symm
        (volume.restrict ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _))
        (volume.restrict ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _)) := by
      have hpre : ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) =
          (eSplit (E := E)).symm ⁻¹' ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _) := by
        ext x
        change eSplit.symm x ∈ (U_cyl : Set _) ∧ x ∈ (halfSpaceD (E := E) : Set _) ↔ _
        rw [coe_halfSpaceD_eq_preimage_normalHalfSpace]; rfl
      simpa only [← hpre] using
        (eSplit (E := E)).symm.measurePreserving.restrict_preimage
          (U_cyl ⊓ normalHalfSpace 0).isOpen.measurableSet
    have hu_ae : (W1p.value u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict Ω₀] φ_u :=
      W1p.value_restrictL_ofTestFunctionₗ_ae (le_top (a := Ω₀)) φ_u
    have hu_z : (fun z : WithLp 2 (ℝ × E) ↦ W1p.value u (C.Φ z))
        =ᵐ[volume.restrict ((U_cyl ⊓ normalHalfSpace 0 : Opens _) : Set _)]
        fun z ↦ φ_u (C.Φ z) :=
      ae_comp_collar_fwd (p := fun x ↦ W1p.value u x = φ_u x) C
        (hu_ae.filter_mono
          (ae_mono (Measure.restrict_mono (inf_le_right : C.domNbhd ⊓ Ω₀ ≤ Ω₀) le_rfl)))
    have hu_x := hmp_D.quasiMeasurePreserving.ae_eq_comp hu_z
    have h1 : (W1p.value (T u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict ((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _)] g_u := by
      filter_upwards [(hT u).1, hu_x,
        ae_restrict_mem (U_cyl_D ⊓ halfSpaceD (E := E)).isOpen.measurableSet]
        with x h1x h2x ⟨hxU, _⟩
      simp only [Function.comp_apply] at h2x
      dsimp only [g_u]; rw [h1x, h2x, Set.indicator_of_mem hxU]
    have h2 : (W1p.value (T u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _))] g_u := by
      filter_upwards [(hT u).2,
        ae_restrict_mem ((isClosed_tsupport η).isOpen_compl.inter
          (halfSpaceD (E := E)).isOpen).measurableSet] with x hx ⟨hxnot, _⟩
      rw [hx, hgu_zero_out x hxnot]
    have h12 : (W1p.value (T u) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
        =ᵐ[volume.restrict (((U_cyl_D ⊓ halfSpaceD (E := E) : Opens _) : Set _) ∪
          ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)))] g_u :=
      (ae_restrict_union_iff _ _ _).2 ⟨h1, h2⟩
    rw [← hunion] at h12
    exact h12.trans (W1p.value_restrictL_ofTestFunctionₗ_ae
      (le_top (a := halfSpaceD (E := E))) φ_gu).symm
  refine ⟨φ_gu, hTu_eq, fun z hz ↦ ?_⟩
  have hzD : eSplit z ∈ (U_cyl_D : Set _) := by
    change eSplit.symm (eSplit z) ∈ (U_cyl : Set _)
    rwa [eSplit.symm_apply_apply]
  change g_u (eSplit z) = _
  dsimp only [g_u]
  rw [Set.indicator_of_mem hzD, eSplit.symm_apply_apply]

/-- Pure continuous-function boundary-integral change of variables along `C`. -/
private theorem collar_boundary_integral_cont
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ r_cut : ℝ}
    (hr₂_cut : r₂ < r_cut) (hrcut : r_cut < C.δ)
    {χ η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    (hη_one : ∀ z ∈ normalCylinder (E := E) r_cut r_cut, η (eSplit z) = 1)
    {f_u g_v : WithLp 2 (ℝ × E) → ℝ}
    {f_gu f_v : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hfu_cont : Continuous f_u) (hgv_cont : Continuous g_v)
    (hgv_zero_out : ∀ x ∉ C.Φ '' ((eSplit (E := E)).symm '' tsupport χ), g_v x = 0)
    (hgv_on : ∀ x ∈ (C.domNbhd : Set _),
      g_v x = χ (eSplit (C.invMap x)) * f_v (eSplit (C.invMap x)))
    (hgu_on : ∀ z ∈ normalCylinder (E := E) (2 * C.δ) (2 * C.δ),
      f_gu (eSplit z) = η (eSplit z) * f_u (C.Φ z)) :
    ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))), f_u x * g_v x ∂μHE[finrank ℝ E] =
      ∫ y : E,
        (χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * √(1 + ‖gradient C.φ y‖ ^ 2)) *
          f_gu (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) *
          f_v (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) := by
  have hts_χ_cyl : ∀ x ∈ tsupport χ,
      eSplit.symm x ∈ normalCylinder (E := E) (2 * C.δ) (2 * C.δ) := fun x hx ↦ by
    have ⟨h1, h2⟩ := hχ_tsupp hx; have hδ := C.hδ
    exact mem_normalCylinder.2 ⟨by linarith [(abs_le.1 h1).1],
      by linarith [(abs_le.1 h1).2], by linarith⟩
  let K_Ω : Set (WithLp 2 (ℝ × E)) := C.Φ '' ((eSplit (E := E)).symm '' tsupport χ)
  have hK_Ω_sub : K_Ω ⊆ (C.domNbhd : Set _) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact C.hmaps_cyl (hts_χ_cyl x hx)
  have hK_sub_chart : K_Ω ⊆ C.e ⁻¹' normalCylinder C.a C.b := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change C.e (C.e.symm (collarMap C.φ (eSplit.symm x))) ∈ normalCylinder C.a C.b
    rw [C.e.apply_symm_apply]; exact C.hcollar_sub_cyl _ (hts_χ_cyl x hx)
  have hshrink :
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))), f_u x * g_v x ∂μHE[finrank ℝ E] =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) ∩ C.e ⁻¹' normalCylinder C.a C.b,
        f_u x * g_v x ∂μHE[finrank ℝ E] := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      isClosed_frontier.measurableSet.nullMeasurableSet
      Set.inter_subset_left (Filter.Eventually.of_forall fun x ⟨hxfr, hxnot⟩ ↦ ?_)
    have hxK : x ∉ K_Ω := fun hm ↦ hxnot ⟨hxfr, hK_sub_chart hm⟩
    rw [hgv_zero_out x hxK, mul_zero]
  have hg_cont : Continuous (fun x ↦ f_u x * g_v x) := hfu_cont.mul hgv_cont
  have hg_int : Integrable (fun x ↦ f_u x * g_v x)
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω₀ : Set _) ∩ C.e ⁻¹' normalCylinder C.a C.b)) := by
    have hfin : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
        (frontier (Ω₀ : Set _) ∩ C.e ⁻¹' normalCylinder C.a C.b) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        (frontier_euclideanHausdorffMeasure_lt_top hΩ₀ h.isBounded)
    have hfr_cpt : IsCompact (frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
      h.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    refine (hfr_cpt.exists_bound_of_continuousOn hg_cont.continuousOn).elim fun M hM ↦
      (integrableOn_const (hs := hfin.ne) (C := M)).mono' hg_cont.aestronglyMeasurable
        ((ae_restrict_mem (isClosed_frontier.measurableSet.inter
          ((isOpen_normalCylinder C.a C.b).preimage C.e.continuous).measurableSet)).mono
          fun x hx ↦ hM x hx.1)
  have hP_meas : MeasurableSet (normalGraphEmbedding C.φ ⁻¹' normalCylinder C.a C.b) :=
    ((isOpen_normalCylinder C.a C.b).preimage
      C.hchart.toIsLipschitzChart.lipschitzWith.normalGraphEmbedding.continuous).measurableSet
  refine hshrink.trans ((integral_frontier_inter_eq C.hchart hg_cont.measurable hg_int).trans ?_)
  rw [← integral_indicator hP_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  set z₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), y)
  have hcol0 : collarMap C.φ z₀ = normalGraphEmbedding C.φ y := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · change (collarMap C.φ z₀).fst = (normalGraphEmbedding C.φ y).fst
      rw [normalGraphEmbedding_fst, collarMap_fst]; simp [z₀]
    · change (collarMap C.φ z₀).snd = (normalGraphEmbedding C.φ y).snd
      rw [normalGraphEmbedding_snd, collarMap_snd]; simp [z₀]
  have hΦ0 : C.Φ z₀ = C.e.symm (normalGraphEmbedding C.φ y) := by
    change C.e.symm (collarMap C.φ z₀) = _; rw [hcol0]
  by_cases hy_ts : eSplit z₀ ∈ tsupport χ
  · have hy_r2 : ‖y‖ ≤ r₂ := by
      have ⟨_, h2⟩ := hχ_tsupp hy_ts
      rw [eSplit.symm_apply_apply] at h2
      exact h2
    have hz_cyl : z₀ ∈ normalCylinder (2 * C.δ) (2 * C.δ) := by
      have := hts_χ_cyl _ hy_ts
      rwa [eSplit.symm_apply_apply] at this
    have hz_cut : z₀ ∈ normalCylinder r_cut r_cut := by
      have hrc_pos : 0 < r_cut := lt_of_le_of_lt (norm_nonneg y) (lt_of_le_of_lt hy_r2 hr₂_cut)
      exact mem_normalCylinder.2 ⟨by change -r_cut < (0 : ℝ); linarith,
        by change (0 : ℝ) < r_cut; linarith, by change ‖y‖ < r_cut; linarith⟩
    have hy_P : y ∈ normalGraphEmbedding C.φ ⁻¹' normalCylinder C.a C.b := by
      change normalGraphEmbedding C.φ y ∈ normalCylinder C.a C.b
      rw [← hcol0]; exact C.hcollar_sub_cyl z₀ hz_cyl
    have hy_ball : y ∈ Metric.ball (0 : E) C.b := by
      rw [Metric.mem_ball, dist_zero_right]
      have hm := mem_normalCylinder.1 hz_cyl
      have hlt : ‖y‖ < 2 * C.δ := hm.2.2
      linarith [C.h2δ_lt_b]
    rw [Set.indicator_of_mem hy_P, C.hφ_jac y hy_ball, ← hΦ0]
    have hgv_y : g_v (C.Φ z₀) = χ (eSplit z₀) * f_v (eSplit z₀) := by
      rw [hgv_on (C.Φ z₀) (C.hmaps_cyl hz_cyl), OrthogonalCollarChart.Φ_apply,
        C.hleftInv hz_cyl]
    have hgu_y : f_gu (eSplit z₀) = f_u (C.Φ z₀) := by
      rw [hgu_on z₀ hz_cyl, hη_one z₀ hz_cut, one_mul]
    rw [hgv_y, hgu_y]; ring
  · have hχ0 : χ (eSplit z₀) = 0 := image_eq_zero_of_notMem_tsupport hy_ts
    rw [hχ0, zero_mul, zero_mul, zero_mul]
    by_cases hy_P : y ∈ normalGraphEmbedding C.φ ⁻¹' normalCylinder C.a C.b
    · rw [Set.indicator_of_mem hy_P]
      set xy := C.e.symm (normalGraphEmbedding C.φ y)
      have hgv0 : g_v xy = 0 := by
        by_cases hV : xy ∈ (C.domNbhd : Set _)
        · have hxy_fr : xy ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
            have hmem : normalGraphEmbedding C.φ y ∈
                {w : WithLp 2 (ℝ × E) | w.fst = C.φ w.snd} ∩ normalCylinder C.a C.b :=
              ⟨by simp [normalGraphEmbedding_fst, normalGraphEmbedding_snd], hy_P⟩
            rw [← C.hchart.toIsLipschitzChart.image_frontier_inter_normalCylinder] at hmem
            exact hmem.1.elim fun w ⟨hwfr, hwe⟩ ↦ by
              have : xy = w := by simp [xy, ← hwe, C.e.symm_apply_apply]
              rwa [this]
          have hbd := collar_boundary_point_eq_zero_fst C hxy_fr hV
          have hsnd_eq : (C.invMap xy).snd = y := by
            have h1 := C.e.symm.injective hbd.2
            simpa [normalGraphEmbedding_snd] using
              congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.snd) h1.symm
          have hinv_eq : C.invMap xy = z₀ := by
            apply WithLp.ofLp_injective; apply Prod.ext
            · simpa [z₀] using hbd.1
            · simpa [z₀] using hsnd_eq
          rw [hgv_on xy hV, hinv_eq, hχ0, zero_mul]
        · exact hgv_zero_out xy (fun hm ↦ hV (hK_Ω_sub hm))
      rw [hgv0, mul_zero, mul_zero]
    · exact Set.indicator_of_notMem hy_P _

/-- Boundary trace pullback on global test functions `(φ_u, φ_v)`. -/
private theorem collar_trace_pullback_testFun
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ r_cut r_cut₂ : ℝ}
    (hr₂_cut : r₂ < r_cut) (hrcut : r_cut < C.δ) (hrcut₂ : r_cut₂ < C.δ)
    {χ η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_one : ∀ z ∈ normalCylinder (E := E) r_cut r_cut, η (eSplit z) = 1)
    (hη_tsupp : tsupport η ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r_cut₂ ∧ ‖z.snd‖ ≤ r_cut₂})
    {T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2}
    (hT : ∀ u : W1p volume Ω₀ 2,
      (∀ᵐ x ∂volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _)),
        W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
      (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
        W1p.value (T u) x = 0))
    {E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2}
    (hE_val : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.value (E_Ω v) x =
          χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.value (E_Ω v) x = 0))
    (φ_u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (φ_v : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ))
    {u : W1p volume Ω₀ 2} {v : W1p volume (halfSpaceD (E := E)) 2}
    (hu_def : u = W1p.restrictL (le_top (a := Ω₀)) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_u))
    (hv_def : v = W1p.restrictL (le_top (a := halfSpaceD (E := E)))
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ_v)) :
    ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω v) x
        ∂μHE[finrank ℝ E] =
      ∫ y : E,
        (χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * √(1 + ‖gradient C.φ y‖ ^ 2)) *
          halfSpaceTraceD (T u) y * halfSpaceTraceD v y := by
  refine (collar_testFun_push_rep C (hr₂_cut.trans hrcut) hχ_cd hχ_cpt hχ_tsupp
    hE_val φ_v).elim fun g_v hg_v ↦ ?_
  have hEv_ae_gv :
      (W1p.value (E_Ω v) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict Ω₀] g_v := by
    rw [hv_def]; exact hg_v.2.2.2
  refine (collar_testFun_pull_rep C hrcut₂ hη_cd hη_cpt hη_tsupp hT φ_u).elim
    fun φ_gu hφ_gu ↦ ?_
  have hTu_eq : T u = W1p.restrictL (le_top (a := halfSpaceD (E := E)))
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ_gu) := by
    rw [hu_def]; exact hφ_gu.1
  have htr_u :
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[
          (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω₀ : Set _))]
        φ_u := by
    rw [hu_def]
    exact W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ₀
      h.isBounded φ_u.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top (a := Ω₀)) φ_u)
  have htr_Ev :
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω v) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[
          (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω₀ : Set _))]
        g_v :=
    W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ₀
      h.isBounded hg_v.1.continuousOn hEv_ae_gv
  have htr_Tu : (halfSpaceTraceD (T u) : E → ℝ) =ᵐ[volume]
      fun y ↦ φ_gu (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) := by
    rw [hTu_eq]; exact halfSpaceTraceD_ofTestFunction_restrictL_ae φ_gu
  have htr_v : (halfSpaceTraceD v : E → ℝ) =ᵐ[volume]
      fun y ↦ φ_v (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) := by
    rw [hv_def]; exact halfSpaceTraceD_ofTestFunction_restrictL_ae φ_v
  have hLHS : ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω v) x
        ∂μHE[finrank ℝ E] =
      ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        φ_u x * g_v x ∂μHE[finrank ℝ E] :=
    integral_congr_ae (htr_u.mp (htr_Ev.mono fun _ h2 h1 ↦ congrArg₂ (· * ·) h1 h2))
  have hRHS : ∫ y : E,
        (χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * √(1 + ‖gradient C.φ y‖ ^ 2)) *
          halfSpaceTraceD (T u) y * halfSpaceTraceD v y =
      ∫ y : E,
        (χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * √(1 + ‖gradient C.φ y‖ ^ 2)) *
          φ_gu (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) *
          φ_v (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) :=
    integral_congr_ae
      (htr_Tu.mp (htr_v.mono fun _ h2 h1 ↦ congrArg₂ (· * ·) (congrArg _ h1) h2))
  exact (hLHS.trans (collar_boundary_integral_cont h hΩ₀ C hr₂_cut hrcut hχ_tsupp hη_one
    φ_u.continuous hg_v.1 hg_v.2.1 hg_v.2.2.1 hφ_gu.2)).trans hRHS.symm

/-- **Boundary-trace pullback identity** along an orthogonal collar chart `C` for all
`u ∈ W^{1,2}(Ω₀)` and `v ∈ W^{1,2}(halfSpaceD)`. -/
theorem collar_trace_pullback
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0}
    (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {x₀ : WithLp 2 (ℝ × E)}
    (C : OrthogonalCollarChart Ω₀ ψ x₀) {r₂ r_cut r_cut₂ : ℝ}
    (hr₂_cut : r₂ < r_cut) (hrcut : r_cut < C.δ) (hrcut₂ : r_cut₂ < C.δ)
    {χ η : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_tsupp : tsupport χ ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r₂ ∧ ‖z.snd‖ ≤ r₂})
    (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_one : ∀ z ∈ normalCylinder (E := E) r_cut r_cut, η (eSplit z) = 1)
    (hη_tsupp : tsupport η ⊆ (eSplit (E := E)).symm ⁻¹'
      {z : WithLp 2 (ℝ × E) | |z.fst| ≤ r_cut₂ ∧ ‖z.snd‖ ≤ r_cut₂})
    {T : W1p volume Ω₀ 2 →L[ℝ] W1p volume (halfSpaceD (E := E)) 2}
    (hT : ∀ u : W1p volume Ω₀ 2,
      (∀ᵐ x ∂volume.restrict
          (((⟨(eSplit (E := E)).symm ⁻¹' normalCylinder (2 * C.δ) (2 * C.δ),
            (isOpen_normalCylinder _ _).preimage (eSplit (E := E)).symm.continuous⟩ ⊓
            halfSpaceD (E := E) : Opens _) : Set _)),
        W1p.value (T u) x = η x * W1p.value u (C.Φ (eSplit.symm x))) ∧
      (∀ᵐ x ∂volume.restrict ((tsupport η)ᶜ ∩ (halfSpaceD (E := E) : Set _)),
        W1p.value (T u) x = 0))
    {E_Ω : W1p volume (halfSpaceD (E := E)) 2 →L[ℝ] W1p volume Ω₀ 2}
    (hE_val : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      (∀ᵐ x ∂volume.restrict ((C.domNbhd ⊓ Ω₀ : Opens _) : Set _),
        W1p.value (E_Ω v) x =
          χ (eSplit (C.invMap x)) * W1p.value v (eSplit (C.invMap x))) ∧
      (∀ᵐ x ∂volume.restrict
        ((C.Φ '' ((eSplit (E := E)).symm '' tsupport χ))ᶜ ∩ (Ω₀ : Set _)),
        W1p.value (E_Ω v) x = 0))
    (u : W1p volume Ω₀ 2) (v : W1p volume (halfSpaceD (E := E)) 2) :
    ∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω v) x
        ∂μHE[finrank ℝ E] =
      ∫ y : E,
        (χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * √(1 + ‖gradient C.φ y‖ ^ 2)) *
          halfSpaceTraceD (T u) y * halfSpaceTraceD v y := by
  let w_b : E → ℝ := fun y ↦
    χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * √(1 + ‖gradient C.φ y‖ ^ 2)
  have hwb_zero : ∀ y : E, r₂ < ‖y‖ → w_b y = 0 := fun y hy ↦ by
    have hnot : eSplit (WithLp.toLp 2 ((0 : ℝ), y)) ∉ tsupport χ := fun hm ↦ by
      have ⟨_, h2⟩ := hχ_tsupp hm
      rw [eSplit.symm_apply_apply] at h2
      have hle : ‖y‖ ≤ r₂ := h2
      linarith
    simp [w_b, image_eq_zero_of_notMem_tsupport hnot]
  have hwb_cont : Continuous w_b := by
    have hgrad_cont : ContinuousOn (fun y : E ↦ √(1 + ‖gradient C.φ y‖ ^ 2))
        (Metric.ball (0 : E) C.b) := by
      have hg : ContinuousOn (gradient C.φ) (Metric.ball (0 : E) C.b) :=
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
          (C.hφ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := (1 : ℕ∞)) (by simp))).continuousOn
      exact (continuousOn_const.add (hg.norm.pow 2)).sqrt
    have hχb_cont : Continuous (fun y : E ↦ χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))) :=
      hχ_cd.continuous.comp ((eSplit (E := E)).continuous.comp
        ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_const.prodMk continuous_id)))
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball (0 : E) C.b
    · exact (hχb_cont.continuousOn.mul hgrad_cont).continuousAt (Metric.isOpen_ball.mem_nhds hy)
    · have hgt : r₂ < ‖y‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
        linarith [C.h2δ_lt_b, C.hδ]
      have hopen : IsOpen {z : E | r₂ < ‖z‖} := isOpen_lt continuous_const continuous_norm
      exact (continuous_const (y := (0 : ℝ))).continuousAt.congr
        (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun z hz ↦ (hwb_zero z hz).symm)
  have hwb_cpt : HasCompactSupport w_b :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max r₂ 0))
      fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        exact hy (hwb_zero y (lt_of_le_of_lt (le_max_left _ _) hgt))
  refine (hwb_cpt.exists_bound_of_continuous hwb_cont).elim fun Mw hMw ↦ ?_
  have hwb_mul_memLp : ∀ f : Lp ℝ 2 (volume : Measure E),
      MemLp (fun y : E ↦ w_b y * f y) 2 (volume : Measure E) := fun f ↦
    ((Lp.memLp f).norm.const_mul Mw).mono'
      (hwb_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hMw y) (norm_nonneg _))
  have hM_ex : ∃ M_w : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
      ∀ f : Lp ℝ 2 (volume : Measure E),
        (M_w f : E → ℝ) =ᵐ[volume] fun y ↦ w_b y * f y :=
    ⟨LinearMap.mkContinuous
      { toFun := fun f ↦ (hwb_mul_memLp f).toLp _
        map_add' := fun f₁ f₂ ↦ Lp.ext (by
          filter_upwards [(hwb_mul_memLp (f₁ + f₂)).coeFn_toLp,
            Lp.coeFn_add ((hwb_mul_memLp f₁).toLp _) ((hwb_mul_memLp f₂).toLp _),
            (hwb_mul_memLp f₁).coeFn_toLp, (hwb_mul_memLp f₂).coeFn_toLp,
            Lp.coeFn_add f₁ f₂] with y h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add])
        map_smul' := fun c f ↦ Lp.ext (by
          filter_upwards [(hwb_mul_memLp (c • f)).coeFn_toLp,
            Lp.coeFn_smul c ((hwb_mul_memLp f).toLp _),
            (hwb_mul_memLp f).coeFn_toLp, Lp.coeFn_smul c f] with y h1 h2 h3 h4
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
          rw [h1, h2, h3, h4]; ring) }
      Mw fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul (μ := (volume : Measure E))
        (f := (hwb_mul_memLp f).toLp _) (g := f) (c := Mw) (by
          filter_upwards [(hwb_mul_memLp f).coeFn_toLp] with y hy
          rw [hy, norm_mul]
          exact mul_le_mul_of_nonneg_right (hMw y) (norm_nonneg _)),
      fun f ↦ (hwb_mul_memLp f).coeFn_toLp⟩
  refine hM_ex.elim fun M_w hM_w_ae ↦ ?_
  have hinner : ∀ r s : ℝ, r * s = ⟪r, s⟫_ℝ := fun r s ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hRHS_eq : ∀ (a : W1p volume Ω₀ 2) (b : W1p volume (halfSpaceD (E := E)) 2),
      (∫ y : E, w_b y * halfSpaceTraceD (T a) y * halfSpaceTraceD b y) =
        ⟪M_w (halfSpaceTraceD (T a)), halfSpaceTraceD b⟫_ℝ := fun a b ↦ by
    refine (integral_congr_ae ?_).trans
      (L2.inner_def (M_w (halfSpaceTraceD (T a))) (halfSpaceTraceD b)).symm
    filter_upwards [hM_w_ae (halfSpaceTraceD (T a))] with y hy
    exact (congrArg (· * halfSpaceTraceD b y) hy.symm).trans (hinner _ _)
  have hLHS_eq : ∀ (a : W1p volume Ω₀ 2) (b : W1p volume (halfSpaceD (E := E)) 2),
      (∫ x in frontier (Ω₀ : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded a x *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω b) x
        ∂μHE[finrank ℝ E]) =
        ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded a,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω b)⟫_ℝ :=
    fun a b ↦
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hinner _ _)).trans
        (L2.inner_def
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded a)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω b))).symm
  have htest_v : ∀ (φ_u : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
      (w : W1p volume (halfSpaceD (E := E)) 2),
      ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded
          (W1p.restrictL (le_top (a := Ω₀)) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_u)),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω w)⟫_ℝ =
      ⟪M_w (halfSpaceTraceD (T (W1p.restrictL (le_top (a := Ω₀))
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ_u)))), halfSpaceTraceD w⟫_ℝ := fun φ_u ↦ by
    let u_φ := W1p.restrictL (le_top (a := Ω₀)) (W1p.ofTestFunctionₗ volume ⊤ 2 φ_u)
    have hcont1 : Continuous (fun w : W1p volume (halfSpaceD (E := E)) 2 ↦
        ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded u_φ,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω w)⟫_ℝ) :=
      continuous_const.inner
        ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded).continuous.comp
          E_Ω.continuous)
    have hcont2 : Continuous (fun w : W1p volume (halfSpaceD (E := E)) 2 ↦
        ⟪M_w (halfSpaceTraceD (T u_φ)), halfSpaceTraceD w⟫_ℝ) :=
      continuous_const.inner (continuous_halfSpaceTraceD (E := E))
    exact congrFun ((denseRange_restrictL_ofTestFunction_halfSpaceD (E := E)).equalizer
      hcont1 hcont2 (funext fun φ_v ↦
        (hLHS_eq u_φ _).symm.trans
          ((collar_trace_pullback_testFun h hΩ₀ C hr₂_cut hrcut hrcut₂ hχ_cd hχ_cpt
            hχ_tsupp hη_cd hη_cpt hη_one hη_tsupp hT hE_val φ_u φ_v rfl rfl).trans
            (hRHS_eq u_φ _))))
  have hcontL : Continuous (fun a : W1p volume Ω₀ 2 ↦
      ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded a,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded (E_Ω v)⟫_ℝ) :=
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀ h.isBounded).continuous.inner
      continuous_const
  have hcontR : Continuous (fun a : W1p volume Ω₀ 2 ↦
      ⟪M_w (halfSpaceTraceD (T a)), halfSpaceTraceD v⟫_ℝ) :=
    (M_w.continuous.comp ((continuous_halfSpaceTraceD (E := E)).comp T.continuous)).inner
      continuous_const
  have hmain := congrFun
    ((W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2)
      ENNReal.ofNat_ne_top hΩ₀ h.isBounded).equalizer
      hcontL hcontR (funext fun φ_u ↦ htest_v φ_u v)) u
  exact (hLHS_eq u v).trans (hmain.trans (hRHS_eq u v).symm)

end CollarPullbackIntegrals

end TauCeti
