/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalShift
public import TauCeti.Analysis.Sobolev.W1p.Translation

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary-Chart Cone Savaré Shift Estimate for Steklov Eigenfunctions

This module proves `TauCeti.exists_boundary_chart_cone_shift_bound`: in any Lipschitz boundary
chart `(e, φ, a, b)` with smooth cutoff `ψ` supported in `e⁻¹(normalCylinder a b)`, every Steklov
eigenfunction `u` satisfies the inward-cone `L^2` gradient shift bound of order `‖hc‖^{1/2}` on
the normal epigraph `normalEpigraph ⟨φ, _⟩`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

section BoundaryChartShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Restriction of a `W^{1,2}` function does not increase the `L^2` norm of its value. -/
lemma norm_value_restrictL_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {U V : Opens X} (hUV : U ≤ V) (u : W1p volume V 2) :
    ‖W1p.value (W1p.restrictL hUV u)‖ ≤ ‖W1p.value u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← W1p.integral_value_sq_eq_norm_value_sq (W1p.restrictL hUV u),
    ← W1p.integral_value_sq_eq_norm_value_sq u]
  have hcong : ∫ x in (U : Set X), (W1p.value (W1p.restrictL hUV u) x) ^ 2 ∂volume =
      ∫ x in (U : Set X), (W1p.value u x) ^ 2 ∂volume :=
    integral_congr_ae ((W1p.value_restrictL_ae hUV u).mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [hcong]
  exact setIntegral_mono_set (Lp.memLp (W1p.value u)).integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (SetLike.coe_subset_coe.mpr hUV).eventuallySubset

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Translation by an inward cone vector preserves the normal epigraph of an `L`-Lipschitz graph. -/
lemma cone_mapsTo_normalEpigraph {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {hc : WithLp 2 (ℝ × E)} (hhc : (L : ℝ) * ‖hc.snd‖ < hc.fst) :
    MapsTo (· + hc)
      (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E)))
      (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))) := fun z hz ↦ by
  rw [SetLike.mem_coe, mem_normalEpigraph] at hz ⊢
  dsimp only [ContinuousMap.coe_mk] at hz ⊢
  have hlip := hφ.dist_le_mul (z.snd + hc.snd) z.snd
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hlip
  have hle : φ (z.snd + hc.snd) - φ z.snd ≤ (L : ℝ) * ‖hc.snd‖ := (le_abs_self _).trans hlip
  have hfst : (z + hc).fst = z.fst + hc.fst := rfl
  have hsnd : (z + hc).snd = z.snd + hc.snd := rfl
  rw [hfst, hsnd]; linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Set-level characterization of a Lipschitz chart inside `e ⁻¹' normalCylinder a b`. -/
lemma inter_preimage_normalCylinder_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b) :
    (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b =
      e ⁻¹' ((normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × E))) ∩ normalCylinder a b) := by
  have hchar := ((Set.isLipschitzChartWith_iff ..).1 hchart).2.2.2.2
  ext y
  simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, mem_normalEpigraph]
  refine ⟨fun ⟨hyΩ, hyc⟩ ↦ ⟨?_, hyc⟩, fun ⟨hyO, hyc⟩ ↦ ⟨?_, hyc⟩⟩
  · have hiff := hchar (e y) hyc
    rw [e.symm_apply_apply] at hiff
    exact hiff.1 hyΩ
  · have hiff := hchar (e y) hyc
    rw [e.symm_apply_apply] at hiff
    exact hiff.2 hyO

/-- Almost-everywhere formula for the gradient of `W1p.lipschitzChartLocalizeL`. -/
lemma gradient_lipschitzChartLocalizeL_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (u : W1p volume Ω 2) :
    W1p.gradient (W1p.lipschitzChartLocalizeL hchart ψ hψ hM
        (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u)
      =ᵐ[volume.restrict (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × E)))]
      fun z ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ e.linearIsometryEquiv
          (W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u) y))
        (e.symm z) := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  let Vch : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e hchart.lipschitzWith.continuous
  have hO_coord : (O : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Vch : Set (WithLp 2 (ℝ × E))) :=
    coe_normalEpigraph_eq_preimage e hchart.lipschitzWith.continuous
  have hs : (Vch : Set (WithLp 2 (ℝ × E))) ∩ tsupport ψ ⊆ (Ω ⊓ Vch : Opens _) := fun _ hx ↦
    ⟨chartEpigraph_inter_tsupport_subset hchart hψ_sub hx, hx.1⟩
  rw [W1p.lipschitzChartLocalizeL_apply]
  let loc := W1p.localizeL (inf_le_right : Ω ⊓ Vch ≤ Vch) ψ hψ hM
    (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs (W1p.restrictL inf_le_left u)
  have h1 := W1p.gradient_compAffineIsometryEquivL_ae e.symm hO_coord loc
  have h2 := (ae_restrict_iff' Vch.isOpen.measurableSet).1
    (W1p.gradient_localizeL_ae (inf_le_right : Ω ⊓ Vch ≤ Vch) hψ hM
      (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hs (W1p.restrictL inf_le_left u))
  have h3v := (ae_restrict_iff' (Ω ⊓ Vch).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ Vch ≤ Ω) u)
  have h3g := (ae_restrict_iff' (Ω ⊓ Vch).isOpen.measurableSet).1
    (W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ Vch ≤ Ω) u)
  have h4 := (ae_restrict_iff' Ω.isOpen.measurableSet).1
    (W1p.gradient_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u)
  filter_upwards [h1,
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae h2),
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae h3v),
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae h3g),
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae h4),
    ae_restrict_mem O.isOpen.measurableSet] with z hz1 hz2 hz3v hz3g hz4 hzO
  have hzV : e.symm z ∈ (Vch : Set (WithLp 2 (ℝ × E))) := hO_coord.subset hzO
  rw [hz1, hz2 hzV]
  by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
  · have hzU : e.symm z ∈ (Ω ⊓ Vch : Opens _) := ⟨hzΩ, hzV⟩
    rw [indicator_of_mem hzU, indicator_of_mem hzΩ, hz3v hzU, hz3g hzU, ← hz4 hzΩ]; rfl
  · have hzU : e.symm z ∉ (Ω ⊓ Vch : Opens _) := fun h ↦ hzΩ h.1
    rw [indicator_of_notMem hzU, indicator_of_notMem hzΩ, map_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coe_chartEpigraph_eq_preimage
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} (hφ : Continuous φ) :
    (chartEpigraph e hφ : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalEpigraph ⟨φ, hφ⟩ : Set (WithLp 2 (ℝ × E))) := by
  ext y; simp [coe_normalEpigraph_eq_preimage e hφ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_symm_eq_inner_map
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (u v : WithLp 2 (ℝ × E)) :
    ⟪u, e.linearIsometryEquiv.symm v⟫_ℝ = ⟪e.linearIsometryEquiv u, v⟫_ℝ := by
  rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- Pull back a domain integral to the chart epigraph when the integrand is supported in the
chart epigraph and its chart pushforward vanishes outside `e '' Ω`. -/
private lemma setIntegral_domain_eq_epigraph
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {f g : WithLp 2 (ℝ × E) → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ g (e y)))
    (hg0 : ∀ᵐ z ∂volume.restrict
        (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
      e.symm z ∉ (Ω : Set (WithLp 2 (ℝ × E))) → g z = 0) :
    ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), f y ∂volume =
      ∫ z in (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        g z ∂volume := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  let Vch : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e hchart.lipschitzWith.continuous
  have hO_coord : (O : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Vch : Set (WithLp 2 (ℝ × E))) :=
    coe_normalEpigraph_eq_preimage e hchart.lipschitzWith.continuous
  have hVch_coord : (Vch : Set (WithLp 2 (ℝ × E))) = e ⁻¹' (O : Set (WithLp 2 (ℝ × E))) :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  have h1 : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), f y ∂volume =
      ∫ y in ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E)))),
        g (e y) ∂volume := by
    rw [integral_congr_ae hfg,
      ← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator (Ω.isOpen.measurableSet.inter Vch.isOpen.measurableSet)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hyΩ : y ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · by_cases hyV : y ∈ (Vch : Set (WithLp 2 (ℝ × E)))
      · have hyΩV : y ∈ (Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))) :=
          ⟨hyΩ, hyV⟩
        rw [indicator_of_mem hyΩ, indicator_of_mem hyV, indicator_of_mem hyΩV]
      · have hyΩV : y ∉ (Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))) :=
          fun h ↦ hyV h.2
        rw [indicator_of_mem hyΩ, indicator_of_notMem hyV, indicator_of_notMem hyΩV]
    · have hyΩV : y ∉ (Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))) :=
        fun h ↦ hyΩ h.1
      rw [indicator_of_notMem hyΩ, indicator_of_notMem hyΩV]
  rw [h1]
  have hchg : ∫ y in ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E)))),
        g (e y) ∂volume =
      ∫ z in (e '' ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))))),
        g z ∂volume := by
    have hpre : (Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))) =
        e ⁻¹' (e '' ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))))) :=
      (e.injective.preimage_image _).symm
    conv_lhs => rw [hpre]
    exact e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding g _
  rw [hchg]
  have hmeas_img :
      MeasurableSet (e '' ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E))))) :=
    (e.toHomeomorph.isOpenMap _ (Ω.isOpen.inter Vch.isOpen)).measurableSet
  rw [← integral_indicator hmeas_img, ← integral_indicator O.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' O.isOpen.measurableSet).1 hg0] with z hz0
  by_cases hzO : z ∈ (O : Set (WithLp 2 (ℝ × E)))
  · by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · have hmem : z ∈ e '' ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E)))) :=
        ⟨e.symm z, ⟨hzΩ, hO_coord.subset hzO⟩, by simp⟩
      rw [indicator_of_mem hmem, indicator_of_mem hzO]
    · have hnot : z ∉ e '' ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E)))) := by
        rintro ⟨y, ⟨hyΩ, _⟩, rfl⟩
        rw [e.symm_apply_apply] at hzΩ; exact hzΩ hyΩ
      rw [indicator_of_notMem hnot, indicator_of_mem hzO, hz0 hzO hzΩ]
  · have hnot : z ∉ e '' ((Ω : Set (WithLp 2 (ℝ × E))) ∩ (Vch : Set (WithLp 2 (ℝ × E)))) := by
      rintro ⟨y, ⟨_, hyV⟩, rfl⟩; exact hzO (hVch_coord.subset hyV)
    rw [indicator_of_notMem hnot, indicator_of_notMem hzO]

/-- Split the epigraph inner product against `∇(τ_{hc} w - w)` into the shifted interior term on
`O + hc` and the boundary-shell term on `O \ (O + hc)`. -/
private lemma boundary_chart_term3_split
    {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {F_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF_mem : MemLp F_ext 2 volume)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    (w : W1p volume (normalEpigraph ⟨φ, hφ.continuous⟩) 2) :
    let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hφ.continuous⟩
    let Oh : Set (WithLp 2 (ℝ × E)) := (· + hc) '' (O : Set (WithLp 2 (ℝ × E)))
    ∫ z in (O : Set (WithLp 2 (ℝ × E))),
        ⟪F_ext z,
          W1p.gradient (W1p.translate (cone_mapsTo_normalEpigraph hφ hhc_cone) w - w) z⟫_ℝ ∂volume =
      (∫ z in Oh, ⟪F_ext (z - hc) - F_ext z, W1p.gradient w z⟫_ℝ ∂volume) -
      (∫ z in ((O : Set (WithLp 2 (ℝ × E))) \ Oh), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume) := by
  intro O Oh
  have hmaps := cone_mapsTo_normalEpigraph hφ hhc_cone
  have hOh_sub : Oh ⊆ (O : Set (WithLp 2 (ℝ × E))) := image_subset_iff.2 hmaps
  have hOh_meas : MeasurableSet Oh := ((Homeomorph.addRight hc).isOpenMap _ O.isOpen).measurableSet
  have hgw_O : MemLp (W1p.gradient w) 2 (volume.restrict (O : Set (WithLp 2 (ℝ × E)))) := Lp.memLp _
  have hgw_Oh : MemLp (W1p.gradient w) 2 (volume.restrict Oh) :=
    hgw_O.mono_measure (Measure.restrict_mono hOh_sub le_rfl)
  have hD_ae : W1p.gradient (W1p.translate hmaps w - w) =ᵐ[volume.restrict (O : Set _)]
      fun z ↦ W1p.gradient w (z + hc) - W1p.gradient w z := by
    rw [W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.translate hmaps w)) (W1p.gradient w),
      W1p.gradient_translate_ae hmaps w] with z hsub ht
    rw [hsub, Pi.sub_apply, ht]
  have hcong : ∫ z in (O : Set _),
        ⟪F_ext z, W1p.gradient (W1p.translate hmaps w - w) z⟫_ℝ ∂volume =
      ∫ z in (O : Set _),
        ⟪F_ext z, W1p.gradient w (z + hc) - W1p.gradient w z⟫_ℝ ∂volume :=
    integral_congr_ae (hD_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  rw [hcong]
  have hgw_shift : MemLp (fun z ↦ W1p.gradient w (z + hc)) 2 (volume.restrict (O : Set _)) := by
    have hqmp := ((measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      hc).restrict_preimage O.isOpen.measurableSet)
    exact (hgw_O.comp_measurePreserving hqmp).mono_measure
      (Measure.restrict_mono (fun _ hz ↦ hmaps hz) le_rfl)
  have hF_O : MemLp F_ext 2 (volume.restrict (O : Set _)) := hF_mem.restrict _
  have hi1 : IntegrableOn (fun z ↦ ⟪F_ext z, W1p.gradient w (z + hc)⟫_ℝ) (O : Set _) volume :=
    hF_O.integrable_inner hgw_shift
  have hi2 : IntegrableOn (fun z ↦ ⟪F_ext z, W1p.gradient w z⟫_ℝ) (O : Set _) volume :=
    hF_O.integrable_inner hgw_O
  have hsub_int :
      ∫ z in (O : Set _), ⟪F_ext z, W1p.gradient w (z + hc) - W1p.gradient w z⟫_ℝ ∂volume =
      (∫ z in (O : Set _), ⟪F_ext z, W1p.gradient w (z + hc)⟫_ℝ ∂volume) -
      (∫ z in (O : Set _), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume) := by
    simp_rw [inner_sub_right]; exact integral_sub hi1 hi2
  rw [hsub_int]
  have hchg : ∫ z in (O : Set _), ⟪F_ext z, W1p.gradient w (z + hc)⟫_ℝ ∂volume =
      ∫ z in Oh, ⟪F_ext (z - hc), W1p.gradient w z⟫_ℝ ∂volume := by
    have hpre : (O : Set (WithLp 2 (ℝ × E))) = (· + hc) ⁻¹' Oh :=
      ((add_left_injective hc).preimage_image _).symm
    have h := (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      hc).setIntegral_preimage_emb (MeasurableEquiv.addRight hc).measurableEmbedding
      (fun z ↦ ⟪F_ext (z - hc), W1p.gradient w z⟫_ℝ) Oh
    rw [← hpre] at h
    simpa only [add_sub_cancel_right] using h
  have hunion : (O : Set (WithLp 2 (ℝ × E))) = Oh ∪ ((O : Set (WithLp 2 (ℝ × E))) \ Oh) :=
    (union_sdiff_cancel hOh_sub).symm
  have hsplit2 : ∫ z in (O : Set _), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume =
      (∫ z in Oh, ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume) +
      (∫ z in ((O : Set _) \ Oh), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume) := by
    have h := setIntegral_union disjoint_sdiff_self_right (O.isOpen.measurableSet.diff hOh_meas)
      (hi2.mono_set hOh_sub) (hi2.mono_set sdiff_subset)
    rwa [← hunion] at h
  rw [hchg, hsplit2]
  have hi1' : IntegrableOn (fun z ↦ ⟪F_ext (z - hc), W1p.gradient w z⟫_ℝ) Oh volume :=
    ((hF_mem.comp_measurePreserving
      (measurePreserving_sub_right volume hc)).restrict Oh).integrable_inner hgw_Oh
  have hcomb : (∫ z in Oh, ⟪F_ext (z - hc), W1p.gradient w z⟫_ℝ ∂volume) -
      (∫ z in Oh, ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume) =
      ∫ z in Oh, ⟪F_ext (z - hc) - F_ext z, W1p.gradient w z⟫_ℝ ∂volume := by
    rw [← integral_sub hi1' (hi2.mono_set hOh_sub)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (inner_sub_left _ _ _).symm)
  linarith

/-- Vertical-strip bound for the boundary-shell integral `∫_{O \ (O + hc)} ⟪F_ext, ∇w⟫`. -/
private lemma boundary_chart_term3_strip
    {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (ob : OrthonormalBasis (Fin (finrank ℝ (WithLp 2 (ℝ × E)))) ℝ (WithLp 2 (ℝ × E)))
    {F_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF_mem : MemLp F_ext 2 volume)
    (fi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hfi_ae : ∀ i, W1p.value (fi i) =ᵐ[volume] fun z ↦ ⟪ob i, F_ext z⟫_ℝ)
    {ci : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → ℝ} (hci : ∀ i, 0 ≤ ci i)
    (hfi_norm : ∀ i, ‖fi i‖ ≤ ci i)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    (w : W1p volume (normalEpigraph ⟨φ, hφ.continuous⟩) 2) :
    let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hφ.continuous⟩
    let Oh : Set (WithLp 2 (ℝ × E)) := (· + hc) '' (O : Set (WithLp 2 (ℝ × E)))
    |∫ z in ((O : Set (WithLp 2 (ℝ × E))) \ Oh), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume| ≤
      (∑ i, ci i) * Real.sqrt ((L : ℝ) + 1) * ‖hc‖ ^ (1 / 2 : ℝ) * ‖W1p.gradient w‖ := by
  intro O Oh
  have hhc_pos : 0 < ‖hc‖ := by
    have hfst : 0 < hc.fst :=
      lt_of_le_of_lt (mul_nonneg L.coe_nonneg (norm_nonneg _)) hhc_cone
    exact norm_pos_iff.2 fun h0 ↦ by simp [h0] at hfst
  let C_F : ℝ := ∑ i, ci i
  have hC_F : 0 ≤ C_F := Finset.sum_nonneg fun i _ ↦ hci i
  let δ : ℝ := ((L : ℝ) + 1) * ‖hc‖
  have hδ : 0 < δ := by positivity
  let Strip : Set (WithLp 2 (ℝ × E)) := {z | φ z.snd < z.fst ∧ z.fst ≤ φ z.snd + δ}
  have hdiff_sub : (O : Set (WithLp 2 (ℝ × E))) \ Oh ⊆ Strip := by
    rintro z ⟨hzO, hzOh⟩
    rw [SetLike.mem_coe, mem_normalEpigraph] at hzO
    dsimp only [ContinuousMap.coe_mk] at hzO
    refine ⟨hzO, ?_⟩
    have hnot : z - hc ∉ (O : Set (WithLp 2 (ℝ × E))) :=
      fun hmem ↦ hzOh ⟨z - hc, hmem, sub_add_cancel z hc⟩
    have hle1 : z.fst - hc.fst ≤ φ (z.snd - hc.snd) := by
      rw [SetLike.mem_coe, mem_normalEpigraph] at hnot
      dsimp only [ContinuousMap.coe_mk] at hnot
      exact not_lt.1 hnot
    have hlip := hφ.dist_le_mul (z.snd - hc.snd) z.snd
    rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hlip
    have hle2 : φ (z.snd - hc.snd) - φ z.snd ≤ (L : ℝ) * ‖hc.snd‖ := (le_abs_self _).trans hlip
    have hfst_le : hc.fst ≤ ‖hc‖ :=
      (le_abs_self hc.fst).trans (by simpa [Real.norm_eq_abs] using WithLp.norm_fst_le (x := hc))
    have hL_le : (L : ℝ) * ‖hc.snd‖ ≤ (L : ℝ) * ‖hc‖ :=
      mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := hc)) L.coe_nonneg
    dsimp only [δ]; linarith
  have hF_strip_sq : ∫ z in Strip, ‖F_ext z‖ ^ 2 ∂volume ≤ δ * C_F ^ 2 := by
    have hexp : ∀ z : WithLp 2 (ℝ × E),
        ‖F_ext z‖ ^ 2 = ∑ i : Fin (finrank ℝ (WithLp 2 (ℝ × E))), ⟪ob i, F_ext z⟫_ℝ ^ 2 :=
      fun z ↦ (ob.sum_sq_inner_right (F_ext z)).symm
    have hi_F (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
        IntegrableOn (fun z ↦ ⟪ob i, F_ext z⟫_ℝ ^ 2) Strip volume := by
      have hm : MemLp (fun z ↦ ⟪ob i, F_ext z⟫_ℝ) 2 (volume.restrict Strip) :=
        (hF_mem.mono_measure Measure.restrict_le_self).of_le
          (aestronglyMeasurable_const.inner
            (hF_mem.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs]
            simpa [ob.orthonormal.1 i] using abs_real_inner_le_norm (ob i) (F_ext z))
      exact hm.integrable_sq
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ hi_F i]
    have hterm_i (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
        ∫ z in Strip, ⟪ob i, F_ext z⟫_ℝ ^ 2 ∂volume ≤ δ * (ci i) ^ 2 := by
      have hcong : ∫ z in Strip, ⟪ob i, F_ext z⟫_ℝ ^ 2 ∂volume =
          ∫ z in Strip, (W1p.value (fi i) z) ^ 2 ∂volume :=
        integral_congr_ae ((ae_restrict_of_ae (hfi_ae i)).mono fun _ hz ↦ by dsimp only; rw [hz])
      rw [hcong]
      exact (setIntegral_strip_sq_le hφ.continuous hδ (fi i)).trans (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (hci i)).2 (hfi_norm i)) hδ.le)
    calc ∑ i, ∫ z in Strip, ⟪ob i, F_ext z⟫_ℝ ^ 2 ∂volume
        ≤ ∑ i, δ * (ci i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_i i
      _ = δ * ∑ i, (ci i) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ δ * C_F ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hci i) hδ.le
  have hF_diff_sqrt :
      Real.sqrt (∫ z in ((O : Set _) \ Oh), ‖F_ext z‖ ^ 2 ∂volume) ≤
      Real.sqrt ((L : ℝ) + 1) * ‖hc‖ ^ (1 / 2 : ℝ) * C_F := by
    have hle : ∫ z in ((O : Set _) \ Oh), ‖F_ext z‖ ^ 2 ∂volume ≤ δ * C_F ^ 2 :=
      (setIntegral_mono_set (hF_mem.norm.integrable_sq.mono_measure Measure.restrict_le_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_sub.eventuallySubset).trans hF_strip_sq
    calc Real.sqrt (∫ z in ((O : Set _) \ Oh), ‖F_ext z‖ ^ 2 ∂volume)
        ≤ Real.sqrt (δ * C_F ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt δ * C_F := by rw [Real.sqrt_mul hδ.le, Real.sqrt_sq hC_F]
      _ = Real.sqrt ((L : ℝ) + 1) * ‖hc‖ ^ (1 / 2 : ℝ) * C_F := by
          rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
  have hgw_O : MemLp (W1p.gradient w) 2 (volume.restrict (O : Set _)) := Lp.memLp _
  have hgw_diff : MemLp (W1p.gradient w) 2 (volume.restrict ((O : Set _) \ Oh)) :=
    hgw_O.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  have hgw_diff_sqrt :
      Real.sqrt (∫ z in ((O : Set _) \ Oh), ‖W1p.gradient w z‖ ^ 2 ∂volume) ≤ ‖W1p.gradient w‖ := by
    have hle :
        ∫ z in ((O : Set _) \ Oh), ‖W1p.gradient w z‖ ^ 2 ∂volume ≤ ‖W1p.gradient w‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
      exact setIntegral_mono_set hgw_O.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _) sdiff_subset.eventuallySubset
    calc Real.sqrt (∫ z in ((O : Set _) \ Oh), ‖W1p.gradient w z‖ ^ 2 ∂volume)
        ≤ Real.sqrt (‖W1p.gradient w‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = ‖W1p.gradient w‖ := Real.sqrt_sq (norm_nonneg _)
  have hcs := setIntegral_norm_mul_norm_le (hF_mem.mono_measure Measure.restrict_le_self) hgw_diff
  calc |∫ z in ((O : Set _) \ Oh), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume|
      ≤ ∫ z in ((O : Set _) \ Oh), |⟪F_ext z, W1p.gradient w z⟫_ℝ| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in ((O : Set _) \ Oh), ‖F_ext z‖ * ‖W1p.gradient w z‖ ∂volume :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((hF_mem.mono_measure Measure.restrict_le_self).norm.integrable_mul hgw_diff.norm)
          (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)
    _ ≤ Real.sqrt (∫ z in ((O : Set _) \ Oh), ‖F_ext z‖ ^ 2 ∂volume) *
          Real.sqrt (∫ z in ((O : Set _) \ Oh), ‖W1p.gradient w z‖ ^ 2 ∂volume) := hcs
    _ ≤ (Real.sqrt ((L : ℝ) + 1) * ‖hc‖ ^ (1 / 2 : ℝ) * C_F) * ‖W1p.gradient w‖ := by gcongr
    _ = C_F * Real.sqrt ((L : ℝ) + 1) * ‖hc‖ ^ (1 / 2 : ℝ) * ‖W1p.gradient w‖ := by ring

/-- Global `L^2` membership of the pushed-forward vector field
`z ↦ e.linearIsometryEquiv ((T u)(e⁻¹ z) • ∇ψ(e⁻¹ z))`. -/
private lemma boundary_chart_F_ext_memLp
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (v : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    MemLp (fun z ↦ e.linearIsometryEquiv (W1p.value v (e.symm z) • ∇ ψ (e.symm z))) 2 volume := by
  have hv_mem : MemLp (W1p.value v) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value v)
  have hv_comp : MemLp (fun z ↦ W1p.value v (e.symm z)) 2 volume :=
    hv_mem.comp_measurePreserving e.symm.measurePreserving
  have hmeas_g : AEStronglyMeasurable (fun z ↦ ∇ ψ (e.symm z)) volume :=
    ((hψ.continuous_gradient (by simp)).comp e.symm.continuous).aestronglyMeasurable
  refine hv_comp.of_le_mul (c := M)
    (e.linearIsometryEquiv.continuous.comp_aestronglyMeasurable
      (hv_comp.aestronglyMeasurable.smul hmeas_g))
    (Eventually.of_forall fun z ↦ ?_)
  rw [e.linearIsometryEquiv.norm_map, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hgM (e.symm z)) (norm_nonneg _)

/-- Coordinate Sobolev components `fi` of the pushed-forward vector field `F_ext`. -/
private lemma boundary_chart_term3_coords
    {Ω : Opens (WithLp 2 (ℝ × E))}
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (ob : OrthonormalBasis (Fin (finrank ℝ (WithLp 2 (ℝ × E)))) ℝ (WithLp 2 (ℝ × E)))
    {Mgi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → ℝ}
    (hMgi : ∀ i, 0 ≤ Mgi i)
    (hMgi_v : ∀ i y, |⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ| ≤ Mgi i)
    (hMgi_g : ∀ i y, ‖∇ (fun y ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ) y‖ ≤ Mgi i)
    (u : W1p volume Ω 2) :
    ∃ fi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2,
      (∀ i, W1p.value (fi i) =ᵐ[volume] fun z ↦
        ⟪ob i, e.linearIsometryEquiv (W1p.value (T u) (e.symm z) • ∇ ψ (e.symm z))⟫_ℝ) ∧
      (∀ i, ‖fi i‖ ≤ 2 * Mgi i * ‖T‖ * ‖u‖) := by
  have htop_coord : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      e.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  have hgrad_coord_smooth (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
      ContDiff ℝ ∞ (fun y : WithLp 2 (ℝ × E) ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ) :=
    ContDiff.inner ℝ contDiff_const (hψ.gradient_right (by simp))
  let fi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    fun i ↦ W1p.compAffineIsometryEquivL e.symm htop_coord
      (W1p.contDiffSMul (fun y ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ)
        (hgrad_coord_smooth i) (hMgi i) (fun y _ ↦ hMgi_v i y) (fun y _ ↦ hMgi_g i y) (T u))
  refine ⟨fi, fun i ↦ ?_, fun i ↦ ?_⟩
  · have ha := W1p.value_compAffineIsometryEquivL_ae e.symm htop_coord
      (W1p.contDiffSMul (fun y ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ)
        (hgrad_coord_smooth i) (hMgi i) (fun y _ ↦ hMgi_v i y) (fun y _ ↦ hMgi_g i y) (T u))
    have hb' := W1p.value_contDiffSMul_ae (hgrad_coord_smooth i) (hMgi i)
      (fun y _ ↦ hMgi_v i y) (fun y _ ↦ hMgi_g i y) (T u)
    simp only [Opens.coe_top, Measure.restrict_univ] at ha hb'
    refine (ha.trans (e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hb')).mono
      fun z hz ↦ ?_
    rw [hz]
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, map_smul, inner_smul_right, mul_comm]
    congr 1
    rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  · calc ‖fi i‖
        ≤ ‖W1p.contDiffSMul (fun y ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ)
            (hgrad_coord_smooth i) (hMgi i) (fun y _ ↦ hMgi_v i y)
            (fun y _ ↦ hMgi_g i y) (T u)‖ :=
          W1p.norm_compAffineIsometryEquivL_le _ _ _
      _ ≤ 2 * Mgi i * ‖T u‖ := W1p.norm_contDiffSMul_le _ _ _ _ _
      _ ≤ 2 * Mgi i * (‖T‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm u) (mul_nonneg zero_le_two (hMgi i))
      _ = 2 * Mgi i * ‖T‖ * ‖u‖ := by ring

/-- Transfer the Term 3 domain integral `∫_Ω ⟪u ∇ψ, ∇V⟫` to the epigraph integral `∫_O ⟪F_ext, ∇D⟫`.
-/
private lemma boundary_chart_term3_eq_epigraph
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    (u : W1p volume Ω 2)
    (D : W1p volume (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩) 2)
    {V : W1p volume Ω 2}
    (hV_grad_ae : W1p.gradient V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ e.linearIsometryEquiv.symm (W1p.gradient D (e y)))) :
    ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), ⟪W1p.value u y • ∇ ψ y, W1p.gradient V y⟫_ℝ ∂volume =
      ∫ z in (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        ⟪e.linearIsometryEquiv (W1p.value (T u) (e.symm z) • ∇ ψ (e.symm z)),
          W1p.gradient D z⟫_ℝ ∂volume := by
  have hchar_set := inter_preimage_normalCylinder_eq hchart
  have hres_Tu : W1p.value (T u) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u := by
    have hres_u : W1p.restrictL le_top (T u) = u := by
      simpa using congrArg (fun f : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 ↦ f u) hT
    exact (W1p.value_restrictL_ae le_top (T u)).symm.trans (by rw [hres_u])
  refine setIntegral_domain_eq_epigraph hchart ?_ ?_
  · filter_upwards [hres_Tu, hV_grad_ae] with y hyTu hyV
    rw [hyV]
    by_cases hyV' : y ∈ (chartEpigraph e hchart.lipschitzWith.continuous : Set _)
    · rw [indicator_of_mem hyV', indicator_of_mem hyV', ← hyTu, e.symm_apply_apply y,
        inner_symm_eq_inner_map]
    · rw [indicator_of_notMem hyV', indicator_of_notMem hyV', inner_zero_right]
  · filter_upwards [ae_restrict_mem
      (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩).isOpen.measurableSet] with z hzO hnotΩ
    have hnot_cyl : z ∉ normalCylinder a b := by
      intro hcyl
      have hmem : e.symm z ∈ e ⁻¹' ((normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ :
          Set (WithLp 2 (ℝ × E))) ∩ normalCylinder a b) := by
        change e (e.symm z) ∈ (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ :
          Set (WithLp 2 (ℝ × E))) ∩ normalCylinder a b
        rw [e.apply_symm_apply]
        exact ⟨hzO, hcyl⟩
      exact hnotΩ (hchar_set.symm.subset hmem).1
    have hnot_supp : e.symm z ∉ tsupport ψ := fun hmem ↦ by
      have hcyl : e (e.symm z) ∈ normalCylinder a b := hψ_sub hmem
      rw [e.apply_symm_apply] at hcyl
      exact hnot_cyl hcyl
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot_supp, map_zero, smul_zero,
      inner_zero_left]

/-- Bulk translation bound for `∫_{O + hc} ⟪F_ext (z - hc) - F_ext z, ∇w z⟫`. -/
private lemma boundary_chart_term3_bulk
    {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (ob : OrthonormalBasis (Fin (finrank ℝ (WithLp 2 (ℝ × E)))) ℝ (WithLp 2 (ℝ × E)))
    {F_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF_mem : MemLp F_ext 2 volume)
    (fi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hfi_ae : ∀ i, W1p.value (fi i) =ᵐ[volume] fun z ↦ ⟪ob i, F_ext z⟫_ℝ)
    {ci : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → ℝ}
    (hfi_norm : ∀ i, ‖fi i‖ ≤ ci i)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    (w : W1p volume (normalEpigraph ⟨φ, hφ.continuous⟩) 2) :
    |∫ z in ((· + hc) '' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E)))),
        ⟪F_ext (z - hc) - F_ext z, W1p.gradient w z⟫_ℝ ∂volume| ≤
      (∑ i, ci i) * ‖hc‖ * ‖W1p.gradient w‖ := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hφ.continuous⟩
  have hOh_sub : (· + hc) '' (O : Set (WithLp 2 (ℝ × E))) ⊆ (O : Set (WithLp 2 (ℝ × E))) :=
    image_subset_iff.2 (cone_mapsTo_normalEpigraph hφ hhc_cone)
  have hgw_O : MemLp (W1p.gradient w) 2 (volume.restrict (O : Set (WithLp 2 (ℝ × E)))) := Lp.memLp _
  have hgw_Oh : MemLp (W1p.gradient w) 2
      (volume.restrict ((· + hc) '' (O : Set (WithLp 2 (ℝ × E))))) :=
    hgw_O.mono_measure (Measure.restrict_mono hOh_sub le_rfl)
  have hbd := abs_setIntegral_inner_sub_translate_le ob hF_mem hgw_Oh fi hfi_ae hc
  have hsum_le : ∑ i, ‖W1p.gradient (fi i)‖ ≤ ∑ i, ci i :=
    Finset.sum_le_sum fun i _ ↦ (W1p.norm_gradient_le _).trans (hfi_norm i)
  have hgw_le :
      Real.sqrt (∫ z in ((· + hc) '' (O : Set (WithLp 2 (ℝ × E)))),
        ‖W1p.gradient w z‖ ^ 2 ∂volume) ≤ ‖W1p.gradient w‖ := by
    have hle : ∫ z in ((· + hc) '' (O : Set (WithLp 2 (ℝ × E)))),
        ‖W1p.gradient w z‖ ^ 2 ∂volume ≤ ‖W1p.gradient w‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
      exact setIntegral_mono_set hgw_O.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hOh_sub.eventuallySubset
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  calc |∫ z in ((· + hc) '' (O : Set (WithLp 2 (ℝ × E)))),
          ⟪F_ext (z - hc) - F_ext z, W1p.gradient w z⟫_ℝ ∂volume|
      ≤ ‖hc‖ * (∑ i, ‖W1p.gradient (fi i)‖) *
          Real.sqrt (∫ z in ((· + hc) '' (O : Set (WithLp 2 (ℝ × E)))),
            ‖W1p.gradient w z‖ ^ 2 ∂volume) := hbd
    _ ≤ ‖hc‖ * (∑ i, ci i) * ‖W1p.gradient w‖ := by
        have h1 : 0 ≤ ∑ i, ‖W1p.gradient (fi i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have h2 : 0 ≤ ∑ i, ci i := h1.trans hsum_le
        have h3 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg hc)
        exact mul_le_mul h3 hgw_le (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg hc) h2)
    _ = (∑ i, ci i) * ‖hc‖ * ‖W1p.gradient w‖ := by ring

/-- Bound on Term 3 of the Savaré boundary-chart commutator via translation on `O + hc` and the
vertical-strip trace inequality on the shell `O \ (O + hc)`. -/
private lemma boundary_chart_term3_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    (ob : OrthonormalBasis (Fin (finrank ℝ (WithLp 2 (ℝ × E)))) ℝ (WithLp 2 (ℝ × E)))
    {Mgi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → ℝ}
    (hMgi : ∀ i, 0 ≤ Mgi i)
    (hMgi_v : ∀ i y, |⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ| ≤ Mgi i)
    (hMgi_g : ∀ i y, ‖∇ (fun y ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ) y‖ ≤ Mgi i)
    (u : W1p volume Ω 2)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    {w D : W1p volume (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩) 2}
    (hD_eq : D = W1p.translate (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone) w - w)
    (hw_norm : ‖w‖ ≤ 2 * M * ‖u‖)
    {V : W1p volume Ω 2}
    (hV_grad_ae : W1p.gradient V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ e.linearIsometryEquiv.symm (W1p.gradient D (e y)))) :
    |∫ y in (Ω : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.value u y • ∇ ψ y, W1p.gradient V y⟫_ℝ ∂volume| ≤
      ((2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) * ‖hc‖ +
        (2 * (∑ i, Mgi i) * ‖T‖) * Real.sqrt ((L : ℝ) + 1) * (2 * M) *
          ‖hc‖ ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  let F_ext : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
    e.linearIsometryEquiv (W1p.value (T u) (e.symm z) • ∇ ψ (e.symm z))
  obtain ⟨fi, hfi_ae, hfi_norm⟩ :=
    boundary_chart_term3_coords e hψ T ob hMgi hMgi_v hMgi_g u
  have hF_mem : MemLp F_ext 2 volume := boundary_chart_F_ext_memLp e hψ hgM (T u)
  have heq_O := boundary_chart_term3_eq_epigraph hchart hψ_sub T hT u D hV_grad_ae
  have hsplit := hD_eq ▸ boundary_chart_term3_split hchart.lipschitzWith hF_mem hhc_cone w
  have hsum_eq : ∑ i, 2 * Mgi i * ‖T‖ * ‖u‖ = 2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  have hgw_le : ‖W1p.gradient w‖ ≤ 2 * M * ‖u‖ := (W1p.norm_gradient_le w).trans hw_norm
  have hMg_nn : 0 ≤ ∑ i, Mgi i := Finset.sum_nonneg fun i _ ↦ hMgi i
  have h3a_raw := boundary_chart_term3_bulk hchart.lipschitzWith ob hF_mem fi hfi_ae hfi_norm
    hhc_cone w
  rw [hsum_eq] at h3a_raw
  have h3a : |∫ z in ((· + hc) '' (O : Set (WithLp 2 (ℝ × E)))),
        ⟪F_ext (z - hc) - F_ext z, W1p.gradient w z⟫_ℝ ∂volume| ≤
      (2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) * ‖hc‖ * ‖u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgw_le
      (show 0 ≤ 2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖ * ‖hc‖ by positivity)
    exact h3a_raw.trans (hmul.trans_eq (by ring))
  have h3b_raw := boundary_chart_term3_strip hchart.lipschitzWith ob hF_mem fi hfi_ae
    (fun i ↦ by have := hMgi i; positivity) hfi_norm hhc_cone w
  rw [hsum_eq] at h3b_raw
  have h3b : |∫ z in ((O : Set (WithLp 2 (ℝ × E))) \
        ((· + hc) '' (O : Set (WithLp 2 (ℝ × E))))), ⟪F_ext z, W1p.gradient w z⟫_ℝ ∂volume| ≤
      (2 * (∑ i, Mgi i) * ‖T‖) * Real.sqrt ((L : ℝ) + 1) * (2 * M) *
        ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgw_le
      (show 0 ≤ 2 * (∑ i, Mgi i) * ‖T‖ * ‖u‖ * Real.sqrt ((L : ℝ) + 1) * ‖hc‖ ^ (1 / 2 : ℝ) by
        positivity)
    exact h3b_raw.trans (hmul.trans_eq (by ring))
  rw [heq_O, hsplit]
  exact (abs_sub _ _).trans ((add_le_add h3a h3b).trans_eq (by ring))

/-- Transport a chart-epigraph difference `D ∈ W^{1,2}(O)` vanishing outside
`K' ⊆ normalCylinder a b` back to `V ∈ W^{1,2}(Ω)` with identical `L^2`, gradient, and `W^{1,2}`
norms. -/
private lemma transport_shift_to_domain
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {K' : Set (WithLp 2 (ℝ × E))} (hK'_sub : K' ⊆ normalCylinder a b)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_one : K' ⊆ interior {z | χ z = 1}) (hχ_cpt : HasCompactSupport χ)
    (hχ_tsupp : tsupport χ ⊆ normalCylinder a b)
    {D : W1p volume (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩) 2}
    (hD_zero_off_K' : ∀ᵐ z ∂volume.restrict
      (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
      z ∉ K' → W1p.value D z = 0)
    (hD_grad_zero_off_K' : ∀ᵐ z ∂volume.restrict
      (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
      z ∉ K' → W1p.gradient D z = 0) :
    ∃ V : W1p volume Ω 2,
      W1p.value V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
          (fun y ↦ W1p.value D (e y)) ∧
      W1p.gradient V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
          (fun y ↦ e.linearIsometryEquiv.symm (W1p.gradient D (e y))) ∧
      ‖W1p.value V‖ = ‖W1p.value D‖ ∧
      ‖W1p.gradient V‖ = ‖W1p.gradient D‖ ∧
      ‖V‖ = ‖D‖ := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  let Vch : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e hchart.lipschitzWith.continuous
  have hVch_coord : (Vch : Set (WithLp 2 (ℝ × E))) = e ⁻¹' (O : Set (WithLp 2 (ℝ × E))) :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  have hchar_set : (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b =
      e ⁻¹' ((O : Set (WithLp 2 (ℝ × E))) ∩ normalCylinder a b) :=
    inter_preimage_normalCylinder_eq hchart
  let χΩ : WithLp 2 (ℝ × E) → ℝ := χ ∘ e
  have hχΩ : ContDiff ℝ ∞ χΩ := hχ.comp e.toAffineIsometry.toContinuousAffineMap.contDiff
  have hχΩ_cpt : HasCompactSupport χΩ := hχ_cpt.comp_homeomorph e.toHomeomorph
  obtain ⟨Mχ, hMχ, hχΩM, hgχΩM⟩ :=
    (hχΩ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχΩ_cpt
  have hχΩ_tsupp : tsupport χΩ ⊆ e ⁻¹' normalCylinder a b :=
    (e.continuous.closure_preimage_subset (Function.support χ)).trans (preimage_mono hχ_tsupp)
  let UD : W1p volume Vch 2 := W1p.compAffineIsometryEquivL e hVch_coord D
  have hχΩ_sub_inter : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport χΩ ⊆ (Ω ⊓ Vch : Opens _) :=
    fun _ hy ↦ ⟨hy.1, inter_tsupport_subset_chartEpigraph hchart hχΩ_tsupp hy⟩
  let V : W1p volume Ω 2 :=
    W1p.localizeL (inf_le_left : Ω ⊓ Vch ≤ Ω) χΩ hχΩ hMχ (fun y _ ↦ hχΩM y) (fun y _ ↦ hgχΩM y)
      hχΩ_sub_inter (W1p.restrictL inf_le_right UD)
  have hV_val_ae : W1p.value V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (Vch : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦ W1p.value D (e y)) := by
    have h1 := W1p.value_localizeL_ae (inf_le_left : Ω ⊓ Vch ≤ Ω) hχΩ hMχ
      (fun y _ ↦ hχΩM y) (fun y _ ↦ hgχΩM y) hχΩ_sub_inter (W1p.restrictL inf_le_right UD)
    have h2 := (ae_restrict_iff' (Ω ⊓ Vch).isOpen.measurableSet).1
      (W1p.value_restrictL_ae (inf_le_right : Ω ⊓ Vch ≤ Vch) UD)
    have h3 := (ae_restrict_iff' Vch.isOpen.measurableSet).1
      (W1p.value_compAffineIsometryEquivL_ae e hVch_coord D)
    have h4' := e.measurePreserving.quasiMeasurePreserving.ae
      ((ae_restrict_iff' O.isOpen.measurableSet).1 hD_zero_off_K')
    filter_upwards [h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3, ae_restrict_of_ae h4',
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy1 hy2 hy3 hy4 hyΩ
    rw [hy1]
    by_cases hyV : y ∈ (Vch : Set (WithLp 2 (ℝ × E)))
    · have hyU : y ∈ (Ω ⊓ Vch : Opens _) := ⟨hyΩ, hyV⟩
      rw [indicator_of_mem hyU, indicator_of_mem hyV, hy2 hyU, hy3 hyV]
      by_cases hyK' : e y ∈ K'
      · have hχ1 : χ (e y) = 1 := interior_subset (hχ_one hyK')
        simp [χΩ, hχ1]
      · rw [hy4 (hVch_coord.subset hyV) hyK', smul_zero]
    · have hyU : y ∉ (Ω ⊓ Vch : Opens _) := fun h ↦ hyV h.2
      rw [indicator_of_notMem hyU, indicator_of_notMem hyV]
  have hV_grad_ae : W1p.gradient V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (Vch : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ e.linearIsometryEquiv.symm (W1p.gradient D (e y))) := by
    have h1 := W1p.gradient_localizeL_ae (inf_le_left : Ω ⊓ Vch ≤ Ω) hχΩ hMχ
      (fun y _ ↦ hχΩM y) (fun y _ ↦ hgχΩM y) hχΩ_sub_inter (W1p.restrictL inf_le_right UD)
    have h2v := (ae_restrict_iff' (Ω ⊓ Vch).isOpen.measurableSet).1
      (W1p.value_restrictL_ae (inf_le_right : Ω ⊓ Vch ≤ Vch) UD)
    have h2g := (ae_restrict_iff' (Ω ⊓ Vch).isOpen.measurableSet).1
      (W1p.gradient_restrictL_ae (inf_le_right : Ω ⊓ Vch ≤ Vch) UD)
    have h3v := (ae_restrict_iff' Vch.isOpen.measurableSet).1
      (W1p.value_compAffineIsometryEquivL_ae e hVch_coord D)
    have h3g := (ae_restrict_iff' Vch.isOpen.measurableSet).1
      (W1p.gradient_compAffineIsometryEquivL_ae e hVch_coord D)
    have h4v := e.measurePreserving.quasiMeasurePreserving.ae
      ((ae_restrict_iff' O.isOpen.measurableSet).1 hD_zero_off_K')
    have h4g := e.measurePreserving.quasiMeasurePreserving.ae
      ((ae_restrict_iff' O.isOpen.measurableSet).1 hD_grad_zero_off_K')
    filter_upwards [h1, ae_restrict_of_ae h2v, ae_restrict_of_ae h2g, ae_restrict_of_ae h3v,
      ae_restrict_of_ae h3g, ae_restrict_of_ae h4v, ae_restrict_of_ae h4g,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy1 hy2v hy2g hy3v hy3g hy4v hy4g hyΩ
    rw [hy1]
    by_cases hyV : y ∈ (Vch : Set (WithLp 2 (ℝ × E)))
    · have hyU : y ∈ (Ω ⊓ Vch : Opens _) := ⟨hyΩ, hyV⟩
      rw [indicator_of_mem hyU, indicator_of_mem hyV, hy2v hyU, hy2g hyU, hy3v hyV, hy3g hyV]
      by_cases hyK' : e y ∈ K'
      · have hχ1 : χ (e y) = 1 := interior_subset (hχ_one hyK')
        have hχ_ev : χ =ᶠ[𝓝 (e y)] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds (hχ_one hyK')) fun _ hz ↦
            interior_subset hz
        have hχΩ_ev : χΩ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := e.continuous.continuousAt.eventually hχ_ev
        have hgχ0 : ∇ χΩ y = 0 := by rw [gradient, hχΩ_ev.fderiv_eq, fderiv_const_apply, map_zero]
        simp [χΩ, hχ1, hgχ0]
      · rw [hy4v (hVch_coord.subset hyV) hyK', hy4g (hVch_coord.subset hyV) hyK',
          map_zero, smul_zero, zero_smul, add_zero]
    · have hyU : y ∉ (Ω ⊓ Vch : Opens _) := fun h ↦ hyV h.2
      rw [indicator_of_notMem hyU, indicator_of_notMem hyV]
  have hV_val_norm : ‖W1p.value V‖ = ‖W1p.value D‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← W1p.integral_value_sq_eq_norm_value_sq V, ← W1p.integral_value_sq_eq_norm_value_sq D]
    refine setIntegral_domain_eq_epigraph hchart ?_ ?_
    · refine hV_val_ae.mono fun y hy ↦ ?_
      dsimp only; rw [hy]
      by_cases hyV : y ∈ (Vch : Set (WithLp 2 (ℝ × E)))
      · rw [indicator_of_mem hyV, indicator_of_mem hyV]
      · rw [indicator_of_notMem hyV, indicator_of_notMem hyV, zero_pow two_ne_zero]
    · filter_upwards [hD_zero_off_K', ae_restrict_mem O.isOpen.measurableSet] with z hz0 hzO hnotΩ
      have hnotK' : z ∉ K' := fun hk ↦
        hnotΩ ((hchar_set.symm.subset (show e (e.symm z) ∈ (O : Set _) ∩ normalCylinder a b by
          rw [e.apply_symm_apply]; exact ⟨hzO, hK'_sub hk⟩)).1)
      rw [hz0 hnotK', zero_pow two_ne_zero]
  have hV_grad_norm : ‖W1p.gradient V‖ = ‖W1p.gradient D‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq V,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq D]
    refine setIntegral_domain_eq_epigraph hchart ?_ ?_
    · refine hV_grad_ae.mono fun y hy ↦ ?_
      dsimp only; rw [hy]
      by_cases hyV : y ∈ (Vch : Set (WithLp 2 (ℝ × E)))
      · rw [indicator_of_mem hyV, indicator_of_mem hyV, LinearIsometryEquiv.norm_map]
      · rw [indicator_of_notMem hyV, indicator_of_notMem hyV, norm_zero, zero_pow two_ne_zero]
    · filter_upwards [hD_grad_zero_off_K', ae_restrict_mem O.isOpen.measurableSet] with
        z hz0 hzO hnotΩ
      have hnotK' : z ∉ K' := fun hk ↦
        hnotΩ ((hchar_set.symm.subset (show e (e.symm z) ∈ (O : Set _) ∩ normalCylinder a b by
          rw [e.apply_symm_apply]; exact ⟨hzO, hK'_sub hk⟩)).1)
      rw [hz0 hnotK', norm_zero, zero_pow two_ne_zero]
  have hV_norm_eq : ‖V‖ = ‖D‖ := (sq_eq_sq₀ (norm_nonneg V) (norm_nonneg D)).1 <| by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq V,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq D, hV_val_norm, hV_grad_norm]
  exact ⟨V, hV_val_ae, hV_grad_ae, hV_val_norm, hV_grad_norm, hV_norm_eq⟩

/-- Energy monotonicity and `H^1` norm bound for the inward-cone shift `D = τ_{hc} w - w`. -/
private lemma boundary_chart_shift_grad_and_norm
    {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (w : W1p volume (normalEpigraph ⟨φ, hφ.continuous⟩) 2)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst) :
    let D := W1p.translate (cone_mapsTo_normalEpigraph hφ hhc_cone) w - w
    ‖W1p.gradient D‖ ^ 2 ≤ -2 * ⟪W1p.gradient w, W1p.gradient D⟫_ℝ ∧ ‖D‖ ≤ 2 * ‖w‖ := by
  intro D
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hφ.continuous⟩
  have hmaps := cone_mapsTo_normalEpigraph hφ hhc_cone
  let τw : W1p volume O 2 := W1p.translate hmaps w
  have hpre : (O : Set (WithLp 2 (ℝ × E))) =
      (· + hc) ⁻¹' ((· + hc) '' (O : Set (WithLp 2 (ℝ × E)))) :=
    ((add_left_injective hc).preimage_image _).symm
  have hnorm_τ_le : ‖W1p.gradient τw‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq τw,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
    have hcong : ∫ z in (O : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient τw z‖ ^ 2 ∂volume =
        ∫ z in (O : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient w (z + hc)‖ ^ 2 ∂volume :=
      integral_congr_ae ((W1p.gradient_translate_ae hmaps w).mono fun _ hz ↦ by dsimp only; rw [hz])
    rw [hcong]
    have hchg := (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      hc).setIntegral_preimage_emb (MeasurableEquiv.addRight hc).measurableEmbedding
      (fun z ↦ ‖W1p.gradient w z‖ ^ 2) ((· + hc) '' (O : Set (WithLp 2 (ℝ × E))))
    rw [← hpre] at hchg
    rw [hchg]
    exact setIntegral_mono_set (Lp.memLp (W1p.gradient w)).norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (image_subset_iff.2 hmaps).eventuallySubset
  have hD_grad_sq_le : ‖W1p.gradient D‖ ^ 2 ≤ -2 * ⟪W1p.gradient w, W1p.gradient D⟫_ℝ := by
    rw [W1p.gradient_sub τw w, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (W1p.gradient τw) (W1p.gradient w)]
    linarith
  have hτ_val_le : ‖W1p.value τw‖ ^ 2 ≤ ‖W1p.value w‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq τw, ← W1p.integral_value_sq_eq_norm_value_sq w]
    have hcong : ∫ z in (O : Set (WithLp 2 (ℝ × E))), (W1p.value τw z) ^ 2 ∂volume =
        ∫ z in (O : Set (WithLp 2 (ℝ × E))), (W1p.value w (z + hc)) ^ 2 ∂volume :=
      integral_congr_ae ((W1p.value_translate_ae hmaps w).mono fun _ hz ↦ by dsimp only; rw [hz])
    rw [hcong]
    have hchg := (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      hc).setIntegral_preimage_emb (MeasurableEquiv.addRight hc).measurableEmbedding
      (fun z ↦ (W1p.value w z) ^ 2) ((· + hc) '' (O : Set (WithLp 2 (ℝ × E))))
    rw [← hpre] at hchg
    rw [hchg]
    exact setIntegral_mono_set (Lp.memLp (W1p.value w)).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (image_subset_iff.2 hmaps).eventuallySubset
  have hτ_norm_le : ‖τw‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg τw) (norm_nonneg w)).1 <| by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq τw,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w]
    linarith
  exact ⟨hD_grad_sq_le, (norm_sub_le τw w).trans (by linarith)⟩

/-- On the normal epigraph `O`, the chart localization `w` equals the restriction of the
whole-space extension `W_ext = (ψ · T u) ∘ e⁻¹`. -/
private lemma boundary_chart_localize_eq_restrictL
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    (u : W1p volume Ω 2) :
    W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u =
      W1p.restrictL (le_top : normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ ≤ ⊤)
        (W1p.compAffineIsometryEquivL e.symm (by simp)
          (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) (T u))) := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  have hchar_set := inter_preimage_normalCylinder_eq hchart
  have htop_coord : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      e.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  have hres_Tu : W1p.value (T u) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u := by
    have hres_u : W1p.restrictL le_top (T u) = u := by
      simpa using congrArg (fun f : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 ↦ f u) hT
    exact (W1p.value_restrictL_ae le_top (T u)).symm.trans (by rw [hres_u])
  let W_ext : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL e.symm htop_coord
      (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) (T u))
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := W1p.value_lipschitzChartLocalizeL_ae hchart hψ hM
    (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u
  have h2 := W1p.value_restrictL_ae (le_top : O ≤ ⊤) W_ext
  have h3 : W1p.value W_ext =ᵐ[volume]
      fun z ↦ ψ (e.symm z) • W1p.value (T u) (e.symm z) := by
    have ha := W1p.value_compAffineIsometryEquivL_ae e.symm htop_coord
      (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) (T u))
    have hb' := W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) (T u)
    simp only [Opens.coe_top, Measure.restrict_univ] at ha hb'
    exact ha.trans (e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hb')
  have hTu_pull := e.symm.measurePreserving.quasiMeasurePreserving.ae
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hres_Tu)
  filter_upwards [h1, h2, ae_restrict_of_ae h3, ae_restrict_of_ae hTu_pull,
    ae_restrict_mem O.isOpen.measurableSet] with z hz1 hz2 hz3 hzTu hzO
  rw [hz1, hz2, hz3]
  by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
  · rw [indicator_of_mem hzΩ, hzTu hzΩ]
  · rw [indicator_of_notMem hzΩ]
    have hnot_cyl : z ∉ normalCylinder a b := fun hcyl ↦ by
      have hmem : e.symm z ∈ e ⁻¹' ((O : Set (WithLp 2 (ℝ × E))) ∩ normalCylinder a b) := by
        change e (e.symm z) ∈ (O : Set (WithLp 2 (ℝ × E))) ∩ normalCylinder a b
        rw [e.apply_symm_apply]
        exact ⟨hzO, hcyl⟩
      exact hzΩ (hchar_set.symm.subset hmem).1
    have hnot_supp : e.symm z ∉ tsupport ψ := fun hmem ↦ by
      have hcyl : e (e.symm z) ∈ normalCylinder a b := hψ_sub hmem
      rw [e.apply_symm_apply] at hcyl
      exact hnot_cyl hcyl
    rw [image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul]

/-- For any whole-space `W_ext ∈ W^{1,2}(ℝ^d)` and inward cone shift `hc` on an open set `O`, the
`L^2(O)` difference of `W_ext|_O` is bounded by `‖hc‖ * ‖W_ext‖`. -/
private lemma norm_value_translate_sub_restrictL_le
    {O : Opens (WithLp 2 (ℝ × E))} {hc : WithLp 2 (ℝ × E)}
    (hmaps : MapsTo (· + hc) (O : Set (WithLp 2 (ℝ × E))) (O : Set (WithLp 2 (ℝ × E))))
    (W_ext : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    ‖W1p.value (W1p.translate hmaps (W1p.restrictL (le_top : O ≤ ⊤) W_ext) -
        W1p.restrictL (le_top : O ≤ ⊤) W_ext)‖ ≤ ‖hc‖ * ‖W_ext‖ := by
  let w : W1p volume O 2 := W1p.restrictL (le_top : O ≤ ⊤) W_ext
  let q := W1p.differenceQuotient le_rfl hc 1 (mapsTo_univ (· + (1 : ℝ) • hc) _) W_ext
  have hD_eq : W1p.translate hmaps w - w = W1p.restrictL (le_top : O ≤ ⊤) q := by
    refine W1p.ext_value (Lp.ext ?_)
    have h2 := W1p.value_translate_ae hmaps w
    have h3 : W1p.value w =ᵐ[volume.restrict (O : Set (WithLp 2 (ℝ × E)))] W1p.value W_ext :=
      W1p.value_restrictL_ae (le_top : O ≤ ⊤) W_ext
    have h3' := ((measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
      hc).restrict_preimage O.isOpen.measurableSet).quasiMeasurePreserving.ae_eq_comp h3
    have h4 := W1p.value_restrictL_ae (le_top : O ≤ ⊤) q
    have h5 := W1p.value_differenceQuotient_ae le_rfl hc 1
      (mapsTo_univ (· + (1 : ℝ) • hc) _) W_ext
    simp only [Opens.coe_top, Measure.restrict_univ, inv_one, one_mul, one_smul] at h5
    have hmono : volume.restrict (O : Set (WithLp 2 (ℝ × E))) ≤
        volume.restrict ((· + hc) ⁻¹' (O : Set (WithLp 2 (ℝ × E)))) :=
      Measure.restrict_mono (fun _ hz ↦ hmaps hz) le_rfl
    filter_upwards [W1p.value_sub_ae (W1p.translate hmaps w) w, h2, h3,
      (ae_mono hmono) h3', h4, ae_restrict_of_ae h5] with z hsub ht hw1 hw2 hq1 hq2
    dsimp only [Function.comp_apply] at hw2
    rw [hsub, Pi.sub_apply, ht, hw2, hw1, hq1, hq2]
  calc ‖W1p.value (W1p.translate hmaps w - w)‖
      = ‖W1p.value (W1p.restrictL (le_top : O ≤ ⊤) q)‖ := by rw [hD_eq]
    _ ≤ ‖W1p.value q‖ := norm_value_restrictL_le (le_top : O ≤ ⊤) q
    _ ≤ ‖hc‖ * ‖W1p.gradient W_ext‖ :=
        W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top hc 1 W_ext
    _ ≤ ‖hc‖ * ‖W_ext‖ :=
        mul_le_mul_of_nonneg_left (W1p.norm_gradient_le W_ext) (norm_nonneg hc)

/-- `L^2` difference-quotient bound for the chart-epigraph cone shift `D = τ_{hc} w - w`. -/
private lemma boundary_chart_shift_val_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    (u : W1p volume Ω 2)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst) :
    ‖W1p.value (W1p.translate (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone)
        (W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
          hψ_sub u) -
        W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
          hψ_sub u)‖ ≤
      ‖hc‖ * (2 * M * ‖T‖ * ‖u‖) := by
  let W_ext : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL e.symm (by simp)
      (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) (T u))
  have hW_ext_norm : ‖W_ext‖ ≤ 2 * M * ‖T‖ * ‖u‖ := by
    calc ‖W_ext‖ ≤ ‖W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) (T u)‖ :=
          W1p.norm_compAffineIsometryEquivL_le _ _ _
      _ ≤ 2 * M * ‖T u‖ := W1p.norm_contDiffSMul_le _ _ _ _ _
      _ ≤ 2 * M * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (by positivity)
      _ = 2 * M * ‖T‖ * ‖u‖ := by ring
  rw [boundary_chart_localize_eq_restrictL hchart hψ hψ_sub hM hψM hgM T hT u]
  exact (norm_value_translate_sub_restrictL_le
    (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone) W_ext).trans
    (mul_le_mul_of_nonneg_left hW_ext_norm (norm_nonneg hc))

/-- Support vanishing of the value and gradient of the cone shift `D = τ_{hc} w - w` outside the
`ε/2`-thickening of `e '' tsupport ψ`. -/
private lemma boundary_chart_shift_support
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (u : W1p volume Ω 2)
    {ε : ℝ} {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    (hhc_le_eps : ‖hc‖ ≤ ε / 2) :
    let w := W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
      hψ_sub u
    let D := W1p.translate (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone) w - w
    (∀ᵐ z ∂volume.restrict
        (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
      z ∉ cthickening (ε / 2) (e '' tsupport ψ) → W1p.value D z = 0) ∧
    (∀ᵐ z ∂volume.restrict
        (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))),
      z ∉ cthickening (ε / 2) (e '' tsupport ψ) → W1p.gradient D z = 0) := by
  intro w D
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  have hmaps := cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone
  let K : Set (WithLp 2 (ℝ × E)) := e '' tsupport ψ
  let K' : Set (WithLp 2 (ℝ × E)) := cthickening (ε / 2) K
  have hw_zero_off_K :
      ∀ᵐ z ∂volume.restrict (O : Set (WithLp 2 (ℝ × E))), z ∉ K → W1p.value w z = 0 := by
    filter_upwards [W1p.value_lipschitzChartLocalizeL_ae hchart hψ hM
      (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u] with z hz hnot
    rw [hz]
    by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · rw [indicator_of_mem hzΩ]
      have hnot_supp : e.symm z ∉ tsupport ψ := fun hmem ↦ hnot ⟨e.symm z, hmem, by simp⟩
      rw [image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul]
    · rw [indicator_of_notMem hzΩ]
  have hD_zero_off_K' :
      ∀ᵐ z ∂volume.restrict (O : Set (WithLp 2 (ℝ × E))), z ∉ K' → W1p.value D z = 0 := by
    have h2 := W1p.value_translate_ae hmaps w
    have hmono : volume.restrict (O : Set (WithLp 2 (ℝ × E))) ≤
        volume.restrict ((· + hc) ⁻¹' (O : Set (WithLp 2 (ℝ × E)))) :=
      Measure.restrict_mono (fun _ hz ↦ hmaps hz) le_rfl
    have h3 := (ae_mono hmono)
      (((measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E))) hc).restrict_preimage
        O.isOpen.measurableSet).quasiMeasurePreserving.ae hw_zero_off_K)
    filter_upwards [W1p.value_sub_ae (W1p.translate hmaps w) w, h2, hw_zero_off_K, h3]
      with z hsub ht hz0 hzh0 hnotK'
    rw [hsub, Pi.sub_apply, ht]
    have hnotK : z ∉ K := fun hmem ↦ hnotK' (self_subset_cthickening K hmem)
    have hnotKh : z + hc ∉ K := fun hmem ↦ hnotK' <|
      mem_cthickening_of_dist_le z (z + hc) (ε / 2) K hmem (by
        rw [dist_eq_norm, show z - (z + hc) = -hc by abel, norm_neg]; exact hhc_le_eps)
    rw [hzh0 hnotKh, hz0 hnotK, sub_self]
  have hD_grad_zero_off_K' :
      ∀ᵐ z ∂volume.restrict (O : Set (WithLp 2 (ℝ × E))), z ∉ K' → W1p.gradient D z = 0 := by
    let Uoff : Opens (WithLp 2 (ℝ × E)) :=
      ⟨(O : Set (WithLp 2 (ℝ × E))) \ K', O.isOpen.sdiff isClosed_cthickening⟩
    have hUoff_le : Uoff ≤ O := sdiff_subset
    have hv0 : ∀ᵐ z ∂volume.restrict (Uoff : Set (WithLp 2 (ℝ × E))), W1p.value D z = 0 := by
      rw [ae_restrict_iff' Uoff.isOpen.measurableSet]
      filter_upwards [(ae_restrict_iff' O.isOpen.measurableSet).1 hD_zero_off_K'] with z hz hmem
      exact hz hmem.1 hmem.2
    have hg0 := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hUoff_le hv0
    rw [ae_restrict_iff' Uoff.isOpen.measurableSet] at hg0
    rw [ae_restrict_iff' O.isOpen.measurableSet]
    filter_upwards [hg0] with z hz hzO hnotK'
    exact hz ⟨hzO, hnotK'⟩
  exact ⟨hD_zero_off_K', hD_grad_zero_off_K'⟩

/-- Product-rule decomposition for `⟪∇(ψ u), ∇ V⟫` on `Ω`. -/
private lemma boundary_chart_prod_id
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (u V : W1p volume Ω 2) :
    ⟪W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u),
        W1p.gradient V⟫_ℝ =
      ⟪W1p.gradient u,
        W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) V)⟫_ℝ -
        ∫ y in (Ω : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ ∂volume +
        ∫ y in (Ω : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.value u y • ∇ ψ y, W1p.gradient V y⟫_ℝ ∂volume := by
  let ψV : W1p volume Ω 2 := W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) V
  rw [L2.inner_def, L2.inner_def]
  have h1 : IntegrableOn (fun y ↦ ⟪W1p.gradient u y, W1p.gradient ψV y⟫_ℝ)
      (Ω : Set (WithLp 2 (ℝ × E))) volume := L2.integrable_inner _ _
  have h2 : IntegrableOn (fun y ↦ ⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ)
      (Ω : Set (WithLp 2 (ℝ × E))) volume := by
    have hmem : MemLp (fun y ↦ W1p.value V y • ∇ ψ y) 2
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (W1p.value V)).of_le_mul (c := M)
        ((Lp.aestronglyMeasurable (W1p.value V)).smul
          (hψ.continuous_gradient (by simp)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hgM y) (norm_nonneg _))
    exact (Lp.memLp (W1p.gradient u)).integrable_inner hmem
  have h3 : IntegrableOn (fun y ↦ ⟪W1p.value u y • ∇ ψ y, W1p.gradient V y⟫_ℝ)
      (Ω : Set (WithLp 2 (ℝ × E))) volume := by
    have hmem : MemLp (fun y ↦ W1p.value u y • ∇ ψ y) 2
        (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (W1p.value u)).of_le_mul (c := M)
        ((Lp.aestronglyMeasurable (W1p.value u)).smul
          (hψ.continuous_gradient (by simp)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hgM y) (norm_nonneg _))
    exact hmem.integrable_inner (Lp.memLp (W1p.gradient V))
  have h12 : IntegrableOn (fun y ↦ ⟪W1p.gradient u y, W1p.gradient ψV y⟫_ℝ -
      ⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ) (Ω : Set (WithLp 2 (ℝ × E))) volume := h1.sub h2
  rw [← integral_sub h1 h2, ← integral_add h12 h3]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u,
    W1p.gradient_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) V] with y hyu hyV
  rw [hyu, hyV, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

/-- Steklov boundary-trace bound for Term 1 `|⟪∇u, ∇(ψ V)⟫|`. -/
private lemma boundary_chart_term1_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {Ctr A_val σ : ℝ} (hCtr : 0 ≤ Ctr) (hA : 0 ≤ A_val)
    (htr_bound : ∀ v : W1p volume Ω 2,
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ≤
        Ctr * ‖W1p.value v‖ ^ (1 / 2 : ℝ) * ‖v‖ ^ (1 / 2 : ℝ))
    {u V : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u)
    {hc : WithLp 2 (ℝ × E)}
    (hV_val : ‖W1p.value V‖ ≤ ‖hc‖ * (A_val * ‖u‖))
    (hV_norm : ‖V‖ ≤ 4 * M * ‖u‖) :
    |⟪W1p.gradient u,
        W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) V)⟫_ℝ| ≤
      σ * Ctr ^ 2 * Real.sqrt (M * A_val) * Real.sqrt (8 * M ^ 2) *
        ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  let ψV : W1p volume Ω 2 := W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) V
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
  rw [((isSteklovEigenfunction_iff hΩ hb σ u).1 hu).2 ψV, abs_mul, abs_of_nonneg hσ]
  have htr_u : ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ≤ Ctr * ‖u‖ := by
    have hvl : ‖W1p.value u‖ ^ (1 / 2 : ℝ) ≤ ‖u‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_value_le u) (by norm_num)
    calc ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖
        ≤ Ctr * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := htr_bound u
      _ ≤ Ctr * ‖u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by gcongr
      _ = Ctr * ‖u‖ := by
          rw [mul_assoc, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg u)]
  have hψV_val : ‖W1p.value ψV‖ ≤ M * A_val * ‖hc‖ * ‖u‖ := by
    have hle : ‖W1p.value ψV‖ ≤ M * ‖W1p.value V‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [← W1p.integral_value_sq_eq_norm_value_sq ψV, mul_pow,
        ← W1p.integral_value_sq_eq_norm_value_sq V, ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp (W1p.value ψV)).integrable_sq
        ((Lp.memLp (W1p.value V)).integrable_sq.const_mul _) ?_
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) V]
        with y hy
      rw [hy, smul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs (ψ y)]; exact (sq_le_sq₀ (abs_nonneg _) hM).2 (hψM y)) (sq_nonneg _)
    calc ‖W1p.value ψV‖ ≤ M * ‖W1p.value V‖ := hle
      _ ≤ M * (‖hc‖ * (A_val * ‖u‖)) := mul_le_mul_of_nonneg_left hV_val hM
      _ = M * A_val * ‖hc‖ * ‖u‖ := by ring
  have hψV_norm : ‖ψV‖ ≤ 8 * M ^ 2 * ‖u‖ := by
    calc ‖ψV‖ ≤ 2 * M * ‖V‖ := W1p.norm_contDiffSMul_le _ _ _ _ _
      _ ≤ 2 * M * (4 * M * ‖u‖) := mul_le_mul_of_nonneg_left hV_norm (by positivity)
      _ = 8 * M ^ 2 * ‖u‖ := by ring
  have htr_ψV : ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb ψV‖ ≤
      Ctr * Real.sqrt (M * A_val) * Real.sqrt (8 * M ^ 2) * ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ := by
    have h1 : ‖W1p.value ψV‖ ^ (1 / 2 : ℝ) ≤
        Real.sqrt (M * A_val) * ‖hc‖ ^ (1 / 2 : ℝ) * Real.sqrt ‖u‖ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      calc Real.sqrt ‖W1p.value ψV‖
          ≤ Real.sqrt (M * A_val * ‖hc‖ * ‖u‖) := Real.sqrt_le_sqrt hψV_val
        _ = Real.sqrt (M * A_val) * Real.sqrt ‖hc‖ * Real.sqrt ‖u‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h2 : ‖ψV‖ ^ (1 / 2 : ℝ) ≤ Real.sqrt (8 * M ^ 2) * Real.sqrt ‖u‖ := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt ‖ψV‖ ≤ Real.sqrt (8 * M ^ 2 * ‖u‖) := Real.sqrt_le_sqrt hψV_norm
        _ = Real.sqrt (8 * M ^ 2) * Real.sqrt ‖u‖ := Real.sqrt_mul (by positivity) ‖u‖
    calc ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb ψV‖
        ≤ Ctr * ‖W1p.value ψV‖ ^ (1 / 2 : ℝ) * ‖ψV‖ ^ (1 / 2 : ℝ) := htr_bound ψV
      _ ≤ Ctr * (Real.sqrt (M * A_val) * ‖hc‖ ^ (1 / 2 : ℝ) * Real.sqrt ‖u‖) *
            (Real.sqrt (8 * M ^ 2) * Real.sqrt ‖u‖) := by gcongr
      _ = Ctr * Real.sqrt (M * A_val) * Real.sqrt (8 * M ^ 2) * ‖hc‖ ^ (1 / 2 : ℝ) *
            (Real.sqrt ‖u‖ * Real.sqrt ‖u‖) := by ring
      _ = Ctr * Real.sqrt (M * A_val) * Real.sqrt (8 * M ^ 2) * ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ := by
          rw [Real.mul_self_sqrt (norm_nonneg u)]
  calc σ * |⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb ψV⟫_ℝ|
      ≤ σ * (‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ *
          ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb ψV‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hσ
    _ ≤ σ * ((Ctr * ‖u‖) *
          (Ctr * Real.sqrt (M * A_val) * Real.sqrt (8 * M ^ 2) *
            ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖)) := by gcongr
    _ = σ * Ctr ^ 2 * Real.sqrt (M * A_val) * Real.sqrt (8 * M ^ 2) *
          ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by ring

/-- Cauchy–Schwarz bound for Term 2 `|∫_Ω ⟪∇u, V • ∇ψ⟫|`. -/
private lemma boundary_chart_term2_bound
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M A_val : ℝ} (hM : 0 ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {u V : W1p volume Ω 2} {hc : WithLp 2 (ℝ × E)}
    (hV_val : ‖W1p.value V‖ ≤ ‖hc‖ * (A_val * ‖u‖)) :
    |∫ y in (Ω : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ ∂volume| ≤
      M * A_val * ‖hc‖ * ‖u‖ ^ 2 := by
  have hpt : ∀ y : WithLp 2 (ℝ × E), ‖⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ‖ ≤
      M * (‖W1p.gradient u y‖ * ‖W1p.value V y‖) := fun y ↦ by
    rw [Real.norm_eq_abs, inner_smul_right, abs_mul]
    calc |W1p.value V y| * |⟪W1p.gradient u y, ∇ ψ y⟫_ℝ|
        ≤ |W1p.value V y| * (‖W1p.gradient u y‖ * ‖∇ ψ y‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |W1p.value V y| * (‖W1p.gradient u y‖ * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hgM y) (norm_nonneg _)) (abs_nonneg _)
      _ = M * (‖W1p.gradient u y‖ * ‖W1p.value V y‖) := by rw [Real.norm_eq_abs]; ring
  have hint_rhs : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ * ‖W1p.value V y‖)
      (Ω : Set (WithLp 2 (ℝ × E))) volume :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_mul (Lp.memLp (W1p.value V)).norm
  have hcs : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient u y‖ * ‖W1p.value V y‖ ∂volume ≤
      ‖W1p.gradient u‖ * ‖W1p.value V‖ := by
    have h := setIntegral_norm_mul_norm_le (Lp.memLp (W1p.gradient u)) (Lp.memLp (W1p.value V))
    have hval_sq :
        ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), ‖W1p.value V y‖ ^ 2 ∂volume = ‖W1p.value V‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using W1p.integral_value_sq_eq_norm_value_sq V
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u, hval_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  calc |∫ y in (Ω : Set (WithLp 2 (ℝ × E))),
          ⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ ∂volume|
      ≤ ∫ y in (Ω : Set (WithLp 2 (ℝ × E))),
          ‖⟪W1p.gradient u y, W1p.value V y • ∇ ψ y⟫_ℝ‖ ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), M * (‖W1p.gradient u y‖ * ‖W1p.value V y‖) ∂volume :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_rhs.const_mul M) (Eventually.of_forall hpt)
    _ = M * ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient u y‖ * ‖W1p.value V y‖ ∂volume :=
        integral_const_mul _ _
    _ ≤ M * (‖W1p.gradient u‖ * ‖W1p.value V‖) := mul_le_mul_of_nonneg_left hcs hM
    _ ≤ M * (‖u‖ * (‖hc‖ * (A_val * ‖u‖))) := by
        gcongr
        exact W1p.norm_gradient_le u
    _ = M * A_val * ‖hc‖ * ‖u‖ ^ 2 := by ring

/-- Inner product identity transferring `⟪∇w, ∇D⟫_{L^2(O)}` to `⟪∇(ψ u), ∇V⟫_{L^2(Ω)}`. -/
private lemma boundary_chart_inner_O_eq_Ω
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (u : W1p volume Ω 2)
    {D : W1p volume (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩) 2}
    {V : W1p volume Ω 2}
    (hV_grad_ae : W1p.gradient V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ e.linearIsometryEquiv.symm (W1p.gradient D (e y)))) :
    ⟪W1p.gradient (W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        hψ_sub u), W1p.gradient D⟫_ℝ =
      ⟪W1p.gradient (W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u),
        W1p.gradient V⟫_ℝ := by
  let O : Opens (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩
  let Vch : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e hchart.lipschitzWith.continuous
  have hVch_coord : (Vch : Set (WithLp 2 (ℝ × E))) = e ⁻¹' (O : Set (WithLp 2 (ℝ × E))) :=
    coe_chartEpigraph_eq_preimage hchart.lipschitzWith.continuous
  have hgrad_w_ae := gradient_lipschitzChartLocalizeL_ae hchart hψ hψ_sub hM hψM hgM u
  rw [L2.inner_def, L2.inner_def]
  symm
  refine setIntegral_domain_eq_epigraph hchart ?_ ?_
  · have hgw_pull := e.measurePreserving.quasiMeasurePreserving.ae
      ((ae_restrict_iff' O.isOpen.measurableSet).1 hgrad_w_ae)
    filter_upwards [hV_grad_ae, ae_restrict_of_ae hgw_pull,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hyV hgw hyΩ
    rw [hyV]
    by_cases hyV' : y ∈ (Vch : Set (WithLp 2 (ℝ × E)))
    · have hyO : e y ∈ (O : Set (WithLp 2 (ℝ × E))) := hVch_coord.subset hyV'
      rw [indicator_of_mem hyV', indicator_of_mem hyV', hgw hyO, e.symm_apply_apply y,
        indicator_of_mem hyΩ, inner_symm_eq_inner_map]
    · rw [indicator_of_notMem hyV', indicator_of_notMem hyV', inner_zero_right]
  · filter_upwards [hgrad_w_ae] with z hz hnotΩ
    rw [hz, indicator_of_notMem hnotΩ, inner_zero_left]

/-- Pure-real algebraic combination of the three commutator bounds in the boundary chart. -/
private lemma boundary_chart_cone_algebra_le
    {gD t1 t2 t3 σ Ctr M nT Mg Lr nhc nu : ℝ}
    (hσ : 0 ≤ σ) (hM : 0 ≤ M) (hnT : 0 ≤ nT) (hMg : 0 ≤ Mg) (hLr : 0 ≤ Lr)
    (hnhc_rpow : nhc ≤ nhc ^ (1 / 2 : ℝ)) (hnhc : 0 ≤ nhc)
    (hgD : gD ≤ 2 * t1 + 2 * t2 + 2 * t3)
    (ht1 : t1 ≤ σ * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2) *
      nhc ^ (1 / 2 : ℝ) * nu ^ 2)
    (ht2 : t2 ≤ M * (2 * M * nT) * nhc * nu ^ 2)
    (ht3 : t3 ≤ ((2 * Mg * nT) * (2 * M) * nhc +
      (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M) * nhc ^ (1 / 2 : ℝ)) * nu ^ 2) :
    gD ≤ (1 + 2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2) +
        2 * M * (2 * M * nT) + 2 * (2 * Mg * nT) * (2 * M) +
        2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M)) *
        (1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2 := by
  have hscale : 0 ≤ (1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2 := by positivity
  have hB₁ : σ * nhc ^ (1 / 2 : ℝ) * nu ^ 2 ≤ (1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2 := by
    have : 0 ≤ nhc ^ (1 / 2 : ℝ) * nu ^ 2 := by positivity
    nlinarith
  have hB₂ : nhc * nu ^ 2 ≤ (1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2 :=
    mul_le_mul_of_nonneg_right
      (hnhc_rpow.trans (le_mul_of_one_le_left (by positivity) (by linarith))) (sq_nonneg _)
  have hB₃ : nhc ^ (1 / 2 : ℝ) * nu ^ 2 ≤ (1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2 := by
    have : 0 ≤ nhc ^ (1 / 2 : ℝ) * nu ^ 2 := by positivity
    nlinarith
  have h1' : 2 * (σ * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2) *
      nhc ^ (1 / 2 : ℝ) * nu ^ 2) ≤
      (2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2)) *
        ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) :=
    (mul_le_mul_of_nonneg_left hB₁ (by positivity)).trans_eq' (by ring)
  have h2' : 2 * (M * (2 * M * nT) * nhc * nu ^ 2) ≤
      (2 * M * (2 * M * nT)) * ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) :=
    (mul_le_mul_of_nonneg_left hB₂ (by positivity)).trans_eq' (by ring)
  have h3' : 2 * (((2 * Mg * nT) * (2 * M) * nhc +
      (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M) * nhc ^ (1 / 2 : ℝ)) * nu ^ 2) ≤
      (2 * (2 * Mg * nT) * (2 * M) +
        2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M)) *
        ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) := by
    have ha := mul_le_mul_of_nonneg_left hB₂ (show 0 ≤ 2 * (2 * Mg * nT) * (2 * M) by positivity)
    have hb := mul_le_mul_of_nonneg_left hB₃
      (show 0 ≤ 2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M) by positivity)
    exact (le_of_eq (by ring)).trans ((add_le_add ha hb).trans_eq (by ring))
  have hcomb : gD ≤
      (2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2) +
        2 * M * (2 * M * nT) + 2 * (2 * Mg * nT) * (2 * M) +
        2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M)) *
        ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) := by
    have h0 : gD ≤
        (2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2)) *
          ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) +
        (2 * M * (2 * M * nT)) * ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) +
        (2 * (2 * Mg * nT) * (2 * M) +
          2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M)) *
          ((1 + σ) * nhc ^ (1 / 2 : ℝ) * nu ^ 2) := by
      linarith [hgD, ht1, ht2, ht3, h1', h2', h3']
    exact h0.trans_eq (by ring)
  have h1le :
      (2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2) +
        2 * M * (2 * M * nT) + 2 * (2 * Mg * nT) * (2 * M) +
        2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M)) ≤
      (1 + 2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * nT)) * Real.sqrt (8 * M ^ 2) +
        2 * M * (2 * M * nT) + 2 * (2 * Mg * nT) * (2 * M) +
        2 * (2 * Mg * nT) * Real.sqrt (Lr + 1) * (2 * M)) := by linarith
  exact hcomb.trans ((mul_le_mul_of_nonneg_right h1le hscale).trans_eq (by ring))

/-- Pure-real triangle inequality step for `gD ≤ -2 * x`, `x = y`, `y = a - b + c`. -/
private lemma le_two_abs_add_of_le_neg_two {gD x y a b c : ℝ}
    (h1 : gD ≤ -2 * x) (h2 : x = y) (h3 : y = a - b + c) :
    gD ≤ 2 * |a| + 2 * |b| + 2 * |c| := by
  linarith [neg_le_abs a, le_abs_self b, neg_le_abs c]

/-- Construct the transported test function `V ∈ W^{1,2}(Ω)` and collect its norm, gradient-shift,
and `L^2` difference bounds. -/
private lemma boundary_chart_exists_transport
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {ε : ℝ} (hK'_sub : cthickening (ε / 2) (e '' tsupport ψ) ⊆ normalCylinder a b)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_one : cthickening (ε / 2) (e '' tsupport ψ) ⊆ interior {z | χ z = 1})
    (hχ_cpt : HasCompactSupport χ) (hχ_tsupp : tsupport χ ⊆ normalCylinder a b)
    (u : W1p volume Ω 2)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    (hhc_le_eps : ‖hc‖ ≤ ε / 2) :
    let w := W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
      hψ_sub u
    let D := W1p.translate (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone) w - w
    ∃ V : W1p volume Ω 2,
      W1p.gradient V =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        (chartEpigraph e hchart.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
          (fun y ↦ e.linearIsometryEquiv.symm (W1p.gradient D (e y))) ∧
      ‖W1p.value V‖ ≤ ‖hc‖ * ((2 * M * ‖T‖) * ‖u‖) ∧ ‖V‖ ≤ 4 * M * ‖u‖ ∧
      ‖W1p.gradient D‖ ^ 2 ≤ -2 * ⟪W1p.gradient w, W1p.gradient D⟫_ℝ := by
  intro w D
  have hw_norm : ‖w‖ ≤ 2 * M * ‖u‖ :=
    W1p.norm_lipschitzChartLocalizeL_le hchart hψ hM _ _ hψ_sub u
  rcases boundary_chart_shift_grad_and_norm hchart.lipschitzWith w hhc_cone with
    ⟨hD_grad_sq_le, hD_norm_w⟩
  have hD_val_le : ‖W1p.value D‖ ≤ ‖hc‖ * ((2 * M * ‖T‖) * ‖u‖) := by
    simpa only [mul_assoc] using
      boundary_chart_shift_val_le hchart hψ hψ_sub hM hψM hgM T hT u hhc_cone
  rcases boundary_chart_shift_support hchart hψ hψ_sub hM hψM hgM u hhc_cone hhc_le_eps with
    ⟨hD_zero_off_K', hD_grad_zero_off_K'⟩
  rcases transport_shift_to_domain hchart hK'_sub hχ hχ_one hχ_cpt hχ_tsupp
      hD_zero_off_K' hD_grad_zero_off_K' with ⟨V, _, hV_grad_ae, hV_val_norm, _, hV_norm_eq⟩
  exact ⟨V, hV_grad_ae, hV_val_norm ▸ hD_val_le, by rw [hV_norm_eq]; linarith [hD_norm_w, hw_norm],
    hD_grad_sq_le⟩

/-- Per-eigenfunction Savaré cone-shift bound given fixed extension `T`, trace constant `Ctr`,
cutoff `χ`, and gradient-coordinate bounds `Mgi`. -/
private lemma boundary_chart_cone_shift_step
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {ε : ℝ} (hK'_sub : cthickening (ε / 2) (e '' tsupport ψ) ⊆ normalCylinder a b)
    (T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hT : (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ _)
    {Ctr : ℝ} (hCtr : 0 ≤ Ctr)
    (htr_bound : ∀ v : W1p volume Ω 2,
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ≤
        Ctr * ‖W1p.value v‖ ^ (1 / 2 : ℝ) * ‖v‖ ^ (1 / 2 : ℝ))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_one : cthickening (ε / 2) (e '' tsupport ψ) ⊆ interior {z | χ z = 1})
    (hχ_cpt : HasCompactSupport χ) (hχ_tsupp : tsupport χ ⊆ normalCylinder a b)
    (ob : OrthonormalBasis (Fin (finrank ℝ (WithLp 2 (ℝ × E)))) ℝ (WithLp 2 (ℝ × E)))
    {Mgi : Fin (finrank ℝ (WithLp 2 (ℝ × E))) → ℝ}
    (hMgi : ∀ i, 0 ≤ Mgi i)
    (hMgi_v : ∀ i y, |⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ| ≤ Mgi i)
    (hMgi_g : ∀ i y, ‖∇ (fun y ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ) y‖ ≤ Mgi i)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u)
    {hc : WithLp 2 (ℝ × E)} (hhc_cone : (L : ℝ) * ‖hc.snd‖ < hc.fst)
    (hhc_le : ‖hc‖ ≤ min (ε / 2) 1) :
    ‖W1p.gradient (W1p.translate
        (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc_cone)
        (W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
          hψ_sub u) -
        W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
          hψ_sub u)‖ ^ 2 ≤
      (1 + 2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * ‖T‖)) * Real.sqrt (8 * M ^ 2) +
        2 * M * (2 * M * ‖T‖) + 2 * (2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) +
        2 * (2 * (∑ i, Mgi i) * ‖T‖) * Real.sqrt ((L : ℝ) + 1) * (2 * M)) *
        (1 + σ) * ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
  have hhc_pos : 0 < ‖hc‖ := by
    have hfst_pos : 0 < hc.fst :=
      lt_of_le_of_lt (mul_nonneg L.coe_nonneg (norm_nonneg _)) hhc_cone
    exact norm_pos_iff.2 fun h0 ↦ by simp [h0] at hfst_pos
  have hhc_rpow : ‖hc‖ ≤ ‖hc‖ ^ (1 / 2 : ℝ) := by
    calc ‖hc‖ = ‖hc‖ ^ (1 : ℝ) := (Real.rpow_one ‖hc‖).symm
      _ ≤ ‖hc‖ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hhc_pos (hhc_le.trans (min_le_right _ _)) (by norm_num)
  have hw_norm := W1p.norm_lipschitzChartLocalizeL_le hchart hψ hM
    (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) hψ_sub u
  rcases boundary_chart_exists_transport hchart hψ hψ_sub hM hψM hgM hK'_sub T hT hχ hχ_one
      hχ_cpt hχ_tsupp u hhc_cone (hhc_le.trans (min_le_left _ _)) with
    ⟨V, hV_grad_ae, hV_val_le, hV_norm_le, hD_grad_sq_le⟩
  have hinner_O_eq_Ω := boundary_chart_inner_O_eq_Ω hchart hψ hψ_sub hM hψM hgM u hV_grad_ae
  have hprod_id := boundary_chart_prod_id hψ hM hψM hgM u V
  have hterm1 := boundary_chart_term1_bound hΩ hb hψ hM hψM hgM hCtr (by positivity)
    htr_bound hu hV_val_le hV_norm_le
  have hterm2 := boundary_chart_term2_bound hM hgM hV_val_le
  have hterm3 := boundary_chart_term3_bound hchart hψ hψ_sub hgM T hT ob hMgi hMgi_v hMgi_g u
    hhc_cone rfl hw_norm hV_grad_ae
  exact boundary_chart_cone_algebra_le hσ hM (norm_nonneg T)
    (Finset.sum_nonneg fun i _ ↦ hMgi i) L.coe_nonneg hhc_rpow (norm_nonneg hc)
    (le_two_abs_add_of_le_neg_two hD_grad_sq_le hinner_O_eq_Ω hprod_id) hterm1 hterm2 hterm3

/-- Cone-direction Savaré shift estimate in a single Lipschitz boundary chart. -/
theorem exists_boundary_chart_cone_shift_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hε_cyl : cthickening ε (e '' tsupport ψ) ⊆ normalCylinder a b) :
    ∃ C_cone : ℝ, 0 < C_cone ∧
      ∀ (σ : ℝ) (u : W1p volume Ω 2), IsSteklovEigenfunction hΩ hb σ u →
        ∀ (hc : WithLp 2 (ℝ × E)) (hhc : (L : ℝ) * ‖hc.snd‖ < hc.fst), ‖hc‖ ≤ min (ε / 2) 1 →
          ‖W1p.gradient (W1p.translate
              (cone_mapsTo_normalEpigraph hchart.lipschitzWith hhc)
              (W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
                hψ_sub u) -
              W1p.lipschitzChartLocalizeL hchart ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
                hψ_sub u)‖ ^ 2 ≤
            C_cone * (1 + σ) * ‖hc‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω) (p := 2) hΩ hb
  obtain ⟨Ctr, hCtr_pos, htr_bound⟩ :=
    W1p.exists_norm_frontierTrace_le_mul_rpow (Ω := Ω) hΩ hb
  have hK'_sub : cthickening (ε / 2) (e '' tsupport ψ) ⊆ normalCylinder a b :=
    (cthickening_mono (by linarith) _).trans hε_cyl
  have hK'_cpt : IsCompact (cthickening (ε / 2) (e '' tsupport ψ)) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening
      ((isBounded_normalCylinder a b).subset hK'_sub)
  obtain ⟨χ, hχ, _, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    hK'_cpt.exists_contDiff_cutoff (isOpen_normalCylinder a b) hK'_sub
  let ob := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  have hgrad_coord_smooth (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
      ContDiff ℝ ∞ (fun y : WithLp 2 (ℝ × E) ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ) :=
    ContDiff.inner ℝ contDiff_const (hψ.gradient_right (by simp))
  have hgrad_coord_cpt (i : Fin (finrank ℝ (WithLp 2 (ℝ × E)))) :
      HasCompactSupport
        (fun y : WithLp 2 (ℝ × E) ↦ ⟪e.linearIsometryEquiv.symm (ob i), ∇ ψ y⟫_ℝ) :=
    hψ_cpt.gradient.comp_left (inner_zero_right _)
  choose Mgi hMgi hMgi_v hMgi_g using fun i : Fin (finrank ℝ (WithLp 2 (ℝ × E))) ↦
    ((hgrad_coord_smooth i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hgrad_coord_cpt i)
  have hMg_nn : 0 ≤ ∑ i, Mgi i := Finset.sum_nonneg fun i _ ↦ hMgi i
  refine ⟨1 + 2 * Ctr ^ 2 * Real.sqrt (M * (2 * M * ‖T‖)) * Real.sqrt (8 * M ^ 2) +
    2 * M * (2 * M * ‖T‖) + 2 * (2 * (∑ i, Mgi i) * ‖T‖) * (2 * M) +
    2 * (2 * (∑ i, Mgi i) * ‖T‖) * Real.sqrt ((L : ℝ) + 1) * (2 * M), by positivity,
    fun σ u hu hc hhc_cone hhc_le ↦
      boundary_chart_cone_shift_step hΩ hb hchart hψ hψ_sub hM hψM hgM hK'_sub T hT.1 hCtr_pos
        htr_bound hχ hχ_one hχ_cpt hχ_tsupp ob hMgi hMgi_v hMgi_g hu hhc_cone hhc_le⟩

end BoundaryChartShift

end TauCeti
