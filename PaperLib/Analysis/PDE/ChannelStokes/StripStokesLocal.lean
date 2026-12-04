module

public import PaperLib.Analysis.PDE.ChannelStokes.SlicePoiseuille
public import PaperLib.Analysis.PDE.ChannelStokes.SliceStream
public import PaperLib.Analysis.PDE.ChannelStokes.SliceCutoff
public import PaperLib.Analysis.PDE.ChannelStokes.StripStokesGlobal
public import PaperLib.Analysis.PDE.ChannelStokes.StreamStokes
public import PaperLib.Analysis.PDE.ChannelStokes.StripConvective
public import PaperLib.Analysis.PDE.ChannelStokes.StripPressure
public import PaperLib.Analysis.PDE.ChannelStokes.StripSobolev

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Local Interior-up-to-Wall Channel Stokes Regularity

This module proves local interior-up-to-wall $H^2 \times L^2$ Stokes regularity on arbitrary unit
channel slices $S_{a, a+1} \subset S_{a-1, a+2}$ (`thm:channel-stokes-strip-properties`(d)),
together with the direct uniformly local a priori estimate on
`UniformLocalH2Solenoidal × DotX1Quotient`.

## Main declarations

* `TauCeti.PDE.ChannelStokes.exists_local_stokes_regularity_slice`: universal local Stokes
  regularity and a priori estimate
  $\|v\|_{W^{2,2}(S_{a,a+1})} + \|\nabla q\|_{L^2(S_{a,a+1})} \le
  C (\|F\|_{L^2(S_{a-1,a+2})} + \|v\|_{W^{1,2}(S_{a-1,a+2})})$
  for every weak Stokes velocity $v \in W^{1,2}(S_{a-1,a+2}; \mathbb{R}^2)$ with zero wall trace
  and $\mathrm{div}\,v = 0$.
* `TauCeti.PDE.ChannelStokes.sum_inner_dotX1Grad_slice_eq_zero`: pressure gradient orthogonality
  against divergence-free zero-boundary test fields on any finite channel slice $S_{a,b}$.
* `TauCeti.PDE.ChannelStokes.exists_uniformLocal_stokes_estimate`: uniformly local Stokes a priori
  bound `‖v‖ ≤ C * (‖F‖ + ‖v‖_{𝕏¹})` for `(v, q) ∈ UniformLocalH2Solenoidal × DotX1Quotient`
  solving `-Δv + ∇q = F` on every channel slice.
-/

@[expose] public section

noncomputable section

open _root_.MeasureTheory _root_.Topology _root_.TopologicalSpace _root_.Filter _root_.Set
  _root_.Function
open scoped _root_.ContDiff _root_.Distributions _root_.InnerProductSpace

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

/-! ### Section 2: Solenoidal Cutoff Localization and Weak Stokes Commutator Identity -/

section LocalStokesCutoffSolver

private abbrev sliceRef3 : Opens (EuclideanSpace ℝ (Fin 2)) := channelSlice (-1 : ℝ) 2
private abbrev μSliceRef3 := volume.restrict (sliceRef3 : Set (EuclideanSpace ℝ (Fin 2)))
private abbrev sliceCutoffChi := intervalCutoff (-(3 / 4 : ℝ)) (-(1 / 4)) (5 / 4) (7 / 4)
private lemma contDiff_sliceCutoffChi : ContDiff ℝ ∞ sliceCutoffChi :=
  contDiff_intervalCutoff ..
private lemma contDiff_deriv_sliceCutoffChi : ContDiff ℝ ∞ (deriv sliceCutoffChi) :=
  (contDiff_infty_iff_deriv.1 contDiff_sliceCutoffChi).2
private lemma contDiff_deriv2_sliceCutoffChi : ContDiff ℝ ∞ (deriv (deriv sliceCutoffChi)) :=
  (contDiff_infty_iff_deriv.1 contDiff_deriv_sliceCutoffChi).2
private lemma contDiff_deriv3_sliceCutoffChi :
    ContDiff ℝ ∞ (deriv (deriv (deriv sliceCutoffChi))) :=
  (contDiff_infty_iff_deriv.1 contDiff_deriv2_sliceCutoffChi).2
private lemma hasCompactSupport_sliceCutoffChi : HasCompactSupport sliceCutoffChi :=
  hasCompactSupport_intervalCutoff (by norm_num) (by norm_num)
private lemma tsupport_sliceCutoffChi_subset : tsupport sliceCutoffChi ⊆ Ioo (-1 : ℝ) 2 :=
  (tsupport_intervalCutoff_subset (by norm_num) (by norm_num)).trans
    (Icc_subset_Ioo (by norm_num) (by norm_num))
private lemma tsupport_deriv_sliceCutoffChi_subset :
    tsupport (deriv sliceCutoffChi) ⊆ Ioo (-1 : ℝ) 2 :=
  tsupport_deriv_subset.trans tsupport_sliceCutoffChi_subset

/-- Extension by zero from `S_{-1,2}` to `channelStrip` preserves `L²` inner products against the
restriction of any `L²(S)` function. -/
private lemma inner_extendByZero_strip_eq {f : Wkp volume sliceRef3 2 0}
    {g : Wkp volume channelStrip 2 0} :
    ⟪extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
        (channelSlice_subset_channelStrip (-1) 2) f, g⟫_ℝ =
      ⟪f, Wkp.restrictL (channelSlice_le_channelStrip (-1) 2) 0 g⟫_ℝ := by
  have hres := Wkp.value_restrictL_ae (channelSlice_le_channelStrip (-1) 2) 0 g
  rw [Wkp.value_zero, Wkp.value_zero] at hres
  rw [L2.inner_def, L2.inner_def,
    setIntegral_extendByZeroLpₗᵢ ℝ sliceRef3.isOpen.nullMeasurableSet
      (channelSlice_subset_channelStrip (-1) 2) (fun p x ↦ ⟪x, (g : _ → ℝ) p⟫_ℝ)
      (fun _ ↦ inner_zero_left _) f]
  exact integral_congr_ae (hres.mono fun p hp ↦ by dsimp only; rw [hp])

private lemma wkp0_inner_add_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (a b c : Wkp volume Ω 2 0) : ⟪a + b, c⟫_ℝ = ⟪a, c⟫_ℝ + ⟪b, c⟫_ℝ :=
  inner_add_left (a : Lp ℝ 2 _) (b : Lp ℝ 2 _) (c : Lp ℝ 2 _)
private lemma wkp0_inner_sub_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (a b c : Wkp volume Ω 2 0) : ⟪a - b, c⟫_ℝ = ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ :=
  inner_sub_left (a : Lp ℝ 2 _) (b : Lp ℝ 2 _) (c : Lp ℝ 2 _)
private lemma wkp0_inner_sub_right {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (a b c : Wkp volume Ω 2 0) : ⟪a, b - c⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ :=
  inner_sub_right (a : Lp ℝ 2 _) (b : Lp ℝ 2 _) (c : Lp ℝ 2 _)
private lemma wkp0_inner_smul_left {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ℝ) (a b : Wkp volume Ω 2 0) : ⟪r • a, b⟫_ℝ = r * ⟪a, b⟫_ℝ := by
  rw [inner_smul_left (a : Lp ℝ 2 _) (b : Lp ℝ 2 _) r, RCLike.conj_to_real]

/-- Directional derivative commutes with `Wkp0.extendByZeroₗᵢ` from `S_{-1,2}` to `channelStrip`. -/
private lemma wkpLineDerivL_extendByZero_sliceRef3 (ξ : EuclideanSpace ℝ (Fin 2))
    (u : Wkp0 volume sliceRef3 2 1) :
    wkpLineDerivL ξ 0
      (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1 u :
        Wkp volume channelStrip 2 1) =
      extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
        (channelSlice_subset_channelStrip (-1) 2)
        (wkpLineDerivL ξ 0 (u : Wkp volume sliceRef3 2 1)) := by
  let ext1 : Wkp0 volume sliceRef3 2 1 →L[ℝ] Wkp volume channelStrip 2 1 :=
    (wkp0Submodule volume channelStrip 2 1).toSubmodule.subtypeL.comp
      (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1).toContinuousLinearMap
  let L1 : Wkp0 volume sliceRef3 2 1 →L[ℝ] Wkp volume channelStrip 2 0 :=
    (wkpLineDerivL ξ 0).comp ext1
  let L2 : Wkp0 volume sliceRef3 2 1 →L[ℝ] Wkp volume channelStrip 2 0 :=
    (extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
      (channelSlice_subset_channelStrip (-1) 2)).toContinuousLinearMap.comp
      ((wkpLineDerivL ξ 0).comp
        (wkp0Submodule volume sliceRef3 2 1).toSubmodule.subtypeL)
  suffices h : L1 u = L2 u from h
  have hdense : DenseRange (Wkp0.ofTestFunctionₗ (mu := volume) (Omega := sliceRef3) (p := 2) 1) :=
    Wkp0.denseRange_ofTestFunctionₗ 1
  have heq : (L1 : Wkp0 volume sliceRef3 2 1 → Wkp volume channelStrip 2 0) = L2 := by
    refine hdense.equalizer L1.continuous L2.continuous (funext fun φ ↦ ?_)
    -- Check equality on test functions `φ ∈ 𝓓(sliceRef3, ℝ)`
    dsimp only [Function.comp_apply, L1, L2, ext1, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, Submodule.coe_subtypeL, Submodule.coe_subtype]
    rw [Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ,
      wkpLineDerivL_ofTestFunctionₗ, wkpLineDerivL_ofTestFunctionₗ]
    have hof (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (f : 𝓓(Ω, ℝ)) :
        Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 f = testFunctionLp (mu := volume) 2 f := by
      rw [← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 _), Wkp.value_ofTestFunctionₗ]
    rw [hof, hof]
    apply Lp.ext
    let dφ : 𝓓(sliceRef3, ℝ) := TestFunction.lineDerivCLM ℝ ξ φ
    have h1 := testFunctionLp_apply_ae (mu := volume) 2
      (TestFunction.lineDerivCLM ℝ ξ (TestFunction.monoCLM ℝ φ : 𝓓(channelStrip, ℝ)))
    have h2 := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) sliceRef3.isOpen.nullMeasurableSet
      (channelSlice_subset_channelStrip (-1) 2) (testFunctionLp (mu := volume) 2 dφ)
    have h3_ind : (sliceRef3 : Set _).indicator (testFunctionLp (mu := volume) 2 dφ : _ → ℝ)
        =ᵐ[volume.restrict (channelStrip : Set _)] (sliceRef3 : Set _).indicator (dφ : _ → ℝ) := by
      have h4 := ae_restrict_of_ae (μ := volume) (s := (channelStrip : Set _))
        ((ae_restrict_iff' (measurableSet_channelSlice (-1) 2)).1
          (testFunctionLp_apply_ae (mu := volume) 2 dφ))
      refine h4.mono fun p hp ↦ ?_
      by_cases hmem : p ∈ (sliceRef3 : Set _)
      · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hp hmem
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
    filter_upwards [h1, h2, h3_ind] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3, TestFunction.lineDerivCLM_apply_of_le le_top]
    have hcoe : ((TestFunction.monoCLM ℝ φ : 𝓓(channelStrip, ℝ)) : _ → ℝ) = (φ : _ → ℝ) := by
      ext x
      simp [TestFunction.monoCLM_apply, channelSlice_le_channelStrip (-1) 2]
    rw [hcoe]
    by_cases hmem : p ∈ (sliceRef3 : Set _)
    · rw [indicator_of_mem hmem, TestFunction.lineDerivCLM_apply_of_le le_top]
    · rw [indicator_of_notMem hmem]
      have hnot : p ∉ tsupport ((TestFunction.lineDerivCLM ℝ ξ φ : 𝓓(sliceRef3, ℝ)) : _ → ℝ) :=
        fun hm ↦ hmem ((TestFunction.lineDerivCLM ℝ ξ φ : 𝓓(sliceRef3, ℝ)).tsupport_subset hm)
      have hz := image_eq_zero_of_notMem_tsupport hnot
      rwa [TestFunction.lineDerivCLM_apply_of_le le_top] at hz
  exact congrFun heq u

private theorem value1_horizCutoffSliceL (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (b : Wkp volume sliceRef3 2 1) :
    Wkp.value 1 (horizCutoffSliceL 1 ζ hζ b) = horizCutoffSliceL 0 ζ hζ (Wkp.value 1 b) := by
  apply Lp.ext
  have ha := value_horizCutoffSliceL_ae 1 ζ hζ b
  have hb := value_horizCutoffSliceL_ae 0 ζ hζ (Wkp.value 1 b)
  rw [Wkp.value_zero, Wkp.value_zero] at hb
  exact ha.trans hb.symm

private theorem ibp_horizCutoff_partXL (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Ioo (-1 : ℝ) 2)
    (a b : Wkp volume sliceRef3 2 1) (hb_wall : HasZeroWallTraceSlice (-1) 2 b) :
    ⟪horizCutoffSliceL 0 ζ hζ (Wkp.value 1 a), partXL 0 b⟫_ℝ =
      -⟪horizCutoffSliceL 0 ζ hζ (partXL 0 a), Wkp.value 1 b⟫_ℝ -
        ⟪horizCutoffSliceL 0 (deriv ζ) (contDiff_infty_iff_deriv.1 hζ).2 (Wkp.value 1 a),
          Wkp.value 1 b⟫_ℝ := by
  have hζb_mem : horizCutoffSliceL 1 ζ hζ b ∈ wkp0Submodule volume sliceRef3 2 1 :=
    (hasZeroWallTraceSlice_def (-1) 2 b).1 hb_wall ζ hζ hζ_cs hζ_sub
  have h1 := inner_wkpLineDerivL_eq_neg eX a (horizCutoffSliceL 1 ζ hζ b) hζb_mem
  rw [← partXL_def, partXL_horizCutoffSliceL ζ hζ b, inner_add_right,
    ← inner_horizCutoff0_left ζ hζ, ← inner_horizCutoff0_left (deriv ζ) _,
    value1_horizCutoffSliceL ζ hζ b, ← inner_horizCutoff0_left ζ hζ] at h1
  linarith

private noncomputable def localStokesG0
    (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0) :
    Wkp volume sliceRef3 2 0 :=
  horizCutoffSliceL 0 sliceCutoffChi contDiff_sliceCutoffChi (F 0) -
    vertAdjointSliceL (-1) 2
      (horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (F 1)) -
    (2 : ℝ) • horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
      (partXL 0 (w 0)) -
    horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi
      (Wkp.value 1 (w 0)) +
    vertAdjointSliceL (-1) 2 (horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi))
      contDiff_deriv2_sliceCutoffChi (partXL 0 (w 1))) +
    horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (partYL 0 (w 1))

private noncomputable def localStokesG1
    (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0)
    (ψ : Wkp volume sliceRef3 2 1) :
    Wkp volume sliceRef3 2 0 :=
  horizCutoffSliceL 0 sliceCutoffChi contDiff_sliceCutoffChi (F 1) -
    (4 : ℝ) • horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
      (partXL 0 (w 1)) -
    (3 : ℝ) • horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi
      (Wkp.value 1 (w 1)) +
    horizCutoffSliceL 0 (deriv (deriv (deriv sliceCutoffChi))) contDiff_deriv3_sliceCutoffChi
      (Wkp.value 1 ψ) +
    horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (partYL 0 (w 0))

private theorem commutator_partXL_chi (a b : Wkp volume sliceRef3 2 1)
    (hb_wall : HasZeroWallTraceSlice (-1) 2 b) :
    ⟪partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi a), partXL 0 b⟫_ℝ -
      ⟪partXL 0 a, partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi b)⟫_ℝ =
      -((2 : ℝ) * ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
          (partXL 0 a), Wkp.value 1 b⟫_ℝ) -
        ⟪horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi
          (Wkp.value 1 a), Wkp.value 1 b⟫_ℝ := by
  rw [partXL_horizCutoffSliceL sliceCutoffChi contDiff_sliceCutoffChi a,
    partXL_horizCutoffSliceL sliceCutoffChi contDiff_sliceCutoffChi b,
    inner_add_left, inner_add_right,
    inner_horizCutoff0_left sliceCutoffChi contDiff_sliceCutoffChi (partXL 0 a) (partXL 0 b),
    ← inner_horizCutoff0_left (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
      (partXL 0 a) (Wkp.value 1 b)]
  have hstep := ibp_horizCutoff_partXL (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
    hasCompactSupport_sliceCutoffChi.deriv tsupport_deriv_sliceCutoffChi_subset a b hb_wall
  linarith

private theorem commutator_psi_partXL (w1 ψ b : Wkp volume sliceRef3 2 1)
    (hψ_px : partXL 0 ψ = -Wkp.value 1 w1) (hb_wall : HasZeroWallTraceSlice (-1) 2 b) :
    -⟪partXL 0 (horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ),
        partXL 0 b⟫_ℝ =
      -⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
          (partXL 0 w1), Wkp.value 1 b⟫_ℝ -
        (2 : ℝ) * ⟪horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi))
          contDiff_deriv2_sliceCutoffChi (Wkp.value 1 w1), Wkp.value 1 b⟫_ℝ +
        ⟪horizCutoffSliceL 0 (deriv (deriv (deriv sliceCutoffChi)))
          contDiff_deriv3_sliceCutoffChi (Wkp.value 1 ψ), Wkp.value 1 b⟫_ℝ := by
  rw [partXL_horizCutoffSliceL (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ,
    hψ_px, map_neg, inner_add_left, inner_neg_left]
  have h1 := ibp_horizCutoff_partXL (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
    hasCompactSupport_sliceCutoffChi.deriv tsupport_deriv_sliceCutoffChi_subset w1 b hb_wall
  have h2 := ibp_horizCutoff_partXL (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi
    hasCompactSupport_sliceCutoffChi.deriv.deriv
    (tsupport_deriv_subset.trans tsupport_deriv_sliceCutoffChi_subset) ψ b hb_wall
  rw [hψ_px, map_neg, inner_neg_left] at h2
  linarith

private theorem commutator_psi_partYL (w0 ψ b : Wkp volume sliceRef3 2 1)
    (hψ_py : partYL 0 ψ = Wkp.value 1 w0) (hb_wall : HasZeroWallTraceSlice (-1) 2 b) :
    -⟪partYL 0 (horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ),
        partYL 0 b⟫_ℝ =
      ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
        (partYL 0 w0), Wkp.value 1 b⟫_ℝ := by
  rw [partYL_horizCutoffSliceL (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ, hψ_py]
  have hmem : horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi b ∈
      wkp0Submodule volume sliceRef3 2 1 :=
    (hasZeroWallTraceSlice_def (-1) 2 b).1 hb_wall (deriv sliceCutoffChi)
      contDiff_deriv_sliceCutoffChi hasCompactSupport_sliceCutoffChi.deriv
      tsupport_deriv_sliceCutoffChi_subset
  have hibp := inner_wkpLineDerivL_eq_neg eY w0
    (horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi b) hmem
  rw [← partYL_def, partYL_horizCutoffSliceL (deriv sliceCutoffChi) _ b,
    ← inner_horizCutoff0_left (deriv sliceCutoffChi) _,
    value1_horizCutoffSliceL (deriv sliceCutoffChi) _ b,
    ← inner_horizCutoff0_left (deriv sliceCutoffChi) _] at hibp
  linarith

private theorem localStokesG0_inner_eq (w : Fin 2 → Wkp volume sliceRef3 2 1)
    (F : Fin 2 → Wkp volume sliceRef3 2 0) (b : Wkp volume sliceRef3 2 0) :
    ⟪localStokesG0 w F, b⟫_ℝ =
      ⟪horizCutoffSliceL 0 sliceCutoffChi contDiff_sliceCutoffChi (F 0) -
          vertAdjointSliceL (-1) 2 (horizCutoffSliceL 0 (deriv sliceCutoffChi)
            contDiff_deriv_sliceCutoffChi (F 1)), b⟫_ℝ -
      (2 : ℝ) * ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
          (partXL 0 (w 0)), b⟫_ℝ -
      ⟪horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi
          (Wkp.value 1 (w 0)), b⟫_ℝ +
      ⟪vertAdjointSliceL (-1) 2 (horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi))
          contDiff_deriv2_sliceCutoffChi (partXL 0 (w 1))), b⟫_ℝ +
      ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
          (partYL 0 (w 1)), b⟫_ℝ := by
  dsimp only [localStokesG0]
  rw [wkp0_inner_add_left, wkp0_inner_add_left, wkp0_inner_sub_left, wkp0_inner_sub_left,
    wkp0_inner_smul_left]

private theorem localStokesG1_inner_eq (w : Fin 2 → Wkp volume sliceRef3 2 1)
    (F : Fin 2 → Wkp volume sliceRef3 2 0) (ψ : Wkp volume sliceRef3 2 1)
    (b : Wkp volume sliceRef3 2 0) :
    ⟪localStokesG1 w F ψ, b⟫_ℝ =
      ⟪horizCutoffSliceL 0 sliceCutoffChi contDiff_sliceCutoffChi (F 1), b⟫_ℝ -
      (4 : ℝ) * ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
          (partXL 0 (w 1)), b⟫_ℝ -
      (3 : ℝ) * ⟪horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi
          (Wkp.value 1 (w 1)), b⟫_ℝ +
      ⟪horizCutoffSliceL 0 (deriv (deriv (deriv sliceCutoffChi))) contDiff_deriv3_sliceCutoffChi
          (Wkp.value 1 ψ), b⟫_ℝ +
      ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi
          (partYL 0 (w 0)), b⟫_ℝ := by
  dsimp only [localStokesG1]
  rw [wkp0_inner_add_left, wkp0_inner_add_left, wkp0_inner_sub_left, wkp0_inner_sub_left,
    wkp0_inner_smul_left, wkp0_inner_smul_left]

private theorem localStokes_localized_weak_eq
    (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0)
    (hw_weak : ∀ φ : Fin 2 → Wkp volume sliceRef3 2 1,
      (∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1) →
      weakDivL φ = 0 →
      (⟪partXL 0 (w 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (w 0), partYL 0 (φ 0)⟫_ℝ) +
      (⟪partXL 0 (w 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (w 1), partYL 0 (φ 1)⟫_ℝ) =
        ⟪F 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F 1, Wkp.value 1 (φ 1)⟫_ℝ)
    (φS3 : Fin 2 → Wkp volume sliceRef3 2 1)
    (hφS3_wall : ∀ i : Fin 2, HasZeroWallTraceSlice (-1) 2 (φS3 i))
    (hφS3_div : weakDivL φS3 = 0)
    (η : Wkp volume sliceRef3 2 1)
    (hη_ae : (Wkp.value 1 η : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μSliceRef3]
      fun p ↦ ∫ s in (-1 : ℝ)..p 1, Wkp.value 1 (φS3 0) (pt2D (p 0) s))
    (hη_py : partYL 0 η = Wkp.value 1 (φS3 0))
    (hη_wall : HasZeroWallTraceSlice (-1) 2 η) :
    (⟪partXL 0 (w 0), partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi
          (φS3 0))⟫_ℝ +
      ⟪partYL 0 (w 0), partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi
          (φS3 0))⟫_ℝ) +
    (⟪partXL 0 (w 1), partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi
          (φS3 1) - horizCutoffSliceL 1 (deriv sliceCutoffChi)
            contDiff_deriv_sliceCutoffChi η)⟫_ℝ +
      ⟪partYL 0 (w 1), partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi
          (φS3 1) - horizCutoffSliceL 1 (deriv sliceCutoffChi)
            contDiff_deriv_sliceCutoffChi η)⟫_ℝ) =
    ⟪horizCutoffSliceL 0 sliceCutoffChi contDiff_sliceCutoffChi (F 0) -
        vertAdjointSliceL (-1) 2 (horizCutoffSliceL 0 (deriv sliceCutoffChi)
          contDiff_deriv_sliceCutoffChi (F 1)), Wkp.value 1 (φS3 0)⟫_ℝ +
      ⟪horizCutoffSliceL 0 sliceCutoffChi contDiff_sliceCutoffChi (F 1),
        Wkp.value 1 (φS3 1)⟫_ℝ := by
  let χ := sliceCutoffChi; let χ1 := deriv sliceCutoffChi
  have hχ0 := contDiff_sliceCutoffChi; have hχ1 := contDiff_deriv_sliceCutoffChi
  let φ0_loc : Wkp volume sliceRef3 2 1 := horizCutoffSliceL 1 χ hχ0 (φS3 0)
  let φ1_loc : Wkp volume sliceRef3 2 1 :=
    horizCutoffSliceL 1 χ hχ0 (φS3 1) - horizCutoffSliceL 1 χ1 hχ1 η
  have hφ0_mem : φ0_loc ∈ wkp0Submodule volume sliceRef3 2 1 :=
    (hasZeroWallTraceSlice_def (-1) 2 (φS3 0)).1 (hφS3_wall 0) χ hχ0
      hasCompactSupport_sliceCutoffChi tsupport_sliceCutoffChi_subset
  have hφ1_mem : φ1_loc ∈ wkp0Submodule volume sliceRef3 2 1 :=
    Submodule.sub_mem _
      ((hasZeroWallTraceSlice_def (-1) 2 (φS3 1)).1 (hφS3_wall 1) χ hχ0
        hasCompactSupport_sliceCutoffChi tsupport_sliceCutoffChi_subset)
      ((hasZeroWallTraceSlice_def (-1) 2 η).1 hη_wall χ1 hχ1
        hasCompactSupport_sliceCutoffChi.deriv tsupport_deriv_sliceCutoffChi_subset)
  have hφ_div_loc : weakDivL ![φ0_loc, φ1_loc] = 0 := by
    rw [weakDivL_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv_φ : partXL 0 (φS3 0) + partYL 0 (φS3 1) = 0 := by rwa [weakDivL_def] at hφS3_div
    rw [show partXL 0 φ0_loc = horizCutoffSliceL 0 χ hχ0 (partXL 0 (φS3 0)) +
          horizCutoffSliceL 0 χ1 hχ1 (Wkp.value 1 (φS3 0)) from
            partXL_horizCutoffSliceL χ hχ0 (φS3 0),
      map_sub, partYL_horizCutoffSliceL χ hχ0 (φS3 1), partYL_horizCutoffSliceL χ1 hχ1 η, hη_py]
    have hsum : horizCutoffSliceL 0 χ hχ0 (partXL 0 (φS3 0)) +
        horizCutoffSliceL 0 χ hχ0 (partYL 0 (φS3 1)) = 0 := by rw [← map_add, hdiv_φ, map_zero]
    abel_nf; exact hsum
  have hweak_loc := hw_weak ![φ0_loc, φ1_loc] (fun i ↦ by fin_cases i <;> assumption) hφ_div_loc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hweak_loc
  have hv1 : Wkp.value 1 φ1_loc = horizCutoffSliceL 0 χ hχ0 (Wkp.value 1 (φS3 1)) -
      horizCutoffSliceL 0 χ1 hχ1 (Wkp.value 1 η) := by
    dsimp only [φ1_loc]
    rw [← Wkp.valueL_apply 1, map_sub, Wkp.valueL_apply 1, Wkp.valueL_apply 1,
      value1_horizCutoffSliceL, value1_horizCutoffSliceL]
  refine hweak_loc.trans ?_
  rw [value1_horizCutoffSliceL χ hχ0 (φS3 0), hv1, wkp0_inner_sub_right,
    ← inner_horizCutoff0_left χ hχ0, ← inner_horizCutoff0_left χ hχ0,
    ← inner_horizCutoff0_left χ1 hχ1,
    inner_vertAdjointSliceL_eq (horizCutoffSliceL 0 χ1 hχ1 (F 1)) (Wkp.value 1 (φS3 0)) hη_ae,
    wkp0_inner_sub_left]
  ring

private theorem localStokes_eta_commutators
    (w1 : Wkp volume sliceRef3 2 1) (φS3 : Fin 2 → Wkp volume sliceRef3 2 1)
    (η : Wkp volume sliceRef3 2 1)
    (hη_ae : (Wkp.value 1 η : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μSliceRef3]
      fun p ↦ ∫ s in (-1 : ℝ)..p 1, Wkp.value 1 (φS3 0) (pt2D (p 0) s))
    (hη_py : partYL 0 η = Wkp.value 1 (φS3 0))
    (hη_px : partXL 0 η = -Wkp.value 1 (φS3 1)) :
    (⟪partXL 0 w1, partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi
        (φS3 1))⟫_ℝ +
      ⟪partYL 0 w1, partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi
        (φS3 1))⟫_ℝ) -
    (⟪partXL 0 w1, partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (φS3 1) -
        horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi η)⟫_ℝ +
      ⟪partYL 0 w1, partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (φS3 1) -
        horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi η)⟫_ℝ) =
    -⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (partXL 0 w1),
        Wkp.value 1 (φS3 1)⟫_ℝ +
      ⟪vertAdjointSliceL (-1) 2 (horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi))
        contDiff_deriv2_sliceCutoffChi (partXL 0 w1)), Wkp.value 1 (φS3 0)⟫_ℝ +
      ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (partYL 0 w1),
        Wkp.value 1 (φS3 0)⟫_ℝ := by
  have hG : ⟪partXL 0 w1, partXL 0 (horizCutoffSliceL 1 (deriv sliceCutoffChi)
        contDiff_deriv_sliceCutoffChi η)⟫_ℝ =
      -⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (partXL 0 w1),
          Wkp.value 1 (φS3 1)⟫_ℝ +
        ⟪vertAdjointSliceL (-1) 2 (horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi))
          contDiff_deriv2_sliceCutoffChi (partXL 0 w1)), Wkp.value 1 (φS3 0)⟫_ℝ := by
    rw [partXL_horizCutoffSliceL (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi η,
      hη_px, map_neg, inner_add_right, inner_neg_right,
      ← inner_horizCutoff0_left (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi,
      ← inner_horizCutoff0_left (deriv (deriv sliceCutoffChi)) contDiff_deriv2_sliceCutoffChi,
      inner_vertAdjointSliceL_eq (horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi))
        contDiff_deriv2_sliceCutoffChi (partXL 0 w1)) (Wkp.value 1 (φS3 0)) hη_ae]
  have hH : ⟪partYL 0 w1, partYL 0 (horizCutoffSliceL 1 (deriv sliceCutoffChi)
        contDiff_deriv_sliceCutoffChi η)⟫_ℝ =
      ⟪horizCutoffSliceL 0 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi (partYL 0 w1),
        Wkp.value 1 (φS3 0)⟫_ℝ := by
    rw [partYL_horizCutoffSliceL (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi η,
      hη_py, ← inner_horizCutoff0_left (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi]
  rw [map_sub, map_sub, wkp0_inner_sub_right, wkp0_inner_sub_right, hG, hH]
  ring

private theorem ref_local_stokes_weak_identity
    (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0)
    (ψ : Wkp volume sliceRef3 2 1)
    (hψ_py : partYL 0 ψ = Wkp.value 1 (w 0)) (hψ_px : partXL 0 ψ = -Wkp.value 1 (w 1))
    (hw_weak : ∀ φ : Fin 2 → Wkp volume sliceRef3 2 1,
      (∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1) →
      weakDivL φ = 0 →
      (⟪partXL 0 (w 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (w 0), partYL 0 (φ 0)⟫_ℝ) +
      (⟪partXL 0 (w 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (w 1), partYL 0 (φ 1)⟫_ℝ) =
        ⟪F 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F 1, Wkp.value 1 (φ 1)⟫_ℝ)
    (φS3 : Fin 2 → Wkp volume sliceRef3 2 1)
    (hφS3_wall : ∀ i : Fin 2, HasZeroWallTraceSlice (-1) 2 (φS3 i))
    (hφS3_div : weakDivL φS3 = 0)
    (hφS3_flux : crossSectionFluxSliceL 0
      (Wkp.restrictL (channelSlice_mono (by norm_num) (by norm_num)) 1 (φS3 0)) = 0) :
    (⟪partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 0)),
        partXL 0 (φS3 0)⟫_ℝ +
      ⟪partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 0)),
        partYL 0 (φS3 0)⟫_ℝ) +
    (⟪partXL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 1) -
        horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ),
        partXL 0 (φS3 1)⟫_ℝ +
      ⟪partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 1) -
        horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ),
        partYL 0 (φS3 1)⟫_ℝ) =
    ⟪localStokesG0 w F, Wkp.value 1 (φS3 0)⟫_ℝ +
      ⟪localStokesG1 w F ψ, Wkp.value 1 (φS3 1)⟫_ℝ := by
  obtain ⟨η, hη_ae, hη_py, hη_px, _, hη_wall⟩ :=
    PaperLib.Analysis.PDE.ChannelStokes.exists_sliceStreamFn
      (x₀ := (0 : ℝ)) ⟨by norm_num, by norm_num⟩ φS3 hφS3_wall hφS3_div
      ((PaperLib.Analysis.PDE.ChannelStokes.crossSectionFluxOnSliceL_eq_crossSectionFluxSliceL
        0 (by norm_num) (by norm_num) (φS3 0)).trans hφS3_flux)
  have hweak := localStokes_localized_weak_eq w F hw_weak φS3 hφS3_wall hφS3_div
    η hη_ae hη_py hη_wall
  have hY (a b : Wkp volume sliceRef3 2 1) :
      ⟪partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi a), partYL 0 b⟫_ℝ =
      ⟪partYL 0 a, partYL 0 (horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi b)⟫_ℝ := by
    rw [partYL_horizCutoffSliceL, partYL_horizCutoffSliceL, inner_horizCutoff0_left]
  have hA := commutator_partXL_chi (w 0) (φS3 0) (hφS3_wall 0)
  have hC := commutator_partXL_chi (w 1) (φS3 1) (hφS3_wall 1)
  have hE := commutator_psi_partXL (w 1) ψ (φS3 1) hψ_px (hφS3_wall 1)
  have hF := commutator_psi_partYL (w 0) ψ (φS3 1) hψ_py (hφS3_wall 1)
  have hGH := localStokes_eta_commutators (w 1) φS3 η hη_ae hη_py hη_px
  rw [map_sub, map_sub, wkp0_inner_sub_left, wkp0_inner_sub_left,
    localStokesG0_inner_eq, localStokesG1_inner_eq]
  linarith only [hweak, hA, hY (w 0) (φS3 0), hC, hY (w 1) (φS3 1), hE, hF, hGH]

private theorem ref_local_stokes_G_norm_bound
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ n ≤ 3, ∀ x : ℝ, |iteratedDeriv n sliceCutoffChi x| ≤ M)
    (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0)
    (ψ : Wkp volume sliceRef3 2 1) (hψ_norm : ‖Wkp.value 1 ψ‖ ≤ 2 * ‖Wkp.value 1 (w 0)‖) :
    ‖localStokesG0 w F‖ + ‖localStokesG1 w F ψ‖ ≤
      17 * M * (‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖) := by
  have hM0 : ∀ x, |sliceCutoffChi x| ≤ M := fun x ↦ by simpa using hM 0 (by norm_num) x
  have hM1 : ∀ x, |deriv sliceCutoffChi x| ≤ M := fun x ↦ by
    simpa only [iteratedDeriv_one] using hM 1 (by norm_num) x
  have hM2 : ∀ x, |deriv (deriv sliceCutoffChi) x| ≤ M := fun x ↦ by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hM 2 (by norm_num) x
  have hM3 : ∀ x, |deriv (deriv (deriv sliceCutoffChi)) x| ≤ M := fun x ↦ by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hM 3 (by norm_num) x
  have hχ0 := contDiff_sliceCutoffChi; have hχ1 := contDiff_deriv_sliceCutoffChi
  have hχ2 := contDiff_deriv2_sliceCutoffChi; have hχ3 := contDiff_deriv3_sliceCutoffChi
  have hnn0 := norm_nonneg (F 0); have hnn1 := norm_nonneg (F 1)
  have hnn2 := norm_nonneg (w 0); have hnn3 := norm_nonneg (w 1)
  have hG0 : ‖localStokesG0 w F‖ ≤ 6 * M * (‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖) := by
    have h1 := norm_horizCutoff0_le hχ0 hM_pos.le hM0 (F 0)
    have h2 := (norm_vertAdjointSliceL_le _).trans
      (mul_le_mul_of_nonneg_left (norm_horizCutoff0_le hχ1 hM_pos.le hM1 (F 1)) (by norm_num))
    have h3 : ‖(2 : ℝ) • horizCutoffSliceL 0 (deriv sliceCutoffChi) hχ1 (partXL 0 (w 0))‖ ≤
        2 * M * ‖w 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := (norm_horizCutoff0_le hχ1 hM_pos.le hM1 (partXL 0 (w 0))).trans
        (mul_le_mul_of_nonneg_left (norm_partXL_le (w 0)) hM_pos.le)
      linarith
    have h4 := (norm_horizCutoff0_le hχ2 hM_pos.le hM2 (Wkp.value 1 (w 0))).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_value_le 1 (w 0)) hM_pos.le)
    have h5 := (norm_vertAdjointSliceL_le _).trans (mul_le_mul_of_nonneg_left
      ((norm_horizCutoff0_le hχ2 hM_pos.le hM2 (partXL 0 (w 1))).trans
        (mul_le_mul_of_nonneg_left (norm_partXL_le (w 1)) hM_pos.le)) (by norm_num))
    have h6 := (norm_horizCutoff0_le hχ1 hM_pos.le hM1 (partYL 0 (w 1))).trans
      (mul_le_mul_of_nonneg_left (norm_partYL_le (w 1)) hM_pos.le)
    have htri : ‖localStokesG0 w F‖ ≤ M * ‖F 0‖ + 2 * (M * ‖F 1‖) + 2 * M * ‖w 0‖ + M * ‖w 0‖ +
        2 * (M * ‖w 1‖) + M * ‖w 1‖ := by
      dsimp only [localStokesG0]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)) h6)
    nlinarith
  have hG1 : ‖localStokesG1 w F ψ‖ ≤ 11 * M * (‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖) := by
    have h1 := norm_horizCutoff0_le hχ0 hM_pos.le hM0 (F 1)
    have h2 : ‖(4 : ℝ) • horizCutoffSliceL 0 (deriv sliceCutoffChi) hχ1 (partXL 0 (w 1))‖ ≤
        4 * M * ‖w 1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := (norm_horizCutoff0_le hχ1 hM_pos.le hM1 (partXL 0 (w 1))).trans
        (mul_le_mul_of_nonneg_left (norm_partXL_le (w 1)) hM_pos.le)
      linarith
    have h3 : ‖(3 : ℝ) • horizCutoffSliceL 0 (deriv (deriv sliceCutoffChi)) hχ2
        (Wkp.value 1 (w 1))‖ ≤ 3 * M * ‖w 1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := (norm_horizCutoff0_le hχ2 hM_pos.le hM2 _).trans
        (mul_le_mul_of_nonneg_left (Wkp.norm_value_le 1 (w 1)) hM_pos.le)
      linarith
    have h4 := (norm_horizCutoff0_le hχ3 hM_pos.le hM3 (Wkp.value 1 ψ)).trans
      (mul_le_mul_of_nonneg_left
        (hψ_norm.trans (mul_le_mul_of_nonneg_left
          (Wkp.norm_value_le 1 (w 0)) (by norm_num))) hM_pos.le)
    have h5 := (norm_horizCutoff0_le hχ1 hM_pos.le hM1 (partYL 0 (w 0))).trans
      (mul_le_mul_of_nonneg_left (norm_partYL_le (w 0)) hM_pos.le)
    have htri : ‖localStokesG1 w F ψ‖ ≤ M * ‖F 1‖ + 4 * M * ‖w 1‖ + 3 * M * ‖w 1‖ +
        M * (2 * ‖w 0‖) + M * ‖w 0‖ := by
      dsimp only [localStokesG1]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add h1 h2)) h3)) h4)) h5)
    nlinarith
  linarith

private theorem stripH1Solenoidal_eq_of_weak_eq (v : StripH2Solenoidal) (u : StripH1Solenoidal)
    (G0 G1 : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv_weak : ∀ w : StripH1Solenoidal,
      (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0))), Wkp.value 0 (partXL 0 (w.1 0))⟫_ℝ +
        ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0))), Wkp.value 0 (partYL 0 (w.1 0))⟫_ℝ) +
      (⟪Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1))), Wkp.value 0 (partXL 0 (w.1 1))⟫_ℝ +
        ⟪Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 1))), Wkp.value 0 (partYL 0 (w.1 1))⟫_ℝ) =
      ⟪G0, Wkp.value 1 (w.1 0)⟫_ℝ + ⟪G1, Wkp.value 1 (w.1 1)⟫_ℝ)
    (hu_weak : ∀ w : StripH1Solenoidal,
      (⟪partXL 0 (u.1 0), partXL 0 (w.1 0)⟫_ℝ + ⟪partYL 0 (u.1 0), partYL 0 (w.1 0)⟫_ℝ) +
      (⟪partXL 0 (u.1 1), partXL 0 (w.1 1)⟫_ℝ + ⟪partYL 0 (u.1 1), partYL 0 (w.1 1)⟫_ℝ) =
      ⟪G0, Wkp.value 1 (w.1 0)⟫_ℝ + ⟪G1, Wkp.value 1 (w.1 1)⟫_ℝ) :
    stripH2ToH1Solenoidal v = u := by
  let d : StripH1Solenoidal := stripH2ToH1Solenoidal v - u
  have hd_val (i : Fin 2) : d.1 i = Wkp.lowerOrder 1 (v.1 i) - u.1 i := by
    change (stripH2ToH1Solenoidal v).1 i - u.1 i = _
    rw [coe_stripH2ToH1Solenoidal]
  have hdiff :
      (⟪partXL 0 (d.1 0), partXL 0 (d.1 0)⟫_ℝ + ⟪partYL 0 (d.1 0), partYL 0 (d.1 0)⟫_ℝ) +
      (⟪partXL 0 (d.1 1), partXL 0 (d.1 1)⟫_ℝ + ⟪partYL 0 (d.1 1), partYL 0 (d.1 1)⟫_ℝ) = 0 := by
    have h1 := hv_weak d
    have h2 := hu_weak d
    simp only [Wkp.value_zero] at h1
    have hsub_inner (L : Wkp volume channelStrip 2 1 →L[ℝ] Wkp volume channelStrip 2 0)
        (i : Fin 2) :
        ⟪L (d.1 i), L (d.1 i)⟫_ℝ =
          ⟪L (Wkp.lowerOrder 1 (v.1 i)), L (d.1 i)⟫_ℝ - ⟪L (u.1 i), L (d.1 i)⟫_ℝ := by
      rw [show ⟪L (d.1 i), L (d.1 i)⟫_ℝ =
          ⟪L (Wkp.lowerOrder 1 (v.1 i)) - L (u.1 i), L (d.1 i)⟫_ℝ by rw [← map_sub, ← hd_val i]]
      exact wkp0_inner_sub_left _ _ _
    linarith only [h1, h2, hsub_inner (partXL 0) 0, hsub_inner (partYL 0) 0,
      hsub_inner (partXL 0) 1, hsub_inner (partYL 0) 1]
  simp only [real_inner_self_eq_norm_sq] at hdiff
  have hd_zero : d = 0 := by
    have hcoord (i : Fin 2) : d.1 i = 0 := by
      have hpy : ‖partYL 0 (d.1 i)‖ ^ 2 = 0 := by
        have a := sq_nonneg ‖partXL 0 (d.1 0)‖
        have b := sq_nonneg ‖partYL 0 (d.1 0)‖
        have c := sq_nonneg ‖partXL 0 (d.1 1)‖
        have e := sq_nonneg ‖partYL 0 (d.1 1)‖
        fin_cases i
        · change ‖partYL 0 (d.1 0)‖ ^ 2 = 0; linarith
        · change ‖partYL 0 (d.1 1)‖ ^ 2 = 0; linarith
      have hp := strip_poincare_norm_sq (d.1 i) ((mem_stripH1Solenoidal_iff.1 d.2).1 i)
      rw [hpy] at hp
      have hval : Wkp.value 1 (d.1 i) = 0 :=
        norm_eq_zero.1 (by have hnn := norm_nonneg (Wkp.value 1 (d.1 i)); nlinarith)
      exact Wkp.ext 1 (by rw [hval, ← Wkp.valueL_apply 1, map_zero])
    apply Subtype.ext; funext i; exact hcoord i
  exact sub_eq_zero.1 hd_zero

private theorem restrict_stripH1Solenoidal_flux (φ : StripH1Solenoidal) :
    crossSectionFluxSliceL 0
      (Wkp.restrictL (channelSlice_mono (by norm_num) (by norm_num)) 1
        (Wkp.restrictL (channelSlice_le_channelStrip (-1) 2) 1 (φ.1 0))) = 0 := by
  have hsubS : sliceRef3 ≤ channelStrip := channelSlice_le_channelStrip (-1) 2
  have hf := crossSectionFluxStripL_eq_zero_of_solenoidal φ 0
  rw [crossSectionFluxStripL_def, ContinuousLinearMap.comp_apply] at hf
  have hsub0_3 : channelSlice (0 - 1 / 2) (0 + 1 / 2) ≤ sliceRef3 :=
    channelSlice_mono (by norm_num) (by norm_num)
  have hsub0_S : channelSlice (0 - 1 / 2) (0 + 1 / 2) ≤ channelStrip :=
    channelSlice_le_channelStrip (0 - 1 / 2) (0 + 1 / 2)
  have hreq : Wkp.restrictL hsub0_3 1 (Wkp.restrictL hsubS 1 (φ.1 0)) =
      Wkp.restrictL hsub0_S 1 (φ.1 0) := by
    apply Wkp.ext 1; apply Lp.ext
    exact EventuallyEq.trans
      (Wkp.value_restrictL_ae hsub0_3 1 (Wkp.restrictL hsubS 1 (φ.1 0)))
      (EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset hsub0_3 (Wkp.value_restrictL_ae hsubS 1 (φ.1 0)))
        (Wkp.value_restrictL_ae hsub0_S 1 (φ.1 0)).symm)
  rw [hreq]; exact hf

private theorem inner_partXY_extendByZero_strip (z : Wkp0 volume sliceRef3 2 1)
    (ψ : Wkp volume channelStrip 2 1) :
    ⟪partXL 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1 z :
        Wkp volume channelStrip 2 1), partXL 0 ψ⟫_ℝ +
      ⟪partYL 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1 z :
        Wkp volume channelStrip 2 1), partYL 0 ψ⟫_ℝ =
    ⟪partXL 0 (z : Wkp volume sliceRef3 2 1),
        partXL 0 (Wkp.restrictL (channelSlice_le_channelStrip (-1) 2) 1 ψ)⟫_ℝ +
      ⟪partYL 0 (z : Wkp volume sliceRef3 2 1),
        partYL 0 (Wkp.restrictL (channelSlice_le_channelStrip (-1) 2) 1 ψ)⟫_ℝ := by
  have hpair (ξ : EuclideanSpace ℝ (Fin 2)) :
      ⟪wkpLineDerivL ξ 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1 z :
          Wkp volume channelStrip 2 1), wkpLineDerivL ξ 0 ψ⟫_ℝ =
        ⟪wkpLineDerivL ξ 0 (z : Wkp volume sliceRef3 2 1),
          wkpLineDerivL ξ 0 (Wkp.restrictL (channelSlice_le_channelStrip (-1) 2) 1 ψ)⟫_ℝ := by
    rw [wkpLineDerivL_extendByZero_sliceRef3, inner_extendByZero_strip_eq,
      restrictL_wkpLineDerivL]
  simp only [partXL_def, partYL_def, hpair]

private theorem inner_extendByZero_strip_value1 (g : Wkp volume sliceRef3 2 0)
    (ψ : Wkp volume channelStrip 2 1) :
    ⟪extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
        (channelSlice_subset_channelStrip (-1) 2) g, Wkp.value 1 ψ⟫_ℝ =
      ⟪g, Wkp.value 1 (Wkp.restrictL (channelSlice_le_channelStrip (-1) 2) 1 ψ)⟫_ℝ := by
  have hsubS : sliceRef3 ≤ channelStrip := channelSlice_le_channelStrip (-1) 2
  have hres : Wkp.restrictL hsubS 0 (Wkp.value 1 ψ) =
      Wkp.value 1 (Wkp.restrictL hsubS 1 ψ) := by
    apply Lp.ext
    have h1 := Wkp.value_restrictL_ae hsubS 0 (Wkp.value 1 ψ)
    have h2 := Wkp.value_restrictL_ae hsubS 1 ψ
    rw [Wkp.value_zero, Wkp.value_zero] at h1
    exact h1.trans h2.symm
  rw [inner_extendByZero_strip_eq, hres]

private theorem ref_local_stokes_strip_weak_identity
    (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0)
    (ψ : Wkp volume sliceRef3 2 1)
    (hψ_py : partYL 0 ψ = Wkp.value 1 (w 0)) (hψ_px : partXL 0 ψ = -Wkp.value 1 (w 1))
    (hw_weak : ∀ φ : Fin 2 → Wkp volume sliceRef3 2 1,
      (∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1) →
      weakDivL φ = 0 →
      (⟪partXL 0 (w 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (w 0), partYL 0 (φ 0)⟫_ℝ) +
      (⟪partXL 0 (w 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (w 1), partYL 0 (φ 1)⟫_ℝ) =
        ⟪F 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F 1, Wkp.value 1 (φ 1)⟫_ℝ)
    (hu0_mem : horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 0) ∈
      wkp0Submodule volume sliceRef3 2 1)
    (hu1_mem : horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 1) -
      horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ ∈
      wkp0Submodule volume sliceRef3 2 1)
    (φ : StripH1Solenoidal) :
    (⟪partXL 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1
        ⟨horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 0), hu0_mem⟩ :
        Wkp volume channelStrip 2 1), partXL 0 (φ.1 0)⟫_ℝ +
      ⟪partYL 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1
        ⟨horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 0), hu0_mem⟩ :
        Wkp volume channelStrip 2 1), partYL 0 (φ.1 0)⟫_ℝ) +
    (⟪partXL 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1
        ⟨horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 1) -
          horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ, hu1_mem⟩ :
        Wkp volume channelStrip 2 1), partXL 0 (φ.1 1)⟫_ℝ +
      ⟪partYL 0 (Wkp0.extendByZeroₗᵢ (channelSlice_le_channelStrip (-1) 2) 1
        ⟨horizCutoffSliceL 1 sliceCutoffChi contDiff_sliceCutoffChi (w 1) -
          horizCutoffSliceL 1 (deriv sliceCutoffChi) contDiff_deriv_sliceCutoffChi ψ, hu1_mem⟩ :
        Wkp volume channelStrip 2 1), partYL 0 (φ.1 1)⟫_ℝ) =
    ⟪(extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
        (channelSlice_subset_channelStrip (-1) 2) (localStokesG0 w F)),
      Wkp.value 1 (φ.1 0)⟫_ℝ +
    ⟪(extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
        (channelSlice_subset_channelStrip (-1) 2) (localStokesG1 w F ψ)),
      Wkp.value 1 (φ.1 1)⟫_ℝ := by
  have hsubS : sliceRef3 ≤ channelStrip := channelSlice_le_channelStrip (-1) 2
  let φS3 : Fin 2 → Wkp volume sliceRef3 2 1 := fun i ↦ Wkp.restrictL hsubS 1 (φ.1 i)
  have hφS3_wall (i : Fin 2) : HasZeroWallTraceSlice (-1) 2 (φS3 i) :=
    hasZeroWallTraceSlice_of_mem_wkp0Strip ((mem_stripH1Solenoidal_iff.1 φ.2).1 i) (-1) 2
  have hφS3_div : weakDivL φS3 = 0 := by
    have h1 := restrictL_weakDivL hsubS φ.1
    rw [(mem_stripH1Solenoidal_iff.1 φ.2).2, map_zero] at h1
    exact h1.symm
  rw [inner_partXY_extendByZero_strip ⟨_, hu0_mem⟩ (φ.1 0),
    inner_partXY_extendByZero_strip ⟨_, hu1_mem⟩ (φ.1 1),
    inner_extendByZero_strip_value1 _ (φ.1 0),
    inner_extendByZero_strip_value1 _ (φ.1 1)]
  exact ref_local_stokes_weak_identity w F ψ hψ_py hψ_px hw_weak φS3
    hφS3_wall hφS3_div (restrict_stripH1Solenoidal_flux φ)

/-- Core zero-flux local Stokes regularity on `S_{-1,2}`: if `w ∈ W^{1,2}(S_{-1,2}; ℝ²)` has
zero wall trace, zero divergence, zero cross-sectional flux at `x = 0`, and solves the weak Stokes
system against all zero-boundary divergence-free test fields on `S_{-1,2}` with forcing
`F ∈ L²(S_{-1,2}; ℝ²)`, then `w` agrees on `S_{0,1}` with a global `StripH2Solenoidal` field
bounded by `C₀ * (‖F‖ + ‖w‖)` for a universal constant `C₀ > 0`. -/
private lemma exists_ref_local_stokes_zeroFlux :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (w : Fin 2 → Wkp volume sliceRef3 2 1) (F : Fin 2 → Wkp volume sliceRef3 2 0),
        (∀ i : Fin 2, HasZeroWallTraceSlice (-1) 2 (w i)) →
        weakDivL w = 0 →
        crossSectionFluxSliceL 0
          (Wkp.restrictL (channelSlice_mono (by norm_num) (by norm_num)) 1 (w 0)) = 0 →
        (∀ φ : Fin 2 → Wkp volume sliceRef3 2 1,
          (∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1) →
          weakDivL φ = 0 →
          (⟪partXL 0 (w 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (w 0), partYL 0 (φ 0)⟫_ℝ) +
          (⟪partXL 0 (w 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (w 1), partYL 0 (φ 1)⟫_ℝ) =
            ⟪F 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F 1, Wkp.value 1 (φ 1)⟫_ℝ) →
        ∃ v : StripH2Solenoidal,
          (∀ i : Fin 2,
            Wkp.restrictL (channelSlice_le_channelStrip 0 1) 1 (Wkp.lowerOrder 1 (v.1 i)) =
              Wkp.restrictL (channelSlice_mono (by norm_num) (by norm_num)) 1 (w i)) ∧
          ‖v.1 0‖ + ‖v.1 1‖ ≤ C₀ * (‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_stripH2Solenoidal_of_biharmonic_rhs
  obtain ⟨M, hM_pos, hM⟩ :=
    exists_intervalCutoff_iteratedDeriv_bound (c := -(3 / 4 : ℝ)) (a := -(1 / 4 : ℝ))
      (b := 5 / 4) (d := 7 / 4) (by norm_num) (by norm_num) 3
  let χ := sliceCutoffChi; let χ1 := deriv sliceCutoffChi
  have hχ0 := contDiff_sliceCutoffChi; have hχ1 := contDiff_deriv_sliceCutoffChi
  let C_G : ℝ := 17 * M; have hCG_pos : 0 < C_G := by positivity
  refine ⟨2 * Real.sqrt Cg * C_G, by positivity, fun w F hw_wall hw_div hw_flux hw_weak ↦ ?_⟩
  -- Step 1: Stream function `ψ` for `w` on `S_{-1,2}`
  obtain ⟨ψ, _, hψ_py, hψ_px, hψ_norm, hψ_wall⟩ :=
    exists_sliceStreamFn (x₀ := (0 : ℝ)) ⟨by norm_num, by norm_num⟩ w hw_wall hw_div
      ((crossSectionFluxOnSliceL_eq_crossSectionFluxSliceL
        0 (by norm_num) (by norm_num) (w 0)).trans hw_flux)
  -- Step 2: Localized divergence-free zero-boundary velocity `u_loc = (χ w₀, χ w₁ - χ' ψ)`
  let u0_loc : Wkp volume sliceRef3 2 1 := horizCutoffSliceL 1 χ hχ0 (w 0)
  let u1_loc : Wkp volume sliceRef3 2 1 :=
    horizCutoffSliceL 1 χ hχ0 (w 1) - horizCutoffSliceL 1 χ1 hχ1 ψ
  have hu0_mem : u0_loc ∈ wkp0Submodule volume sliceRef3 2 1 :=
    (hasZeroWallTraceSlice_def (-1) 2 (w 0)).1 (hw_wall 0) χ hχ0
      hasCompactSupport_sliceCutoffChi tsupport_sliceCutoffChi_subset
  have hu1_mem : u1_loc ∈ wkp0Submodule volume sliceRef3 2 1 :=
    Submodule.sub_mem _
      ((hasZeroWallTraceSlice_def (-1) 2 (w 1)).1 (hw_wall 1) χ hχ0
        hasCompactSupport_sliceCutoffChi tsupport_sliceCutoffChi_subset)
      ((hasZeroWallTraceSlice_def (-1) 2 ψ).1 hψ_wall χ1 hχ1
        hasCompactSupport_sliceCutoffChi.deriv tsupport_deriv_sliceCutoffChi_subset)
  have hu_div_loc : partXL 0 u0_loc + partYL 0 u1_loc = 0 := by
    have hdiv_w : partXL 0 (w 0) + partYL 0 (w 1) = 0 := by
      rwa [weakDivL_def] at hw_div
    rw [show partXL 0 u0_loc = horizCutoffSliceL 0 χ hχ0 (partXL 0 (w 0)) +
          horizCutoffSliceL 0 χ1 hχ1 (Wkp.value 1 (w 0)) from partXL_horizCutoffSliceL χ hχ0 (w 0),
      map_sub, partYL_horizCutoffSliceL χ hχ0 (w 1), partYL_horizCutoffSliceL χ1 hχ1 ψ, hψ_py]
    have hsum : horizCutoffSliceL 0 χ hχ0 (partXL 0 (w 0)) +
        horizCutoffSliceL 0 χ hχ0 (partYL 0 (w 1)) = 0 := by
      rw [← map_add, hdiv_w, map_zero]
    abel_nf; exact hsum
  -- Extend `u_loc` by zero to `u ∈ StripH1Solenoidal`
  let hsubS : sliceRef3 ≤ channelStrip := channelSlice_le_channelStrip (-1) 2
  let u0_ext : Wkp0 volume channelStrip 2 1 := Wkp0.extendByZeroₗᵢ hsubS 1 ⟨u0_loc, hu0_mem⟩
  let u1_ext : Wkp0 volume channelStrip 2 1 := Wkp0.extendByZeroₗᵢ hsubS 1 ⟨u1_loc, hu1_mem⟩
  let uStrip : Fin 2 → Wkp volume channelStrip 2 1 := ![u0_ext.1, u1_ext.1]
  have huStrip_mem : uStrip ∈ stripH1SolenoidalSubmodule := by
    rw [mem_stripH1Solenoidal_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact u0_ext.2
      · exact u1_ext.2
    · rw [weakDivL_def, partXL_def, partYL_def]
      change wkpLineDerivL eX 0 u0_ext.1 + wkpLineDerivL eY 0 u1_ext.1 = 0
      rw [wkpLineDerivL_extendByZero_sliceRef3 eX, wkpLineDerivL_extendByZero_sliceRef3 eY,
        ← map_add, ← partXL_def, ← partYL_def, hu_div_loc, map_zero]
  let u : StripH1Solenoidal := ⟨uStrip, huStrip_mem⟩
  -- Step 3: Explicit commutator forcing extended by zero to `channelStrip`
  let G0_strip : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :=
    extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
      (channelSlice_subset_channelStrip (-1) 2) (localStokesG0 w F)
  let G1_strip : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :=
    extendByZeroLpₗᵢ ℝ volume sliceRef3.isOpen.nullMeasurableSet
      (channelSlice_subset_channelStrip (-1) 2) (localStokesG1 w F ψ)
  -- Step 4: Weak Stokes variational identity on `channelStrip`
  have hu_weak (φ : StripH1Solenoidal) :
      (⟪partXL 0 (u.1 0), partXL 0 (φ.1 0)⟫_ℝ + ⟪partYL 0 (u.1 0), partYL 0 (φ.1 0)⟫_ℝ) +
      (⟪partXL 0 (u.1 1), partXL 0 (φ.1 1)⟫_ℝ + ⟪partYL 0 (u.1 1), partYL 0 (φ.1 1)⟫_ℝ) =
      ⟪G0_strip, Wkp.value 1 (φ.1 0)⟫_ℝ + ⟪G1_strip, Wkp.value 1 (φ.1 1)⟫_ℝ :=
    ref_local_stokes_strip_weak_identity w F ψ hψ_py hψ_px hw_weak hu0_mem hu1_mem φ
  -- Step 5: Global Stokes solution `v ∈ StripH2Solenoidal` for `(G0_strip, G1_strip)`
  obtain ⟨v, hv_weak, hv_bd⟩ := hCg G0_strip G1_strip
  -- Step 6: Uniqueness in `StripH1Solenoidal`: `stripH2ToH1Solenoidal v = u`
  have hv_eq_u : stripH2ToH1Solenoidal v = u :=
    stripH1Solenoidal_eq_of_weak_eq v u G0_strip G1_strip hv_weak hu_weak
  -- Step 7: On `S_{0,1}`, `v` agrees with `w` (since `χ = 1`, `χ' = 0` on `(0, 1)`)
  have hv_agree (i : Fin 2) :
      Wkp.restrictL (channelSlice_le_channelStrip 0 1) 1 (Wkp.lowerOrder 1 (v.1 i)) =
        Wkp.restrictL (channelSlice_mono (by norm_num) (by norm_num)) 1 (w i) := by
    have hvi : Wkp.lowerOrder 1 (v.1 i) = u.1 i := by
      rw [← coe_stripH2ToH1Solenoidal, hv_eq_u]
    rw [hvi]
    have hsub01 : channelSlice (0 : ℝ) 1 ≤ sliceRef3 :=
      channelSlice_mono (by norm_num) (by norm_num)
    apply Wkp.ext 1; apply Lp.ext
    have hres_u (z : Wkp0 volume sliceRef3 2 1) :
        (Wkp.value 1 (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 1
          (Wkp0.extendByZeroₗᵢ hsubS 1 z : Wkp volume channelStrip 2 1)) : _ → ℝ)
          =ᵐ[volume.restrict (channelSlice (0 : ℝ) 1 : Set _)]
          (Wkp.value 1 (z : Wkp volume sliceRef3 2 1) : _ → ℝ) := by
      have h1 := Wkp.value_restrictL_ae (channelSlice_le_channelStrip 0 1) 1
        (Wkp0.extendByZeroₗᵢ hsubS 1 z : Wkp volume channelStrip 2 1)
      have h2 := Wkp0.value_extendByZeroₗᵢ hsubS 1 z
      have h3 := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) sliceRef3.isOpen.nullMeasurableSet
        (channelSlice_subset_channelStrip (-1) 2) (Wkp.value 1 (z : Wkp volume sliceRef3 2 1))
      have h3' := ae_restrict_of_ae_restrict_of_subset
        (channelSlice_subset_channelStrip 0 1) h3
      filter_upwards [h1, h3', ae_restrict_mem (measurableSet_channelSlice 0 1)] with p hp1 hp3 hmem
      rw [hp1, h2, hp3, indicator_of_mem (hsub01 hmem)]
    fin_cases i
    · change (Wkp.value 1 (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 1 u0_ext.1) : _ → ℝ)
          =ᵐ[volume.restrict (channelSlice (0 : ℝ) 1 : Set _)]
          (Wkp.value 1 (Wkp.restrictL hsub01 1 (w 0)) : _ → ℝ)
      filter_upwards [hres_u ⟨u0_loc, hu0_mem⟩,
        ae_restrict_of_ae_restrict_of_subset hsub01 (value_horizCutoffSliceL_ae 1 χ hχ0 (w 0)),
        Wkp.value_restrictL_ae hsub01 1 (w 0),
        ae_restrict_mem (measurableSet_channelSlice 0 1)] with p h1 h2 h3 hmem
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hmem
      rw [h1, h2, h3]; dsimp only [χ, sliceCutoffChi]
      rw [intervalCutoff_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith), one_mul]
    · change (Wkp.value 1 (Wkp.restrictL (channelSlice_le_channelStrip 0 1) 1 u1_ext.1) : _ → ℝ)
          =ᵐ[volume.restrict (channelSlice (0 : ℝ) 1 : Set _)]
          (Wkp.value 1 (Wkp.restrictL hsub01 1 (w 1)) : _ → ℝ)
      have hu1_ae : (Wkp.value 1 u1_loc : _ → ℝ) =ᵐ[μSliceRef3]
          fun p ↦ χ (p 0) * Wkp.value 1 (w 1) p - χ1 (p 0) * Wkp.value 1 ψ p := by
        have hu1_val : Wkp.value 1 u1_loc = Wkp.value 1 (horizCutoffSliceL 1 χ hχ0 (w 1)) -
            Wkp.value 1 (horizCutoffSliceL 1 χ1 hχ1 ψ) := by
          dsimp only [u1_loc]
          rw [← Wkp.valueL_apply 1, map_sub, Wkp.valueL_apply 1, Wkp.valueL_apply 1]
        rw [hu1_val]
        filter_upwards [Lp.coeFn_sub (Wkp.value 1 (horizCutoffSliceL 1 χ hχ0 (w 1)))
            (Wkp.value 1 (horizCutoffSliceL 1 χ1 hχ1 ψ)),
          value_horizCutoffSliceL_ae 1 χ hχ0 (w 1),
          value_horizCutoffSliceL_ae 1 χ1 hχ1 ψ] with p hsub ha hb
        rw [hsub, Pi.sub_apply, ha, hb]
      filter_upwards [hres_u ⟨u1_loc, hu1_mem⟩,
        ae_restrict_of_ae_restrict_of_subset hsub01 hu1_ae,
        Wkp.value_restrictL_ae hsub01 1 (w 1),
        ae_restrict_mem (measurableSet_channelSlice 0 1)] with p h1 h2 h3 hmem
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hmem
      rw [h1, h2, h3]; dsimp only [χ, χ1, sliceCutoffChi]
      rw [intervalCutoff_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith),
        ← iteratedDeriv_one,
        iteratedDeriv_intervalCutoff_eq_zero_on (by norm_num) (by norm_num)
          (by linarith) (by linarith) le_rfl]
      ring
  -- Step 8: Norm estimate `‖v 0‖ + ‖v 1‖ ≤ C₀ * (‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖)`
  have hv_norm : ‖v.1 0‖ + ‖v.1 1‖ ≤
      2 * Real.sqrt Cg * C_G * (‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖) := by
    let S : ℝ := ‖F 0‖ + ‖F 1‖ + ‖w 0‖ + ‖w 1‖
    have hS_nn : 0 ≤ S := by positivity
    have hsum_G : ‖G0_strip‖ + ‖G1_strip‖ ≤ C_G * S := by
      dsimp only [G0_strip, G1_strip, C_G, S]
      rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
      exact ref_local_stokes_G_norm_bound hM_pos hM w F ψ hψ_norm
    have hG_sq : ‖G0_strip‖ ^ 2 + ‖G1_strip‖ ^ 2 ≤ (C_G * S) ^ 2 := by
      have h1 : ‖G0_strip‖ ^ 2 + ‖G1_strip‖ ^ 2 ≤ (‖G0_strip‖ + ‖G1_strip‖) ^ 2 := by
        nlinarith only [norm_nonneg G0_strip, norm_nonneg G1_strip]
      exact h1.trans (pow_le_pow_left₀ (by positivity) hsum_G 2)
    have hv_sq : (‖v.1 0‖ + ‖v.1 1‖) ^ 2 ≤ (2 * Real.sqrt Cg * C_G * S) ^ 2 := by
      have h1 : (‖v.1 0‖ + ‖v.1 1‖) ^ 2 ≤ 2 * (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖v.1 0‖ - ‖v.1 1‖)]
      have h2 : 2 * (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) ≤ 2 * (Cg * (C_G * S) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hv_bd.trans (mul_le_mul_of_nonneg_left hG_sq hCg_pos.le)) (by norm_num)
      have h3 : (2 * Real.sqrt Cg * C_G * S) ^ 2 = 4 * Cg * (C_G * S) ^ 2 := by
        rw [show 2 * Real.sqrt Cg * C_G * S = 2 * Real.sqrt Cg * (C_G * S) by ring,
          mul_pow, mul_pow, Real.sq_sqrt hCg_pos.le]; ring
      rw [h3]
      linarith only [h1, h2, mul_nonneg hCg_pos.le (sq_nonneg (C_G * S))]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hv_sq
  exact ⟨v, hv_agree, hv_norm⟩

end LocalStokesCutoffSolver

/-! ### Section 3: Local Stokes Regularity on Arbitrary Slices and Uniformly Local Corollary -/

section LocalStokesRegularity

private theorem wkpTranslateLIE_mem_wkp0 {U V : Opens (EuclideanSpace ℝ (Fin 2))} {s : ℝ}
    (hUV : (U : Set _) = (fun p ↦ p + horizShift s) ⁻¹' (V : Set _))
    {z : Wkp volume V 2 1} (hz : z ∈ wkp0Submodule volume V 2 1) :
    wkpTranslateLIE hUV 1 z ∈ wkp0Submodule volume U 2 1 := by
  have hmaps : MapsTo (· + horizShift (-s)) (V : Set _) (U : Set _) := fun p hp ↦ by
    dsimp only
    rwa [hUV, Set.mem_preimage, horizShift_neg, ← sub_eq_add_neg, sub_add_cancel]
  have hsub : (wkp0Submodule volume V 2 1 : Set (Wkp volume V 2 1)) ⊆
      (wkpTranslateLIE hUV 1) ⁻¹' (wkp0Submodule volume U 2 1 : Set (Wkp volume U 2 1)) := by
    refine wkp0Submodule_subset_of_isClosed 1
      ((wkp0Submodule volume U 2 1).isClosed.preimage (wkpTranslateLIE hUV 1).continuous) fun φ ↦ ?_
    change wkpTranslateLIE hUV 1 (Wkp.ofTestFunctionₗ 1 φ) ∈ wkp0Submodule volume U 2 1
    have heq : wkpTranslateLIE hUV 1 (Wkp.ofTestFunctionₗ 1 φ) =
        Wkp.ofTestFunctionₗ 1 (translateTestFunction hmaps φ) := by
      apply Wkp.ext 1; apply Lp.ext
      have hmp : MeasurePreserving (fun p ↦ p + horizShift s)
          (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) := by
        have h5 := (measurePreserving_add_right volume (horizShift s)).restrict_preimage
          V.isOpen.measurableSet
        rwa [← hUV] at h5
      filter_upwards [value_wkpTranslateLIE_ae hUV 1 (Wkp.ofTestFunctionₗ 1 φ),
        hmp.quasiMeasurePreserving.ae (testFunctionLp_apply_ae (mu := volume) 2 φ),
        testFunctionLp_apply_ae (mu := volume) 2 (translateTestFunction hmaps φ)]
        with p hpa hpb hpc
      rw [Wkp.value_ofTestFunctionₗ] at hpa ⊢
      rw [hpa, hpb, hpc, translateTestFunction_apply, horizShift_neg, sub_neg_eq_add]
    rw [heq]; exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 _
  exact hsub hz

private theorem wkpTranslateLIE_symm_mem_wkp0 {U V : Opens (EuclideanSpace ℝ (Fin 2))} {s : ℝ}
    (hUV : (U : Set _) = (fun p ↦ p + horizShift s) ⁻¹' (V : Set _))
    {z : Wkp volume U 2 1} (hz : z ∈ wkp0Submodule volume U 2 1) :
    (wkpTranslateLIE hUV 1).symm z ∈ wkp0Submodule volume V 2 1 := by
  have hVU : (V : Set _) = (fun p ↦ p + horizShift (-s)) ⁻¹' (U : Set _) := by
    ext p; rw [Set.mem_preimage, hUV, Set.mem_preimage, horizShift_neg, ← sub_eq_add_neg,
      sub_add_cancel]
  have heq : (wkpTranslateLIE hUV 1).symm z = wkpTranslateLIE hVU 1 z := by
    apply (wkpTranslateLIE hUV 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Wkp.ext 1; apply Lp.ext
    have hmp : MeasurePreserving (fun p ↦ p + horizShift s)
        (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) := by
      have h5 := (measurePreserving_add_right volume (horizShift s)).restrict_preimage
        V.isOpen.measurableSet
      rwa [← hUV] at h5
    filter_upwards [value_wkpTranslateLIE_ae hUV 1 (wkpTranslateLIE hVU 1 z),
      hmp.quasiMeasurePreserving.ae (value_wkpTranslateLIE_ae hVU 1 z)] with p h1 h2
    rw [h1, h2, horizShift_neg, add_neg_cancel_right]
  rw [heq]; exact wkpTranslateLIE_mem_wkp0 hVU hz

private theorem poiseuilleSlice0_partYL_inner_eq_zero
    (φ : Fin 2 → Wkp volume sliceRef3 2 1)
    (hφ0 : ∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1)
    (hφ_div : weakDivL φ = 0) :
    ⟪partYL 0 (Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2)), partYL 0 (φ 0)⟫_ℝ = 0 := by
  rw [poiseuilleSlice_ibp (φ 0) (hφ0 0)]
  have : IsFiniteMeasure μSliceRef3 := isFiniteMeasure_channelSlice (-1) 2
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hx_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ proj0 p) 2 μSliceRef3 := by
    refine MemLp.of_bound proj0.continuous.aestronglyMeasurable 2 ?_
    filter_upwards [ae_restrict_mem (measurableSet_channelSlice (-1) 2)] with p hp
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by simp [proj0]; linarith [hp.1], by simp [proj0]; linarith [hp.2.1]⟩
  have hweak_x0 : HasWeakFDerivOn volume sliceRef3 (fun p ↦ proj0 p)
      (fderiv ℝ (fun p ↦ proj0 p)) :=
    hasWeakFDerivOn_of_differentiableOn
      (by
        have h : fderiv ℝ (fun p ↦ proj0 p) = fun _ ↦ proj0 := by
          ext x v; rw [proj0.hasFDerivAt.fderiv]
        rw [h]; exact locallyIntegrableOn_const _)
      fun x _ ↦ proj0.differentiableAt
  have hweak_x : HasWeakLineDerivOn volume sliceRef3
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ proj0 p) (fun _ ↦ (1 : ℝ)) eX := by
    refine (hweak_x0.hasWeakLineDerivOn eX).congr_ae_deriv (.of_forall fun p ↦ ?_)
    dsimp only; rw [proj0.hasFDerivAt.fderiv]; simp [proj0, eX_zero]
  have hweak_y : HasWeakLineDerivOn volume sliceRef3
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ proj0 p) (fun _ ↦ (0 : ℝ)) eY := by
    refine (hweak_x0.hasWeakLineDerivOn eY).congr_ae_deriv (.of_forall fun p ↦ ?_)
    dsimp only; rw [proj0.hasFDerivAt.fderiv]; simp [proj0, eY_zero]
  have hibp_x := integral_hasWeakLineDerivOn_mul_wkp0 hx_mem (memLp_const 1) hweak_x (hφ0 0)
  have hibp_y := integral_hasWeakLineDerivOn_mul_wkp0 hx_mem (memLp_const 0) hweak_y (hφ0 1)
  have hdiv_φ : partXL 0 (φ 0) + partYL 0 (φ 1) = 0 := by
    rwa [weakDivL_def] at hφ_div
  have hsum0 : ∫ p in (sliceRef3 : Set _),
        proj0 p * ((partXL 0 (φ 0) : _ → ℝ) p + (partYL 0 (φ 1) : _ → ℝ) p) = 0 := by
    have h0 : (fun p : EuclideanSpace ℝ (Fin 2) ↦
          proj0 p * ((partXL 0 (φ 0) : _ → ℝ) p + (partYL 0 (φ 1) : _ → ℝ) p))
        =ᵐ[μSliceRef3] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_add (partXL 0 (φ 0)) (partYL 0 (φ 1)),
        Lp.coeFn_zero ℝ 2 μSliceRef3] with p hadd hz
      have hze : ((partXL 0 (φ 0) + partYL 0 (φ 1) : Wkp volume sliceRef3 2 0) : _ → ℝ) p =
          0 := by rw [hdiv_φ, hz]; rfl
      rw [← Pi.add_apply, ← hadd, hze, mul_zero]
    rw [integral_congr_ae h0, integral_zero]
  have hsplit : ∫ p in (sliceRef3 : Set _),
        proj0 p * ((partXL 0 (φ 0) : _ → ℝ) p + (partYL 0 (φ 1) : _ → ℝ) p) =
      (∫ p in (sliceRef3 : Set _), proj0 p * (partXL 0 (φ 0) : _ → ℝ) p) +
      (∫ p in (sliceRef3 : Set _), proj0 p * (partYL 0 (φ 1) : _ → ℝ) p) := by
    have hi0 : Integrable (fun p ↦ proj0 p * (partXL 0 (φ 0) : _ → ℝ) p) μSliceRef3 :=
      hx_mem.integrable_mul (Lp.memLp (partXL 0 (φ 0)))
    have hi1 : Integrable (fun p ↦ proj0 p * (partYL 0 (φ 1) : _ → ℝ) p) μSliceRef3 :=
      hx_mem.integrable_mul (Lp.memLp (partYL 0 (φ 1)))
    rw [← integral_add hi0 hi1]
    refine integral_congr_ae (.of_forall fun p ↦ by dsimp only; ring)
  simp only [zero_mul, one_mul, integral_zero, neg_zero, ← partXL_def, ← partYL_def]
    at hibp_x hibp_y
  have hint0 : ∫ p in (sliceRef3 : Set _), (Wkp.value 1 (φ 0) : _ → ℝ) p = 0 := by linarith
  rw [hint0, mul_zero]

private theorem norm_planarLaplacianL_le {a b : ℝ} (u : Wkp volume (channelSlice a b) 2 2) :
    ‖planarLaplacianL u‖ ≤ 2 * ‖u‖ := by
  rw [planarLaplacianL_apply]
  have hpd (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2))
      (hξ : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, ξ⟫_ℝ = v i) :
      wkpLineDerivL ξ 1 u = (partialDerivW1p i u : Wkp volume _ 2 1) := by
    symm
    refine (eq_wkpLineDerivL_iff (v := ξ) (k := 1) (u := u)
      (d := (partialDerivW1p i u : Wkp volume _ 2 1))).2 ?_
    rw [Wkp.value_succ 1]
    refine ((Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn
      ξ).congr_ae_deriv ?_
    rw [Wkp.value_one (partialDerivW1p i u)]
    filter_upwards [value_partialDerivW1p_ae i u] with x hx
    rw [hx, innerSL_apply_apply, Wkp.iteratedGradient_zero, hξ]
  have h1 : ‖partXL 0 (partXL 1 u)‖ ≤ ‖u‖ :=
    (norm_partXL_le _).trans (by
      rw [partXL_def, hpd 0 eX (fun v ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial])]
      exact norm_partialDerivW1p_le 0 u)
  have h2 : ‖partYL 0 (partYL 1 u)‖ ≤ ‖u‖ :=
    (norm_partYL_le _).trans (by
      rw [partYL_def, hpd 1 eY (fun v ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial])]
      exact norm_partialDerivW1p_le 1 u)
  linarith [norm_add_le (partXL 0 (partXL 1 u)) (partYL 0 (partYL 1 u))]

private theorem inner_wkpTranslateLIE_zero (a : ℝ)
    (hpre3 : (sliceRef3 : Set _) =
      (fun p ↦ p + horizShift a) ⁻¹' (channelSlice (a - 1) (a + 2) : Set _))
    (f g : Wkp volume (channelSlice (a - 1) (a + 2)) 2 0) :
    ⟪wkpTranslateLIE hpre3 0 f, wkpTranslateLIE hpre3 0 g⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hf := value_wkpTranslateLIE_ae hpre3 0 f
  have hg := value_wkpTranslateLIE_ae hpre3 0 g
  rw [Wkp.value_zero, Wkp.value_zero] at hf hg
  rw [integral_congr_ae (by filter_upwards [hf, hg] with p hfp hgp; rw [hfp, hgp])]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (horizShift a))
      μSliceRef3 (volume.restrict (channelSlice (a - 1) (a + 2) : Set _)) := by
    have hadd : MeasurePreserving (MeasurableEquiv.addRight (horizShift a)) volume volume :=
      measurePreserving_add_right volume (horizShift a)
    have h5 := hadd.restrict_preimage (measurableSet_channelSlice (a - 1) (a + 2))
    have hpre3' : (sliceRef3 : Set _) =
        (MeasurableEquiv.addRight (horizShift a)) ⁻¹' (channelSlice (a - 1) (a + 2) : Set _) :=
      hpre3
    rwa [← hpre3'] at h5
  exact hmp.integral_comp' (g := fun p ↦ ⟪(f : _ → ℝ) p, (g : _ → ℝ) p⟫_ℝ)

private theorem translated_zeroFlux_weak_stokes (a c : ℝ)
    (hpre3 : (sliceRef3 : Set _) =
      (fun p ↦ p + horizShift a) ⁻¹' (channelSlice (a - 1) (a + 2) : Set _))
    (v : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1)
    (F : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 0)
    (hv_weak : ∀ φ : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1,
      (∀ i : Fin 2, φ i ∈ wkp0Submodule volume (channelSlice (a - 1) (a + 2)) 2 1) →
      weakDivL φ = 0 →
      (⟪partXL 0 (v 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (v 0), partYL 0 (φ 0)⟫_ℝ) +
      (⟪partXL 0 (v 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (v 1), partYL 0 (φ 1)⟫_ℝ) =
        ⟪F 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F 1, Wkp.value 1 (φ 1)⟫_ℝ)
    (φ : Fin 2 → Wkp volume sliceRef3 2 1)
    (hφ0 : ∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1)
    (hφ_div : weakDivL φ = 0) :
    (⟪partXL 0 (wkpTranslateLIE hpre3 1 (v 0) - c • Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2)),
        partXL 0 (φ 0)⟫_ℝ +
      ⟪partYL 0 (wkpTranslateLIE hpre3 1 (v 0) - c • Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2)),
        partYL 0 (φ 0)⟫_ℝ) +
    (⟪partXL 0 (wkpTranslateLIE hpre3 1 (v 1)), partXL 0 (φ 1)⟫_ℝ +
      ⟪partYL 0 (wkpTranslateLIE hpre3 1 (v 1)), partYL 0 (φ 1)⟫_ℝ) =
      ⟪wkpTranslateLIE hpre3 0 (F 0), Wkp.value 1 (φ 0)⟫_ℝ +
        ⟪wkpTranslateLIE hpre3 0 (F 1), Wkp.value 1 (φ 1)⟫_ℝ := by
  have hP_orth :
      ⟪partYL 0 (Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2)), partYL 0 (φ 0)⟫_ℝ = 0 :=
    poiseuilleSlice0_partYL_inner_eq_zero φ hφ0 hφ_div
  let φa : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1 :=
    fun i ↦ (wkpTranslateLIE hpre3 1).symm (φ i)
  have hφa_mem (i : Fin 2) : φa i ∈ wkp0Submodule volume (channelSlice (a - 1) (a + 2)) 2 1 :=
    wkpTranslateLIE_symm_mem_wkp0 hpre3 (hφ0 i)
  have hφa_div : weakDivL φa = 0 := by
    apply (wkpTranslateLIE hpre3 0).injective
    rw [map_zero, weakDivL_def, map_add, partXL_def, partYL_def,
      wkpTranslateLIE_wkpLineDerivL hpre3 eX 0 (φa 0),
      wkpTranslateLIE_wkpLineDerivL hpre3 eY 0 (φa 1)]
    have h0 : wkpTranslateLIE hpre3 1 (φa 0) = φ 0 := (wkpTranslateLIE hpre3 1).apply_symm_apply _
    have h1 : wkpTranslateLIE hpre3 1 (φa 1) = φ 1 := (wkpTranslateLIE hpre3 1).apply_symm_apply _
    rw [h0, h1, ← partXL_def, ← partYL_def]
    rwa [weakDivL_def] at hφ_div
  have hweak_a := hv_weak φa hφa_mem hφa_div
  have hpair_d (ξ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      ⟪wkpLineDerivL ξ 0 (wkpTranslateLIE hpre3 1 (v i)), wkpLineDerivL ξ 0 (φ i)⟫_ℝ =
        ⟪wkpLineDerivL ξ 0 (v i), wkpLineDerivL ξ 0 (φa i)⟫_ℝ := by
    have h1 := wkpTranslateLIE_wkpLineDerivL hpre3 ξ 0 (v i)
    have h2 : wkpTranslateLIE hpre3 0 (wkpLineDerivL ξ 0 (φa i)) = wkpLineDerivL ξ 0 (φ i) := by
      have h := wkpTranslateLIE_wkpLineDerivL hpre3 ξ 0 (φa i)
      have hinv : wkpTranslateLIE hpre3 1 (φa i) = φ i :=
        (wkpTranslateLIE hpre3 1).apply_symm_apply _
      rwa [hinv] at h
    rw [← h1, ← h2]
    exact inner_wkpTranslateLIE_zero a hpre3 _ _
  have hpair_f (i : Fin 2) :
      ⟪wkpTranslateLIE hpre3 0 (F i), Wkp.value 1 (φ i)⟫_ℝ = ⟪F i, Wkp.value 1 (φa i)⟫_ℝ := by
    have hval : wkpTranslateLIE hpre3 0 (Wkp.value 1 (φa i)) = Wkp.value 1 (φ i) := by
      apply Lp.ext
      have h1 := value_wkpTranslateLIE_ae hpre3 0 (Wkp.value 1 (φa i))
      have h2 := value_wkpTranslateLIE_ae hpre3 1 (φa i)
      rw [Wkp.value_zero, Wkp.value_zero] at h1
      have hinv : wkpTranslateLIE hpre3 1 (φa i) = φ i :=
        (wkpTranslateLIE hpre3 1).apply_symm_apply _
      rw [hinv] at h2
      exact h1.trans h2.symm
    rw [← hval]
    exact inner_wkpTranslateLIE_zero a hpre3 _ _
  rw [map_sub, map_smul, poiseuilleSlice_partXL, smul_zero, sub_zero,
    map_sub, map_smul, wkp0_inner_sub_left, wkp0_inner_smul_left,
    hP_orth, mul_zero, sub_zero]
  simp only [partXL_def, partYL_def] at hweak_a ⊢
  rw [hpair_d eX 0, hpair_d eY 0, hpair_d eX 1, hpair_d eY 1, hpair_f 0, hpair_f 1]
  exact hweak_a

/-- **Local interior-up-to-wall channel Stokes regularity** (`thm:channel-stokes-strip-properties`,
part (d)): there exists a universal constant `C > 0` such that for every `a ∈ ℝ`, every forcing
`F ∈ L²(S_{a-1,a+2}; ℝ²)`, and every velocity `v ∈ W^{1,2}(S_{a-1,a+2}; ℝ²)` with zero wall trace,
`div v = 0`, and solving the weak Stokes system against all divergence-free test fields in
`W₀^{1,2}(S_{a-1,a+2}; ℝ²)`, the restriction `v|_{S_{a,a+1}}` belongs to `W^{2,2}(S_{a,a+1}; ℝ²)`
and the associated pressure gradient `gradQ = F|_{S_{a,a+1}} + Δ(v|_{S_{a,a+1}})` satisfies
`‖v_loc‖_{W^{2,2}(S_{a,a+1})} + ‖gradQ‖_{L²(S_{a,a+1})} ≤
C * (‖F‖_{L²(S_{a-1,a+2})} + ‖v‖_{W^{1,2}(S_{a-1,a+2})})`. -/
theorem exists_local_stokes_regularity_slice :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ)
        (v : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1)
        (F : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 0),
        (∀ i : Fin 2, HasZeroWallTraceSlice (a - 1) (a + 2) (v i)) →
        weakDivL v = 0 →
        (∀ φ : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1,
          (∀ i : Fin 2, φ i ∈ wkp0Submodule volume (channelSlice (a - 1) (a + 2)) 2 1) →
          weakDivL φ = 0 →
          (⟪partXL 0 (v 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (v 0), partYL 0 (φ 0)⟫_ℝ) +
          (⟪partXL 0 (v 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (v 1), partYL 0 (φ 1)⟫_ℝ) =
            ⟪F 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F 1, Wkp.value 1 (φ 1)⟫_ℝ) →
        ∃ (vLoc : Fin 2 → Wkp volume (channelSlice a (a + 1)) 2 2)
          (gradQ : Fin 2 → Wkp volume (channelSlice a (a + 1)) 2 0),
          (∀ i : Fin 2,
            Wkp.lowerOrder 1 (vLoc i) =
              Wkp.restrictL (channelSlice_mono (by linarith) (by linarith)) 1 (v i)) ∧
          (∀ i : Fin 2,
            -planarLaplacianL (vLoc i) + gradQ i =
              Wkp.restrictL (channelSlice_mono (by linarith) (by linarith)) 0 (F i)) ∧
          (‖vLoc 0‖ + ‖vLoc 1‖) + (‖gradQ 0‖ + ‖gradQ 1‖) ≤
            C * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_ref_local_stokes_zeroFlux
  let fluxNorm : ℝ := ‖crossSectionFluxSliceL 0‖
  let Pnorm2 : ℝ := ‖poiseuilleSlice (-1) 2‖
  let Pnorm1 : ℝ := ‖Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2)‖
  let C_v : ℝ := C₀ * (1 + fluxNorm * Pnorm1) + fluxNorm * Pnorm2
  let C_tot : ℝ := 3 * C_v + 1
  refine ⟨C_tot, by positivity, fun a v F hv_wall hv_div hv_weak ↦ ?_⟩
  -- Step 1: Translate `S_{a-1,a+2}` to `sliceRef3 = S_{-1,2}` by `horizShift a`
  have hpre3 : (sliceRef3 : Set _) =
      (fun p ↦ p + horizShift a) ⁻¹' (channelSlice (a - 1) (a + 2) : Set _) := by
    have h := preimage_add_horizShift_channelSlice a (-1) 2
    simpa only [show (-1 : ℝ) + a = a - 1 by ring, show (2 : ℝ) + a = a + 2 by ring] using h
  let T1 : Wkp volume (channelSlice (a - 1) (a + 2)) 2 1 ≃ₗᵢ[ℝ] Wkp volume sliceRef3 2 1 :=
    wkpTranslateLIE hpre3 1
  let T0 : Wkp volume (channelSlice (a - 1) (a + 2)) 2 0 ≃ₗᵢ[ℝ] Wkp volume sliceRef3 2 0 :=
    wkpTranslateLIE hpre3 0
  let v3 : Fin 2 → Wkp volume sliceRef3 2 1 := fun i ↦ T1 (v i)
  let F3 : Fin 2 → Wkp volume sliceRef3 2 0 := fun i ↦ T0 (F i)
  -- Step 2: Subtract Poiseuille flux corrector `c • (P₀, 0)` where `c = flux₀(v3 0)`
  let hsub0 : channelSlice (0 - 1 / 2 : ℝ) (0 + 1 / 2) ≤ sliceRef3 :=
    channelSlice_mono (by norm_num) (by norm_num)
  let c : ℝ := crossSectionFluxSliceL 0 (Wkp.restrictL hsub0 1 (v3 0))
  let w : Fin 2 → Wkp volume sliceRef3 2 1 :=
    ![v3 0 - c • Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2), v3 1]
  have hc_bound : |c| ≤ fluxNorm * ‖v 0‖ := by
    have h1 : |c| ≤ fluxNorm * ‖Wkp.restrictL hsub0 1 (v3 0)‖ := by
      simpa only [Real.norm_eq_abs] using (crossSectionFluxSliceL 0).le_opNorm _
    have h2 : ‖Wkp.restrictL hsub0 1 (v3 0)‖ ≤ ‖v3 0‖ := Wkp.norm_restrictL_le hsub0 1 (v3 0)
    have h3 : ‖v3 0‖ = ‖v 0‖ := T1.norm_map (v 0)
    nlinarith [norm_nonneg (crossSectionFluxSliceL 0)]
  -- Verify wall trace, div = 0, flux = 0, and weak Stokes for `w`
  have hw_wall (i : Fin 2) : HasZeroWallTraceSlice (-1) 2 (w i) := by
    have hv3_wall (j : Fin 2) : HasZeroWallTraceSlice (-1) 2 (v3 j) := by
      refine (hasZeroWallTraceSlice_def (-1) 2 (v3 j)).2 fun ζ hζ hζ_cs hζ_tsupp ↦ ?_
      let ζa : ℝ → ℝ := fun x ↦ ζ (x - a)
      have hζa_cd : ContDiff ℝ ∞ ζa := hζ.comp (contDiff_id.sub contDiff_const)
      have hζa_cs : HasCompactSupport ζa :=
        hζ_cs.comp_homeomorph (Homeomorph.subRight a)
      have hζa_tsupp : tsupport ζa ⊆ Ioo (a - 1) (a + 2) := by
        intro x hx
        have hmem : x - a ∈ tsupport ζ := by
          have h1 : tsupport ζa = (fun t ↦ t - a) ⁻¹' tsupport ζ :=
            tsupport_comp_eq_preimage ζ (Homeomorph.subRight a)
          rw [h1] at hx; exact hx
        have h2 := hζ_tsupp hmem
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hmem_a : horizCutoffSliceL 1 ζa hζa_cd (v j) ∈
          wkp0Submodule volume (channelSlice (a - 1) (a + 2)) 2 1 :=
        (hasZeroWallTraceSlice_def (a - 1) (a + 2) (v j)).1 (hv_wall j) ζa hζa_cd hζa_cs hζa_tsupp
      have htr_eq : T1 (horizCutoffSliceL 1 ζa hζa_cd (v j)) =
          horizCutoffSliceL 1 ζ hζ (v3 j) := by
        apply Wkp.ext 1; apply Lp.ext
        have h1 := value_wkpTranslateLIE_ae hpre3 1 (horizCutoffSliceL 1 ζa hζa_cd (v j))
        have h2 := value_wkpTranslateLIE_ae hpre3 1 (v j)
        have h3 := value_horizCutoffSliceL_ae 1 ζ hζ (v3 j)
        have h4 := value_horizCutoffSliceL_ae 1 ζa hζa_cd (v j)
        have hmp : MeasurePreserving (fun p ↦ p + horizShift a)
            μSliceRef3 (volume.restrict (channelSlice (a - 1) (a + 2) : Set _)) := by
          have hadd := measurePreserving_add_right volume (horizShift a)
          have h5 := hadd.restrict_preimage (measurableSet_channelSlice (a - 1) (a + 2))
          rwa [← hpre3] at h5
        have h4' := hmp.quasiMeasurePreserving.ae h4
        filter_upwards [h1, h2, h3, h4'] with p hp1 hp2 hp3 hp4
        rw [hp1, hp4, hp3, hp2]
        simp only [ζa, PiLp.add_apply, horizShift_apply_zero, add_sub_cancel_right]
      rw [← htr_eq]
      exact wkpTranslateLIE_mem_wkp0 hpre3 hmem_a
    fin_cases i
    · change HasZeroWallTraceSlice (-1) 2 (v3 0 - c • Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2))
      refine (hasZeroWallTraceSlice_def (-1) 2 _).2 fun ζ hζ hζ_cs hζ_tsupp ↦ ?_
      rw [map_sub, map_smul]
      exact Submodule.sub_mem _
        ((hasZeroWallTraceSlice_def (-1) 2 (v3 0)).1 (hv3_wall 0) ζ hζ hζ_cs hζ_tsupp)
        (Submodule.smul_mem _ _
          ((hasZeroWallTraceSlice_def (-1) 2 _).1 (poiseuilleSlice_wall (-1) 2)
            ζ hζ hζ_cs hζ_tsupp))
    · change HasZeroWallTraceSlice (-1) 2 (v3 1)
      exact hv3_wall 1
  have hw_div : weakDivL w = 0 := by
    rw [weakDivL_def]
    change partXL 0 (v3 0 - c • Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2)) + partYL 0 (v3 1) = 0
    rw [map_sub, map_smul, poiseuilleSlice_partXL, smul_zero, sub_zero]
    rw [partXL_def, partYL_def, ← wkpTranslateLIE_wkpLineDerivL hpre3 eX 0 (v 0),
      ← wkpTranslateLIE_wkpLineDerivL hpre3 eY 0 (v 1), ← map_add]
    have hdiv_v : wkpLineDerivL eX 0 (v 0) + wkpLineDerivL eY 0 (v 1) = 0 := by
      have h := hv_div
      rw [weakDivL_def, partXL_def, partYL_def] at h
      exact h
    rw [hdiv_v, map_zero]
  have hw_flux : crossSectionFluxSliceL 0 (Wkp.restrictL hsub0 1 (w 0)) = 0 := by
    change crossSectionFluxSliceL 0
      (Wkp.restrictL hsub0 1 (v3 0 - c • Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2))) = 0
    rw [map_sub, map_smul, map_sub, map_smul]
    have hpf : crossSectionFluxSliceL 0
        (Wkp.restrictL hsub0 1 (Wkp.lowerOrder 1 (poiseuilleSlice (-1) 2))) = 1 :=
      poiseuilleSlice_flux (by norm_num) (by norm_num)
    rw [hpf, smul_eq_mul, mul_one]
    exact sub_self c
  have hw_weak (φ : Fin 2 → Wkp volume sliceRef3 2 1)
      (hφ0 : ∀ i : Fin 2, φ i ∈ wkp0Submodule volume sliceRef3 2 1)
      (hφ_div : weakDivL φ = 0) :
      (⟪partXL 0 (w 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (w 0), partYL 0 (φ 0)⟫_ℝ) +
      (⟪partXL 0 (w 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (w 1), partYL 0 (φ 1)⟫_ℝ) =
        ⟪F3 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F3 1, Wkp.value 1 (φ 1)⟫_ℝ :=
    translated_zeroFlux_weak_stokes a c hpre3 v F hv_weak φ hφ0 hφ_div
  -- Step 3: Apply zero-flux solver `hC₀` to `(w, F3)`
  obtain ⟨vGlob, hvGlob_agree, hvGlob_bd⟩ := hC₀ w F3 hw_wall hw_div hw_flux hw_weak
  -- Step 4: Reconstruct `vLoc` on `S_{a, a+1}` from `vGlob|_{S_{0,1}} + c • (P₀|_{S_{0,1}}, 0)`
  have hpre01 : (channelSlice a (a + 1) : Set _) =
      (fun p ↦ p + horizShift (-a)) ⁻¹' (channelSlice (0 : ℝ) 1 : Set _) := by
    have h := preimage_add_horizShift_channelSlice (-a) a (a + 1)
    simpa only [show a + (-a) = 0 by ring, show (a + 1) + (-a) = 1 by ring] using h
  let S2 : Wkp volume (channelSlice (0 : ℝ) 1) 2 2 ≃ₗᵢ[ℝ]
      Wkp volume (channelSlice a (a + 1)) 2 2 := wkpTranslateLIE hpre01 2
  let hsub01_S : channelSlice (0 : ℝ) 1 ≤ channelStrip := channelSlice_le_channelStrip 0 1
  let hsub01_3 : channelSlice (0 : ℝ) 1 ≤ sliceRef3 :=
    channelSlice_mono (by norm_num) (by norm_num)
  let v01 : Fin 2 → Wkp volume (channelSlice (0 : ℝ) 1) 2 2 :=
    ![Wkp.restrictL hsub01_S 2 (vGlob.1 0) +
        c • Wkp.restrictL hsub01_3 2 (poiseuilleSlice (-1) 2),
      Wkp.restrictL hsub01_S 2 (vGlob.1 1)]
  let vLoc : Fin 2 → Wkp volume (channelSlice a (a + 1)) 2 2 := fun i ↦ S2 (v01 i)
  let gradQ : Fin 2 → Wkp volume (channelSlice a (a + 1)) 2 0 := fun i ↦
    Wkp.restrictL (channelSlice_mono (by linarith) (by linarith)) 0 (F i) +
      planarLaplacianL (vLoc i)
  refine ⟨vLoc, gradQ, ?_, ?_, ?_⟩
  · intro i
    -- Show `lowerOrder 1 (vLoc i) = restrictL (v i)` via a.e. value equality
    apply Wkp.ext 1; apply Lp.ext
    have h1 := Wkp.value_succ 1 (vLoc i)
    have h2 := value_wkpTranslateLIE_ae hpre01 2 (v01 i)
    have hmp : MeasurePreserving (fun p ↦ p + horizShift (-a))
        (volume.restrict (channelSlice a (a + 1) : Set _))
        (volume.restrict (channelSlice (0 : ℝ) 1 : Set _)) := by
      have hadd := measurePreserving_add_right volume (horizShift (-a))
      have h5 := hadd.restrict_preimage (measurableSet_channelSlice 0 1)
      rwa [← hpre01] at h5
    have hv01_ae : (Wkp.value 2 (v01 i) : _ → ℝ)
        =ᵐ[volume.restrict (channelSlice (0 : ℝ) 1 : Set _)]
        Wkp.value 1 (Wkp.restrictL hsub01_3 1 (v3 i)) := by
      have hlo : Wkp.lowerOrder 1 (v01 i) = Wkp.restrictL hsub01_3 1 (v3 i) := by
        fin_cases i
        · change Wkp.lowerOrder 1
            (Wkp.restrictL hsub01_S 2 (vGlob.1 0) +
              c • Wkp.restrictL hsub01_3 2 (poiseuilleSlice (-1) 2)) =
            Wkp.restrictL hsub01_3 1 (v3 0)
          rw [← Wkp.lowerOrderL_apply 1, map_add, map_smul, Wkp.lowerOrderL_apply 1,
            Wkp.lowerOrderL_apply 1, Wkp.lowerOrder_restrictL, Wkp.lowerOrder_restrictL]
          have hg0 : Wkp.restrictL hsub01_S 1 (Wkp.lowerOrder 1 (vGlob.1 0)) =
              Wkp.restrictL hsub01_3 1 (w 0) := hvGlob_agree 0
          rw [hg0, ← map_smul, ← map_add]
          congr 1; simp [w]
        · change Wkp.lowerOrder 1 (Wkp.restrictL hsub01_S 2 (vGlob.1 1)) =
            Wkp.restrictL hsub01_3 1 (v3 1)
          rw [Wkp.lowerOrder_restrictL]
          exact hvGlob_agree 1
      rw [Wkp.value_succ 1, hlo]
    have h3 := hmp.quasiMeasurePreserving.ae hv01_ae
    have h4 := hmp.quasiMeasurePreserving.ae (Wkp.value_restrictL_ae hsub01_3 1 (v3 i))
    have h5 := hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset hsub01_3 (value_wkpTranslateLIE_ae hpre3 1 (v i)))
    have h6 := Wkp.value_restrictL_ae
      (channelSlice_mono (a₁ := a) (b₁ := a + 1) (a₂ := a - 1) (b₂ := a + 2)
        (by linarith) (by linarith)) 1 (v i)
    filter_upwards [h2, h3, h4, h5, h6] with p hp2 hp3 hp4 hp5 hp6
    have h1p : (Wkp.value 1 (Wkp.lowerOrder 1 (vLoc i)) : _ → ℝ) p = (Wkp.value 2 (vLoc i)) p := by
      rw [← h1]
    rw [h1p, hp2, hp3, hp4, hp5, hp6]
    have hcancel : (p + horizShift (-a)) + horizShift a = p := by
      rw [add_assoc, ← horizShift_add, neg_add_cancel, horizShift_zero, add_zero]
    rw [hcancel]
  · intro i; dsimp only [gradQ]; abel
  · -- Norm bound
    have hvLoc_bd : ‖vLoc 0‖ + ‖vLoc 1‖ ≤ C_v * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) := by
      have hS0 : ‖vLoc 0‖ = ‖v01 0‖ := S2.norm_map _
      have hS1 : ‖vLoc 1‖ = ‖v01 1‖ := S2.norm_map _
      have h0 : ‖v01 0‖ ≤ ‖vGlob.1 0‖ + |c| * Pnorm2 := by
        refine (norm_add_le _ _).trans (add_le_add (Wkp.norm_restrictL_le hsub01_S 2 _) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (Wkp.norm_restrictL_le hsub01_3 2 _) (abs_nonneg c)
      have h1 : ‖v01 1‖ ≤ ‖vGlob.1 1‖ := Wkp.norm_restrictL_le hsub01_S 2 _
      have hw0_bd : ‖w 0‖ ≤ ‖v 0‖ + |c| * Pnorm1 := by
        simp only [w, Matrix.cons_val_zero]
        refine (norm_sub_le _ _).trans ?_
        rw [T1.norm_map, norm_smul, Real.norm_eq_abs]
      have hw1_bd : ‖w 1‖ = ‖v 1‖ := T1.norm_map _
      have hF0_eq : ‖F3 0‖ = ‖F 0‖ := T0.norm_map _
      have hF1_eq : ‖F3 1‖ = ‖F 1‖ := T0.norm_map _
      have hnnF0 := norm_nonneg (F 0); have hnnF1 := norm_nonneg (F 1)
      have hnnv0 := norm_nonneg (v 0); have hnnv1 := norm_nonneg (v 1)
      have hnnP1 : 0 ≤ Pnorm1 := norm_nonneg _
      have hnnP2 : 0 ≤ Pnorm2 := norm_nonneg _
      have hnnfl : 0 ≤ fluxNorm := norm_nonneg _
      have hcP1 : |c| * Pnorm1 ≤ fluxNorm * Pnorm1 * ‖v 0‖ := by
        calc |c| * Pnorm1 ≤ (fluxNorm * ‖v 0‖) * Pnorm1 :=
              mul_le_mul_of_nonneg_right hc_bound hnnP1
          _ = fluxNorm * Pnorm1 * ‖v 0‖ := by ring
      have hcP2 : |c| * Pnorm2 ≤ fluxNorm * Pnorm2 * ‖v 0‖ := by
        calc |c| * Pnorm2 ≤ (fluxNorm * ‖v 0‖) * Pnorm2 :=
              mul_le_mul_of_nonneg_right hc_bound hnnP2
          _ = fluxNorm * Pnorm2 * ‖v 0‖ := by ring
      have hv0_le : ‖v 0‖ ≤ (‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖) := by linarith
      have harg : ‖F3 0‖ + ‖F3 1‖ + ‖w 0‖ + ‖w 1‖ ≤
          (1 + fluxNorm * Pnorm1) * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) := by
        have hmul1 : fluxNorm * Pnorm1 * ‖v 0‖ ≤
            fluxNorm * Pnorm1 * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) :=
          mul_le_mul_of_nonneg_left hv0_le (mul_nonneg hnnfl hnnP1)
        linarith
      have hGlob2 : ‖vGlob.1 0‖ + ‖vGlob.1 1‖ ≤
          C₀ * (1 + fluxNorm * Pnorm1) * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) := by
        calc ‖vGlob.1 0‖ + ‖vGlob.1 1‖
            ≤ C₀ * (‖F3 0‖ + ‖F3 1‖ + ‖w 0‖ + ‖w 1‖) := hvGlob_bd
          _ ≤ C₀ * ((1 + fluxNorm * Pnorm1) * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖))) :=
              mul_le_mul_of_nonneg_left harg hC₀_pos.le
          _ = C₀ * (1 + fluxNorm * Pnorm1) * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) := by ring
      have hmul2 : fluxNorm * Pnorm2 * ‖v 0‖ ≤
          fluxNorm * Pnorm2 * ((‖F 0‖ + ‖F 1‖) + (‖v 0‖ + ‖v 1‖)) :=
        mul_le_mul_of_nonneg_left hv0_le (mul_nonneg hnnfl hnnP2)
      dsimp only [C_v]
      linarith
    have hgradQ_bd : ‖gradQ 0‖ + ‖gradQ 1‖ ≤
        (‖F 0‖ + ‖F 1‖) + 2 * (‖vLoc 0‖ + ‖vLoc 1‖) := by
      let hsub_a : channelSlice a (a + 1) ≤ channelSlice (a - 1) (a + 2) :=
        channelSlice_mono (by linarith) (by linarith)
      have hg (j : Fin 2) : ‖gradQ j‖ ≤ ‖F j‖ + 2 * ‖vLoc j‖ :=
        (norm_add_le _ _).trans
          (add_le_add (Wkp.norm_restrictL_le hsub_a 0 (F j)) (norm_planarLaplacianL_le (vLoc j)))
      linarith [hg 0, hg 1]
    have hnnv0 := norm_nonneg (v 0); have hnnv1 := norm_nonneg (v 1)
    dsimp only [C_tot]
    linarith

/-- Pressure gradient orthogonality on a finite channel slice `S_{a, b}`: for any
`q : DotX1Quotient` and any divergence-free test field `φ ∈ W₀^{1,2}(S_{a, b}; ℝ²)`,
`⟪(∇q 0)|_{S_{a,b}}, φ 0⟫ + ⟪(∇q 1)|_{S_{a,b}}, φ 1⟫ = 0`. -/
theorem sum_inner_dotX1Grad_slice_eq_zero (q : DotX1Quotient) {a b : ℝ}
    (φ : Fin 2 → Wkp volume (channelSlice a b) 2 1)
    (hφ0 : ∀ i : Fin 2, φ i ∈ wkp0Submodule volume (channelSlice a b) 2 1)
    (hφ_div : weakDivL φ = 0) :
    ⟪(DotX1Quotient.gradₗᵢ q 0).slice a b, Wkp.value 1 (φ 0)⟫_ℝ +
      ⟪(DotX1Quotient.gradₗᵢ q 1).slice a b, Wkp.value 1 (φ 1)⟫_ℝ = 0 := by
  obtain ⟨q₀, rfl⟩ := DotX1Quotient.mk_surjective q
  have hloc : IsInLocalWkp 1 q₀.1 := (mem_dotX1Submodule_iff.1 q₀.2).1
  let qs : Wkp volume (channelSlice a b) 2 1 := sliceWkp hloc a b
  have hgx : (DotX1Quotient.gradₗᵢ (DotX1Quotient.mk q₀) 0).slice a b = partXL 0 qs := by
    apply Lp.ext
    rw [DotX1Quotient.gradₗᵢ_mk]
    have h1 := UniformLocalSobolev.value_slice_ae (dotX1GradLinear q₀ 0) a b
    have h2 := ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
      (coeFn_dotX1GradLinear q₀ hloc 0)
    have h3 := localGrad_ae_slice hloc a b
    rw [Wkp.value_zero] at h1
    filter_upwards [h1, h2, h3, (wkp_gradient_coords_ae_open qs).1] with p hp1 hp2 hp3 hgx
    rw [hp1, hp2, hp3, hgx]
  have hgy : (DotX1Quotient.gradₗᵢ (DotX1Quotient.mk q₀) 1).slice a b = partYL 0 qs := by
    apply Lp.ext
    rw [DotX1Quotient.gradₗᵢ_mk]
    have h1 := UniformLocalSobolev.value_slice_ae (dotX1GradLinear q₀ 1) a b
    have h2 := ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
      (coeFn_dotX1GradLinear q₀ hloc 1)
    have h3 := localGrad_ae_slice hloc a b
    rw [Wkp.value_zero] at h1
    filter_upwards [h1, h2, h3, (wkp_gradient_coords_ae_open qs).2] with p hp1 hp2 hp3 hgy
    rw [hp1, hp2, hp3, hgy]
  rw [hgx, hgy, partXL_def, partYL_def,
    inner_wkpLineDerivL_eq_neg eX qs (φ 0) (hφ0 0),
    inner_wkpLineDerivL_eq_neg eY qs (φ 1) (hφ0 1),
    ← neg_add, ← inner_add_right, ← partXL_def, ← partYL_def]
  have hdiv : partXL 0 (φ 0) + partYL 0 (φ 1) = 0 := by
    rwa [weakDivL_def] at hφ_div
  rw [hdiv, inner_zero_right, neg_zero]

/-- **Uniformly local Stokes `H²` a priori estimate**: there exists a universal constant `C > 0`
such that for every `(v, q) ∈ UniformLocalH2Solenoidal × DotX1Quotient` and
`F ∈ UniformLocalSobolevVec 0` satisfying `-Δ(v i) + (∇q) i = F i` on every finite slice,
`‖v‖_{𝕏²} ≤ C * (‖F‖_{𝕏⁰} + ‖v‖_{𝕏¹})`. -/
theorem exists_uniformLocal_stokes_estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : UniformLocalH2Solenoidal) (q : DotX1Quotient) (F : UniformLocalSobolevVec 0),
        (∀ (a b : ℝ) (i : Fin 2),
          -planarLaplacianL ((v.1 i).slice a b) + (DotX1Quotient.gradₗᵢ q i).slice a b =
            (F i).slice a b) →
        ‖v‖ ≤ C * (‖F‖ + ‖(fun i : Fin 2 ↦ UniformLocalSobolev.lowerOrderL 1 (v.1 i))‖) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_local_stokes_regularity_slice
  refine ⟨14 * C, by positivity, fun v q F hEq ↦ ?_⟩
  have hnnF : 0 ≤ ‖F‖ := norm_nonneg F
  let v1 : UniformLocalSobolevVec 1 := fun i ↦ UniformLocalSobolev.lowerOrderL 1 (v.1 i)
  have hnnv1 : 0 ≤ ‖v1‖ := norm_nonneg v1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  refine UniformLocalSobolev.norm_le_of_forall_unitSlice fun a ↦ ?_
  change ‖(v.1 i).slice a (a + 1)‖ ≤ 14 * C * (‖F‖ + ‖v1‖)
  let v3 : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1 :=
    fun j ↦ (v1 j).slice (a - 1) (a + 2)
  let F3 : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 0 :=
    fun j ↦ (F j).slice (a - 1) (a + 2)
  have hv3_eq (j : Fin 2) : v3 j = Wkp.lowerOrder 1 ((v.1 j).slice (a - 1) (a + 2)) :=
    UniformLocalSobolev.slice_lowerOrderL 1 (v.1 j) (a - 1) (a + 2)
  have hv3_wall (j : Fin 2) : HasZeroWallTraceSlice (a - 1) (a + 2) (v3 j) := by
    rw [hv3_eq j]
    exact (mem_uniformLocalH2Solenoidal_iff.1 v.2).1 (a - 1) (a + 2) j
  have hv3_div : weakDivL v3 = 0 := by
    rw [show v3 = fun j ↦ Wkp.lowerOrder 1 ((v.1 j).slice (a - 1) (a + 2)) from funext hv3_eq]
    exact (mem_uniformLocalH2Solenoidal_iff.1 v.2).2.1 (a - 1) (a + 2)
  have hv3_weak (φ : Fin 2 → Wkp volume (channelSlice (a - 1) (a + 2)) 2 1)
      (hφ0 : ∀ j : Fin 2, φ j ∈ wkp0Submodule volume (channelSlice (a - 1) (a + 2)) 2 1)
      (hφ_div : weakDivL φ = 0) :
      (⟪partXL 0 (v3 0), partXL 0 (φ 0)⟫_ℝ + ⟪partYL 0 (v3 0), partYL 0 (φ 0)⟫_ℝ) +
      (⟪partXL 0 (v3 1), partXL 0 (φ 1)⟫_ℝ + ⟪partYL 0 (v3 1), partYL 0 (φ 1)⟫_ℝ) =
        ⟪F3 0, Wkp.value 1 (φ 0)⟫_ℝ + ⟪F3 1, Wkp.value 1 (φ 1)⟫_ℝ := by
    have h0 := inner_neg_planarLaplacianL_eq ((v.1 0).slice (a - 1) (a + 2)) (φ 0) (hφ0 0)
    have h1 := inner_neg_planarLaplacianL_eq ((v.1 1).slice (a - 1) (a + 2)) (φ 1) (hφ0 1)
    have horth := sum_inner_dotX1Grad_slice_eq_zero q φ hφ0 hφ_div
    have he0 := hEq (a - 1) (a + 2) 0
    have he1 := hEq (a - 1) (a + 2) 1
    rw [hv3_eq 0, hv3_eq 1, ← h0, ← h1]
    have hF0 : ⟪F3 0, Wkp.value 1 (φ 0)⟫_ℝ =
        ⟪-planarLaplacianL ((v.1 0).slice (a - 1) (a + 2)), Wkp.value 1 (φ 0)⟫_ℝ +
          ⟪(DotX1Quotient.gradₗᵢ q 0).slice (a - 1) (a + 2), Wkp.value 1 (φ 0)⟫_ℝ := by
      rw [← inner_add_left]; congr 1; exact he0.symm
    have hF1 : ⟪F3 1, Wkp.value 1 (φ 1)⟫_ℝ =
        ⟪-planarLaplacianL ((v.1 1).slice (a - 1) (a + 2)), Wkp.value 1 (φ 1)⟫_ℝ +
          ⟪(DotX1Quotient.gradₗᵢ q 1).slice (a - 1) (a + 2), Wkp.value 1 (φ 1)⟫_ℝ := by
      rw [← inner_add_left]; congr 1; exact he1.symm
    linarith
  obtain ⟨vLoc, gradQ, hvLoc_lo, _, hvLoc_bd⟩ := hC a v3 F3 hv3_wall hv3_div hv3_weak
  have hvLoc_eq (j : Fin 2) : vLoc j = (v.1 j).slice a (a + 1) := by
    apply Wkp.ext 2
    rw [Wkp.value_succ 1, Wkp.value_succ 1, hvLoc_lo j, hv3_eq j,
      ← Wkp.lowerOrder_restrictL,
      UniformLocalSobolev.restrictL_slice (v.1 j) (by linarith) (by linarith)]
  have hnorm_vLoc : ‖(v.1 i).slice a (a + 1)‖ ≤ ‖vLoc 0‖ + ‖vLoc 1‖ := by
    rw [← hvLoc_eq i]
    fin_cases i <;> [exact le_add_of_nonneg_right (norm_nonneg _);
      exact le_add_of_nonneg_left (norm_nonneg _)]
  have hceil : ((⌈2 * max ((a + 2) - (a - 1)) 0⌉₊ + 1 : ℕ) : ℝ) = 7 := by
    rw [show (a + 2) - (a - 1) = 3 by ring]; norm_num
  have hF3_bd (j : Fin 2) : ‖F3 j‖ ≤ 7 * ‖F‖ := by
    have h1 := UniformLocalSobolev.norm_slice_le (F j) (a - 1) (a + 2)
    rw [hceil] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm F j) (by norm_num))
  have hv3_bd (j : Fin 2) : ‖v3 j‖ ≤ 7 * ‖v1‖ := by
    have h1 := UniformLocalSobolev.norm_slice_le (v1 j) (a - 1) (a + 2)
    rw [hceil] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v1 j) (by norm_num))
  have hgrad_nn : 0 ≤ ‖gradQ 0‖ + ‖gradQ 1‖ := by positivity
  have hsum_F3 : ‖F3 0‖ + ‖F3 1‖ ≤ 14 * ‖F‖ := by linarith [hF3_bd 0, hF3_bd 1]
  have hsum_v3 : ‖v3 0‖ + ‖v3 1‖ ≤ 14 * ‖v1‖ := by linarith [hv3_bd 0, hv3_bd 1]
  have hbd2 : ‖vLoc 0‖ + ‖vLoc 1‖ ≤ C * (14 * ‖F‖ + 14 * ‖v1‖) := by
    linarith [hvLoc_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hsum_F3 hsum_v3) hC_pos.le)]
  linarith

end LocalStokesRegularity
end TauCeti.PDE.ChannelStokes
