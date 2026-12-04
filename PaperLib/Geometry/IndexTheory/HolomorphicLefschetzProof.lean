/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultInvariants
public import PaperLib.Geometry.IndexTheory.DolbeaultParametrix
public import PaperLib.Geometry.IndexTheory.DolbeaultReduce

import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Proof of the Atiyah–Bott Holomorphic Lefschetz Fixed-Point Formula

This module completes the pure-proof under standard Lean axioms of
`TauCeti.atiyahBott_holomorphic_lefschetz_fixedPoint` by assembling:
1. Flat-chart ball integration and local `√ε`-rescaling asymptotics of
   `kernelTraceIntegrand` at each nondegenerate holomorphic fixed point `x₀`,
   yielding `fiberChartTrace eE x₀ f q y₀ / localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hfix⟩`.
2. Identification of `fiberChartTrace eE x₀ f q y₀` with the complex conjugate of
   the exterior-power trace `tr_ℂ(⋀^q (∂f_{x₀})*)`.
3. Global partition of `M` into pairwise-disjoint flat balls around `Fix(f)` plus
   a fixed-point-free compact complement, combined with the exact global resolvent
   kernel trace formula, off-diagonal Agmon vanishing, Woods Hole exterior-power
   cancellation, `WithMetric` transport, and coefficient-space reduction.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open scoped TauCeti.ComplexManifold

namespace TauCeti

open PaperLib SmoothAlmostComplexStructure

/-! ### Part 1: Flat-Chart Ball Geometry and Local Integration -/

section FlatBallIntegration

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- On `(chartAt E x₀).source`, `chartMap eE x₀` equals `chartCoordCLE eE ∘ extChartAt`. -/
private theorem chartMap_eq_on_source {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {x : M}
    (hx : x ∈ (chartAt E x₀).source) :
    chartMap eE x₀ x = chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x) := by
  let y : CoordinateSpace (2 * n) := chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x)
  have hyD : y ∈ chartDomain eE x₀ := by
    rw [mem_chartDomain_iff]
    simp only [y, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_source (by simpa [extChartAt_source] using hx)
  have hpt : chartPt eE x₀ y = x := by
    rw [chartPt_def]
    simp only [y, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt 𝓘(ℝ, E) x₀).left_inv (by simpa [extChartAt_source] using hx)
  conv_lhs => rw [← hpt]
  exact chartMap_chartPt eE x₀ hyD

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The image under `chartPt eE x₀` of an open set `s ⊆ chartDomain eE x₀` is open in `M`. -/
private theorem isOpen_image_chartPt_of_isOpen {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {s : Set (CoordinateSpace (2 * n))} (hs_open : IsOpen s) (hsD : s ⊆ chartDomain eE x₀) :
    IsOpen (chartPt eE x₀ '' s) := by
  have hS_eq : chartPt eE x₀ '' s =
      (chartAt E x₀).source ∩ (chartAt E x₀) ⁻¹' ((chartCoordCLE eE) ⁻¹' s) := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hp : chartPt eE x₀ y ∈ (chartAt E x₀).source := chartPt_mem_source eE x₀ (hsD hy)
      refine ⟨hp, ?_⟩
      have hcm := chartMap_eq_on_source eE x₀ hp
      rw [chartMap_chartPt eE x₀ (hsD hy)] at hcm
      have h1 : chartCoordCLE eE (chartAt E x₀ (chartPt eE x₀ y)) = y := by
        simpa [extChartAt_coe] using hcm.symm
      simpa [mem_preimage, h1] using hy
    · intro ⟨hp_src, hp_s⟩
      have hcm := chartMap_eq_on_source eE x₀ hp_src
      have hmem : chartMap eE x₀ p ∈ s := by
        rw [hcm]
        simpa [mem_preimage, extChartAt_coe] using hp_s
      exact ⟨chartMap eE x₀ p, hmem, chartPt_chartMap eE x₀ hp_src⟩
  rw [hS_eq]
  exact (chartAt E x₀).continuousOn_toFun.isOpen_inter_preimage (chartAt E x₀).open_source
    (hs_open.preimage (chartCoordCLE eE).continuous)

/-- On a flat-metric open coordinate set `s ⊆ U ⊆ chartDomain eE x₀`, integrating a function
against `dolbeaultMeasure E M` over `chartPt eE x₀ '' s` equals Lebesgue integration over `s`. -/
theorem setIntegral_dolbeaultMeasure_image_chartPt_of_flat
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {U s : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hs_open : IsOpen s) (hs_sub : s ⊆ U)
    (hflat : ∀ w ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ w),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ w) v₁ v₂)
    (g : M → ℂ) :
    (∫ p in chartPt eE x₀ '' s, g p ∂(dolbeaultMeasure E M)) =
      ∫ y in s, g (chartPt eE x₀ y) ∂(volume : Measure (CoordinateSpace (2 * n))) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hsD : s ⊆ chartDomain eE x₀ := hs_sub.trans hU_sub
  have hS_sub : chartPt eE x₀ '' s ⊆ (chartAt E x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact chartPt_mem_source eE x₀ (hsD hy)
  have hS_open : IsOpen (chartPt eE x₀ '' s) := isOpen_image_chartPt_of_isOpen eE x₀ hs_open hsD
  rw [dolbeaultMeasure_def,
    setIntegral_riemannianVolume_of_subset hS_sub hS_open.measurableSet]
  let L := chartCoordCLE eE
  have himg : extChartAt 𝓘(ℝ, E) x₀ '' (chartPt eE x₀ '' s) = L ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hyT : L.symm y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        (mem_chartDomain_iff eE x₀).mp (hsD hy)
      have h1 : extChartAt 𝓘(ℝ, E) x₀ (chartPt eE x₀ y) = L.symm y := by
        simpa [chartPt_def, L] using (extChartAt 𝓘(ℝ, E) x₀).right_inv hyT
      rw [mem_preimage, h1, L.apply_symm_apply]
      exact hy
    · intro hz
      have hLz : L z ∈ chartDomain eE x₀ := hsD hz
      have hzT : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
        simpa [L, ContinuousLinearEquiv.symm_apply_apply] using (mem_chartDomain_iff eE x₀).mp hLz
      refine ⟨chartPt eE x₀ (L z), ⟨L z, hz, rfl⟩, ?_⟩
      simpa [chartPt_def, L] using (extChartAt 𝓘(ℝ, E) x₀).right_inv hzT
  rw [himg]
  have hmap : Measure.map L (Module.finBasis ℝ E).addHaar =
      (haarScale eE).toNNReal • (volume : Measure (CoordinateSpace (2 * n))) :=
    map_chartCoordCLE_addHaar eE
  have hset_int := L.toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := (Module.finBasis ℝ E).addHaar)
    (fun y : CoordinateSpace (2 * n) ↦
      chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) • g (chartPt eE x₀ y)) s
  change (∫ y in s, _ ∂Measure.map L (Module.finBasis ℝ E).addHaar) =
    ∫ z in L ⁻¹' s, _ ∂(Module.finBasis ℝ E).addHaar at hset_int
  rw [hmap] at hset_int
  have hL_eq :
      (∫ z in L ⁻¹' s,
        chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z) •
          g ((extChartAt 𝓘(ℝ, E) x₀).symm z) ∂(Module.finBasis ℝ E).addHaar) =
      ∫ y in s,
        chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) • g (chartPt eE x₀ y)
          ∂((haarScale eE).toNNReal • volume) := by
    rw [hset_int]
    refine setIntegral_congr_fun (hs_open.preimage L.continuous).measurableSet fun z _ ↦ ?_
    have hz' : chartPt eE x₀ (L.toHomeomorph z) = (extChartAt 𝓘(ℝ, E) x₀).symm z := by
      simp [chartPt_def, L]
    rw [hz']
  rw [hL_eq, Measure.restrict_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ (haarScale_pos eE).le, ← integral_smul]
  refine setIntegral_congr_fun hs_open.measurableSet fun y hy ↦ ?_
  rw [smul_smul,
    haarScale_mul_chartVolumeDensity_eq_one_of_flat eE x₀ (hsD hy) (hflat y (hs_sub hy)),
    one_smul]

/-- If `g : M → ℂ` is `AEStronglyMeasurable` for `dolbeaultMeasure E M`, then its pullback along
`chartPt eE x₀` is `AEStronglyMeasurable` on any finite-measure open flat-metric subset
`s ⊆ U ⊆ chartDomain eE x₀`. -/
private theorem aestronglyMeasurable_comp_chartPt_of_flat
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {U s : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hs_open : IsOpen s) (hs_sub : s ⊆ U) (hs_fin : volume s < ⊤)
    (hflat : ∀ y ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ y) v₁ v₂)
    {g : M → ℂ} (hg : AEStronglyMeasurable g (dolbeaultMeasure E M)) :
    AEStronglyMeasurable (fun y ↦ g (chartPt eE x₀ y)) (volume.restrict s) := by
  let g' := hg.mk g
  have hg'_sm : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hg_ae : g =ᵐ[dolbeaultMeasure E M] g' := hg.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  have hcont_pt : ContinuousOn (chartPt eE x₀) s :=
    (continuousOn_chartPt eE x₀).mono (hs_sub.trans hU_sub)
  have hg'_comp : AEStronglyMeasurable (fun y ↦ g' (chartPt eE x₀ y)) (volume.restrict s) :=
    (hg'_sm.measurable.comp_aemeasurable
      (hcont_pt.aemeasurable hs_open.measurableSet)).aestronglyMeasurable
  -- Show `volume (s ∩ chartPt eE x₀ ⁻¹' N) = 0` by integrating `N.indicator 1`.
  have hpre_meas : MeasurableSet (s ∩ chartPt eE x₀ ⁻¹' N) := by
    have h1 : MeasurableSet ((fun y : s ↦ chartPt eE x₀ y.1) ⁻¹' N) :=
      hN_meas.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_pt).measurable
    have himg : Subtype.val '' ((fun y : s ↦ chartPt eE x₀ y.1) ⁻¹' N) =
        s ∩ chartPt eE x₀ ⁻¹' N := by
      ext y; simp [and_comm]
    rw [← himg]
    exact (MeasurableEmbedding.subtype_coe hs_open.measurableSet).measurableSet_image.mpr h1
  have hind_ae : N.indicator (fun _ : M ↦ (1 : ℂ)) =ᵐ[dolbeaultMeasure E M] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hN_zero
    by_contra hpN
    exact hp (by simp [Set.indicator_of_notMem hpN])
  have hint_zero :
      (∫ p in chartPt eE x₀ '' s, N.indicator (fun _ : M ↦ (1 : ℂ)) p
        ∂(dolbeaultMeasure E M)) = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae hind_ae)]
    simp
  have hint_eq := setIntegral_dolbeaultMeasure_image_chartPt_of_flat eE x₀ hU_sub hs_open hs_sub
    hflat (N.indicator (fun _ : M ↦ (1 : ℂ)))
  have hrhs : (∫ y in s, N.indicator (fun _ : M ↦ (1 : ℂ)) (chartPt eE x₀ y)) =
      ((volume.real (s ∩ chartPt eE x₀ ⁻¹' N) : ℝ) : ℂ) := by
    have hcongr :
        (∫ y in s, N.indicator (fun _ : M ↦ (1 : ℂ)) (chartPt eE x₀ y)) =
          ∫ y in s, (s ∩ chartPt eE x₀ ⁻¹' N).indicator (fun _ ↦ (1 : ℂ)) y := by
      refine setIntegral_congr_fun hs_open.measurableSet fun y hy ↦ ?_
      by_cases hyN : chartPt eE x₀ y ∈ N
      · have hmem : y ∈ s ∩ chartPt eE x₀ ⁻¹' N := ⟨hy, hyN⟩
        simp [Set.indicator_of_mem hyN, Set.indicator_of_mem hmem]
      · have hnot : y ∉ s ∩ chartPt eE x₀ ⁻¹' N := fun h ↦ hyN h.2
        simp [Set.indicator_of_notMem hyN, Set.indicator_of_notMem hnot]
    rw [hcongr, setIntegral_indicator hpre_meas, Set.inter_eq_right.mpr inter_subset_left,
      setIntegral_const, Complex.real_smul, mul_one]
  have hreal_zero : volume.real (s ∩ chartPt eE x₀ ⁻¹' N) = 0 :=
    Complex.ofReal_eq_zero.mp (by rw [← hrhs, ← hint_eq, hint_zero])
  have hfin_pre : volume (s ∩ chartPt eE x₀ ⁻¹' N) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hs_fin).ne
  have hmeas_zero : volume (s ∩ chartPt eE x₀ ⁻¹' N) = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal_zero
    exact hreal_zero.resolve_right hfin_pre
  have hae_comp : (fun y ↦ g' (chartPt eE x₀ y)) =ᵐ[volume.restrict s]
      (fun y ↦ g (chartPt eE x₀ y)) := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hs_open.measurableSet]
    refine measure_mono_null (fun y hy ↦ ?_) hmeas_zero
    exact ⟨hy.2, hN_sub (fun heq ↦ hy.1 heq.symm)⟩
  exact hg'_comp.congr hae_comp

end FlatBallIntegration

/-! ### Part 2: Exterior-Power Conjugate Trace Bridge at a Fixed Point -/

section ExteriorPowerBridge

/-- For a conjugate-linear equiv `e : X ≃ₛₗ[starRingEnd ℂ] Y` intertwining `ℂ`-linear
endomorphisms `T` and `S`, `trace_ℂ(T) = conj(trace_ℂ(S))`. -/
theorem trace_eq_conj_of_semilinearEquiv {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    (e : X ≃ₛₗ[starRingEnd ℂ] Y) (T : X →ₗ[ℂ] X) (S : Y →ₗ[ℂ] Y)
    (hcomm : ∀ x : X, e (T x) = S (e x)) :
    LinearMap.trace ℂ X T = starRingEnd ℂ (LinearMap.trace ℂ Y S) := by
  let d := Module.finrank ℂ X
  let b : Basis (Fin d) ℂ X := Module.finBasis ℂ X
  let reprY : Y ≃ₗ[ℂ] (Fin d →₀ ℂ) :=
    { toFun := fun y ↦ (b.repr (e.symm y)).mapRange (starRingEnd ℂ) (map_zero _)
      invFun := fun f ↦ e (b.repr.symm (f.mapRange (starRingEnd ℂ) (map_zero _)))
      map_add' := fun y₁ y₂ ↦ by ext i; simp [map_add]
      map_smul' := fun a y ↦ by
        ext i
        simp only [map_smulₛₗ, Finsupp.mapRange_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      left_inv := fun y ↦ by
        dsimp only
        have h1 : ((b.repr (e.symm y)).mapRange (starRingEnd ℂ) (map_zero _)).mapRange
            (starRingEnd ℂ) (map_zero _) = b.repr (e.symm y) := by
          ext i; simp
        rw [h1, b.repr.symm_apply_apply, e.apply_symm_apply]
      right_inv := fun f ↦ by
        dsimp only; rw [e.symm_apply_apply, b.repr.apply_symm_apply]
        ext i; simp }
  let c : Basis (Fin d) ℂ Y := Basis.ofRepr reprY
  have hc_apply (i : Fin d) : c i = e (b i) := by
    change e (b.repr.symm ((Finsupp.single i (1 : ℂ)).mapRange (starRingEnd ℂ) (map_zero _))) =
      e (b i)
    have h1 : (Finsupp.single i (1 : ℂ)).mapRange (starRingEnd ℂ) (map_zero _) =
        Finsupp.single i (1 : ℂ) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [h1, b.repr_symm_single_one]
  have hc_repr (x : X) (i : Fin d) : c.repr (e x) i = starRingEnd ℂ (b.repr x i) := by
    change reprY (e x) i = starRingEnd ℂ (b.repr x i)
    simp [reprY]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ c,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hc_apply, ← hcomm, hc_repr,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Forward map of `zeroQSubmoduleConjEquiv`: sends a `(0, q)`-form on `CoordinateSpace (2 * n)`
to its conjugate `ℂ`-multilinear alternating `q`-form on `EuclideanSpace ℂ (Fin n)`. -/
private def zeroQToConjForm (n q : ℕ) (u : ↥(zeroQSubmodule n q)) :
    (EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ :=
  let φ := complexToRealEuclideanCLE n
  let α : EuclideanSpace ℂ (Fin n) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
    ((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
      φ.toContinuousLinearMap
  have hα :
      α.IsOfType ((Complex.I • ContinuousLinearMap.id ℂ _).restrictScalars ℝ) 0 q := by
    rw [ContinuousAlternatingMap.isOfType_iff]
    refine ⟨rfl, ?_⟩
    ext v
    have hu := ContinuousAlternatingMap.isOfType_iff.mp (zeroQToForm_isOfType n q u)
    have hderiv :=
      congrArg (fun α₀ ↦ α₀ (fun i ↦ φ (v (Fin.cast (zero_add q).symm i)))) hu.2
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, castZeroAddForm_symm_apply,
      α] at hderiv ⊢
    refine Eq.trans ?_ hderiv
    refine Finset.sum_equiv (finCongr (zero_add q)) (by simp) fun i _ ↦ ?_
    congr 1; funext j
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, finCongr_symm, finCongr_apply]
    by_cases hj : j = Fin.cast (zero_add q) i
    · subst hj
      have hci : Fin.cast (zero_add q).symm (Fin.cast (zero_add q) i) = i := by ext; simp
      rw [hci, Function.update_self, Function.update_self]
      change φ (Complex.I • v i) = stdComplexStruct n (φ (v i))
      rw [stdComplexStruct_apply]; simp [φ]
    · have hne : Fin.cast (zero_add q).symm j ≠ i := fun h ↦
        hj (by ext; simpa using congrArg Fin.val h)
      rw [Function.update_of_ne hne, Function.update_of_ne hj]
  (zeroQToConjAlternating α hα).domDomCongr (finCongr (zero_add q))

private theorem zeroQToConjForm_apply (n q : ℕ) (u : ↥(zeroQSubmodule n q))
    (v : Fin q → EuclideanSpace ℂ (Fin n)) :
    zeroQToConjForm n q u v =
      starRingEnd ℂ (zeroQToForm n q u (fun i ↦ complexToRealEuclideanCLE n (v i))) := by
  simp only [zeroQToConjForm, AlternatingMap.domDomCongr_apply, zeroQToConjAlternating_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, castZeroAddForm_symm_apply,
    ContinuousLinearEquiv.coe_coe]
  congr 2

/-- Conjugate-linear equivalence between `(0, q)`-forms on `CoordinateSpace (2 * n)` and
`ℂ`-multilinear alternating `q`-forms on `EuclideanSpace ℂ (Fin n)`. -/
private def zeroQSubmoduleConjEquiv (n q : ℕ) :
    ↥(zeroQSubmodule n q) ≃ₛₗ[starRingEnd ℂ]
      ((EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ) :=
  let φ := complexToRealEuclideanCLE n
  let bC := EuclideanSpace.basisFun (Fin n) ℂ
  let invFun : ((EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ) →
      ↥(zeroQSubmodule n q) := fun β ↦
    let α_alt : CoordinateSpace (2 * n) [⋀^Fin q]→ₗ[ℝ] ℂ :=
      { toFun := fun v ↦ starRingEnd ℂ (β (fun i ↦ φ.symm (v i)))
        map_update_add' := fun v i x y ↦ by
          have h1 : (fun j ↦ φ.symm (Function.update v i (x + y) j)) =
              Function.update (fun j ↦ φ.symm (v j)) i (φ.symm x + φ.symm y) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          have h2 : (fun j ↦ φ.symm (Function.update v i x j)) =
              Function.update (fun j ↦ φ.symm (v j)) i (φ.symm x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          have h3 : (fun j ↦ φ.symm (Function.update v i y j)) =
              Function.update (fun j ↦ φ.symm (v j)) i (φ.symm y) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [h1, h2, h3, β.map_update_add, map_add]
        map_update_smul' := fun v i c x ↦ by
          have h1 : (fun j ↦ φ.symm (Function.update v i (c • x) j)) =
              Function.update (fun j ↦ φ.symm (v j)) i ((c : ℂ) • φ.symm x) := by
            funext j; by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          have h2 : (fun j ↦ φ.symm (Function.update v i x j)) =
              Function.update (fun j ↦ φ.symm (v j)) i (φ.symm x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [h1, h2, β.map_update_smul, smul_eq_mul, map_mul, Complex.conj_ofReal,
            RingHom.id_apply, Complex.real_smul]
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          rw [β.map_eq_zero_of_eq _ (congrArg φ.symm hv) hij, map_zero] }
    have hbdd : ∃ C : ℝ, ∀ v : Fin q → CoordinateSpace (2 * n),
        ‖α_alt v‖ ≤ C * ∏ i : Fin q, ‖v i‖ := by
      refine ⟨(∑ f : Fin q → Fin n, ‖β (fun i ↦ bC (f i))‖) *
          ‖φ.symm.toContinuousLinearMap‖ ^ q, fun v ↦ ?_⟩
      change ‖starRingEnd ℂ (β (fun i ↦ φ.symm (v i)))‖ ≤ _
      rw [Complex.norm_conj]
      have hdecomp : (fun i : Fin q ↦ φ.symm (v i)) =
          fun i ↦ ∑ j : Fin n, (φ.symm (v i) j) • bC j := by
        funext i; simpa [bC] using (bC.sum_repr (φ.symm (v i))).symm
      change ‖β.toMultilinearMap (fun i ↦ φ.symm (v i))‖ ≤ _
      rw [hdecomp, MultilinearMap.map_sum_finset]
      calc ‖∑ f : Fin q → Fin n,
              β.toMultilinearMap (fun i ↦ (φ.symm (v i) (f i)) • bC (f i))‖
          ≤ ∑ f : Fin q → Fin n,
              ‖β.toMultilinearMap (fun i ↦ (φ.symm (v i) (f i)) • bC (f i))‖ :=
            norm_sum_le _ _
        _ = ∑ f : Fin q → Fin n,
              (∏ i : Fin q, ‖φ.symm (v i) (f i)‖) * ‖β (fun i ↦ bC (f i))‖ := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [MultilinearMap.map_smul_univ, smul_eq_mul, norm_mul, norm_prod]; rfl
        _ ≤ ∑ f : Fin q → Fin n,
              (∏ i : Fin q, ‖φ.symm.toContinuousLinearMap‖ * ‖v i‖) *
                ‖β (fun i ↦ bC (f i))‖ := by
            refine Finset.sum_le_sum fun f _ ↦ ?_
            gcongr with i _
            exact (PiLp.norm_apply_le _ _).trans (φ.symm.toContinuousLinearMap.le_opNorm (v i))
        _ = (∑ f : Fin q → Fin n, ‖β (fun i ↦ bC (f i))‖) *
              ‖φ.symm.toContinuousLinearMap‖ ^ q * ∏ i : Fin q, ‖v i‖ := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [← Finset.mul_sum]; ring
    let α_cont : CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ :=
      { α_alt with
        cont := (α_alt.toMultilinearMap.mkContinuous hbdd.choose hbdd.choose_spec).cont }
    formToZeroQ n q α_cont
  have hinv_type (β : (EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ)
      (α_cont : CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ)
      (hval : ∀ v, α_cont v = starRingEnd ℂ (β (fun i ↦ φ.symm (v i)))) :
      α_cont.IsOfType (stdComplexStruct n) 0 q := by
    rw [ContinuousAlternatingMap.isOfType_iff]
    refine ⟨zero_add q, ?_⟩
    ext v
    simp only [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hterm (i : Fin q) :
        α_cont (Function.update v i (stdComplexStruct n (v i))) =
          (-Complex.I) * α_cont v := by
      rw [hval, hval]
      have hupd : (fun j ↦ φ.symm (Function.update v i (stdComplexStruct n (v i)) j)) =
          Function.update (fun j ↦ φ.symm (v j)) i (Complex.I • φ.symm (v i)) := by
        funext j; by_cases hj : j = i
        · subst hj; simp [stdComplexStruct_apply, φ]
        · simp [hj]
      rw [hupd, β.map_update_smul, Function.update_eq_self, smul_eq_mul, map_mul, Complex.conj_I]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  { toFun := zeroQToConjForm n q
    invFun := invFun
    map_add' := fun u₁ u₂ ↦ by ext v; simp only [zeroQToConjForm_apply, map_add,
      ContinuousAlternatingMap.add_apply, add_apply]
    map_smul' := fun c u ↦ by
      ext v
      simp only [zeroQToConjForm_apply, map_smul, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, map_mul, smul_apply]
    left_inv := fun u ↦ by
      apply Function.LeftInverse.injective (formToZeroQ_zeroQToForm n q)
      ext v; dsimp only [invFun]
      rw [zeroQToForm_formToZeroQ,
        (hinv_type (zeroQToConjForm n q u) _ (fun _ ↦ rfl)).typeProjection_self]
      change starRingEnd ℂ (zeroQToConjForm n q u (fun i ↦ φ.symm (v i))) = zeroQToForm n q u v
      rw [zeroQToConjForm_apply, starRingEnd_self_apply]
      congr 1; funext i; simp [φ]
    right_inv := fun β ↦ by
      ext v; dsimp only [invFun]
      rw [zeroQToConjForm_apply, zeroQToForm_formToZeroQ,
        (hinv_type β _ (fun _ ↦ rfl)).typeProjection_self]
      change starRingEnd ℂ (starRingEnd ℂ (β (fun i ↦ φ.symm (φ (v i))))) = β v
      simp [φ] }

/-- Explicit evaluation formula for `zeroQSubmoduleConjEquiv`. -/
private theorem zeroQSubmoduleConjEquiv_apply (n q : ℕ) (u : ↥(zeroQSubmodule n q))
    (v : Fin q → EuclideanSpace ℂ (Fin n)) :
    zeroQSubmoduleConjEquiv n q u v =
      starRingEnd ℂ (zeroQToForm n q u (fun i ↦ complexToRealEuclideanCLE n (v i))) :=
  zeroQToConjForm_apply n q u v

/-- At any `ℂ`-linear endomorphism `B` of a finite-dimensional complex space `W`, the trace of
`⋀^q (B^*)` equals the trace of `⋀^q B`. -/
theorem trace_exteriorPower_dualMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (q : ℕ) (B : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ (⋀[ℂ]^q (Module.Dual ℂ W))
        (exteriorPower.map q (Module.Dual.transpose B)) =
      LinearMap.trace ℂ (⋀[ℂ]^q W) (exteriorPower.map q B) := by
  let b := Module.finBasis ℂ W
  have hdual_mat (i j : Fin (Module.finrank ℂ W)) :
      LinearMap.toMatrix b.dualBasis b.dualBasis (Module.Dual.transpose B) i j =
        LinearMap.toMatrix b b B j i := by
    simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply, b.dualBasis_repr]
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.dualBasis.exteriorPower q),
    LinearMap.trace_eq_matrix_trace ℂ (b.exteriorPower q), Matrix.trace, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.diag_apply, Module.Basis.toMatrix_exteriorPower_map]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact hdual_mat _ _

/-- The trace of `α ↦ α.compLinearMap B` on `V [⋀^Fin q]→ₗ[ℂ] ℂ` equals
`trace_ℂ (⋀^q V) (exteriorPower.map q B)`. -/
theorem trace_alternating_compLinearMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (q : ℕ) (B : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V [⋀^Fin q]→ₗ[ℂ] ℂ)
        ({ toFun := fun α ↦ α.compLinearMap B
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          (V [⋀^Fin q]→ₗ[ℂ] ℂ) →ₗ[ℂ] (V [⋀^Fin q]→ₗ[ℂ] ℂ)) =
      LinearMap.trace ℂ (⋀[ℂ]^q V) (exteriorPower.map q B) := by
  let e : (V [⋀^Fin q]→ₗ[ℂ] ℂ) ≃ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^q V) :=
    exteriorPower.alternatingMapLinearEquiv
  have hconj :
      e.conj ({ toFun := fun α ↦ α.compLinearMap B
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl } :
        (V [⋀^Fin q]→ₗ[ℂ] ℂ) →ₗ[ℂ] (V [⋀^Fin q]→ₗ[ℂ] ℂ)) =
      Module.Dual.transpose (exteriorPower.map q B) := by
    refine LinearMap.ext fun φ ↦ ?_
    refine LinearMap.ext_on_range (exteriorPower.ιMulti_span ℂ q V) fun v ↦ ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe]
    change (exteriorPower.alternatingMapLinearEquiv
        ((exteriorPower.alternatingMapLinearEquiv.symm φ).compLinearMap B))
        (exteriorPower.ιMulti ℂ q v) =
      φ (exteriorPower.map q B (exteriorPower.ιMulti ℂ q v))
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, AlternatingMap.compLinearMap_apply]
    have h1 := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
      (exteriorPower.alternatingMapLinearEquiv.symm φ) (fun i ↦ B (v i))
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  rw [← LinearMap.trace_conj' _ e, hconj, LinearMap.trace_transpose']

/-- At a fixed point `x₀` of a holomorphic map `f`, the real chart derivative
`fderiv ℝ (chartMap ∘ f ∘ chartPt)` at `chartMap x₀` conjugates `fixedPointDerivative`
via `chartCoordCLE eE`. -/
theorem fderiv_chartMap_comp_f_comp_chartPt_fixedPt {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    {f : M → M} (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    {x₀ : M} (hfix : f x₀ = x₀) :
    fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) (chartMap eE x₀ x₀) =
      (chartCoordCLE eE).toContinuousLinearMap.comp
        (((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀).restrictScalars ℝ).comp
          (chartCoordCLE eE).symm.toContinuousLinearMap) := by
  have hmdC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ :=
    (isPseudoholomorphic_ofComplexManifold_iff.mp hJf) x₀
  have hhasC : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x₀ f)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀) (extChartAt 𝓘(ℂ, E) x₀ x₀) :=
    hmdC.hasMFDerivAt.2.hasFDerivAt (by rw [modelWithCornersSelf_coe, Set.range_id]; exact univ_mem)
  let dfR : E →L[ℝ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀).restrictScalars ℝ
  have hhasR : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x₀ f)
      dfR (extChartAt 𝓘(ℝ, E) x₀ x₀) := hhasC.restrictScalars ℝ
  let y₀ : CoordinateSpace (2 * n) := chartMap eE x₀ x₀
  have hpt : (chartCoordCLE eE).symm y₀ = extChartAt 𝓘(ℝ, E) x₀ x₀ := by
    rw [show y₀ = chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x₀) from
      chartMap_eq_on_source eE x₀ (mem_chart_source E x₀),
      ContinuousLinearEquiv.symm_apply_apply]
  have hev : (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) =ᶠ[𝓝 y₀]
      ((chartCoordCLE eE) ∘ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x₀ f) ∘
        (chartCoordCLE eE).symm) := by
    have hy₀D : y₀ ∈ chartDomain eE x₀ :=
      chartMap_mem_chartDomain eE x₀ (mem_chart_source E x₀)
    have hpt_y₀ : chartPt eE x₀ y₀ = x₀ :=
      chartPt_chartMap eE x₀ (mem_chart_source E x₀)
    have hpt_cont : ContinuousAt (chartPt eE x₀) y₀ :=
      (continuousOn_chartPt eE x₀).continuousAt ((isOpen_chartDomain eE x₀).mem_nhds hy₀D)
    have hf_cont : ContinuousAt (fun t ↦ f (chartPt eE x₀ t)) y₀ := by
      have hf0 : ContinuousAt f (chartPt eE x₀ y₀) := hpt_y₀.symm ▸ hmdC.continuousAt
      exact hf0.comp hpt_cont
    have hpre : (fun t ↦ f (chartPt eE x₀ t)) ⁻¹' (chartAt E x₀).source ∈ 𝓝 y₀ :=
      hf_cont.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds
        (by rw [hpt_y₀, hfix]; exact mem_chart_source E x₀))
    filter_upwards [hpre] with t ht
    rw [chartMap_eq_on_source eE x₀ ht, Function.comp_apply, Function.comp_apply]
    congr 1; dsimp only; rw [chartPt_def]
    simp only [writtenInExtChartAt, Function.comp_apply, hfix, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
  have hcomp : HasFDerivAt
      ((chartCoordCLE eE) ∘ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x₀ f) ∘
        (chartCoordCLE eE).symm)
      ((chartCoordCLE eE).toContinuousLinearMap.comp
        (dfR.comp (chartCoordCLE eE).symm.toContinuousLinearMap))
      y₀ := by
    have hhasR' : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x₀ f)
        dfR ((chartCoordCLE eE).symm y₀) := hpt.symm ▸ hhasR
    have h1 := hhasR'.comp y₀ (chartCoordCLE eE).symm.toContinuousLinearMap.hasFDerivAt
    exact (chartCoordCLE eE).toContinuousLinearMap.hasFDerivAt.comp y₀ h1
  exact (hcomp.congr_of_eventuallyEq hev).fderiv

/-- **Exterior-power conjugate trace bridge**: at a fixed point `x₀` of a holomorphic map `f`,
`fiberChartTrace eE x₀ f q (chartMap eE x₀ x₀)` equals the complex conjugate of
`trace_ℂ (⋀^q (T_{x₀} M)*) (⋀^q (∂f_{x₀})*)`. -/
theorem fiberChartTrace_fixedPt_eq_conj_trace_exteriorPower {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    {f : M → M} (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    {x₀ : M} (hfix : f x₀ = x₀) (q : ℕ) :
    fiberChartTrace eE x₀ f q (chartMap eE x₀ x₀) =
      starRingEnd ℂ
        (LinearMap.trace ℂ (⋀[ℂ]^q (Module.Dual ℂ (TangentSpace 𝓘(ℂ, E) x₀)))
          (exteriorPower.map q
            (Module.Dual.transpose (fixedPointDerivative 𝓘(ℂ, E) f ⟨x₀, hfix⟩)))) := by
  let _ : FiniteDimensional ℂ ((EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ) :=
    LinearEquiv.finiteDimensional
      (exteriorPower.alternatingMapLinearEquiv (R := ℂ) (M := EuclideanSpace ℂ (Fin n)) (n := q)
        (N := ℂ)).symm
  let B : TangentSpace 𝓘(ℂ, E) x₀ →ₗ[ℂ] TangentSpace 𝓘(ℂ, E) x₀ :=
    fixedPointDerivative 𝓘(ℂ, E) f ⟨x₀, hfix⟩
  let eTan : TangentSpace 𝓘(ℂ, E) x₀ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    eE.toLinearEquiv
  let BE : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := eTan.conj B
  let D := fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) (chartMap eE x₀ x₀)
  have hD_eq (w : EuclideanSpace ℂ (Fin n)) :
      D (complexToRealEuclideanCLE n w) = complexToRealEuclideanCLE n (BE w) := by
    have hfd := fderiv_chartMap_comp_f_comp_chartPt_fixedPt eE hJf hfix
    change fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) (chartMap eE x₀ x₀)
        (complexToRealEuclideanCLE n w) = _
    rw [hfd]
    let uT : TangentSpace 𝓘(ℂ, E) x₀ := eE.symm w
    have hsymm : (chartCoordCLE eE).symm (complexToRealEuclideanCLE n w) = (uT : E) := by
      apply (chartCoordCLE eE).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, chartCoordCLE_apply, eE.apply_symm_apply]
    change chartCoordCLE eE
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀
          ((chartCoordCLE eE).symm (complexToRealEuclideanCLE n w))) =
      complexToRealEuclideanCLE n (BE w)
    rw [hsymm]
    let vE : E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ uT
    change chartCoordCLE eE vE = complexToRealEuclideanCLE n (BE w)
    rw [chartCoordCLE_apply]
    have hfp : B uT = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ uT :=
      fixedPointDerivative_apply (I := 𝓘(ℂ, E)) (f := f) ⟨x₀, hfix⟩ uT
    change complexToRealEuclideanCLE n (eTan (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ uT)) =
      complexToRealEuclideanCLE n (eTan (B uT))
    rw [hfp]
  have hD_J (v : CoordinateSpace (2 * n)) :
      D (stdComplexStruct n v) = stdComplexStruct n (D v) := by
    have h1 := hD_eq (Complex.I • (complexToRealEuclideanCLE n).symm v)
    have h2 := hD_eq ((complexToRealEuclideanCLE n).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    rw [stdComplexStruct_apply, h1, map_smul, stdComplexStruct_apply, h2,
      ContinuousLinearEquiv.symm_apply_apply]
  let S : ((EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ) →ₗ[ℂ]
      ((EuclideanSpace ℂ (Fin n)) [⋀^Fin q]→ₗ[ℂ] ℂ) :=
    { toFun := fun α ↦ α.compLinearMap BE
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomm (u : ↥(zeroQSubmodule n q)) :
      zeroQSubmoduleConjEquiv n q (fiberChartPullback eE x₀ f q (chartMap eE x₀ x₀) u) =
        S (zeroQSubmoduleConjEquiv n q u) := by
    have htype_comp : ((zeroQToForm n q u).compContinuousLinearMap D).IsOfType
        (stdComplexStruct n) 0 q := by
      rw [ContinuousAlternatingMap.isOfType_iff]
      refine ⟨zero_add q, ?_⟩
      ext v
      have hu := ContinuousAlternatingMap.isOfType_iff.mp (zeroQToForm_isOfType n q u)
      have hderiv := congrArg (fun α₀ ↦ α₀ (fun i ↦ D (v i))) hu.2
      simp only [ContinuousAlternatingMap.smul_apply,
        ContinuousLinearMap.alternatingDerivation_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply] at hderiv ⊢
      refine Eq.trans ?_ hderiv
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; funext j; simp only [Function.comp_apply]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self, hD_J]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    ext v
    rw [fiberChartPullback_apply, zeroQSubmoduleConjEquiv_apply,
      zeroQToForm_formToZeroQ, htype_comp.typeProjection_self]
    change starRingEnd ℂ (zeroQToForm n q u (fun i ↦ D (complexToRealEuclideanCLE n (v i)))) =
      zeroQSubmoduleConjEquiv n q u (fun i ↦ BE (v i))
    rw [zeroQSubmoduleConjEquiv_apply]
    congr 2; funext i; exact hD_eq (v i)
  rw [fiberChartTrace_def,
    trace_eq_conj_of_semilinearEquiv (zeroQSubmoduleConjEquiv n q) _ S hcomm,
    trace_alternating_compLinearMap q BE, trace_exteriorPower_dualMap q B]
  congr 1
  let eExt : (⋀[ℂ]^q (TangentSpace 𝓘(ℂ, E) x₀)) ≃ₗ[ℂ]
      (⋀[ℂ]^q (EuclideanSpace ℂ (Fin n))) :=
    LinearEquiv.ofLinearMap
      (exteriorPower.map q eTan.toLinearMap)
      (exteriorPower.map q eTan.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp]; simp)
      (by rw [← exteriorPower.map_comp]; simp)
  have hconj_ext : eExt.conj (exteriorPower.map q B) = exteriorPower.map q BE := by
    rw [LinearEquiv.conj_apply]
    change (exteriorPower.map q eTan.toLinearMap ∘ₗ exteriorPower.map q B) ∘ₗ
        exteriorPower.map q eTan.symm.toLinearMap = exteriorPower.map q BE
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]; rfl
  rw [← hconj_ext, LinearMap.trace_conj']

end ExteriorPowerBridge

/-! ### Part 3: Local Rescaling Asymptotic at a Nondegenerate Fixed Point -/

section LocalRescaling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Local fixed-point rescaling limit**: around a nondegenerate holomorphic fixed point `x₀`
with an open flat-metric neighborhood `V`, there is a small radius `r₁ > 0` such that
`chartPt eE x₀ '' ball y₀ r₁` is an open subset of `V` and for every `q`, the integral of
`kernelTraceIntegrand` over it converges as `ε → 0⁺` to
`fiberChartTrace eE x₀ f q y₀ / localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hfix⟩`. -/
theorem exists_radius_tendsto_setIntegral_kernelTraceIntegrand_fixedPt
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    {x₀ : M} (hnd : IsNondegenerateHolomorphicFixedPt E f x₀)
    {V : Set M} (hV_open : IsOpen V) (hx₀V : x₀ ∈ V)
    (hflat_V : ∀ p ∈ V, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) p,
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ p v₁ v₂) :
    ∃ r₁ : ℝ, 0 < r₁ ∧
      Metric.ball (chartMap eE x₀ x₀) r₁ ⊆ chartDomain eE x₀ ∧
      chartPt eE x₀ '' Metric.ball (chartMap eE x₀ x₀) r₁ ⊆ V ∧
      IsOpen (chartPt eE x₀ '' Metric.ball (chartMap eE x₀ x₀) r₁) ∧
      ∀ q : ℕ,
        Tendsto
          (fun ε : ℝ ↦ if h : 0 < ε ∧ ε ≤ 1 then
            ∫ p in chartPt eE x₀ '' Metric.ball (chartMap eE x₀ x₀) r₁,
              kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
          else 0)
          (𝓝[>] 0)
          (𝓝 (fiberChartTrace eE x₀ f q (chartMap eE x₀ x₀) /
            ((let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
              localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ : ℝ) : ℂ))) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let y₀ : CoordinateSpace (2 * n) := chartMap eE x₀ x₀
  have hy₀D : y₀ ∈ chartDomain eE x₀ :=
    chartMap_mem_chartDomain eE x₀ (mem_chart_source E x₀)
  have hpt_y₀ : chartPt eE x₀ y₀ = x₀ := chartPt_chartMap eE x₀ (mem_chart_source E x₀)
  have hD_open : IsOpen (chartDomain eE x₀) := isOpen_chartDomain eE x₀
  have hpt_cont : ContinuousOn (chartPt eE x₀) (chartDomain eE x₀) :=
    continuousOn_chartPt eE x₀
  let W : Set (CoordinateSpace (2 * n)) :=
    chartDomain eE x₀ ∩ chartPt eE x₀ ⁻¹' (V ∩ f ⁻¹' (chartAt E x₀).source)
  have hW_open : IsOpen W :=
    hpt_cont.isOpen_inter_preimage hD_open
      (hV_open.inter ((chartAt E x₀).open_source.preimage hf.continuous))
  have hy₀W : y₀ ∈ W :=
    ⟨hy₀D, by
      rw [mem_preimage, hpt_y₀]
      exact ⟨hx₀V, by rw [mem_preimage, hnd.1]; exact mem_chart_source E x₀⟩⟩
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hW_open y₀ hy₀W
  let U : Set (CoordinateSpace (2 * n)) := Metric.ball y₀ R
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sub : U ⊆ chartDomain eE x₀ := hballR.trans Set.inter_subset_left
  have hU_V : ∀ w ∈ U, chartPt eE x₀ w ∈ V := fun w hw ↦ (hballR hw).2.1
  have hU_fsrc : ∀ w ∈ U, f (chartPt eE x₀ w) ∈ (chartAt E x₀).source :=
    fun w hw ↦ (hballR hw).2.2
  have hflat : ∀ w ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ w),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ w) v₁ v₂ :=
    fun w hw ↦ hflat_V (chartPt eE x₀ w) (hU_V w hw)
  let r : ℝ := R / 8
  have hr : 0 < r := by positivity
  have hball7 : Metric.ball y₀ (7 * r) ⊆ U :=
    Metric.ball_subset_ball (by dsimp only [r]; linarith)
  let fChart : CoordinateSpace (2 * n) → CoordinateSpace (2 * n) :=
    fun y ↦ chartMap eE x₀ (f (chartPt eE x₀ y))
  let gChart : CoordinateSpace (2 * n) → CoordinateSpace (2 * n) := fun y ↦ fChart y - y
  have hfChart_y₀ : fChart y₀ = y₀ := by
    simp only [fChart, y₀, chartPt_chartMap eE x₀ (mem_chart_source E x₀), hnd.1]
  have hgChart_y₀ : gChart y₀ = 0 := by simp [gChart, hfChart_y₀]
  have hfChart_cd : ContDiffOn ℝ ∞ fChart U :=
    contDiffOn_chartMap_comp_f_comp_chartPt eE x₀ hf hU_sub hU_fsrc
  have hfChart_diff : DifferentiableAt ℝ fChart y₀ :=
    (hfChart_cd.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  let A : CoordinateSpace (2 * n) →L[ℝ] CoordinateSpace (2 * n) :=
    fderiv ℝ fChart y₀ - ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n))
  have hgChart_fderiv : HasFDerivAt gChart A y₀ :=
    hfChart_diff.hasFDerivAt.sub (hasFDerivAt_id y₀)
  -- Identify `A.det` with `localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ > 0`.
  have hdet_pos : 0 < localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ :=
    hnd.localLefschetzDet_pos E ((isPseudoholomorphic_ofComplexManifold_iff.mp hJf) x₀)
  have hdet_A :
      LinearMap.det A.toLinearMap = localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ := by
    have hfd := fderiv_chartMap_comp_f_comp_chartPt_fixedPt eE hJf hnd.1
    have hneg : A.toLinearMap = (-1 : ℝ) •
        (ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n)) -
          fderiv ℝ fChart y₀).toLinearMap := by
      ext v; simp [A]
    have hneg_det : LinearMap.det A.toLinearMap =
        LinearMap.det
          (ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n)) -
            fderiv ℝ fChart y₀).toLinearMap := by
      rw [hneg, LinearMap.det_smul, finrank_euclideanSpace_fin, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hneg_det]
    let eR : TangentSpace 𝓘(ℝ, E) x₀ ≃ₗ[ℝ] CoordinateSpace (2 * n) :=
      (chartCoordCLE eE).toLinearEquiv
    have hconj : eR.conj (LinearMap.id - fixedPointDerivative 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩) =
        (ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n)) -
          fderiv ℝ fChart y₀).toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      rw [LinearEquiv.conj_apply]
      let vE : TangentSpace 𝓘(ℝ, E) x₀ := eR.symm v
      change eR (vE - fixedPointDerivative 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ vE) =
        v - fderiv ℝ fChart y₀ v
      rw [map_sub, show eR vE = v from eR.apply_symm_apply v]
      congr 1
      change chartCoordCLE eE (fixedPointDerivative 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ vE : E) =
        fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) (chartMap eE x₀ x₀) v
      rw [hfd]
      change chartCoordCLE eE (fixedPointDerivative 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ vE : E) =
        chartCoordCLE eE (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ ((chartCoordCLE eE).symm v) : E)
      congr 1
      have hfp : (fixedPointDerivative 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ vE : E) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x₀ vE : E) :=
        fixedPointDerivative_apply (I := 𝓘(ℝ, E)) (f := f) ⟨x₀, hnd.1⟩ vE
      have hfC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x₀ :=
        (isPseudoholomorphic_ofComplexManifold_iff.mp hJf) x₀
      exact hfp.trans (DFunLike.congr_fun (hfC.mfderiv_restrictScalars ℝ) vE)
    rw [← hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      localLefschetzDet_def]
  have hA_unit : IsUnit (LinearMap.toMatrix (Module.finBasis ℝ (CoordinateSpace (2 * n)))
      (Module.finBasis ℝ (CoordinateSpace (2 * n))) A.toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr (by rw [hdet_A]; exact hdet_pos.ne')
  let Aequiv : CoordinateSpace (2 * n) ≃L[ℝ] CoordinateSpace (2 * n) :=
    (LinearEquiv.ofIsUnitDet hA_unit).toContinuousLinearEquiv
  have hAequiv_apply (v : CoordinateSpace (2 * n)) : Aequiv v = A v :=
    DFunLike.congr_fun (LinearEquiv.coe_ofIsUnitDet hA_unit) v
  let Ainv : CoordinateSpace (2 * n) →L[ℝ] CoordinateSpace (2 * n) :=
    Aequiv.symm.toContinuousLinearMap
  let c : ℝ := (2 * (‖Ainv‖ + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  have hA_lower (v : CoordinateSpace (2 * n)) : 2 * c * ‖v‖ ≤ ‖A v‖ := by
    have h1 : ‖v‖ ≤ ‖Ainv‖ * ‖A v‖ := by
      have hv : v = Ainv (A v) := by
        rw [← hAequiv_apply v]; exact (Aequiv.symm_apply_apply v).symm
      calc ‖v‖ = ‖Ainv (A v)‖ := congrArg norm hv
        _ ≤ ‖Ainv‖ * ‖A v‖ := Ainv.le_opNorm (A v)
    have h2 : ‖v‖ ≤ (‖Ainv‖ + 1) * ‖A v‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h3 : 2 * c * (‖Ainv‖ + 1) = 1 := by
      dsimp only [c]; field_simp [show (‖Ainv‖ + 1 : ℝ) ≠ 0 by positivity]
    calc 2 * c * ‖v‖ ≤ 2 * c * ((‖Ainv‖ + 1) * ‖A v‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * c * (‖Ainv‖ + 1)) * ‖A v‖ := by ring
      _ = ‖A v‖ := by rw [h3, one_mul]
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hgChart_fderiv).bound hc_pos
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ₁, hδ₁, hlo_ball⟩ := hlo
  -- Continuity of `fChart` at `y₀` maps a small ball into `ball y₀ (2 * r)`.
  have hcont_fChart : ContinuousAt fChart y₀ := hfChart_diff.continuousAt
  have hpre_2r : fChart ⁻¹' Metric.ball y₀ (2 * r) ∈ 𝓝 y₀ :=
    hcont_fChart.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds
        (by rw [hfChart_y₀]; exact Metric.mem_ball_self (by positivity)))
  obtain ⟨δ₂, hδ₂, hδ₂_map⟩ := Metric.mem_nhds_iff.mp hpre_2r
  let r₁ : ℝ := min r (min δ₁ δ₂)
  have hr₁ : 0 < r₁ := lt_min hr (lt_min hδ₁ hδ₂)
  have hr₁_le_r : r₁ ≤ r := min_le_left _ _
  have hr₁_le_δ₁ : r₁ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁_le_δ₂ : r₁ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hr₁_sub_U : Metric.ball y₀ r₁ ⊆ U :=
    (Metric.ball_subset_ball (by linarith)).trans hball7
  have hr₁_sub_D : Metric.ball y₀ r₁ ⊆ chartDomain eE x₀ := hr₁_sub_U.trans hU_sub
  have hr₁_sub_V : chartPt eE x₀ '' Metric.ball y₀ r₁ ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩; exact hU_V y (hr₁_sub_U hy)
  have hr₁_open : IsOpen (chartPt eE x₀ '' Metric.ball y₀ r₁) :=
    isOpen_image_chartPt_of_isOpen eE x₀ Metric.isOpen_ball hr₁_sub_D
  have hmap_open : ∀ y ∈ Metric.ball y₀ (2 * r₁),
      f (chartPt eE x₀ y) ∈ (chartAt E x₀).source :=
    fun y hy ↦ hU_fsrc y (hball7 (Metric.ball_subset_ball (by linarith) hy))
  have hmap_2r : ∀ y ∈ Metric.ball y₀ r₁, fChart y ∈ Metric.ball y₀ (2 * r) :=
    fun y hy ↦ hδ₂_map (Metric.ball_subset_ball hr₁_le_δ₂ hy)
  have hlower_g : ∀ y ∈ Metric.ball y₀ r₁, c * ‖y - y₀‖ ≤ ‖gChart y‖ := by
    intro y hy
    have hmem : y - y₀ ∈ Metric.ball (0 : CoordinateSpace (2 * n)) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (Metric.mem_ball.mp hy).trans_le hr₁_le_δ₁
    have hbd := hlo_ball (by simpa [dist_zero_right] using hmem)
    rw [add_sub_cancel, hgChart_y₀, sub_zero] at hbd
    have htri : ‖A (y - y₀)‖ ≤ ‖gChart y‖ + ‖gChart y - A (y - y₀)‖ := by
      have : A (y - y₀) = gChart y - (gChart y - A (y - y₀)) := by abel
      calc ‖A (y - y₀)‖ = ‖gChart y - (gChart y - A (y - y₀))‖ := congrArg norm this
        _ ≤ ‖gChart y‖ + ‖gChart y - A (y - y₀)‖ := norm_sub_le _ _
    linarith [hA_lower (y - y₀)]
  refine ⟨r₁, hr₁, hr₁_sub_D, hr₁_sub_V, hr₁_open, fun q ↦ ?_⟩
  -- Step 1: Error between `kernelTraceIntegrand` and `scaledBesselKernel * fiberChartTrace`.
  obtain ⟨Cerr, hCerr_nn, hCerr⟩ :=
    exists_norm_kernelTraceIntegrand_sub_scaledBesselKernel_le hJ eE x₀ hf hJf q
      hU_open hU_sub hflat y₀ hr hr₁ hr₁_le_r hball7 hmap_open hmap_2r
  -- Uniform bound on `fiberChartTrace` on `closedBall y₀ r₁`.
  have htr_cont : ContinuousOn (fiberChartTrace eE x₀ f q) (Metric.ball y₀ (2 * r₁)) :=
    continuousOn_fiberChartTrace eE x₀ hf q Metric.isOpen_ball
      ((Metric.ball_subset_ball (by linarith)).trans (hball7.trans hU_sub)) hmap_open
  obtain ⟨Mtr0, hMtr0⟩ := (isCompact_closedBall y₀ r₁).exists_bound_of_continuousOn
    (htr_cont.mono (Metric.closedBall_subset_ball (by linarith)))
  let Mtr : ℝ := max Mtr0 0
  have hMtr_nn : 0 ≤ Mtr := le_max_right _ _
  have hMtr (y : CoordinateSpace (2 * n)) (hy : y ∈ Metric.ball y₀ r₁) :
      ‖fiberChartTrace eE x₀ f q y‖ ≤ Mtr :=
    (hMtr0 y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _)
  -- Step 2: Rescaling limit of `∫ y in ball y₀ r₁, scaledBesselKernel * fiberChartTrace`.
  have hm_ge : n + 1 ≤ 2 * (n + 1) := by omega
  obtain ⟨Cb, hCb_nn, hCb⟩ := exists_besselKernel_le_mul_exp n (2 * (n + 1)) hm_ge
  let mainInt (ε : ℝ) : ℂ :=
    ∫ y in Metric.ball y₀ r₁,
      (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) * fiberChartTrace eE x₀ f q y
  have hmain_rescale {ε : ℝ} (hε : 0 < ε) :
      mainInt ε = ∫ u : CoordinateSpace (2 * n),
        (Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)).indicator
          (fun u ↦ (besselKernel n (2 * (n + 1))
              ((√ε)⁻¹ • gChart (y₀ + √ε • u)) : ℂ) *
            fiberChartTrace eE x₀ f q (y₀ + √ε • u)) u := by
    have hsq_pos : 0 < √ε := Real.sqrt_pos.mpr hε
    let φ : CoordinateSpace (2 * n) → CoordinateSpace (2 * n) := fun u ↦ y₀ + √ε • u
    let dφ : CoordinateSpace (2 * n) →L[ℝ] CoordinateSpace (2 * n) :=
      √ε • ContinuousLinearMap.id ℝ (CoordinateSpace (2 * n))
    have hφ_deriv (u : CoordinateSpace (2 * n)) : HasFDerivAt φ dφ u := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) u).const_smul (√ε)
      convert (hasFDerivAt_const (𝕜 := ℝ) y₀ u).add h1 using 1
      · funext x; rfl
      · simp [dφ]
    have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦
      smul_right_injective _ hsq_pos.ne' (add_left_cancel h)
    have hφ_img : φ '' Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε) =
        Metric.ball y₀ r₁ := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hsq_pos.le]
        have hu' : ‖u‖ < r₁ / √ε := by simpa [Metric.mem_ball, dist_zero_right] using hu
        exact (lt_div_iff₀' hsq_pos).mp hu'
      · intro hy
        refine ⟨(√ε)⁻¹ • (y - y₀), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le), inv_mul_eq_div]
          exact div_lt_div_of_pos_right (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hsq_pos
        · simp [φ, smul_smul, mul_inv_cancel₀ hsq_pos.ne']
    have hdφ_det : |dφ.det| = ε ^ n := by
      change |LinearMap.det dφ.toLinearMap| = ε ^ n
      have hdet : LinearMap.det dφ.toLinearMap = (√ε) ^ (2 * n) := by
        change LinearMap.det
          ((√ε) • (LinearMap.id : CoordinateSpace (2 * n) →ₗ[ℝ] _)) = _
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
      rw [hdet, pow_mul, Real.sq_sqrt hε.le, abs_of_nonneg (pow_nonneg hε.le n)]
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (CoordinateSpace (2 * n))))
      (s := Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε))
      (f := φ) (f' := fun _ ↦ dφ)
      Metric.isOpen_ball.measurableSet (fun u _ ↦ (hφ_deriv u).hasFDerivWithinAt) hφ_inj.injOn
      (fun y ↦ (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
        fiberChartTrace eE x₀ f q y)
    rw [hφ_img] at hjac
    rw [show mainInt ε = _ from hjac, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, hdφ_det, scaledBesselKernel_apply,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hε.ne', one_pow, one_mul]
    · simp [Set.indicator_of_notMem hu]
  have hint_bess_A :
      (∫ u : CoordinateSpace (2 * n), besselKernel n (2 * (n + 1)) (A u)) =
        (localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩)⁻¹ := by
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (CoordinateSpace (2 * n)))) (f := fun u ↦ A u) (f' := fun _ ↦ A)
      MeasurableSet.univ (fun u _ ↦ A.hasFDerivAt.hasFDerivWithinAt)
      Aequiv.injective.injOn (besselKernel n (2 * (n + 1)))
    have himg : (fun u ↦ A u) '' Set.univ = Set.univ := by
      rw [Set.image_univ]; exact Aequiv.surjective.range_eq
    rw [himg, Measure.restrict_univ] at hjac
    simp only [smul_eq_mul, MeasureTheory.integral_const_mul] at hjac
    rw [integral_besselKernel n (2 * (n + 1)) hm_ge] at hjac
    change 1 = |LinearMap.det A.toLinearMap| * _ at hjac
    rw [hdet_A, abs_of_pos hdet_pos] at hjac
    exact eq_inv_of_mul_eq_one_right hjac.symm
  have hmain_tendsto :
      Tendsto mainInt (𝓝[>] 0)
        (𝓝 (fiberChartTrace eE x₀ f q y₀ /
          ((localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ : ℝ) : ℂ))) := by
    let F (ε : ℝ) (u : CoordinateSpace (2 * n)) : ℂ :=
      (Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)).indicator
        (fun u ↦
          (besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart (y₀ + √ε • u)) : ℂ) *
            fiberChartTrace eE x₀ f q (y₀ + √ε • u)) u
    let Flim (u : CoordinateSpace (2 * n)) : ℂ :=
      (besselKernel n (2 * (n + 1)) (A u) : ℂ) * fiberChartTrace eE x₀ f q y₀
    have hlim_val : (∫ u : CoordinateSpace (2 * n), Flim u) =
        fiberChartTrace eE x₀ f q y₀ /
          ((localLefschetzDet 𝓘(ℝ, E) f ⟨x₀, hnd.1⟩ : ℝ) : ℂ) := by
      dsimp only [Flim]
      rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, hint_bess_A,
        Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    rw [← hlim_val]
    have hF_tendsto : Tendsto (fun ε ↦ ∫ u : CoordinateSpace (2 * n), F ε u) (𝓝[>] 0)
        (𝓝 (∫ u : CoordinateSpace (2 * n), Flim u)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun u : CoordinateSpace (2 * n) ↦ (Cb * Mtr) * Real.exp (-c * ‖u‖)) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hsq_pos : 0 < √ε := Real.sqrt_pos.mpr hε
        have hcont_on : ContinuousOn
            (fun u ↦
              (besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart (y₀ + √ε • u)) : ℂ) *
                fiberChartTrace eE x₀ f q (y₀ + √ε • u))
            (Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)) := by
          have hφ_cont : Continuous (fun u : CoordinateSpace (2 * n) ↦ y₀ + √ε • u) :=
            continuous_const.add (continuous_id.const_smul (√ε))
          have hφ_maps : MapsTo (fun u ↦ y₀ + √ε • u)
              (Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε))
              (Metric.ball y₀ r₁) := by
            intro u hu
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hsq_pos.le]
            exact (lt_div_iff₀' hsq_pos).mp (by simpa [Metric.mem_ball, dist_zero_right] using hu)
          have hg_cont : ContinuousOn gChart (Metric.ball y₀ r₁) :=
            (hfChart_cd.continuousOn.mono hr₁_sub_U).sub continuousOn_id
          have h1 : ContinuousOn (fun u ↦ (besselKernel n (2 * (n + 1))
                ((√ε)⁻¹ • gChart (y₀ + √ε • u)) : ℂ))
              (Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)) :=
            Complex.continuous_ofReal.comp_continuousOn
              ((continuous_besselKernel n (2 * (n + 1)) hm_ge).comp_continuousOn
                ((hg_cont.comp hφ_cont.continuousOn hφ_maps).const_smul (√ε)⁻¹))
          have h2 : ContinuousOn (fun u ↦ fiberChartTrace eE x₀ f q (y₀ + √ε • u))
              (Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)) :=
            (htr_cont.mono (Metric.ball_subset_ball (by linarith))).comp
              hφ_cont.continuousOn hφ_maps
          exact h1.mul h2
        exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hcont_on.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hsq_pos : 0 < √ε := Real.sqrt_pos.mpr hε
        refine Filter.Eventually.of_forall fun u ↦ ?_
        dsimp only [F]
        by_cases hu : u ∈ Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε)
        · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (besselKernel_nonneg n (2 * (n + 1)) _)]
          have hy_mem : y₀ + √ε • u ∈ Metric.ball y₀ r₁ := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hsq_pos.le]
            exact (lt_div_iff₀' hsq_pos).mp (by simpa [Metric.mem_ball, dist_zero_right] using hu)
          have hnorm_ge : c * ‖u‖ ≤ ‖(√ε)⁻¹ • gChart (y₀ + √ε • u)‖ := by
            have h1 := hlower_g (y₀ + √ε • u) hy_mem
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsq_pos.le] at h1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
            calc c * ‖u‖ = (√ε)⁻¹ * (c * (√ε * ‖u‖)) := by field_simp [hsq_pos.ne']
              _ ≤ (√ε)⁻¹ * ‖gChart (y₀ + √ε • u)‖ :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsq_pos.le)
          have hb_le :
              besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart (y₀ + √ε • u)) ≤
                Cb * Real.exp (-c * ‖u‖) :=
            (hCb _).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith)) hCb_nn)
          calc besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart (y₀ + √ε • u)) *
                ‖fiberChartTrace eE x₀ f q (y₀ + √ε • u)‖
              ≤ (Cb * Real.exp (-c * ‖u‖)) * Mtr :=
                mul_le_mul hb_le (hMtr _ hy_mem) (norm_nonneg _) (by positivity)
            _ = (Cb * Mtr) * Real.exp (-c * ‖u‖) := by ring
        · rw [Set.indicator_of_notMem hu, norm_zero]; positivity
      · exact (integrable_exp_neg_mul_norm_coord (2 * n) hc_pos).const_mul (Cb * Mtr)
      · refine Filter.Eventually.of_forall fun u ↦ ?_
        have hsqrt_tend : Tendsto (fun ε : ℝ ↦ √ε) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
              (by simp))
            (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ Real.sqrt_pos.mpr hε)
        have hsqrt_zero : Tendsto (fun ε : ℝ ↦ √ε) (𝓝[>] 0) (𝓝 0) :=
          hsqrt_tend.mono_right nhdsWithin_le_nhds
        have hev_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            u ∈ Metric.ball (0 : CoordinateSpace (2 * n)) (r₁ / √ε) := by
          have hmul : Tendsto (fun ε : ℝ ↦ √ε * ‖u‖) (𝓝[>] 0) (𝓝 0) := by
            simpa using hsqrt_zero.mul_const ‖u‖
          filter_upwards [self_mem_nhdsWithin, hmul.eventually (gt_mem_nhds hr₁)] with ε hε hlt
          rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀' (Real.sqrt_pos.mpr hε)]
          exact hlt
        have hdir : Tendsto (fun ε : ℝ ↦ (√ε)⁻¹ • gChart (y₀ + √ε • u))
            (𝓝[>] 0) (𝓝 (A u)) := by
          have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • u) u (0 : ℝ) := by
            convert (hasDerivAt_const (0 : ℝ) y₀).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
              using 1
            · funext t; rfl
            · simp
          have hcomp : HasDerivAt (fun t : ℝ ↦ gChart (y₀ + t • u)) (A u) (0 : ℝ) := by
            have h0 : HasFDerivAt gChart A ((fun t : ℝ ↦ y₀ + t • u) (0 : ℝ)) := by
              simpa using hgChart_fderiv
            exact h0.comp_hasDerivAt (0 : ℝ) hline
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
          simp only [zero_add, zero_smul, add_zero, hgChart_y₀, sub_zero] at hslope
          exact hslope.comp (hsqrt_tend.mono_right (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht))
        have h1 : Tendsto (fun ε : ℝ ↦
            (besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart (y₀ + √ε • u)) : ℂ))
            (𝓝[>] 0) (𝓝 (besselKernel n (2 * (n + 1)) (A u) : ℂ)) :=
          (Complex.continuous_ofReal.comp
            (continuous_besselKernel n (2 * (n + 1)) hm_ge)).continuousAt.tendsto.comp hdir
        have h2 : Tendsto (fun ε : ℝ ↦ fiberChartTrace eE x₀ f q (y₀ + √ε • u))
            (𝓝[>] 0) (𝓝 (fiberChartTrace eE x₀ f q y₀)) := by
          have hcont_y₀ : ContinuousAt (fiberChartTrace eE x₀ f q) y₀ :=
            htr_cont.continuousAt
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
          have harg : Tendsto (fun ε : ℝ ↦ y₀ + √ε • u) (𝓝[>] 0) (𝓝 y₀) := by
            simpa using tendsto_const_nhds.add (hsqrt_zero.smul_const u)
          exact hcont_y₀.tendsto.comp harg
        refine (h1.mul h2).congr' ?_
        filter_upwards [hev_mem] with ε hmem
        simp [F, Set.indicator_of_mem hmem]
    refine hF_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hmain_rescale hε).symm
  -- Step 3: Combine `mainInt` limit with `O(ε²)` parametrix error on `chartPt '' ball y₀ r₁`.
  have hdiff_tendsto :
      Tendsto
        (fun ε : ℝ ↦ (if h : 0 < ε ∧ ε ≤ 1 then
          ∫ p in chartPt eE x₀ '' Metric.ball y₀ r₁,
            kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
          else 0) - mainInt ε)
        (𝓝[>] 0) (𝓝 0) := by
    have hvol_fin : volume (Metric.ball y₀ r₁) < ⊤ := measure_ball_lt_top
    have hlim0 : Tendsto (fun ε : ℝ ↦ (Cerr * volume.real (Metric.ball y₀ r₁)) * ε ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (Cerr * volume.real (Metric.ball y₀ r₁)) * ε ^ 2)
          (𝓝 0) (𝓝 ((Cerr * volume.real (Metric.ball y₀ r₁)) * (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.mul (tendsto_id.pow 2)
      simpa using h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hcond : 0 < ε ∧ ε ≤ 1 := ⟨hε0, hε1.le⟩
    simp only [dite_eq_left hcond]
    rw [setIntegral_dolbeaultMeasure_image_chartPt_of_flat eE x₀ hU_sub Metric.isOpen_ball
      hr₁_sub_U hflat]
    have hint_main : IntegrableOn
        (fun y ↦ (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
          fiberChartTrace eE x₀ f q y) (Metric.ball y₀ r₁) volume := by
      have hhg : ContinuousOn gChart (Metric.ball y₀ r₁) :=
        (hfChart_cd.continuousOn.mono hr₁_sub_U).sub continuousOn_id
      have hcont_b : ContinuousOn
          (fun y ↦ (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
            fiberChartTrace eE x₀ f q y) (Metric.ball y₀ r₁) := by
        have h1 : ContinuousOn (fun y ↦ (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ))
            (Metric.ball y₀ r₁) := by
          simp_rw [scaledBesselKernel_apply]
          exact Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.mul
              ((continuous_besselKernel n (2 * (n + 1)) hm_ge).comp_continuousOn
                (hhg.const_smul (√ε)⁻¹)))
        exact h1.mul (htr_cont.mono (Metric.ball_subset_ball (by linarith)))
      refine (integrableOn_const (C := ε⁻¹ ^ n * Cb * Mtr) hvol_fin.ne).mono'
        (hcont_b.aestronglyMeasurable Metric.isOpen_ball.measurableSet) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      rw [norm_mul, Complex.norm_real, scaledBesselKernel_apply,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hε0.le) n)
          (besselKernel_nonneg n (2 * (n + 1)) _))]
      have hb1 : besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart y) ≤ Cb := by
        have h := hCb ((√ε)⁻¹ • gChart y)
        have hexp : Real.exp (-‖(√ε)⁻¹ • gChart y‖) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _))
        exact h.trans (mul_le_of_le_one_right hCb_nn hexp)
      calc ε⁻¹ ^ n * besselKernel n (2 * (n + 1)) ((√ε)⁻¹ • gChart y) *
            ‖fiberChartTrace eE x₀ f q y‖
          ≤ (ε⁻¹ ^ n * Cb) * Mtr :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) (hMtr y hy)
              (norm_nonneg _) (by positivity)
        _ = ε⁻¹ ^ n * Cb * Mtr := by ring
    have hint_k : IntegrableOn
        (fun y ↦ kernelTraceIntegrand hJ hJf q ε hε0 hε1.le (chartPt eE x₀ y))
        (Metric.ball y₀ r₁) volume := by
      have hmeas_k : AEStronglyMeasurable
          (fun y ↦ kernelTraceIntegrand hJ hJf q ε hε0 hε1.le (chartPt eE x₀ y))
          (volume.restrict (Metric.ball y₀ r₁)) :=
        aestronglyMeasurable_comp_chartPt_of_flat eE x₀ hU_sub Metric.isOpen_ball hr₁_sub_U
          hvol_fin hflat
          (integrable_kernelTraceIntegrand hJ hf hJf q ε hε0 hε1.le).aestronglyMeasurable
      refine (hint_main.norm.add
        (integrableOn_const (C := Cerr * ε ^ 2) hvol_fin.ne)).mono' hmeas_k ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      calc ‖kernelTraceIntegrand hJ hJf q ε hε0 hε1.le (chartPt eE x₀ y)‖
          ≤ ‖(scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
              fiberChartTrace eE x₀ f q y‖ +
            ‖kernelTraceIntegrand hJ hJf q ε hε0 hε1.le (chartPt eE x₀ y) -
              (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
                fiberChartTrace eE x₀ f q y‖ := norm_le_insert' _ _
        _ ≤ _ + Cerr * ε ^ 2 := add_le_add le_rfl (hCerr ε hε0 hε1.le hy)
    rw [← integral_sub hint_k hint_main]
    calc ‖∫ y in Metric.ball y₀ r₁,
            (kernelTraceIntegrand hJ hJf q ε hε0 hε1.le (chartPt eE x₀ y) -
              (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
                fiberChartTrace eE x₀ f q y)‖
        ≤ ∫ y in Metric.ball y₀ r₁,
            ‖kernelTraceIntegrand hJ hJf q ε hε0 hε1.le (chartPt eE x₀ y) -
              (scaledBesselKernel n (2 * (n + 1)) ε (gChart y) : ℂ) *
                fiberChartTrace eE x₀ f q y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y in Metric.ball y₀ r₁, Cerr * ε ^ 2 :=
          setIntegral_mono_on (hint_k.sub hint_main).norm
            (integrableOn_const hvol_fin.ne) Metric.isOpen_ball.measurableSet
            fun y hy ↦ hCerr ε hε0 hε1.le hy
      _ = Cerr * volume.real (Metric.ball y₀ r₁) * ε ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]; ring
  have hsum := hdiff_tendsto.add hmain_tendsto
  simpa only [sub_add_cancel, zero_add] using hsum

end LocalRescaling

/-! ### Part 4: Global Assembly and Main Theorem Proof -/

section GlobalAssembly

/-- A finite sum of convergent `ℂ`-valued functions converges to the sum of their limits. -/
private theorem tendsto_finset_sum_complex {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Scalar Atiyah–Bott theorem on a Hermitian manifold flat near `Fix(f)`**:
combines the global resolvent trace formula, local fixed-point rescaling, off-diagonal Agmon
vanishing, the exterior-power conjugate trace bridge, and algebraic Woods Hole cancellation. -/
theorem atiyahBott_scalar_of_flatNearFix
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1)
    (V : M → Set M)
    (hV_open : ∀ x : {x // f x = x}, IsOpen (V x.1) ∧ x.1 ∈ V x.1)
    (hV_disj : ({x : M | f x = x}).PairwiseDisjoint V)
    (hg_flat : ∀ x : {x // f x = x}, ∀ p ∈ V x.1, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) p,
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x.1 p v₁ v₂) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q)) ∧
      holomorphicLefschetzNumber E f hf hJf =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJf) x.1))),
          (holomorphicFixedPointDet E f x)⁻¹ := by
  classical
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  refine ⟨fun q ↦ finiteDimensional_dolbeaultCohomology_zero hJ q, ?_⟩
  let fixSet := fixedPointFinset 𝓘(ℝ, E) hf.continuous
    (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
      ((isPseudoholomorphic_ofComplexManifold_iff.mp hJf) x.1))
  have hloc (x : {x // f x = x}) :=
    exists_radius_tendsto_setIntegral_kernelTraceIntegrand_fixedPt hJ eE hf hJf (hnd x)
      (hV_open x).1 (hV_open x).2 (hg_flat x)
  choose r₁ hr₁_pos _hr₁_D hr₁_subV hr₁_open hr₁_lim using hloc
  let B (x : {x // f x = x}) : Set M :=
    chartPt eE x.1 '' Metric.ball (chartMap eE x.1 x.1) (r₁ x)
  have hB_open (x : {x // f x = x}) : IsOpen (B x) := hr₁_open x
  have hB_meas (x : {x // f x = x}) : MeasurableSet (B x) := (hB_open x).measurableSet
  have hB_pair : (fixSet : Set {x // f x = x}).PairwiseDisjoint B := by
    intro x _ y _ hxy
    exact (hV_disj x.2 y.2 fun h ↦ hxy (Subtype.ext h)).mono (hr₁_subV x) (hr₁_subV y)
  let Uballs : Set M := ⋃ x ∈ fixSet, B x
  have hUballs_open : IsOpen Uballs := isOpen_biUnion fun x _ ↦ hB_open x
  let K : Set M := Uballsᶜ
  have hK_compact : IsCompact K := hUballs_open.isClosed_compl.isCompact
  have hK_no : ∀ p ∈ K, f p ≠ p := by
    intro p hp hfix
    let xp : {x // f x = x} := ⟨p, hfix⟩
    have hp_inB : p ∈ B xp :=
      ⟨chartMap eE p p, Metric.mem_ball_self (hr₁_pos xp),
        chartPt_chartMap eE p (mem_chart_source E p)⟩
    exact hp (Set.mem_biUnion (mem_fixedPointFinset _ _ _ _) hp_inB)
  have hq_lim (q : ℕ) :
      Tendsto
        (fun ε : ℝ ↦ if h : 0 < ε ∧ ε ≤ 1 then
          ∫ p : M, kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
        else 0)
        (𝓝[>] 0)
        (𝓝 (∑ x ∈ fixSet,
          fiberChartTrace eE x.1 f q (chartMap eE x.1 x.1) /
            ((localLefschetzDet 𝓘(ℝ, E) f x : ℝ) : ℂ))) := by
    have hsum_lim :
        Tendsto
          (fun ε : ℝ ↦
            (∑ x ∈ fixSet, if h : 0 < ε ∧ ε ≤ 1 then
              ∫ p in B x, kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
            else 0) +
            (if h : 0 < ε ∧ ε ≤ 1 then
              ∫ p in K, kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
            else 0))
          (𝓝[>] 0)
          (𝓝 ((∑ x ∈ fixSet,
            fiberChartTrace eE x.1 f q (chartMap eE x.1 x.1) /
              ((localLefschetzDet 𝓘(ℝ, E) f x : ℝ) : ℂ)) + 0)) :=
      (tendsto_finset_sum_complex fixSet fun x _ ↦ hr₁_lim x q).add
        (tendsto_setIntegral_kernelTraceIntegrand_zero_of_no_fixedPt hJ hf hJf q hK_compact hK_no)
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hcond : 0 < ε ∧ ε ≤ 1 := ⟨hε0, hε1.le⟩
    simp only [dite_eq_left hcond]
    have hint := integrable_kernelTraceIntegrand hJ hf hJf q ε hε0 hε1.le
    rw [← integral_add_compl hUballs_open.measurableSet hint]
    congr 1
    exact (MeasureTheory.integral_biUnion_finset fixSet (fun x _ ↦ hB_meas x) hB_pair
      (fun x _ ↦ hint.integrableOn)).symm
  have htot_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q *
            (if h : 0 < ε ∧ ε ≤ 1 then
              ∫ p : M, kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
            else 0))
        (𝓝[>] 0)
        (𝓝 (∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q *
          ∑ x ∈ fixSet,
            fiberChartTrace eE x.1 f q (chartMap eE x.1 x.1) /
              ((localLefschetzDet 𝓘(ℝ, E) f x : ℝ) : ℂ))) :=
    tendsto_finset_sum_complex _ fun q _ ↦ tendsto_const_nhds.mul (hq_lim q)
  have hconst_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∑ q ∈ Finset.range (Module.finrank ℂ E + 1), (-1 : ℂ) ^ q *
            (if h : 0 < ε ∧ ε ≤ 1 then
              ∫ p : M, kernelTraceIntegrand hJ hJf q ε h.1 h.2 p ∂(dolbeaultMeasure E M)
            else 0))
        (𝓝[>] 0) (𝓝 (holomorphicLefschetzNumber E f hf hJf)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hcond : 0 < ε ∧ ε ≤ 1 := ⟨hε0, hε1.le⟩
    simp only [dite_eq_left hcond]
    exact holomorphicLefschetzNumber_eq_sum_integral_kernelTraceIntegrand hJ hf hJf ε hε0 hε1.le
  rw [tendsto_nhds_unique hconst_lim htot_lim]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdiv_sum :
      (∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℂ) ^ q *
          (fiberChartTrace eE x.1 f q (chartMap eE x.1 x.1) /
            ((localLefschetzDet 𝓘(ℝ, E) f x : ℝ) : ℂ))) =
      (∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℂ) ^ q * fiberChartTrace eE x.1 f q (chartMap eE x.1 x.1)) /
        ((localLefschetzDet 𝓘(ℝ, E) f x : ℝ) : ℂ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_div_assoc]
  rw [hdiv_sum]
  let B_lin : TangentSpace 𝓘(ℂ, E) x.1 →ₗ[ℂ] TangentSpace 𝓘(ℂ, E) x.1 :=
    fixedPointDerivative 𝓘(ℂ, E) f x
  have hdet_eq : localLefschetzDet 𝓘(ℝ, E) f x =
      LinearMap.det ((LinearMap.id : TangentSpace 𝓘(ℂ, E) x.1 →ₗ[ℝ] _) -
        B_lin.restrictScalars ℝ) := by
    rw [localLefschetzDet_eq_normSq_holomorphicFixedPointDet E x
      ((isPseudoholomorphic_ofComplexManifold_iff.mp hJf) x.1),
      holomorphicFixedPointDet_def, det_id_sub_restrictScalars_real B_lin]
  have hfin_tan : Module.finrank ℂ (TangentSpace 𝓘(ℂ, E) x.1) = Module.finrank ℂ E := rfl
  rw [hdet_eq, ← hfin_tan, holomorphicFixedPointDet_def]
  have htr_sum :
      (∑ q ∈ Finset.range (Module.finrank ℂ (TangentSpace 𝓘(ℂ, E) x.1) + 1),
        (-1 : ℂ) ^ q * fiberChartTrace eE x.1 f q (chartMap eE x.1 x.1)) =
      ∑ q ∈ Finset.range (Module.finrank ℂ (TangentSpace 𝓘(ℂ, E) x.1) + 1),
        (-1 : ℂ) ^ q *
          starRingEnd ℂ (LinearMap.trace ℂ
            (⋀[ℂ]^q (Module.Dual ℂ (TangentSpace 𝓘(ℂ, E) x.1)))
            (exteriorPower.map q (Module.Dual.transpose B_lin))) :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [fiberChartTrace_fixedPt_eq_conj_trace_exteriorPower eE hJf x.2 q]
  rw [htr_sum]
  exact woodsHole_exteriorPower_cancellation B_lin
    (by simpa [holomorphicFixedPointDet_def, B_lin] using (hnd x).2)

/-- **Complete proof of the Atiyah–Bott–Woods Hole holomorphic Lefschetz fixed-point theorem**
(exact signature of `TauCeti.atiyahBott_holomorphic_lefschetz_fixedPoint`). -/
theorem atiyahBott_holomorphic_lefschetz_fixedPoint_proof
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ, E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (L : F →L[ℂ] F)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateHolomorphicFixedPt E f x.1) :
    (∀ q, FiniteDimensional ℂ (dolbeaultCohomology E M F 0 q)) ∧
      holomorphicLefschetzNumberCoeff E f hf hJ L =
        ∑ x ∈
          (let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
          fixedPointFinset 𝓘(ℝ, E) hf.continuous
            (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
              ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))),
          LinearMap.trace ℂ F L.toLinearMap / holomorphicFixedPointDet E f x := by
  refine atiyahBott_of_scalar f hf hJ L hnd ?_
  by_cases hemp : IsEmpty M
  · exact atiyahBott_scalar_of_isEmpty f hf hJ hnd
  by_cases hdim : Module.finrank ℂ E = 0
  · exact atiyahBott_scalar_of_finrank_zero hdim f hf hJ hnd
  -- Construct a smooth `J`-invariant Hermitian metric flat near every fixed point of `f`.
  classical
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ((Module.finBasis ℂ E).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm).toContinuousLinearEquiv
  let fixSet := fixedPointFinset 𝓘(ℝ, E) hf.continuous
    (fun x ↦ (hnd x).isNondegenerateFixedPt_real E
      ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ) x.1))
  let S : Finset M := fixSet.image Subtype.val
  have hS : ∀ x ∈ S, f x = x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  obtain ⟨g, rIn, rOut, hgJ, hr_pos, _hr_tgt, hB_disj, _hf_map, hg_flat⟩ :=
    exists_flatNearFix_hermitianMetric eE f hf.continuous S hS
  refine atiyahBott_scalar_of_withMetric g f hf hJ hnd ?_
  let _ : IsManifold 𝓘(ℂ, E) ∞ (WithMetric g) := withMetricIsManifoldComplex g
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let f' : WithMetric g → WithMetric g := fun p ↦ WithMetric.toWithMetric g (f p.ofWithMetric)
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f' :=
    WithMetric.contMDiff_toWithMetric.comp (hf.comp WithMetric.contMDiff_ofWithMetric)
  have hJ' : IsPseudoholomorphic (ofComplexManifold E (WithMetric g))
      (ofComplexManifold E (WithMetric g)) f' :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((withMetric_mdifferentiable_toWithMetric_complex g).comp
        ((isPseudoholomorphic_ofComplexManifold_iff.mp hJ).comp
          (withMetric_mdifferentiable_ofWithMetric_complex g)))
  have hnd' : ∀ x : {x // f' x = x}, IsNondegenerateHolomorphicFixedPt E f' x.1 := by
    intro ⟨x, hx⟩
    refine ⟨hx, ?_⟩
    rw [withMetric_holomorphicFixedPointDet g f hf hJ x hx]
    exact (hnd ⟨x.ofWithMetric, congrArg WithMetric.ofWithMetric hx⟩).2
  have hfix_memS (x : {x // f' x = x}) : x.1.ofWithMetric ∈ S := by
    refine Finset.mem_image.mpr ⟨⟨x.1.ofWithMetric, congrArg WithMetric.ofWithMetric x.2⟩,
      mem_fixedPointFinset _ _ _ _, rfl⟩
  let V : WithMetric g → Set (WithMetric g) := fun p ↦
    WithMetric.ofWithMetric ⁻¹' holoChartBall eE p.ofWithMetric (3 * rOut p.ofWithMetric)
  have hJ_wm (p : WithMetric g) (v w : TangentSpace 𝓘(ℝ, E) p) :
      ⟪(ofComplexManifold E (WithMetric g)).toEndomorphism p v,
        (ofComplexManifold E (WithMetric g)).toEndomorphism p w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [WithMetric.inner_def, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]
    let v' : TangentSpace 𝓘(ℝ, E) p.ofWithMetric := v
    let w' : TangentSpace 𝓘(ℝ, E) p.ofWithMetric := w
    have hJeq (u : TangentSpace 𝓘(ℝ, E) p) :
        ((ofComplexManifold E (WithMetric g)).toEndomorphism p u : E) =
          ((ofComplexManifold E M).toEndomorphism p.ofWithMetric
            (u : TangentSpace 𝓘(ℝ, E) p.ofWithMetric) : E) :=
      (ofComplexManifold_apply (E := E) p u).trans
        (ofComplexManifold_apply (E := E) p.ofWithMetric u).symm
    change g.inner p.ofWithMetric
        ((ofComplexManifold E (WithMetric g)).toEndomorphism p v : E)
        ((ofComplexManifold E (WithMetric g)).toEndomorphism p w : E) =
      g.inner p.ofWithMetric v' w'
    rw [hJeq v, hJeq w]
    exact hgJ p.ofWithMetric v' w'
  have hV_open (x : {x // f' x = x}) : IsOpen (V x.1) ∧ x.1 ∈ V x.1 := by
    have hr := hr_pos x.1.ofWithMetric (hfix_memS x)
    refine ⟨(isOpen_holoChartBall eE x.1.ofWithMetric _).preimage
      WithMetric.continuous_ofWithMetric,
      mem_holoChartBall_self eE x.1.ofWithMetric (by linarith)⟩
  have hV_disj : ({p : WithMetric g | f' p = p}).PairwiseDisjoint V := by
    intro x hx y hy hxy
    have hx' : x.ofWithMetric ∈ (S : Set M) := Finset.mem_coe.mpr (hfix_memS ⟨x, hx⟩)
    have hy' : y.ofWithMetric ∈ (S : Set M) := Finset.mem_coe.mpr (hfix_memS ⟨y, hy⟩)
    have hne' : x.ofWithMetric ≠ y.ofWithMetric :=
      fun h ↦ hxy (WithMetric.ofWithMetric_injective h)
    have hrx := hr_pos x.ofWithMetric (Finset.mem_coe.mp hx')
    have hry := hr_pos y.ofWithMetric (Finset.mem_coe.mp hy')
    have hd := (hB_disj hx' hy' hne').mono
      (holoChartBall_mono eE x.ofWithMetric (r₁ := 3 * rOut x.ofWithMetric) (by linarith))
      (holoChartBall_mono eE y.ofWithMetric (r₁ := 3 * rOut y.ofWithMetric) (by linarith))
    exact hd.preimage WithMetric.ofWithMetric
  have hg_flat_wm (x : {x // f' x = x}) (p : WithMetric g) (hp : p ∈ V x.1)
      (v₁ v₂ : TangentSpace 𝓘(ℝ, E) p) :
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x.1 p v₁ v₂ := by
    let v₁' : TangentSpace 𝓘(ℝ, E) p.ofWithMetric := v₁
    let v₂' : TangentSpace 𝓘(ℝ, E) p.ofWithMetric := v₂
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]
    change g.inner p.ofWithMetric v₁' v₂' = localFlatChartForm eE x.1 p v₁ v₂
    have h1 : g.inner p.ofWithMetric v₁' v₂' =
        localFlatChartForm eE x.1.ofWithMetric p.ofWithMetric v₁' v₂' :=
      congrArg (fun B ↦ B v₁' v₂') (hg_flat x.1.ofWithMetric (hfix_memS x) p.ofWithMetric hp)
    rw [h1, localFlatChartForm_apply, localFlatChartForm_apply]
    have hp_src' : p.ofWithMetric ∈ (chartAt E x.1.ofWithMetric).source :=
      holoChartBall_subset_source eE x.1.ofWithMetric _ hp
    have hp_base : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1).baseSet :=
      (WithMetric.mem_chartAt_source_iff x.1 p).mpr hp_src'
    have hp_base' : p.ofWithMetric ∈
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1.ofWithMetric).baseSet := hp_src'
    have htriv (v : TangentSpace 𝓘(ℝ, E) p) (v' : TangentSpace 𝓘(ℝ, E) p.ofWithMetric)
        (hv : (v : TangentSpace 𝓘(ℝ, E) p.ofWithMetric) = v') :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1.ofWithMetric).continuousLinearMapAt ℝ
          p.ofWithMetric v' =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1).continuousLinearMapAt ℝ p v := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hp_base',
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hp_base, ← hv]
      exact (WithMetric.trivializationAt_apply_snd x.1 p v).symm
    rw [htriv v₁ v₁' rfl, htriv v₂ v₂' rfl]
  exact atiyahBott_scalar_of_flatNearFix hJ_wm eE f' hf' hJ' hnd' V hV_open hV_disj hg_flat_wm

end GlobalAssembly

end TauCeti
