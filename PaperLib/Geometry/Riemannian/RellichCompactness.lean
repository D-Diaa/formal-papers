module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1

import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Regular
import PaperLib.Geometry.Riemannian.LaplaceBeltramiSpectrum
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Rellich–Kondrachov Compactness and Density on Compact Riemannian Manifolds

This module proves unconditionally under standard Lean axioms that on a nonempty compact smooth
boundaryless Riemannian manifold $(M, g)$ of positive dimension:

1. The Sobolev embedding `SobolevH1.toLp : SobolevH1 I M →L[ℝ] Lp ℝ 2 (riemannianVolume I M)` has
   dense range.
2. The Sobolev embedding `SobolevH1.toLp` is a compact linear operator (Rellich–Kondrachov theorem
   on compact Riemannian manifolds), assembled from local chart compactness via a smooth partition
   of unity.
3. The Hilbert space `Lp ℝ 2 (riemannianVolume I M)` is infinite-dimensional.

## Main results

* `PaperLib.Riemannian.denseRange_sobolevH1_toLp`: density of `H¹(M)` inside `L²(M, dV)`.
* `PaperLib.Riemannian.isCompactOperator_sobolevH1_toLp`: compactness of the embedding
  `SobolevH1.toLp : H¹(M) →L[ℝ] L²(M, dV)`.
* `PaperLib.Riemannian.not_finiteDimensional_L2_riemannianVolume`: infinite-dimensionality of
  `L²(M, dV)` for positive-dimensional compact Riemannian manifolds.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Vol. 115, Academic
  Press, Orlando, FL, 1984, Chapter I and Chapter III, ISBN 978-0-12-170640-3.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer Monographs in Mathematics,
  Springer, Berlin, 1998, Chapter 2, ISBN 978-3-540-60752-6.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.Riemannian

private abbrev RellichModelEuclid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def rellichBasisAlignEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] RellichModelEuclid E :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma map_rellichBasisAlignEquiv_addHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map (rellichBasisAlignEquiv E) (Module.finBasis ℝ E).addHaar =
      (volume : Measure (RellichModelEuclid E)) := by
  have hmap : (Module.finBasis ℝ E).map (rellichBasisAlignEquiv E).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis := by
    ext k
    simp [rellichBasisAlignEquiv]
  rw [Module.Basis.map_addHaar, hmap, OrthonormalBasis.addHaar_eq_volume]

section RellichCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Density of `SobolevH1.toLp : H¹(M) →L[ℝ] L²(M, dV)` on a nonempty compact smooth Riemannian
manifold. -/
theorem denseRange_sobolevH1_toLp
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    DenseRange (SobolevH1.toLp (I := I) (M := M)) := by
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have _ : (riemannianVolume I M).WeaklyRegular :=
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace
      (riemannianVolume I M)).weaklyRegular_of_finite (riemannianVolume I M)
  have hC_dense : DenseRange (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ :
      C(M, ℝ) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) ℝ (by norm_num)
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hC_dense f (ε / 2) (half_pos hε)
  set V := riemannianTotalVolume I M
  have hV_pos : 0 < V := riemannianTotalVolume_pos (I := I) (M := M)
  set δ := ε / (2 * (Real.sqrt V + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨u, hu_dist, -⟩ :=
    g.continuous.exists_contMDiff_approx (I := I) (⊤ : ℕ∞) continuous_const (fun _ ↦ hδ_pos)
  refine ⟨SobolevH1.ofSmooth u, ?_⟩
  have hdiff_le : dist f (SobolevH1.toLp (SobolevH1.ofSmooth u)) ≤
      dist f (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ g) +
        dist (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ g)
          (SobolevH1.toLp (SobolevH1.ofSmooth u)) := dist_triangle _ _ _
  have hdist_ug :
      dist (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ g)
        (SobolevH1.toLp (SobolevH1.ofSmooth u)) < ε / 2 := by
    rw [SobolevH1.toLp_ofSmooth, dist_eq_norm, ← map_sub]
    have hsq : ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (g - (u : C(M, ℝ)))‖ ^ 2 ≤
        δ ^ 2 * V := by
      rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
      simp only [conj_trivial, ContinuousMap.coe_sub, Pi.sub_apply, ← sq]
      calc ∫ x, (g x - u x) ^ 2 ∂riemannianVolume I M
          ≤ ∫ _ : M, δ ^ 2 ∂riemannianVolume I M := by
            refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
              (integrable_const _) (ae_of_all _ fun x ↦ ?_)
            have hdx : |g x - u x| < δ := by
              rw [← Real.dist_eq, dist_comm]
              exact hu_dist x
            nlinarith [sq_abs (g x - u x), abs_nonneg (g x - u x)]
        _ = δ ^ 2 * V := integral_const_riemannianVolume _
    have hnorm_le : ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (g - (u : C(M, ℝ)))‖ ≤
        δ * Real.sqrt V := by
      have h1 : ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ (g - (u : C(M, ℝ)))‖ ≤
          Real.sqrt (δ ^ 2 * V) := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le] at h1
    have hstrict : δ * Real.sqrt V < ε / 2 := by
      have hden : 0 < Real.sqrt V + 1 := by positivity
      have hlt : Real.sqrt V < Real.sqrt V + 1 := by linarith
      calc δ * Real.sqrt V < δ * (Real.sqrt V + 1) := mul_lt_mul_of_pos_left hlt hδ_pos
        _ = ε / 2 := by
            dsimp only [δ]
            field_simp [hden.ne']
    exact hnorm_le.trans_lt hstrict
  linarith

omit [I.Boundaryless] [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pushforward measure bound on a small aligned coordinate ball `V = ball (L (φ p)) r` where
`ρ ≤ 2 ρ p`. -/
private lemma map_restrict_le_smul_volume_ball
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {r₁ : ℝ} (hr₁t : ball (extChartAt I p p) r₁ ⊆ (extChartAt I p).target)
    (hr₁_ball : ∀ y ∈ ball (extChartAt I p p) r₁,
      chartVolumeDensity (I := I) p ((extChartAt I p).symm y) ∈
        Ioo (chartVolumeDensity (I := I) p p / 2) (2 * chartVolumeDensity (I := I) p p))
    (V : Opens (RellichModelEuclid E))
    (hV_ball : ∀ y ∈ (V : Set (RellichModelEuclid E)),
      (rellichBasisAlignEquiv E).symm y ∈ ball (extChartAt I p p) r₁)
    (U : Set M)
    (hU_eq : U = (extChartAt I p).source ∩
      (extChartAt I p) ⁻¹' ((rellichBasisAlignEquiv E).symm '' (V : Set (RellichModelEuclid E))))
    (hU_open : IsOpen U) (ψ : M → RellichModelEuclid E) (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ x ∈ U, ψ x = rellichBasisAlignEquiv E (extChartAt I p x)) :
    ((riemannianVolume I M).restrict U).map ψ ≤
      ENNReal.ofReal (2 * chartVolumeDensity (I := I) p p) •
        ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set L := rellichBasisAlignEquiv E
  set φ := extChartAt I p
  set dV := riemannianVolume I M
  set ρ := chartVolumeDensity (I := I) p
  have hLV_open : IsOpen (L.symm '' (V : Set (RellichModelEuclid E))) :=
    L.symm.toHomeomorph.isOpenMap _ V.isOpen
  have hLV_sub_t : L.symm '' (V : Set (RellichModelEuclid E)) ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩; exact hr₁t (hV_ball y hy)
  have hmp_L : MeasurePreserving L (Module.finBasis ℝ E).addHaar
      (volume : Measure (RellichModelEuclid E)) :=
    ⟨L.continuous.measurable, map_rellichBasisAlignEquiv_addHaar⟩
  have hpre_V : L ⁻¹' (V : Set (RellichModelEuclid E)) =
      L.symm '' (V : Set (RellichModelEuclid E)) := by
    ext z; constructor
    · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩; simpa [L.apply_symm_apply] using hy
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hψ_meas hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one (hψ_meas hs), ← lintegral_indicator_one hs]
  have hLHS : ∫⁻ x in U, (ψ ⁻¹' s).indicator 1 x ∂dV =
      ∫⁻ x in U, s.indicator 1 (L (φ x)) ∂dV := by
    refine setLIntegral_congr_fun hU_open.measurableSet fun x hx ↦ ?_
    by_cases hmem : L (φ x) ∈ s
    · have hmem' : x ∈ ψ ⁻¹' s := by rw [mem_preimage, hψ_eq x hx]; exact hmem
      simp [indicator_of_mem hmem, indicator_of_mem hmem']
    · have hmem' : x ∉ ψ ⁻¹' s := by rw [mem_preimage, hψ_eq x hx]; exact hmem
      simp [indicator_of_notMem hmem, indicator_of_notMem hmem']
  rw [hLHS, hU_eq, setLIntegral_riemannianVolume_inter_preimage p hLV_open hLV_sub_t]
  have hbound : ∫⁻ z in L.symm '' (V : Set (RellichModelEuclid E)),
        ENNReal.ofReal (ρ (φ.symm z)) * s.indicator 1 (L (φ (φ.symm z)))
          ∂(Module.finBasis ℝ E).addHaar ≤
      ENNReal.ofReal (2 * ρ p) *
        ∫⁻ z in L ⁻¹' (V : Set (RellichModelEuclid E)), s.indicator 1 (L z)
          ∂(Module.finBasis ℝ E).addHaar := by
    rw [hpre_V, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hLV_open.measurableSet fun z hz ↦ ?_
    rcases hz with ⟨y, hy, rfl⟩
    have hzt : L.symm y ∈ φ.target := hr₁t (hV_ball y hy)
    rw [φ.right_inv hzt]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (hr₁_ball (L.symm y) (hV_ball y hy)).2.le) zero_le
  refine hbound.trans_eq ?_
  congr 1
  have hsub : MeasurePreserving L
      ((Module.finBasis ℝ E).addHaar.restrict (L ⁻¹' (V : Set (RellichModelEuclid E))))
      ((volume : Measure (RellichModelEuclid E)).restrict (V : Set (RellichModelEuclid E))) :=
    hmp_L.restrict_preimage V.isOpen.measurableSet
  exact hsub.lintegral_comp_emb L.toHomeomorph.measurableEmbedding (s.indicator 1)

omit [I.Boundaryless] [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Injectivity of the chart pullback `Lp ℝ 2 (volume.restrict V) →L[ℝ] Lp ℝ 2 dV` on a ball where
the chart volume density is bounded below by `ρ p / 2`. -/
private lemma compOfMapLeSmul_chart_injective
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {r₁ : ℝ} (hr₁t : ball (extChartAt I p p) r₁ ⊆ (extChartAt I p).target)
    (hr₁_lb : ∀ y ∈ ball (extChartAt I p p) r₁,
      chartVolumeDensity (I := I) p p / 2 < chartVolumeDensity (I := I) p ((extChartAt I p).symm y))
    (V : Opens (RellichModelEuclid E))
    (hV_ball : ∀ y ∈ (V : Set (RellichModelEuclid E)),
      (rellichBasisAlignEquiv E).symm y ∈ ball (extChartAt I p p) r₁)
    (U : Set M)
    (hU_eq : U = (extChartAt I p).source ∩
      (extChartAt I p) ⁻¹' ((rellichBasisAlignEquiv E).symm '' (V : Set (RellichModelEuclid E))))
    (hU_open : IsOpen U) (ψ : M → RellichModelEuclid E) (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ x ∈ U, ψ x = rellichBasisAlignEquiv E (extChartAt I p x))
    (hmap_ψ : ((riemannianVolume I M).restrict U).map ψ ≤
      ENNReal.ofReal (2 * chartVolumeDensity (I := I) p p) •
        ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _))) :
    Function.Injective (Lp.compOfMapLeSmul ℝ hψ_meas ENNReal.ofReal_ne_top hmap_ψ :
      Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) →L[ℝ]
        Lp ℝ 2 ((riemannianVolume I M).restrict U)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set L := rellichBasisAlignEquiv E
  set φ := extChartAt I p
  set dV := riemannianVolume I M
  set ρ := chartVolumeDensity (I := I) p
  set Q := (Lp.compOfMapLeSmul ℝ hψ_meas ENNReal.ofReal_ne_top hmap_ψ :
    Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) →L[ℝ]
      Lp ℝ 2 (dV.restrict U))
  have hρp_pos : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hLV_open : IsOpen (L.symm '' (V : Set (RellichModelEuclid E))) :=
    L.symm.toHomeomorph.isOpenMap _ V.isOpen
  have hLV_sub_t : L.symm '' (V : Set (RellichModelEuclid E)) ⊆ φ.target := by
    rintro _ ⟨y, hy, rfl⟩; exact hr₁t (hV_ball y hy)
  rw [injective_iff_map_eq_zero]
  intro f hQf_zero
  have hae_U : ∀ᵐ x ∂dV.restrict U, f (L (φ x)) = 0 := by
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hψ_meas ENNReal.ofReal_ne_top hmap_ψ f,
      Lp.coeFn_zero ℝ 2 (dV.restrict U), ae_restrict_mem hU_open.measurableSet] with x h1 h2 hx
    rw [hQf_zero, h2, Pi.zero_apply, Function.comp_apply, hψ_eq x hx] at h1
    exact h1.symm
  have hlint_zero : ∫⁻ x in U, ‖f (L (φ x))‖ₑ ∂dV = 0 := by
    refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
    · exact (Lp.aestronglyMeasurable (Q f)).eNorm.congr (by
        filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hψ_meas ENNReal.ofReal_ne_top hmap_ψ f,
          ae_restrict_mem hU_open.measurableSet] with x h1 hx
        rw [h1, Function.comp_apply, hψ_eq x hx])
    · filter_upwards [hae_U] with x hx
      simp [hx]
  rw [hU_eq, setLIntegral_riemannianVolume_inter_preimage p hLV_open hLV_sub_t] at hlint_zero
  have hm_pos : 0 < ρ p / 2 := half_pos hρp_pos
  have hmp_L : MeasurePreserving L (Module.finBasis ℝ E).addHaar
      (volume : Measure (RellichModelEuclid E)) :=
    ⟨L.continuous.measurable, map_rellichBasisAlignEquiv_addHaar⟩
  have hpre_V : L ⁻¹' (V : Set (RellichModelEuclid E)) =
      L.symm '' (V : Set (RellichModelEuclid E)) := by
    ext z; constructor
    · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩; simpa [L.apply_symm_apply] using hy
  have hlint_V_zero : ∫⁻ y in (V : Set (RellichModelEuclid E)), ‖f y‖ₑ ∂volume = 0 := by
    have hle : ENNReal.ofReal (ρ p / 2) *
        ∫⁻ y in (V : Set (RellichModelEuclid E)), ‖f y‖ₑ ∂volume ≤ 0 := by
      rw [← hlint_zero]
      have hstep : ∫⁻ y in (V : Set (RellichModelEuclid E)), ‖f y‖ₑ ∂volume =
          ∫⁻ z in L.symm '' (V : Set (RellichModelEuclid E)), ‖f (L z)‖ₑ
            ∂(Module.finBasis ℝ E).addHaar := by
        rw [← hpre_V]
        have hsub : MeasurePreserving L
            ((Module.finBasis ℝ E).addHaar.restrict (L ⁻¹' (V : Set (RellichModelEuclid E))))
            ((volume : Measure (RellichModelEuclid E)).restrict (V : Set (RellichModelEuclid E))) :=
          hmp_L.restrict_preimage V.isOpen.measurableSet
        exact (hsub.lintegral_comp_emb L.toHomeomorph.measurableEmbedding (fun y ↦ ‖f y‖ₑ)).symm
      rw [hstep, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hLV_open.measurableSet fun z hz ↦ ?_
      rcases hz with ⟨y, hy, rfl⟩
      have hzt : L.symm y ∈ φ.target := hr₁t (hV_ball y hy)
      have hrinv : φ (φ.symm (L.symm y)) = L.symm y := φ.right_inv hzt
      rw [hrinv]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hr₁_lb (L.symm y) (hV_ball y hy)).le) zero_le
    have hm_ne : ENNReal.ofReal (ρ p / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
    rcases mul_eq_zero.mp (le_antisymm hle zero_le) with h0 | h0
    · exact absurd h0 hm_ne
    · exact h0
  have hf_ae0 : (f : RellichModelEuclid E → ℝ) =ᵐ[
      (volume : Measure (RellichModelEuclid E)).restrict (V : Set _)] 0 := by
    have hmeas := (Lp.aestronglyMeasurable f).eNorm
    have h0 := (lintegral_eq_zero_iff' hmeas).mp hlint_V_zero
    filter_upwards [h0] with y hy
    simpa using hy
  exact Lp.ext (hf_ae0.trans (Lp.coeFn_zero ℝ 2 _).symm)

omit [T2Space M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Local chart pullback from `Lp ℝ 2 (volume.restrict V)` to `Lp ℝ 2 dV` together with the compact
localized Sobolev embedding `K : H¹(M) →L[ℝ] L²(M, dV)`. -/
private lemma exists_local_chart_compact_and_pullback
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (p : M) :
    ∃ (U : Set M) (_ : IsOpen U) (_ : p ∈ U)
      (V : Opens (RellichModelEuclid E)) (_ : rellichBasisAlignEquiv E (extChartAt I p p) ∈ V)
      (K : SobolevH1 I M →L[ℝ] Lp ℝ 2 (riemannianVolume I M))
      (J_in : Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) →L[ℝ]
        Lp ℝ 2 (riemannianVolume I M)),
      IsCompactOperator K ∧
      Function.Injective J_in ∧
      ∀ w : SobolevH1 I M, K w =ᵐ[riemannianVolume I M] U.indicator (SobolevH1.toLp w) := by
  set φ := extChartAt I p
  set L := rellichBasisAlignEquiv E
  set dV := riemannianVolume I M
  set ρ := chartVolumeDensity (I := I) p
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨Ω, hΩ_mem, -, T, -, hT_val⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨_, _, r₁, hr₁, hr₁t, hr₁_ball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
  have hmem_nhds : (Ω : Set (RellichModelEuclid E)) ∩ L.symm ⁻¹' ball (φ p) r₁ ∈ 𝓝 (L (φ p)) := by
    refine Filter.inter_mem (Ω.isOpen.mem_nhds hΩ_mem)
      ((isOpen_ball.preimage L.symm.continuous).mem_nhds ?_)
    rw [mem_preimage, L.symm_apply_apply]
    exact mem_ball_self hr₁
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem_nhds
  set V : Opens (RellichModelEuclid E) := ⟨ball (L (φ p)) r, isOpen_ball⟩
  have hV_mem : L (φ p) ∈ V := mem_ball_self hr_pos
  have hclV_sub_cb : closure (V : Set (RellichModelEuclid E)) ⊆ closedBall (L (φ p)) r :=
    closure_ball_subset_closedBall
  have hVc : IsCompact (closure (V : Set (RellichModelEuclid E))) :=
    (isCompact_closedBall (L (φ p)) r).of_isClosed_subset isClosed_closure hclV_sub_cb
  have hclVΩ : closure (V : Set (RellichModelEuclid E)) ⊆ (Ω : Set (RellichModelEuclid E)) :=
    fun y hy ↦ (hr_sub (hclV_sub_cb hy)).1
  have hVΩ : V ≤ Ω := subset_closure.trans hclVΩ
  have hV_ball : ∀ y ∈ (V : Set (RellichModelEuclid E)), L.symm y ∈ ball (φ p) r₁ :=
    fun y hy ↦ (hr_sub (ball_subset_closedBall hy)).2
  have hLV_open : IsOpen (L.symm '' (V : Set (RellichModelEuclid E))) :=
    L.symm.toHomeomorph.isOpenMap _ V.isOpen
  set U : Set M := φ.source ∩ φ ⁻¹' (L.symm '' (V : Set (RellichModelEuclid E)))
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p hLV_open
  have hpU : p ∈ U :=
    ⟨mem_extChartAt_source p, ⟨L (φ p), hV_mem, L.symm_apply_apply (φ p)⟩⟩
  classical
  let ψ : M → RellichModelEuclid E := U.piecewise (fun x ↦ L (φ x)) (fun _ ↦ L (φ p))
  have hψ_meas : Measurable ψ :=
    ContinuousOn.measurable_piecewise
      (L.continuous.comp_continuousOn ((continuousOn_extChartAt p).mono inter_subset_left))
      continuousOn_const hU_open.measurableSet
  have hmap_ψ : (dV.restrict U).map ψ ≤
      ENNReal.ofReal (2 * ρ p) • ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) :=
    map_restrict_le_smul_volume_ball p hr₁t (fun y hy ↦ (hr₁_ball y hy).2) V hV_ball U rfl
      hU_open ψ hψ_meas fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  let Q : Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) →L[ℝ]
      Lp ℝ 2 (dV.restrict U) :=
    Lp.compOfMapLeSmul ℝ hψ_meas ENNReal.ofReal_ne_top hmap_ψ
  let E_U : Lp ℝ 2 (dV.restrict U) →L[ℝ] Lp ℝ 2 dV :=
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (Measure.restrict_univ (μ := dV))).toLinearIsometry.toContinuousLinearMap.comp
      (extendByZeroLpₗᵢ ℝ dV hU_open.measurableSet.nullMeasurableSet
        (subset_univ U)).toContinuousLinearMap
  let J_in : Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) →L[ℝ]
      Lp ℝ 2 dV := E_U.comp Q
  let K_loc : SobolevH1 I M →L[ℝ]
      Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _)) :=
    ((W1p.valueL (mu := volume) (Omega := V) (p := 2)).comp (W1p.restrictL hVΩ)).comp T
  have hK_loc : IsCompactOperator K_loc :=
    (W1p.isCompactOperator_valueL_restrictL hVc hclVΩ).comp_clm T
  let K : SobolevH1 I M →L[ℝ] Lp ℝ 2 dV := J_in.comp K_loc
  have hK_compact : IsCompactOperator K := hK_loc.clm_comp J_in
  have hK_ae : ∀ w : SobolevH1 I M, K w =ᵐ[dV] U.indicator (SobolevH1.toLp w) := by
    intro w
    have hKloc_ae : K_loc w =ᵐ[(volume : Measure (RellichModelEuclid E)).restrict (V : Set _)]
        fun y ↦ SobolevH1.toLp w (φ.symm (L.symm y)) := by
      have h1 := W1p.value_restrictL_ae hVΩ (T w)
      have h2 := ae_restrict_of_ae_restrict_of_subset hVΩ (hT_val w)
      have hK_eq : K_loc w = W1p.value (W1p.restrictL hVΩ (T w)) :=
        W1p.valueL_apply (W1p.restrictL hVΩ (T w))
      rw [hK_eq]
      exact h1.trans h2
    have hQ_ae : Q (K_loc w) =ᵐ[dV.restrict U] (SobolevH1.toLp w : M → ℝ) := by
      filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hψ_meas ENNReal.ofReal_ne_top hmap_ψ
          (K_loc w),
        (QuasiMeasurePreserving.of_map_le_smul hψ_meas hmap_ψ).ae_eq_comp hKloc_ae,
        ae_restrict_mem hU_open.measurableSet] with x h1 h2 hx
      simp only [Function.comp_apply] at h1 h2
      have hψx : ψ x = L (φ x) := piecewise_eq_of_mem _ _ _ hx
      rw [h1, h2, hψx, L.symm_apply_apply, φ.left_inv hx.1]
    have hE_ae : (J_in (K_loc w) : M → ℝ) =ᵐ[dV] U.indicator (Q (K_loc w) : M → ℝ) := by
      have h1 : ∀ x, (J_in (K_loc w) : M → ℝ) x =
          (extendByZeroLpₗᵢ ℝ dV hU_open.measurableSet.nullMeasurableSet (subset_univ U)
            (Q (K_loc w)) : M → ℝ) x := fun x ↦ by
        change (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (Measure.restrict_univ (μ := dV))
          (extendByZeroLpₗᵢ ℝ dV hU_open.measurableSet.nullMeasurableSet (subset_univ U)
            (Q (K_loc w))) : M → ℝ) x = _
        exact coeFn_castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := dV)) _ x
      have h2 := coeFn_extendByZeroLpₗᵢ ℝ hU_open.measurableSet.nullMeasurableSet
        (subset_univ U) (Q (K_loc w))
      have h2' : (extendByZeroLpₗᵢ ℝ dV hU_open.measurableSet.nullMeasurableSet (subset_univ U)
          (Q (K_loc w)) : M → ℝ) =ᵐ[dV] U.indicator (Q (K_loc w) : M → ℝ) := by
        filter_upwards [(ae_restrict_iff' MeasurableSet.univ).mp h2] with x hx
        exact hx (mem_univ x)
      filter_upwards [h2'] with x hx
      rw [h1 x, hx]
    have hind_ae : U.indicator (Q (K_loc w) : M → ℝ) =ᵐ[dV]
        U.indicator (SobolevH1.toLp w : M → ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hU_open.measurableSet] at hQ_ae
      filter_upwards [hQ_ae] with x hx
      by_cases hmem : x ∈ U
      · simp [indicator_of_mem hmem, hx hmem]
      · simp [indicator_of_notMem hmem]
    exact hE_ae.trans hind_ae
  have hQ_inj : Function.Injective Q :=
    compOfMapLeSmul_chart_injective p hr₁t (fun y hy ↦ (hr₁_ball y hy).2.1) V hV_ball U rfl
      hU_open ψ hψ_meas (fun x hx ↦ piecewise_eq_of_mem _ _ _ hx) hmap_ψ
  have hEU_inj : Function.Injective E_U := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hnorm : ‖g‖ = 0 := by
      have h1 : ‖E_U g‖ = ‖g‖ := by
        change ‖castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (Measure.restrict_univ (μ := dV))
          (extendByZeroLpₗᵢ ℝ dV hU_open.measurableSet.nullMeasurableSet
            (subset_univ U) g)‖ = ‖g‖
        rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
      rw [← h1, hg, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hJin_inj : Function.Injective J_in := hEU_inj.comp hQ_inj
  exact ⟨U, hU_open, hpU, V, hV_mem, K, J_in, hK_compact, hJin_inj, hK_ae⟩

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Rellich–Kondrachov compactness on compact Riemannian manifolds**: the Sobolev embedding
`SobolevH1.toLp : H¹(M) →L[ℝ] L²(M, dV)` is a compact linear operator. -/
theorem isCompactOperator_sobolevH1_toLp
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    IsCompactOperator (SobolevH1.toLp (I := I) (M := M)) := by
  classical
  set dV := riemannianVolume I M
  choose U hU_open hpU V hV_mem K J_in hK_comp _ hK_ae using
    exists_local_chart_compact_and_pullback (I := I) (M := M)
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hpU x⟩
  have hcover_sub : (univ : Set M) ⊆ ⋃ i : t, U i.1 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht_cover hx)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ
    (fun i : t ↦ U i.1) (fun i ↦ hU_open i.1) hcover_sub
  let multL : t → Lp ℝ 2 dV →L[ℝ] Lp ℝ 2 dV := fun i ↦
    (ContinuousLinearMap.mul ℝ ℝ).holderL dV ∞ 2 2
      (ContinuousMap.toLp ∞ dV ℝ (ρ i : C(M, ℝ)))
  let S : SobolevH1 I M →L[ℝ] Lp ℝ 2 dV := ∑ i : t, (multL i).comp (K i.1)
  have hS_comp : IsCompactOperator S := by
    have hmem : S ∈ compactOperator (RingHom.id ℝ) (SobolevH1 I M) (Lp ℝ 2 dV) :=
      Submodule.sum_mem _ fun i _ ↦ (hK_comp i.1).clm_comp (multL i)
    exact hmem
  have hS_eq : S = SobolevH1.toLp (I := I) (M := M) := by
    ext1 w
    apply Lp.ext
    have hsum_ae : (S w : M → ℝ) =ᵐ[dV]
        fun x ↦ ∑ i : t, ρ i x * (U i.1).indicator (SobolevH1.toLp w) x := by
      have hterm : ∀ i : t, ((multL i) (K i.1 w) : M → ℝ) =ᵐ[dV]
          fun x ↦ ρ i x * (U i.1).indicator (SobolevH1.toLp w) x := by
        intro i
        filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
            (ContinuousMap.toLp ∞ dV ℝ (ρ i : C(M, ℝ))) (K i.1 w),
          ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) dV (ρ i : C(M, ℝ)),
          hK_ae i.1 w] with x h1 h2 h3
        change ((ContinuousLinearMap.mul ℝ ℝ).holder 2
            (ContinuousMap.toLp ∞ dV ℝ (ρ i : C(M, ℝ))) (K i.1 w) : M → ℝ) x = _
        rw [h1, h2, h3]
        simp [ContinuousLinearMap.mul_apply']
      have hSw : S w = ∑ i : t, (multL i) (K i.1 w) := by
        simp [S]
      rw [hSw]
      clear hSw S hS_comp
      induction (Finset.univ : Finset t) using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 dV] with x hx
        simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add ((multL a) (K a.1 w)) (∑ i ∈ s, (multL i) (K i.1 w)),
          hterm a, ih] with x hadd hae hih
        rw [hadd, Pi.add_apply, hae, hih, Finset.sum_insert ha]
    filter_upwards [hsum_ae] with x hx
    rw [hx]
    have hpt : ∀ i : t, ρ i x * (U i.1).indicator (SobolevH1.toLp w) x =
        ρ i x * SobolevH1.toLp w x := by
      intro i
      by_cases hmem : x ∈ U i.1
      · simp [indicator_of_mem hmem]
      · have hzero : ρ i x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem_ts ↦ hmem (hρ_sub i hmem_ts)
        simp [hzero]
    simp_rw [hpt, ← Finset.sum_mul]
    have hsum1 : ∑ i : t, ρ i x = 1 := by
      have h := ρ.sum_eq_one (mem_univ x)
      rwa [finsum_eq_sum_of_fintype] at h
    rw [hsum1, one_mul]
  rwa [← hS_eq]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- `Lp ℝ 2 (riemannianVolume I M)` is infinite-dimensional on any nonempty compact smooth
boundaryless Riemannian manifold of positive dimension. -/
theorem not_finiteDimensional_L2_riemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hd : 0 < Module.finrank ℝ E) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) := by
  intro hfin
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨_, _, _, V, hV_mem, _, J_in, _, hJin_inj, _⟩ :=
    exists_local_chart_compact_and_pullback (I := I) (M := M) p
  have _ : Nontrivial (RellichModelEuclid E) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : RellichModelEuclid E ↦ v ⟨0, hd⟩) h
    simp at h0
  have hfin_V : FiniteDimensional ℝ
      (Lp ℝ 2 ((volume : Measure (RellichModelEuclid E)).restrict (V : Set _))) :=
    Module.Finite.of_injective J_in.toLinearMap hJin_inj
  exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ)
    (volume : Measure (RellichModelEuclid E)) V.isOpen ⟨_, hV_mem⟩ hfin_V

end RellichCompactness

end PaperLib.Riemannian
