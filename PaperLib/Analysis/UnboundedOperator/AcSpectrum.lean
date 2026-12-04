/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Absolutely Continuous Spectrum of Unbounded Self-Adjoint Operators

For a self-adjoint partial linear operator `T : H →ₗ.[ℂ] H` on a complex Hilbert space `H` with
real spectral projection-valued measure `P_T = T.realSpectralPVM hT`, this module defines and
develops the absolutely continuous spectrum under standard Lean axioms:

1. **Real and complex absolutely continuous spectra** (`LinearPMap.realAcSpectrum`,
   `LinearPMap.acSpectrum`): defined as the closure in `ℝ` of the union of topological measure
   supports `((P_T.diag (P_T.acProjection ψ)).support)` over `ψ : H`, and its embedding into `ℂ`
   via `Complex.ofReal`.
2. **Spectral containment and Lebesgue null-set upper bounds**: inclusion in `T.spectrum`
   (`LinearPMap.realAcSpectrum_subset_preimage_spectrum`, `LinearPMap.acSpectrum_subset_spectrum`),
   localization inside any closed set `S ⊆ ℝ` missing the real spectrum only on a Lebesgue-null set
   (`LinearPMap.realAcSpectrum_subset_of_isClosed_of_volume_diff_eq_zero`), and vanishing when the
   real spectrum has Lebesgue measure zero
   (`LinearPMap.realAcSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero`,
   `LinearPMap.acSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero`).
3. **Purely absolutely continuous equality and unitary invariance**: full agreement with the
   spectrum when `P_T` is purely absolutely continuous on `ℝ`
   (`LinearPMap.realAcSpectrum_eq_of_isPurelyAbsolutelyContinuousOn`,
   `LinearPMap.acSpectrum_eq_of_isPurelyAbsolutelyContinuousOn`), and invariance under Hilbert
   space unitary conjugation (`LinearPMap.realAcSpectrum_unitaryConj`,
   `LinearPMap.acSpectrum_unitaryConj`).
4. **Resolvent-agreement transfer**: Stieltjes inversion uniqueness of diagonal spectral measures
   from agreement of resolvent matrix elements off the real axis
   (`LinearPMap.realSpectralPVM_diag_eq_of_im_pos_inner_resolvent_eq`,
   `LinearPMap.realSpectralPVM_diag_eq_of_inner_resolvent_eq`,
   `LinearPMap.realSpectralPVM_diag_eq_of_resolvent_eq`) and resulting transfer of absolute
   continuity and measure support into `T₁.realAcSpectrum hT₁`
   (`LinearPMap.support_diag_subset_realAcSpectrum_of_resolvent_eq`).
5. **Infinite-dimensional separation and non-vacuity witnesses**: on `ℓ²(ℕ, ℂ)`, the compact
   diagonal operator `invSuccDiagPMap` has empty absolutely continuous spectrum despite nontrivial
   non-discrete spectrum; on `L²(ℝ, ℂ)`, position multiplication `mulRealLp volume id` has
   `realAcSpectrum = Set.univ`.

## Main declarations

* `LinearPMap.realAcSpectrum`, `LinearPMap.realAcSpectrum_def`,
  `LinearPMap.isClosed_realAcSpectrum`,
  `LinearPMap.realAcSpectrum_eq_closure_biUnion_absolutelyContinuousSubspace`.
* `LinearPMap.acSpectrum`, `LinearPMap.acSpectrum_def`, `LinearPMap.mem_acSpectrum_ofReal_iff`,
  `LinearPMap.preimage_ofReal_acSpectrum`, `LinearPMap.mem_acSpectrum_iff`,
  `LinearPMap.isClosed_acSpectrum`.
* `LinearPMap.realAcSpectrum_subset_preimage_spectrum`, `LinearPMap.acSpectrum_subset_spectrum`,
  `LinearPMap.realAcSpectrum_subset_of_isClosed_of_volume_diff_eq_zero`,
  `LinearPMap.realAcSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero`,
  `LinearPMap.acSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero`.
* `LinearPMap.realAcSpectrum_eq_of_isPurelyAbsolutelyContinuousOn`,
  `LinearPMap.acSpectrum_eq_of_isPurelyAbsolutelyContinuousOn`,
  `LinearPMap.realAcSpectrum_unitaryConj`, `LinearPMap.acSpectrum_unitaryConj`.
* `LinearPMap.realSpectralPVM_diag_eq_of_im_pos_inner_resolvent_eq`,
  `LinearPMap.realSpectralPVM_diag_eq_of_inner_resolvent_eq`,
  `LinearPMap.realSpectralPVM_diag_eq_of_resolvent_eq`,
  `LinearPMap.mem_absolutelyContinuousSubspace_of_inner_resolvent_eq`,
  `LinearPMap.mem_absolutelyContinuousSubspace_of_resolvent_eq`,
  `LinearPMap.support_diag_subset_realAcSpectrum_of_inner_resolvent_eq`,
  `LinearPMap.support_diag_subset_realAcSpectrum_of_resolvent_eq`.
* `LinearPMap.realAcSpectrum_invSuccDiagPMap`, `LinearPMap.acSpectrum_invSuccDiagPMap`,
  `LinearPMap.acSpectrum_invSuccDiagPMap_ssubset_nonDiscreteSpectrum`,
  `LinearPMap.realAcSpectrum_mulRealLp_volume_id`, `LinearPMap.acSpectrum_mulRealLp_volume_id`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Sections VII.2–VII.3.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter X, Section 1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal

namespace LinearPMap

/-! ### Definitions and basic topological properties -/

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **real absolutely continuous spectrum** `σ_ac,ℝ(T) ⊆ ℝ` of a self-adjoint partial linear
operator `T : H →ₗ.[ℂ] H`, defined as the closure of the union over all `ψ : H` of the topological
supports of the diagonal spectral measures at the absolutely continuous projections
`(T.realSpectralPVM hT).acProjection ψ`. -/
def realAcSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) : Set ℝ :=
  _root_.closure
    (⋃ ψ : H, ((T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)).support)

/-- Definitional expansion of `LinearPMap.realAcSpectrum`. -/
theorem realAcSpectrum_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    T.realAcSpectrum hT =
      _root_.closure (⋃ ψ : H,
        ((T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)).support) := by
  rfl

/-- The real absolutely continuous spectrum `T.realAcSpectrum hT` is closed in `ℝ`. -/
theorem isClosed_realAcSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    _root_.IsClosed (T.realAcSpectrum hT) := by
  rw [realAcSpectrum_def]
  exact _root_.isClosed_closure

/-- For every `ψ : H`, the topological support of the diagonal spectral measure at
`(T.realSpectralPVM hT).acProjection ψ` is contained in `T.realAcSpectrum hT`. -/
theorem support_diag_acProjection_subset_realAcSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T)
    (ψ : H) :
    ((T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)).support ⊆
      T.realAcSpectrum hT := by
  rw [realAcSpectrum_def]
  intro r hr
  exact _root_.subset_closure (mem_iUnion.2 ⟨ψ, hr⟩)

/-- If the diagonal spectral measure of `ψ` is absolutely continuous with respect to Lebesgue
measure `volume`, then its topological support is contained in `T.realAcSpectrum hT`. -/
theorem support_diag_subset_realAcSpectrum {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {ψ : H}
    (hψ : (T.realSpectralPVM hT).diag ψ ≪ volume) :
    ((T.realSpectralPVM hT).diag ψ).support ⊆ T.realAcSpectrum hT := by
  have hac : (T.realSpectralPVM hT).acProjection ψ = ψ :=
    ((T.realSpectralPVM hT).acProjection_eq_self_iff ψ).2
      ((ProjValMeasure.mem_absolutelyContinuousSubspace_iff _ _).2 hψ)
  simpa only [hac] using T.support_diag_acProjection_subset_realAcSpectrum hT ψ

/-- Characterization of `T.realAcSpectrum hT` as the closure of the union of diagonal measure
supports over vectors in `(T.realSpectralPVM hT).absolutelyContinuousSubspace`. -/
theorem realAcSpectrum_eq_closure_biUnion_absolutelyContinuousSubspace (T : H →ₗ.[ℂ] H)
    (hT : IsSelfAdjoint T) :
    T.realAcSpectrum hT =
      _root_.closure (⋃ ψ ∈ (T.realSpectralPVM hT).absolutelyContinuousSubspace,
        ((T.realSpectralPVM hT).diag ψ).support) := by
  rw [realAcSpectrum_def]
  congr 1
  refine Subset.antisymm (iUnion_subset fun ψ r hr ↦ ?_) (iUnion₂_subset fun ψ hψ r hr ↦ ?_)
  · exact mem_iUnion₂.2 ⟨_, (T.realSpectralPVM hT).acProjection_apply_mem ψ, hr⟩
  · have hac : (T.realSpectralPVM hT).acProjection ψ = ψ :=
      ((T.realSpectralPVM hT).acProjection_eq_self_iff ψ).2 hψ
    exact mem_iUnion.2 ⟨ψ, by simpa only [hac] using hr⟩

/-- The **absolutely continuous spectrum** `σ_ac(T) ⊆ ℂ` of a self-adjoint partial linear operator
`T : H →ₗ.[ℂ] H`, obtained by embedding `T.realAcSpectrum hT` along `Complex.ofReal`. -/
def acSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) : Set ℂ :=
  Complex.ofReal '' T.realAcSpectrum hT

/-- Definitional expansion of `LinearPMap.acSpectrum`. -/
theorem acSpectrum_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    T.acSpectrum hT = Complex.ofReal '' T.realAcSpectrum hT := by
  rfl

@[simp, grind =]
theorem mem_acSpectrum_ofReal_iff {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {r : ℝ} :
    (r : ℂ) ∈ T.acSpectrum hT ↔ r ∈ T.realAcSpectrum hT := by
  rw [acSpectrum_def]
  exact Complex.ofReal_injective.mem_set_image

@[simp]
theorem preimage_ofReal_acSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    Complex.ofReal ⁻¹' T.acSpectrum hT = T.realAcSpectrum hT := by
  ext r
  exact mem_acSpectrum_ofReal_iff hT

/-- Complex membership criterion for `T.acSpectrum hT`: `z ∈ T.acSpectrum hT` if and only if `z` is
real and `z.re ∈ T.realAcSpectrum hT`. -/
theorem mem_acSpectrum_iff {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} :
    z ∈ T.acSpectrum hT ↔ z.im = 0 ∧ z.re ∈ T.realAcSpectrum hT := by
  rw [acSpectrum_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Complex.ofReal_im r, by simpa using hr⟩
  · rintro ⟨him, hre⟩
    refine ⟨z.re, hre, ?_⟩
    apply Complex.ext <;> simp [him]

/-- The absolutely continuous spectrum `T.acSpectrum hT` is closed in `ℂ`. -/
theorem isClosed_acSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    _root_.IsClosed (T.acSpectrum hT) := by
  rw [acSpectrum_def]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (T.isClosed_realAcSpectrum hT)

/-! ### Containment in the spectrum and Lebesgue null-set upper bounds -/

private lemma diag_realSpectralPVM_compl_preimage_spectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T)
    (φ : H) :
    (T.realSpectralPVM hT).diag φ (Complex.ofReal ⁻¹' T.spectrum)ᶜ = 0 := by
  have hcl : _root_.IsClosed (Complex.ofReal ⁻¹' T.spectrum) :=
    (T.isClosed_spectrum).preimage Complex.continuous_ofReal
  have hm : MeasurableSet (Complex.ofReal ⁻¹' T.spectrum)ᶜ := hcl.isOpen_compl.measurableSet
  rw [(T.realSpectralPVM hT).diag_apply_eq_zero_iff hm φ,
    realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hT hm disjoint_compl_left,
    _root_.zero_apply]

private lemma support_diag_realSpectralPVM_subset_preimage_spectrum (T : H →ₗ.[ℂ] H)
    (hT : IsSelfAdjoint T) (φ : H) :
    ((T.realSpectralPVM hT).diag φ).support ⊆ Complex.ofReal ⁻¹' T.spectrum :=
  Measure.support_subset_of_isClosed ((T.isClosed_spectrum).preimage Complex.continuous_ofReal)
    (mem_ae_iff.2 (diag_realSpectralPVM_compl_preimage_spectrum T hT φ))

/-- The real absolutely continuous spectrum is contained in the real slice of `T.spectrum`. -/
theorem realAcSpectrum_subset_preimage_spectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    T.realAcSpectrum hT ⊆ Complex.ofReal ⁻¹' T.spectrum := by
  rw [realAcSpectrum_def]
  exact closure_minimal
    (iUnion_subset fun ψ ↦ support_diag_realSpectralPVM_subset_preimage_spectrum T hT _)
    ((T.isClosed_spectrum).preimage Complex.continuous_ofReal)

/-- The absolutely continuous spectrum `T.acSpectrum hT` is a subset of `T.spectrum`. -/
theorem acSpectrum_subset_spectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    T.acSpectrum hT ⊆ T.spectrum := by
  rw [acSpectrum_def, image_subset_iff]
  exact T.realAcSpectrum_subset_preimage_spectrum hT

/-- **Lebesgue null-set upper bound**: if `S ⊆ ℝ` is closed and the part of the real spectrum
outside `S` has Lebesgue measure zero, then `T.realAcSpectrum hT ⊆ S`. -/
theorem realAcSpectrum_subset_of_isClosed_of_volume_diff_eq_zero {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) {S : Set ℝ} (hS : _root_.IsClosed S)
    (hvol : volume ((Complex.ofReal ⁻¹' T.spectrum) \ S) = 0) :
    T.realAcSpectrum hT ⊆ S := by
  rw [realAcSpectrum_def]
  refine closure_minimal (iUnion_subset fun ψ ↦ ?_) hS
  set μ := (T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)
  refine Measure.support_subset_of_isClosed hS (mem_ae_iff.2 ?_)
  have hsub : Sᶜ ⊆ (Complex.ofReal ⁻¹' T.spectrum)ᶜ ∪ ((Complex.ofReal ⁻¹' T.spectrum) \ S) := by
    intro r hr
    by_cases hspec : r ∈ Complex.ofReal ⁻¹' T.spectrum
    · exact Or.inr ⟨hspec, hr⟩
    · exact Or.inl hspec
  have hac : μ ≪ volume := (T.realSpectralPVM hT).diag_acProjection_absolutelyContinuous ψ
  exact measure_mono_null hsub
    (measure_union_null (diag_realSpectralPVM_compl_preimage_spectrum T hT _) (hac hvol))

/-- If the real slice of `T.spectrum` has Lebesgue measure zero, then `T.realAcSpectrum hT = ∅`. -/
theorem realAcSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hvol : volume (Complex.ofReal ⁻¹' T.spectrum) = 0) :
    T.realAcSpectrum hT = ∅ :=
  subset_empty_iff.mp <|
    T.realAcSpectrum_subset_of_isClosed_of_volume_diff_eq_zero hT isClosed_empty
      (by simpa using hvol)

/-- If the real slice of `T.spectrum` has Lebesgue measure zero, then `T.acSpectrum hT = ∅`. -/
theorem acSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hvol : volume (Complex.ofReal ⁻¹' T.spectrum) = 0) :
    T.acSpectrum hT = ∅ := by
  rw [acSpectrum_def, T.realAcSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero hT hvol,
    image_empty]

/-! ### Purely absolutely continuous equality -/

/-- If `T.realSpectralPVM hT` is purely absolutely continuous on `ℝ`, then `T.realAcSpectrum hT`
coincides with the entire real slice `Complex.ofReal ⁻¹' T.spectrum`. -/
theorem realAcSpectrum_eq_of_isPurelyAbsolutelyContinuousOn {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hac : (T.realSpectralPVM hT).IsPurelyAbsolutelyContinuousOn Set.univ) :
    T.realAcSpectrum hT = Complex.ofReal ⁻¹' T.spectrum := by
  refine Subset.antisymm (T.realAcSpectrum_subset_preimage_spectrum hT) fun r hr ↦ ?_
  rw [realAcSpectrum_def, Metric.mem_closure_iff]
  intro ε hε
  have hproj_ne : (T.realSpectralPVM hT).proj (Metric.ball r ε) Metric.isOpen_ball.measurableSet ≠
      0 :=
    realSpectralPVM_proj_ne_zero_of_isOpen hT Metric.isOpen_ball ⟨r, Metric.mem_ball_self hε, hr⟩
  obtain ⟨ψ, hψ_ne⟩ : ∃ ψ : H,
      (T.realSpectralPVM hT).proj (Metric.ball r ε) Metric.isOpen_ball.measurableSet ψ ≠ 0 := by
    by_contra! hall
    exact hproj_ne (ContinuousLinearMap.ext hall)
  have hψ_ac : (T.realSpectralPVM hT).acProjection ψ = ψ := by
    rw [(T.realSpectralPVM hT).acProjection_eq_self_iff,
      ProjValMeasure.mem_absolutelyContinuousSubspace_iff]
    simpa using (ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).1 hac ψ
  have hdiag_pos : 0 < (T.realSpectralPVM hT).diag ψ (Metric.ball r ε) :=
    pos_iff_ne_zero.2 fun h0 ↦ hψ_ne
      (((T.realSpectralPVM hT).diag_apply_eq_zero_iff Metric.isOpen_ball.measurableSet ψ).1 h0)
  obtain ⟨y, hy_ball, hy_supp⟩ := Measure.nonempty_inter_support_of_pos hdiag_pos
  refine ⟨y, mem_iUnion.2 ⟨ψ, ?_⟩, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩
  rwa [hψ_ac]

/-- If `T.realSpectralPVM hT` is purely absolutely continuous on `ℝ`, then `T.acSpectrum hT`
coincides with the full spectrum `T.spectrum`. -/
theorem acSpectrum_eq_of_isPurelyAbsolutelyContinuousOn {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hac : (T.realSpectralPVM hT).IsPurelyAbsolutelyContinuousOn Set.univ) :
    T.acSpectrum hT = T.spectrum := by
  refine Subset.antisymm (T.acSpectrum_subset_spectrum hT) fun z hz ↦ ?_
  have him : z.im = 0 := by
    by_contra hne
    exact (T.mem_spectrum_iff z).1 hz (hT.mem_resolventSet_of_im_ne_zero hne)
  have hz_eq : ((z.re : ℝ) : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  rw [acSpectrum_def, T.realAcSpectrum_eq_of_isPurelyAbsolutelyContinuousOn hT hac]
  exact ⟨z.re, by simpa [hz_eq] using hz, hz_eq⟩

end Basic

/-! ### Unitary conjugation invariance -/

section UnitaryConj

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Unitary conjugation preserves `LinearPMap.realAcSpectrum`. -/
theorem realAcSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    (unitaryConj U T).realAcSpectrum (isSelfAdjoint_unitaryConj hT) = T.realAcSpectrum hT := by
  rw [realAcSpectrum_eq_closure_biUnion_absolutelyContinuousSubspace,
    realAcSpectrum_eq_closure_biUnion_absolutelyContinuousSubspace,
    realSpectralPVM_unitaryConj U hT]
  congr 1
  refine Subset.antisymm (iUnion₂_subset fun ξ hξ r hr ↦ ?_) (iUnion₂_subset fun ψ hψ r hr ↦ ?_)
  · rw [ProjValMeasure.mem_absolutelyContinuousSubspace_iff,
      ProjValMeasure.unitaryConj_diag] at hξ
    rw [ProjValMeasure.unitaryConj_diag] at hr
    exact mem_iUnion₂.2 ⟨U.symm ξ,
      (ProjValMeasure.mem_absolutelyContinuousSubspace_iff _ _).2 hξ, hr⟩
  · have hUψ : U ψ ∈ ((T.realSpectralPVM hT).unitaryConj U).absolutelyContinuousSubspace := by
      rw [ProjValMeasure.mem_absolutelyContinuousSubspace_iff,
        ProjValMeasure.unitaryConj_diag, U.symm_apply_apply]
      exact (ProjValMeasure.mem_absolutelyContinuousSubspace_iff _ _).1 hψ
    refine mem_iUnion₂.2 ⟨U ψ, hUψ, ?_⟩
    rwa [ProjValMeasure.unitaryConj_diag, U.symm_apply_apply]

/-- Unitary conjugation preserves `LinearPMap.acSpectrum`. -/
theorem acSpectrum_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    (unitaryConj U T).acSpectrum (isSelfAdjoint_unitaryConj hT) = T.acSpectrum hT := by
  rw [acSpectrum_def, acSpectrum_def, realAcSpectrum_unitaryConj]

end UnitaryConj

/-! ### Resolvent-agreement transfer of spectral measures and AC supports -/

section ResolventTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_resolvent_eq_neg_resolventTransform {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (ψ : H) {z : ℂ} (hz : z.im ≠ 0) :
    ⟪ψ, T.resolvent z ψ⟫_ℂ =
      -MeasureTheory.resolventTransform ((T.realSpectralPVM hT).diag ψ) z := by
  rw [resolvent_eq_integral_realSpectralPVM hT hz,
    ← (T.realSpectralPVM hT).integral_diag_eq_inner_integral,
    MeasureTheory.resolventTransform_apply, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ProjValMeasure.resolventSymbol_apply, _root_.resolvent, Ring.inverse_eq_inv',
    Complex.coe_algebraMap]
  rw [← inv_neg, neg_sub]

/-- **Stieltjes uniqueness of diagonal spectral measures (upper half-plane)**: if two self-adjoint
operators `T₁` and `T₂` have equal diagonal resolvent matrix elements at `ψ : H` for every `z : ℂ`
with `0 < z.im`, then their diagonal spectral measures at `ψ` coincide. -/
theorem realSpectralPVM_diag_eq_of_im_pos_inner_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, 0 < z.im → ⟪ψ, T₁.resolvent z ψ⟫_ℂ = ⟪ψ, T₂.resolvent z ψ⟫_ℂ) :
    (T₁.realSpectralPVM hT₁).diag ψ = (T₂.realSpectralPVM hT₂).diag ψ := by
  refine MeasureTheory.Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have h := hres z hz
  rw [inner_resolvent_eq_neg_resolventTransform hT₁ ψ hz.ne',
    inner_resolvent_eq_neg_resolventTransform hT₂ ψ hz.ne'] at h
  exact neg_inj.1 h

/-- **Stieltjes uniqueness of diagonal spectral measures**: if two self-adjoint operators `T₁` and
`T₂` have equal diagonal resolvent matrix elements at `ψ : H` for all nonreal `z : ℂ`, then their
diagonal spectral measures at `ψ` coincide. -/
theorem realSpectralPVM_diag_eq_of_inner_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, z.im ≠ 0 → ⟪ψ, T₁.resolvent z ψ⟫_ℂ = ⟪ψ, T₂.resolvent z ψ⟫_ℂ) :
    (T₁.realSpectralPVM hT₁).diag ψ = (T₂.realSpectralPVM hT₂).diag ψ :=
  realSpectralPVM_diag_eq_of_im_pos_inner_resolvent_eq hT₁ hT₂ fun z hz ↦ hres z hz.ne'

/-- If `T₁.resolvent z ψ = T₂.resolvent z ψ` for all nonreal `z : ℂ`, then the diagonal spectral
measures of `T₁` and `T₂` at `ψ` coincide. -/
theorem realSpectralPVM_diag_eq_of_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, z.im ≠ 0 → T₁.resolvent z ψ = T₂.resolvent z ψ) :
    (T₁.realSpectralPVM hT₁).diag ψ = (T₂.realSpectralPVM hT₂).diag ψ :=
  realSpectralPVM_diag_eq_of_inner_resolvent_eq hT₁ hT₂ fun z hz ↦ by rw [hres z hz]

/-- If the diagonal resolvent matrix elements of `T₁` and `T₂` agree at `ψ` off `ℝ` and the
`T₂`-spectral measure of `ψ` is absolutely continuous, then `ψ` lies in the absolutely continuous
subspace of `T₁.realSpectralPVM hT₁`. -/
theorem mem_absolutelyContinuousSubspace_of_inner_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, z.im ≠ 0 → ⟪ψ, T₁.resolvent z ψ⟫_ℂ = ⟪ψ, T₂.resolvent z ψ⟫_ℂ)
    (hac : (T₂.realSpectralPVM hT₂).diag ψ ≪ volume) :
    ψ ∈ (T₁.realSpectralPVM hT₁).absolutelyContinuousSubspace := by
  rw [ProjValMeasure.mem_absolutelyContinuousSubspace_iff,
    realSpectralPVM_diag_eq_of_inner_resolvent_eq hT₁ hT₂ hres]
  exact hac

/-- If `T₁.resolvent z ψ = T₂.resolvent z ψ` for all nonreal `z` and the `T₂`-spectral measure of
`ψ` is absolutely continuous, then `ψ` lies in
`(T₁.realSpectralPVM hT₁).absolutelyContinuousSubspace`. -/
theorem mem_absolutelyContinuousSubspace_of_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, z.im ≠ 0 → T₁.resolvent z ψ = T₂.resolvent z ψ)
    (hac : (T₂.realSpectralPVM hT₂).diag ψ ≪ volume) :
    ψ ∈ (T₁.realSpectralPVM hT₁).absolutelyContinuousSubspace :=
  mem_absolutelyContinuousSubspace_of_inner_resolvent_eq hT₁ hT₂
    (fun z hz ↦ by rw [hres z hz]) hac

/-- If the diagonal resolvent matrix elements of `T₁` and `T₂` agree at `ψ` off `ℝ` and the
`T₂`-spectral measure of `ψ` is absolutely continuous, then the support of
`(T₂.realSpectralPVM hT₂).diag ψ` is contained in `T₁.realAcSpectrum hT₁`. -/
theorem support_diag_subset_realAcSpectrum_of_inner_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, z.im ≠ 0 → ⟪ψ, T₁.resolvent z ψ⟫_ℂ = ⟪ψ, T₂.resolvent z ψ⟫_ℂ)
    (hac : (T₂.realSpectralPVM hT₂).diag ψ ≪ volume) :
    ((T₂.realSpectralPVM hT₂).diag ψ).support ⊆ T₁.realAcSpectrum hT₁ := by
  have hdiag := realSpectralPVM_diag_eq_of_inner_resolvent_eq hT₁ hT₂ hres
  rw [← hdiag]
  exact support_diag_subset_realAcSpectrum hT₁ (hdiag.symm ▸ hac)

/-- **Resolvent-agreement AC support transfer**: if `T₁.resolvent z ψ = T₂.resolvent z ψ` for all
nonreal `z : ℂ` and `(T₂.realSpectralPVM hT₂).diag ψ ≪ volume`, then the topological support of
`(T₂.realSpectralPVM hT₂).diag ψ` is contained in `T₁.realAcSpectrum hT₁`. -/
theorem support_diag_subset_realAcSpectrum_of_resolvent_eq {T₁ T₂ : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) {ψ : H}
    (hres : ∀ z : ℂ, z.im ≠ 0 → T₁.resolvent z ψ = T₂.resolvent z ψ)
    (hac : (T₂.realSpectralPVM hT₂).diag ψ ≪ volume) :
    ((T₂.realSpectralPVM hT₂).diag ψ).support ⊆ T₁.realAcSpectrum hT₁ :=
  support_diag_subset_realAcSpectrum_of_inner_resolvent_eq hT₁ hT₂
    (fun z hz ↦ by rw [hres z hz]) hac

end ResolventTransfer

/-! ### Infinite-dimensional separation and non-vacuity witnesses -/

section Witnesses

private lemma preimage_spectrum_invSuccDiagPMap_subset :
    Complex.ofReal ⁻¹' invSuccDiagPMap.spectrum ⊆
      insert (0 : ℝ) (Set.range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  intro r hr
  by_contra hnotMem
  let K : Set ℝ := insert (0 : ℝ) (Set.range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
  have hK_compact : IsCompact K :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).isCompact_insert_range
  have hK_ne : K.Nonempty := ⟨0, mem_insert 0 _⟩
  have hc : 0 < Metric.infDist r K :=
    (hK_compact.isClosed.notMem_iff_infDist_pos hK_ne).mp hnotMem
  refine (invSuccDiagPMap.mem_spectrum_iff (r : ℂ)).mp hr
    (isSelfAdjoint_invSuccDiagPMap.mem_resolventSet_of_norm_le hc fun x ↦ ?_)
  rw [invSuccDiagPMap_apply]
  set v : lp (fun _ : ℕ ↦ ℂ) 2 := (x : lp (fun _ : ℕ ↦ ℂ) 2)
  have hle_lp : ‖(Metric.infDist r K : ℂ) • v‖ ≤ ‖(r : ℂ) • v - invSuccDiagCLM v‖ := by
    refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
    have hval : ((r : ℂ) • v - invSuccDiagCLM v) n =
        ((r : ℂ) - (1 / ((n : ℂ) + 1) : ℂ)) * v n := by
      change (r : ℂ) * v n - (1 / ((n : ℂ) + 1) : ℂ) * v n = _
      rw [sub_mul]
    have hcast : (r : ℂ) - (1 / ((n : ℂ) + 1) : ℂ) =
        ((r - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [one_div]
    have hge : Metric.infDist r K ≤ ‖(r : ℂ) - (1 / ((n : ℂ) + 1) : ℂ)‖ := by
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact Metric.infDist_le_dist_of_mem (mem_insert_of_mem _ ⟨n, rfl⟩)
    have hmul : ‖((Metric.infDist r K : ℂ) • v) n‖ = Metric.infDist r K * ‖v n‖ := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc]
    rw [hmul, hval, norm_mul]
    exact mul_le_mul_of_nonneg_right hge (norm_nonneg _)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] using hle_lp

/-- On `ℓ²(ℕ, ℂ)`, the diagonal operator `invSuccDiagPMap` has empty real absolutely continuous
spectrum. -/
theorem realAcSpectrum_invSuccDiagPMap :
    invSuccDiagPMap.realAcSpectrum isSelfAdjoint_invSuccDiagPMap = ∅ := by
  refine invSuccDiagPMap.realAcSpectrum_eq_empty_of_volume_preimage_spectrum_eq_zero
    isSelfAdjoint_invSuccDiagPMap (measure_mono_null preimage_spectrum_invSuccDiagPMap_subset ?_)
  exact ((Set.countable_range _).insert 0).measure_zero volume

/-- On `ℓ²(ℕ, ℂ)`, the diagonal operator `invSuccDiagPMap` has empty absolutely continuous
spectrum. -/
theorem acSpectrum_invSuccDiagPMap :
    invSuccDiagPMap.acSpectrum isSelfAdjoint_invSuccDiagPMap = ∅ := by
  rw [acSpectrum_def, realAcSpectrum_invSuccDiagPMap, image_empty]

/-- Strict separation `acSpectrum ⊂ nonDiscreteSpectrum` on `ℓ²(ℕ, ℂ)` for `invSuccDiagPMap`,
whose eigenvalues `(n + 1)⁻¹` accumulate at `0 ∈ nonDiscreteSpectrum` while `acSpectrum = ∅`. -/
theorem acSpectrum_invSuccDiagPMap_ssubset_nonDiscreteSpectrum :
    invSuccDiagPMap.acSpectrum isSelfAdjoint_invSuccDiagPMap ⊂
      invSuccDiagPMap.nonDiscreteSpectrum := by
  rw [acSpectrum_invSuccDiagPMap]
  exact ssubset_iff_subset_ne.mpr ⟨empty_subset _,
    ne_comm.mp (nonempty_iff_ne_empty.mp ⟨0, zero_mem_nonDiscreteSpectrum_invSuccDiagPMap⟩)⟩

/-- On `L²(ℝ, ℂ)`, the unbounded self-adjoint position multiplication operator
`MeasureTheory.mulRealLp volume id` has real absolutely continuous spectrum equal to `Set.univ`. -/
theorem realAcSpectrum_mulRealLp_volume_id :
    (MeasureTheory.mulRealLp (volume : Measure ℝ) id).realAcSpectrum
      (MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure ℝ) id measurable_id.aemeasurable) =
      Set.univ := by
  let T := MeasureTheory.mulRealLp (volume : Measure ℝ) id
  have hT : IsSelfAdjoint T :=
    MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure ℝ) id measurable_id.aemeasurable
  have hpvm : T.realSpectralPVM hT = MeasureTheory.mulRealLpPVM (volume : Measure ℝ) id
      measurable_id := by
    symm
    refine eq_realSpectralPVM_of_integral_resolvent hT (hz := by simp) ?_
    exact (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM (volume : Measure ℝ) id
      measurable_id (by simp)).symm
  have hac : (T.realSpectralPVM hT).IsPurelyAbsolutelyContinuousOn Set.univ := by
    rw [hpvm]
    exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM (volume : Measure ℝ) id
      measurable_id (by simpa using Measure.AbsolutelyContinuous.rfl) Set.univ
  have hspec : T.spectrum = Complex.ofReal '' Set.univ := by
    rw [MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure ℝ) id
      measurable_id.aemeasurable]
    congr 1
    refine eq_univ_of_forall fun r ↦ (MeasureTheory.mem_essentialRange_iff _ _ _).2 fun ε hε ↦ ?_
    have heq : {x : ℝ | |id x - r| < ε} = Metric.ball r ε := by
      ext x
      simp [Metric.mem_ball, Real.dist_eq]
    rw [heq]
    exact (Metric.measure_ball_pos volume r hε).ne'
  rw [T.realAcSpectrum_eq_of_isPurelyAbsolutelyContinuousOn hT hac, hspec,
    Complex.ofReal_injective.preimage_image]

/-- On `L²(ℝ, ℂ)`, the unbounded self-adjoint position multiplication operator
`MeasureTheory.mulRealLp volume id` has absolutely continuous spectrum
`Complex.ofReal '' Set.univ`. -/
theorem acSpectrum_mulRealLp_volume_id :
    (MeasureTheory.mulRealLp (volume : Measure ℝ) id).acSpectrum
      (MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure ℝ) id measurable_id.aemeasurable) =
      Complex.ofReal '' Set.univ := by
  rw [acSpectrum_def, realAcSpectrum_mulRealLp_volume_id]

end Witnesses

end LinearPMap

end
