/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Analysis.UnboundedOperator.AcSpectrum
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Support

/-!
# Simple Spectrum, Cyclic Spectral Reductions, and Inverse Spectral Mapping

For projection-valued measures on `ℝ` and unbounded or bounded self-adjoint operators on a complex
Hilbert space `H`, this module develops simple spectrum (uniform multiplicity one),
projection-valued measure absolutely continuous spectrum, cyclic-vector spectral reductions,
diagonal Stieltjes/resolvent transforms, Rayleigh quotient lower bounds on the infimum of the real
spectrum, and spectral mapping under the operator inverse `LinearPMap.inverse` for injective
self-adjoint operators.

## Main declarations

* `TauCeti.ProjValMeasure`: `HasSimpleSpectrum`, `hasSimpleSpectrum_def`,
  `hasSimpleSpectrum_iff`, `hasSimpleSpectrum_unitaryConj_iff`, `acSpectrum`, `acSpectrum_def`,
  `isClosed_acSpectrum`, `acProjection_unitaryConj`, `scProjection_unitaryConj`,
  `ppProjection_unitaryConj`, `acSpectrum_unitaryConj`,
  `acSpectrum_eq_support_diag_acProjection_of_isCyclicVector`,
  `acSpectrum_eq_support_of_isCyclicVector_of_decomp`.
* `ContinuousLinearMap` and `LinearPMap`: `ContinuousLinearMap.realAcSpectrum`,
  `ContinuousLinearMap.realAcSpectrum_def`, `ContinuousLinearMap.isClosed_realAcSpectrum`,
  `ContinuousLinearMap.HasSimpleSpectrum`, `ContinuousLinearMap.hasSimpleSpectrum_def`,
  `ContinuousLinearMap.hasSimpleSpectrum_iff`, `LinearPMap.HasSimpleSpectrum`,
  `LinearPMap.hasSimpleSpectrum_def`, `LinearPMap.hasSimpleSpectrum_iff`,
  `LinearPMap.hasSimpleSpectrum_unitaryConj_iff`, `LinearPMap.realAcSpectrum_toPMap_top`,
  `LinearPMap.hasSimpleSpectrum_toPMap_top_iff`,
  `LinearPMap.inner_subInv_self_eq_resolventTransform`,
  `LinearPMap.support_diag_realSpectralPVM_subset_spectrum`,
  `LinearPMap.realAcSpectrum_subset_spectrum`,
  `LinearPMap.realSpectrum_eq_support_diag_of_isCyclicVector`,
  `LinearPMap.ker_smulSub_eq_comap_range_realSpectralPVM_singleton`,
  `LinearPMap.mem_realPointSpectrum_iff_proj_singleton_ne_zero`,
  `LinearPMap.mem_realPointSpectrum_iff_diag_singleton_ne_zero_of_isCyclicVector`,
  `LinearPMap.nonempty_ofReal_preimage_spectrum`,
  `LinearPMap.sInf_realSpectrum_le_rayleighQuotient`,
  `LinearPMap.sInf_realSpectrum_le_rayleighQuotient_of_hasLowerBound`.
* Inverse spectral mapping and witnesses (`LinearPMap`): `isSelfAdjoint_inverse`,
  `realSpectralPVM_inverse`, `isCyclicVector_realSpectralPVM_inverse_iff`,
  `hasSimpleSpectrum_inverse_iff`, `mem_realPointSpectrum_inverse_iff`,
  `mem_spectrum_inverse_of_ne_zero`, `zero_mem_resolventSet_inverse_iff_domain_eq_top`,
  `zero_mem_spectrum_inverse_iff_domain_ne_top`, `realSpectrum_inverse`, `realAcSpectrum_inverse`,
  `realSpectralPVM_mulRealLp`, `exists_unbounded_acSpectrum_witness`,
  `exists_inverse_invSuccDiagPMap_witness`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapters VII–VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012),
  Chapters 4–5.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal LinearPMap

/-! ### 1. Absolutely continuous spectrum and simple spectrum of projection-valued measures -/

private lemma starProjection_eq_conjStarAlgEquiv_of_map {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (K : Submodule ℂ H) (L : Submodule ℂ H')
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (hL : K.map U.toLinearEquiv.toLinearMap = L) :
    L.starProjection = U.conjStarAlgEquiv K.starProjection := by
  ext ξ
  change L.starProjection ξ = U (K.starProjection (U.symm ξ))
  have hmem : U (K.starProjection (U.symm ξ)) ∈ L := by
    rw [← hL]
    exact ⟨K.starProjection (U.symm ξ), K.starProjection_apply_mem (U.symm ξ), rfl⟩
  refine L.eq_starProjection_of_mem_orthogonal hmem ?_
  rw [Submodule.mem_orthogonal]
  intro w hwL
  rw [← hL] at hwL
  rcases hwL with ⟨u, huK, rfl⟩
  have hsub : ξ - U (K.starProjection (U.symm ξ)) =
      U (U.symm ξ - K.starProjection (U.symm ξ)) := by
    rw [map_sub, U.apply_symm_apply]
  rw [hsub]
  change ⟪U u, U (U.symm ξ - K.starProjection (U.symm ξ))⟫_ℂ = 0
  rw [U.inner_map_map]
  exact (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal (U.symm ξ)) u huK

namespace TauCeti.ProjValMeasure

section SimpleAndAcSpectrum

variable {X H H' : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- A projection-valued measure `P` has *simple spectrum* (uniform multiplicity at most one) if
it admits a cyclic vector `v : H`. -/
def HasSimpleSpectrum (P : ProjValMeasure X H) : Prop :=
  ∃ v : H, P.IsCyclicVector v

/-- Definitional unfolding of `HasSimpleSpectrum`. -/
theorem hasSimpleSpectrum_def (P : ProjValMeasure X H) :
    P.HasSimpleSpectrum = ∃ v : H, P.IsCyclicVector v := (rfl)

/-- Characterization of `HasSimpleSpectrum` by existence of a cyclic vector. -/
@[simp, grind =] theorem hasSimpleSpectrum_iff (P : ProjValMeasure X H) :
    P.HasSimpleSpectrum ↔ ∃ v : H, P.IsCyclicVector v := (Iff.rfl)

/-- Having simple spectrum is invariant under unitary conjugation. -/
theorem hasSimpleSpectrum_unitaryConj_iff (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).HasSimpleSpectrum ↔ P.HasSimpleSpectrum := by
  simp only [hasSimpleSpectrum_iff, isCyclicVector_unitaryConj_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨U.symm w, hw⟩, fun ⟨v, hv⟩ ↦ ⟨U v, by simpa using hv⟩⟩

/-- The *absolutely continuous spectrum* of a Borel projection-valued measure `P` on `ℝ`, defined
as the closure of the union of the topological supports of `P.diag (P.acProjection ψ)`. -/
def acSpectrum (P : ProjValMeasure ℝ H) : Set ℝ :=
  closure (⋃ ψ : H, (P.diag (P.acProjection ψ)).support)

/-- Definitional unfolding of `acSpectrum`. -/
theorem acSpectrum_def (P : ProjValMeasure ℝ H) :
    P.acSpectrum = closure (⋃ ψ : H, (P.diag (P.acProjection ψ)).support) := (rfl)

/-- The absolutely continuous spectrum of `P` is a closed subset of `ℝ`. -/
theorem isClosed_acSpectrum (P : ProjValMeasure ℝ H) : IsClosed P.acSpectrum := by
  rw [acSpectrum_def]
  exact isClosed_closure

private lemma map_absolutelyContinuousSubspace_unitaryConj (P : ProjValMeasure ℝ H)
    (U : H ≃ₗᵢ[ℂ] H') :
    P.absolutelyContinuousSubspace.map U.toLinearEquiv.toLinearMap =
      (P.unitaryConj U).absolutelyContinuousSubspace := by
  ext ξ
  simp only [Submodule.mem_map, mem_absolutelyContinuousSubspace_iff, unitaryConj_diag]
  refine ⟨?_, fun h ↦ ⟨U.symm ξ, h, U.apply_symm_apply ξ⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa using hu

private lemma map_singularContinuousSubspace_unitaryConj (P : ProjValMeasure ℝ H)
    (U : H ≃ₗᵢ[ℂ] H') :
    P.singularContinuousSubspace.map U.toLinearEquiv.toLinearMap =
      (P.unitaryConj U).singularContinuousSubspace := by
  ext ξ
  simp only [Submodule.mem_map, mem_singularContinuousSubspace_iff, unitaryConj_diag]
  refine ⟨?_, fun h ↦ ⟨U.symm ξ, h, U.apply_symm_apply ξ⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa using hu

private lemma map_purePointSubspace_unitaryConj (P : ProjValMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] H') :
    P.purePointSubspace.map U.toLinearEquiv.toLinearMap =
      (P.unitaryConj U).purePointSubspace := by
  ext ξ
  simp only [Submodule.mem_map, mem_purePointSubspace_iff, unitaryConj_diag]
  refine ⟨?_, fun h ↦ ⟨U.symm ξ, h, U.apply_symm_apply ξ⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa using hu

/-- Unitary conjugation intertwines `acProjection`. -/
theorem acProjection_unitaryConj (P : ProjValMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).acProjection = U.conjStarAlgEquiv P.acProjection := by
  rw [acProjection_def, acProjection_def]
  exact starProjection_eq_conjStarAlgEquiv_of_map U _ _
    (P.map_absolutelyContinuousSubspace_unitaryConj U)

/-- Unitary conjugation intertwines `scProjection`. -/
theorem scProjection_unitaryConj (P : ProjValMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).scProjection = U.conjStarAlgEquiv P.scProjection := by
  rw [scProjection_def, scProjection_def]
  exact starProjection_eq_conjStarAlgEquiv_of_map U _ _
    (P.map_singularContinuousSubspace_unitaryConj U)

/-- Unitary conjugation intertwines `ppProjection`. -/
theorem ppProjection_unitaryConj (P : ProjValMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).ppProjection = U.conjStarAlgEquiv P.ppProjection := by
  rw [ppProjection_def, ppProjection_def]
  exact starProjection_eq_conjStarAlgEquiv_of_map U _ _
    (P.map_purePointSubspace_unitaryConj U)

/-- The absolutely continuous spectrum is invariant under unitary conjugation. -/
@[simp] theorem acSpectrum_unitaryConj (P : ProjValMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).acSpectrum = P.acSpectrum := by
  rw [acSpectrum_def, acSpectrum_def]
  congr 1
  ext x
  simp only [mem_iUnion, acProjection_unitaryConj, unitaryConj_diag,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨U.symm ξ, hξ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨U ψ, by simpa using hψ⟩⟩

/-- **Cyclic-vector reduction of the absolutely continuous spectrum**: if `v` is cyclic for `P`,
then `P.acSpectrum` coincides with the topological support of `P.diag (P.acProjection v)` with no
outer closure needed. -/
theorem acSpectrum_eq_support_diag_acProjection_of_isCyclicVector {P : ProjValMeasure ℝ H} {v : H}
    (hv : P.IsCyclicVector v) :
    P.acSpectrum = (P.diag (P.acProjection v)).support := by
  rw [acSpectrum_def]
  refine Subset.antisymm
    (closure_minimal (iUnion_subset fun ψ x hx ↦ ?_) Measure.isClosed_support)
    (subset_trans (subset_iUnion (fun ψ : H ↦ (P.diag (P.acProjection ψ)).support) v)
      subset_closure)
  by_contra hx_not
  let U : Set ℝ := (P.diag (P.acProjection v)).supportᶜ
  have hU_open : IsOpen U := Measure.isOpen_compl_support
  have hvU0 : P.diag (P.acProjection v) U = 0 := Measure.measure_compl_support
  have hproj_v0 : P.proj U hU_open.measurableSet (P.acProjection v) = 0 :=
    (P.diag_apply_eq_zero_iff hU_open.measurableSet _).mp hvU0
  let T : H →L[ℂ] H := (P.proj U hU_open.measurableSet).comp P.acProjection
  have hker_top : (⊤ : Submodule ℂ H) ≤ T.ker := by
    rw [← (isCyclicVector_iff P v).mp hv]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
    rintro w ⟨B, hB, rfl⟩
    change P.proj U hU_open.measurableSet (P.acProjection (P.proj B hB v)) = 0
    have hcomm1 : P.acProjection (P.proj B hB v) = P.proj B hB (P.acProjection v) :=
      congrArg (fun M : H →L[ℂ] H ↦ M v) (P.commute_acProjection_proj hB).eq
    have hcomm2 : P.proj U hU_open.measurableSet (P.proj B hB (P.acProjection v)) =
        P.proj B hB (P.proj U hU_open.measurableSet (P.acProjection v)) :=
      congrArg (fun M : H →L[ℂ] H ↦ M (P.acProjection v))
        (P.proj_mul_comm U B hU_open.measurableSet hB)
    rw [hcomm1, hcomm2, hproj_v0, map_zero]
  have hproj_ψ0 : P.proj U hU_open.measurableSet (P.acProjection ψ) = 0 := hker_top trivial
  have hdiag_ψ0 : P.diag (P.acProjection ψ) U = 0 :=
    (P.diag_apply_eq_zero_iff hU_open.measurableSet _).mpr hproj_ψ0
  exact Measure.subset_compl_support_of_isOpen hU_open hdiag_ψ0 hx_not hx

/-- **Two-term Lebesgue decomposition criterion for cyclic vectors**: if `v` is cyclic for `P` and
`P.diag v = μ_ac + μ_pp` with `μ_ac ≪ volume` and `μ_pp` purely atomic, then
`P.acSpectrum = μ_ac.support` and `P.scProjection = 0` (no singular continuous spectrum). -/
theorem acSpectrum_eq_support_of_isCyclicVector_of_decomp {P : ProjValMeasure ℝ H} {v : H}
    (hv : P.IsCyclicVector v) {μ_ac μ_pp : Measure ℝ}
    (hsum : P.diag v = μ_ac + μ_pp) (hac : μ_ac ≪ volume)
    (hpp : μ_pp (Measure.positiveSingletons μ_pp)ᶜ = 0) :
    P.acSpectrum = μ_ac.support ∧ P.scProjection = 0 := by
  have hsum3 : P.diag v = μ_ac + 0 + μ_pp := by rw [add_zero, hsum]
  have h0_pos : Measure.positiveSingletons (0 : Measure ℝ) = ∅ := by ext x; simp
  have h0_sing : (0 : Measure ℝ).MutuallySingular volume := Measure.MutuallySingular.zero_left
  obtain ⟨hac_eq, hsc_eq, _⟩ :=
    P.eq_diag_projections_of_measure_decomp v hsum3 hac h0_pos h0_sing hpp
  refine ⟨by rw [acSpectrum_eq_support_diag_acProjection_of_isCyclicVector hv, ← hac_eq], ?_⟩
  have hsc_v0 : P.scProjection v = 0 := by
    have h0_univ : P.diag (P.scProjection v) Set.univ = 0 := by rw [← hsc_eq]; simp
    rw [P.diag_univ] at h0_univ
    exact eNorm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0_univ)
  have hker_top : (⊤ : Submodule ℂ H) ≤ P.scProjection.ker := by
    rw [← (isCyclicVector_iff P v).mp hv]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      P.scProjection.isClosed_ker
    rintro w ⟨B, hB, rfl⟩
    change P.scProjection (P.proj B hB v) = 0
    have hcomm : P.scProjection (P.proj B hB v) = P.proj B hB (P.scProjection v) :=
      congrArg (fun M : H →L[ℂ] H ↦ M v) (P.commute_scProjection_proj hB).eq
    rw [hcomm, hsc_v0, map_zero]
  ext ψ
  exact hker_top trivial

end SimpleAndAcSpectrum

end TauCeti.ProjValMeasure

/-! ### 2. Operator-level AC spectrum, simple spectrum, resolvent transform, and Rayleigh bound -/

namespace ContinuousLinearMap

section BoundedSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The *real absolutely continuous spectrum* of a bounded self-adjoint operator
`T : H →L[ℂ] H`. -/
def realAcSpectrum (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : Set ℝ :=
  (T.realSpectralPVM hT).acSpectrum

/-- Definitional unfolding of `ContinuousLinearMap.realAcSpectrum`. -/
theorem realAcSpectrum_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    T.realAcSpectrum hT = (T.realSpectralPVM hT).acSpectrum := (rfl)

/-- `T.realAcSpectrum hT` is a closed subset of `ℝ`. -/
theorem isClosed_realAcSpectrum (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    IsClosed (T.realAcSpectrum hT) := by
  rw [realAcSpectrum_def]
  exact (T.realSpectralPVM hT).isClosed_acSpectrum

/-- A bounded self-adjoint operator `T : H →L[ℂ] H` has *simple spectrum* if its real spectral
projection-valued measure admits a cyclic vector. -/
def HasSimpleSpectrum (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : Prop :=
  (T.realSpectralPVM hT).HasSimpleSpectrum

/-- Definitional unfolding of `ContinuousLinearMap.HasSimpleSpectrum`. -/
theorem hasSimpleSpectrum_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    T.HasSimpleSpectrum hT = (T.realSpectralPVM hT).HasSimpleSpectrum := (rfl)

/-- Characterization of `ContinuousLinearMap.HasSimpleSpectrum` via cyclic vectors. -/
@[simp, grind =] theorem hasSimpleSpectrum_iff (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    T.HasSimpleSpectrum hT ↔ ∃ v : H, (T.realSpectralPVM hT).IsCyclicVector v := by
  rw [hasSimpleSpectrum_def, TauCeti.ProjValMeasure.hasSimpleSpectrum_iff]

end BoundedSelfAdjoint

end ContinuousLinearMap

namespace LinearPMap

section OperatorAcAndCyclic

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

private lemma realAcSpectrum_eq_pvm_acSpectrum (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    A.realAcSpectrum hA = (A.realSpectralPVM hA).acSpectrum := by
  rw [LinearPMap.realAcSpectrum_def, TauCeti.ProjValMeasure.acSpectrum_def]

/-- An unbounded self-adjoint operator `A : H →ₗ.[ℂ] H` has *simple spectrum* if its real spectral
projection-valued measure admits a cyclic vector. -/
def HasSimpleSpectrum (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : Prop :=
  (A.realSpectralPVM hA).HasSimpleSpectrum

/-- Definitional unfolding of `LinearPMap.HasSimpleSpectrum`. -/
theorem hasSimpleSpectrum_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    A.HasSimpleSpectrum hA = (A.realSpectralPVM hA).HasSimpleSpectrum := (rfl)

/-- Characterization of `LinearPMap.HasSimpleSpectrum` via cyclic vectors. -/
@[simp, grind =] theorem hasSimpleSpectrum_iff (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    A.HasSimpleSpectrum hA ↔ ∃ v : H, (A.realSpectralPVM hA).IsCyclicVector v := by
  rw [hasSimpleSpectrum_def, TauCeti.ProjValMeasure.hasSimpleSpectrum_iff]

/-- Unitary conjugation preserves `LinearPMap.HasSimpleSpectrum`. -/
theorem hasSimpleSpectrum_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    (LinearPMap.unitaryConj U A).HasSimpleSpectrum (isSelfAdjoint_unitaryConj hA) ↔
      A.HasSimpleSpectrum hA := by
  rw [hasSimpleSpectrum_def, hasSimpleSpectrum_def, realSpectralPVM_unitaryConj,
    TauCeti.ProjValMeasure.hasSimpleSpectrum_unitaryConj_iff]

/-- Compatibility of `realAcSpectrum` between a bounded self-adjoint operator `T` and
`T.toPMap ⊤`. -/
@[simp] theorem realAcSpectrum_toPMap_top {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((T : H →ₗ[ℂ] H).toPMap ⊤).realAcSpectrum (isSelfAdjoint_toPMap_top hT) =
      T.realAcSpectrum hT := by
  rw [realAcSpectrum_eq_pvm_acSpectrum, ContinuousLinearMap.realAcSpectrum_def,
    realSpectralPVM_toPMap_top]

/-- Compatibility of `HasSimpleSpectrum` between a bounded self-adjoint operator `T` and
`T.toPMap ⊤`. -/
theorem hasSimpleSpectrum_toPMap_top_iff {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((T : H →ₗ[ℂ] H).toPMap ⊤).HasSimpleSpectrum (isSelfAdjoint_toPMap_top hT) ↔
      T.HasSimpleSpectrum hT := by
  rw [hasSimpleSpectrum_def, ContinuousLinearMap.hasSimpleSpectrum_def,
    realSpectralPVM_toPMap_top]

/-- **Diagonal shifted resolvent as Stieltjes/Cauchy transform**: for a self-adjoint operator `A`,
every nonreal `z : ℂ`, and every vector `v : H`, `⟪v, A.subInv z v⟫_ℂ` equals the Borel/Stieltjes
`resolventTransform` of `(A.realSpectralPVM hA).diag v` at `z`. -/
theorem inner_subInv_self_eq_resolventTransform {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0) (v : H) :
    ⟪v, A.subInv z v⟫_ℂ = MeasureTheory.resolventTransform ((A.realSpectralPVM hA).diag v) z := by
  have hz_res : z ∈ A.resolventSet := hA.mem_resolventSet_of_im_ne_zero hz
  rw [subInv_apply hz_res, inner_neg_right, resolvent_eq_integral_realSpectralPVM hA hz,
    ← (A.realSpectralPVM hA).integral_diag_eq_inner_integral,
    MeasureTheory.resolventTransform_apply, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [TauCeti.ProjValMeasure.resolventSymbol_apply, _root_.resolvent, Ring.inverse_eq_inv',
    Complex.coe_algebraMap, ← inv_neg, neg_sub]

/-- For every vector `v : H`, the topological support of `(A.realSpectralPVM hA).diag v` is
contained in the real spectrum `{r : ℝ | (r : ℂ) ∈ A.spectrum}`. -/
theorem support_diag_realSpectralPVM_subset_spectrum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v : H) :
    ((A.realSpectralPVM hA).diag v).support ⊆ {r : ℝ | (r : ℂ) ∈ A.spectrum} := by
  intro r hr
  by_contra hr_not
  have hr_res : (r : ℂ) ∈ A.resolventSet :=
    not_not.mp ((A.mem_spectrum_iff (r : ℂ)).not.mp hr_not)
  have hopen : IsOpen (Complex.ofReal ⁻¹' A.resolventSet) :=
    A.isOpen_resolventSet.preimage Complex.continuous_ofReal
  have hdisj : Disjoint (Complex.ofReal ⁻¹' A.resolventSet) (Complex.ofReal ⁻¹' A.spectrum) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ (A.mem_spectrum_iff (t : ℂ)).mp ht2 ht1
  have hproj0 := realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA hopen.measurableSet hdisj
  have hdiag0 : (A.realSpectralPVM hA).diag v (Complex.ofReal ⁻¹' A.resolventSet) = 0 := by
    rw [(A.realSpectralPVM hA).diag_apply_eq_zero_iff hopen.measurableSet, hproj0]
    rfl
  exact Measure.subset_compl_support_of_isOpen hopen hdiag0 hr_res hr

/-- `A.realAcSpectrum hA` is contained in `{r : ℝ | (r : ℂ) ∈ A.spectrum}`. -/
theorem realAcSpectrum_subset_spectrum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.realAcSpectrum hA ⊆ {r : ℝ | (r : ℂ) ∈ A.spectrum} := by
  rw [realAcSpectrum_def]
  have hclosed : _root_.IsClosed {r : ℝ | (r : ℂ) ∈ A.spectrum} := by
    have heq : {r : ℝ | (r : ℂ) ∈ A.spectrum} = (Complex.ofReal ⁻¹' A.resolventSet)ᶜ := by
      ext r; simp [LinearPMap.mem_spectrum_iff]
    rw [heq]
    exact isClosed_compl_iff.mpr (A.isOpen_resolventSet.preimage Complex.continuous_ofReal)
  exact closure_minimal
    (iUnion_subset fun ψ ↦ support_diag_realSpectralPVM_subset_spectrum hA _) hclosed

/-- **Cyclic-vector identification of the real spectrum**: if `v` is cyclic for
`A.realSpectralPVM hA`, then `{r : ℝ | (r : ℂ) ∈ A.spectrum}` equals the support of
`(A.realSpectralPVM hA).diag v`. -/
theorem realSpectrum_eq_support_diag_of_isCyclicVector {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {v : H} (hv : (A.realSpectralPVM hA).IsCyclicVector v) :
    {r : ℝ | (r : ℂ) ∈ A.spectrum} = ((A.realSpectralPVM hA).diag v).support := by
  refine Subset.antisymm (fun r hr ↦ ?_) (support_diag_realSpectralPVM_subset_spectrum hA v)
  rw [Measure.support_eq_forall_isOpen]
  intro U hrU hU
  rw [pos_iff_ne_zero]
  intro hdiag0
  have hS := (TauCeti.ProjValMeasure.isCyclicVector_iff_singleton _ v).mp hv
  have hproj0 : (A.realSpectralPVM hA).proj U hU.measurableSet = 0 := by
    rw [(A.realSpectralPVM hA).proj_eq_zero_iff_forall_mem_diag_eq_zero hS hU.measurableSet]
    rintro u rfl
    exact hdiag0
  exact realSpectralPVM_proj_ne_zero_of_isOpen hA hU ⟨r, hrU, hr⟩ hproj0

/-- **Singleton spectral projection and eigenspace**: for a self-adjoint operator `A`, `r : ℝ`,
and `x : H`, `x ∈ ((A.realSpectralPVM hA).proj {r} _).range` if and only if `x ∈ A.domain`
and `A ⟨x, hx⟩ = (r : ℂ) • x`. -/
private theorem mem_range_realSpectralPVM_singleton_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (r : ℝ) (x : H) :
    x ∈ ((A.realSpectralPVM hA).proj {r} (measurableSet_singleton r)).range ↔
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (r : ℂ) • x := by
  set P := A.realSpectralPVM hA
  rw [P.mem_range_proj_iff (measurableSet_singleton r),
    P.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton r)]
  constructor
  · intro hcompl
    have hae_eq : ∀ᵐ t ∂P.diag x, t = r := by
      have hmem : ({r} : Set ℝ) ∈ ae (P.diag x) := mem_ae_iff.mpr hcompl
      filter_upwards [hmem] with t ht
      exact mem_singleton_iff.mp ht
    have hx_dom : x ∈ A.domain := by
      rw [mem_domain_iff_integrable_sq_realSpectralPVM hA]
      exact (integrable_const (r ^ 2)).congr (hae_eq.mono fun t ht ↦ by rw [ht])
    refine ⟨hx_dom, ?_⟩
    set u : A.domain := ⟨x, hx_dom⟩
    suffices hnorm0 : ‖A u - (r : ℂ) • x‖ ^ 2 = 0 by
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hnorm0))
    have hre : RCLike.re ⟪x, A u⟫_ℂ = r * ‖x‖ ^ 2 := by
      have hconst_int : ∫ t : ℝ, (t : ℂ) ∂(P.diag x) = (r : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        have hae : (fun t : ℝ ↦ (t : ℂ)) =ᵐ[P.diag x] fun _ ↦ (r : ℂ) :=
          hae_eq.mono fun t ht ↦ by rw [ht]
        rw [integral_congr_ae hae, integral_const, P.diag_real_univ, Complex.real_smul, mul_comm]
      have hinner := inner_self_apply_eq_integral_realSpectralPVM hA u
      rw [hconst_int] at hinner
      change (⟪(u : H), A u⟫_ℂ).re = r * ‖x‖ ^ 2
      rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
      ring
    have hsq_int : ‖A u‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
      have hae : (fun t : ℝ ↦ t ^ 2) =ᵐ[P.diag x] fun _ ↦ r ^ 2 :=
        hae_eq.mono fun t ht ↦ by rw [ht]
      rw [norm_sq_apply_eq_integral_realSpectralPVM hA u, integral_congr_ae hae, integral_const,
        P.diag_real_univ, smul_eq_mul, mul_comm]
    rw [norm_sub_rev, @norm_sub_sq ℂ, hA.isFormalAdjoint.re_inner_smul_self_apply (r : ℂ) u]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    change r ^ 2 * ‖x‖ ^ 2 - 2 * (r * RCLike.re ⟪x, A u⟫_ℂ) + ‖A u‖ ^ 2 = 0
    rw [hre, hsq_int]
    ring
  · rintro ⟨hx_dom, hAx⟩
    set u : A.domain := ⟨x, hx_dom⟩
    have hni : (-Complex.I).im ≠ 0 := by simp
    have hres : P.integral (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hni) x =
        (-Complex.I - (r : ℂ))⁻¹ • x := by
      rw [← resolvent_eq_integral_realSpectralPVM hA hni]
      exact resolvent_apply_of_apply_eq_smul hA.neg_I_mem_resolventSet u hAx
    let φ : TauCeti.BoundedBorelFunction ℝ :=
      TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hni -
        algebraMap ℂ _ ((-Complex.I - (r : ℂ))⁻¹)
    have hφ0 : P.integral φ x = 0 := by
      rw [_root_.map_sub P.integral, Algebra.algebraMap_eq_smul_one, _root_.map_smul P.integral,
        map_one P.integral, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, hres,
        sub_self]
    have hae := (P.integral_apply_eq_zero_iff φ x).mp hφ0
    have hset : ({r} : Set ℝ)ᶜ ⊆ {t : ℝ | φ t ≠ 0} := by
      intro t ht hφt
      have hval : (-Complex.I - (t : ℂ))⁻¹ = (-Complex.I - (r : ℂ))⁻¹ := by
        have h1 : φ t = 0 := hφt
        simp only [φ, TauCeti.BoundedBorelFunction.sub_apply,
          TauCeti.ProjValMeasure.resolventSymbol_apply,
          TauCeti.BoundedBorelFunction.algebraMap_apply, sub_eq_zero] at h1
        exact h1
      have heq := inv_injective hval
      have htr : (t : ℂ) = (r : ℂ) := by linear_combination -heq
      exact ht (Complex.ofReal_injective htr)
    exact measure_mono_null hset (ae_iff.mp hae)

/-- The kernel `ker (A.smulSub r)` inside `A.domain` is the pullback of the range of the singleton
spectral projection `(A.realSpectralPVM hA).proj {r}`. -/
theorem ker_smulSub_eq_comap_range_realSpectralPVM_singleton {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (r : ℝ) :
    LinearMap.ker (A.smulSub (r : ℂ)) =
      (((A.realSpectralPVM hA).proj {r} (measurableSet_singleton r)).range).comap
        A.domain.subtype := by
  ext x
  rw [LinearMap.mem_ker, smulSub_apply, sub_eq_zero, eq_comm, Submodule.mem_comap,
    Submodule.subtype_apply, mem_range_realSpectralPVM_singleton_iff hA r (x : H)]
  exact ⟨fun h ↦ ⟨x.2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- A real number `r` belongs to `A.realPointSpectrum` if and only if the singleton spectral
projection `(A.realSpectralPVM hA).proj {r}` is nonzero. -/
theorem mem_realPointSpectrum_iff_proj_singleton_ne_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (r : ℝ) :
    r ∈ A.realPointSpectrum ↔
      (A.realSpectralPVM hA).proj {r} (measurableSet_singleton r) ≠ 0 := by
  rw [mem_realPointSpectrum_iff, mem_pointSpectrum_iff]
  constructor
  · rintro ⟨x, hx0, hAx⟩ hproj0
    have hmem : (x : H) ∈ ((A.realSpectralPVM hA).proj {r} (measurableSet_singleton r)).range :=
      (mem_range_realSpectralPVM_singleton_iff hA r (x : H)).mpr ⟨x.2, hAx⟩
    rcases hmem with ⟨y, hy⟩
    rw [hproj0] at hy
    exact hx0 hy.symm
  · intro hne
    have hex : ∃ y : H, (A.realSpectralPVM hA).proj {r} (measurableSet_singleton r) y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (ContinuousLinearMap.ext fun y ↦ hall y)
    obtain ⟨y, hy⟩ := hex
    set w := (A.realSpectralPVM hA).proj {r} (measurableSet_singleton r) y
    obtain ⟨hw_dom, hAw⟩ := (mem_range_realSpectralPVM_singleton_iff hA r w).mp ⟨y, rfl⟩
    exact ⟨⟨w, hw_dom⟩, hy, hAw⟩

/-- **Cyclic-vector eigenvalue criterion**: if `v` is cyclic for `A.realSpectralPVM hA`, then
`r ∈ A.realPointSpectrum` if and only if `(A.realSpectralPVM hA).diag v {r} ≠ 0`. -/
theorem mem_realPointSpectrum_iff_diag_singleton_ne_zero_of_isCyclicVector {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {v : H} (hv : (A.realSpectralPVM hA).IsCyclicVector v) (r : ℝ) :
    r ∈ A.realPointSpectrum ↔ (A.realSpectralPVM hA).diag v {r} ≠ 0 := by
  rw [mem_realPointSpectrum_iff_proj_singleton_ne_zero hA r, not_iff_not]
  have hS := (TauCeti.ProjValMeasure.isCyclicVector_iff_singleton _ v).mp hv
  rw [(A.realSpectralPVM hA).proj_eq_zero_iff_forall_mem_diag_eq_zero hS
    (measurableSet_singleton r)]
  simp

/-- On a nontrivial complex Hilbert space, the real spectrum `{r : ℝ | (r : ℂ) ∈ A.spectrum}` of
every self-adjoint operator `A` is nonempty. -/
theorem nonempty_ofReal_preimage_spectrum [Nontrivial H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) :
    {r : ℝ | (r : ℂ) ∈ A.spectrum}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hne_univ : (A.realSpectralPVM hA).diag v ≠ 0 := by
    intro h0
    have huniv : (A.realSpectralPVM hA).diag v Set.univ = 0 := by rw [h0]; simp
    rw [(A.realSpectralPVM hA).diag_univ] at huniv
    exact hv (eNorm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp huniv))
  exact (Measure.nonempty_support hne_univ).mono
    (support_diag_realSpectralPVM_subset_spectrum hA v)

/-- **Rayleigh–Ritz lower bound**: if `{r : ℝ | (r : ℂ) ∈ A.spectrum}` is bounded below, then for
every nonzero `x ∈ A.domain`,
`sInf {r : ℝ | (r : ℂ) ∈ A.spectrum} ≤ (⟪x, A x⟫_ℂ).re / ‖x‖ ^ 2`. -/
theorem sInf_realSpectrum_le_rayleighQuotient {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hbdd : BddBelow {r : ℝ | (r : ℂ) ∈ A.spectrum})
    {x : A.domain} (hx : (x : H) ≠ 0) :
    sInf {r : ℝ | (r : ℂ) ∈ A.spectrum} ≤ (⟪(x : H), A x⟫_ℂ).re / ‖(x : H)‖ ^ 2 := by
  set P := A.realSpectralPVM hA
  set μ := P.diag (x : H)
  let m : ℝ := sInf {r : ℝ | (r : ℂ) ∈ A.spectrum}
  have hx_pos : 0 < ‖(x : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [le_div_iff₀ hx_pos]
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) μ :=
    (mem_domain_iff_integrable_sq_realSpectralPVM hA (x : H)).mp x.2
  have hint_id : Integrable (fun t : ℝ ↦ t) μ := by
    refine ((integrable_const (1 : ℝ)).add hint_sq).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hre : (⟪(x : H), A x⟫_ℂ).re = ∫ t : ℝ, t ∂μ := by
    rw [inner_self_apply_eq_integral_realSpectralPVM hA x, integral_complex_ofReal,
      Complex.ofReal_re]
  have hae_ge : ∀ᵐ t ∂μ, m ≤ t := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with t ht
    exact csInf_le hbdd (support_diag_realSpectralPVM_subset_spectrum hA (x : H) ht)
  have hconst : m * ‖(x : H)‖ ^ 2 = ∫ _ : ℝ, m ∂μ := by
    rw [integral_const, P.diag_real_univ, smul_eq_mul, mul_comm]
  rw [hre, hconst]
  exact integral_mono_ae (integrable_const m) hint_id hae_ge

/-- **Rayleigh–Ritz lower bound under `HasLowerBound`**: if `A` is self-adjoint and bounded below
(`A.HasLowerBound γ`), then for every nonzero `x ∈ A.domain`,
`sInf {r : ℝ | (r : ℂ) ∈ A.spectrum} ≤ (⟪x, A x⟫_ℂ).re / ‖x‖ ^ 2`. -/
theorem sInf_realSpectrum_le_rayleighQuotient_of_hasLowerBound {A : H →ₗ.[ℂ] H}
    {γ : ℝ} (hA : IsSelfAdjoint A) (hbound : A.HasLowerBound γ)
    {x : A.domain} (hx : (x : H) ≠ 0) :
    sInf {r : ℝ | (r : ℂ) ∈ A.spectrum} ≤ (⟪(x : H), A x⟫_ℂ).re / ‖(x : H)‖ ^ 2 :=
  sInf_realSpectrum_le_rayleighQuotient hA
    ⟨γ, fun r hr ↦ hA.hasLowerBound_imp_bddBelow_realSpectrum hbound r hr⟩ hx

end OperatorAcAndCyclic

end LinearPMap

/-! ### 3. Spectral mapping for `A.inverse` of injective self-adjoint operators -/

private lemma support_map_inv_of_zero_null {μ : Measure ℝ} (h0 : μ {0} = 0) :
    (μ.map (fun t : ℝ ↦ t⁻¹)).support = closure ((fun t : ℝ ↦ t⁻¹) '' (μ.support \ {0})) := by
  have hmap0 : (μ.map (fun t : ℝ ↦ t⁻¹)) {0} = 0 := by
    rw [Measure.map_apply measurable_inv (measurableSet_singleton 0), inv_preimage, inv_singleton,
      inv_zero]
    exact h0
  refine Subset.antisymm (fun y hy ↦ ?_)
    (closure_minimal ?_ Measure.isClosed_support)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hball_pos : 0 < (μ.map (fun t : ℝ ↦ t⁻¹)) (Metric.ball y ε) :=
      (Measure.mem_support_iff_forall y).mp hy _ (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hε))
    have hdiff_pos : 0 < (μ.map (fun t : ℝ ↦ t⁻¹)) (Metric.ball y ε \ {0}) := by
      by_contra hle
      have hnull : (μ.map (fun t : ℝ ↦ t⁻¹)) (Metric.ball y ε \ {0}) = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hle)
      have hcov : Metric.ball y ε ⊆ (Metric.ball y ε \ {0}) ∪ {0} := fun z hz ↦ by
        by_cases hz0 : z = 0
        · exact Or.inr hz0
        · exact Or.inl ⟨hz, hz0⟩
      exact hball_pos.ne' (measure_mono_null hcov (measure_union_null hnull hmap0))
    have hpre_pos : 0 < μ ((fun t : ℝ ↦ t⁻¹) ⁻¹' (Metric.ball y ε \ {0})) := by
      rwa [Measure.map_apply measurable_inv
        (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet] at hdiff_pos
    obtain ⟨t, ht_pre, ht_supp⟩ := Measure.nonempty_inter_support_of_pos hpre_pos
    have ht0 : t ≠ 0 := fun h ↦ ht_pre.2 (by simp [h])
    refine ⟨t⁻¹, ⟨t, ⟨ht_supp, ht0⟩, rfl⟩, ?_⟩
    simpa [dist_comm] using ht_pre.1
  · rintro _ ⟨t, ⟨ht_supp, ht0⟩, rfl⟩
    exact Measure.mem_support_map_of_continuousAt measurable_inv.aemeasurable
      (continuousAt_inv₀ ht0) ht_supp

private lemma volume_map_inv_null {B : Set ℝ} (hvol : volume B = 0) :
    volume ((fun t : ℝ ↦ t⁻¹) ⁻¹' B) = 0 := by
  have hpre : (fun t : ℝ ↦ t⁻¹) ⁻¹' B ⊆ (fun t : ℝ ↦ t⁻¹) '' (B \ {0}) ∪ {0} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · exact Or.inl ⟨x⁻¹, ⟨by simpa using hx, inv_ne_zero hx0⟩, inv_inv x⟩
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t⁻¹) (B \ {0}) :=
    fun t ht ↦ (differentiableAt_inv ht.2).differentiableWithinAt
  have himg0 : volume ((fun t : ℝ ↦ t⁻¹) '' (B \ {0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null Set.sdiff_subset hvol)
  exact measure_mono_null hpre (measure_union_null himg0 Real.volume_singleton)

private lemma absolutelyContinuous_map_inv_iff {μ : Measure ℝ} :
    μ.map (fun t : ℝ ↦ t⁻¹) ≪ volume ↔ μ ≪ volume := by
  constructor
  · intro hmac
    refine Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ ?_
    have hpre : B ⊆ (fun t : ℝ ↦ t⁻¹) ⁻¹' ((fun t : ℝ ↦ t⁻¹) ⁻¹' B) :=
      fun x hx ↦ by simpa using hx
    have h1 : (μ.map (fun t : ℝ ↦ t⁻¹)) ((fun t : ℝ ↦ t⁻¹) ⁻¹' B) = 0 :=
      hmac (volume_map_inv_null hvol)
    have h2 : μ ((fun t : ℝ ↦ t⁻¹) ⁻¹' ((fun t : ℝ ↦ t⁻¹) ⁻¹' B)) = 0 := by
      rwa [Measure.map_apply measurable_inv (measurable_inv hB)] at h1
    exact measure_mono_null hpre h2
  · intro hac
    refine Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ ?_
    rw [Measure.map_apply measurable_inv hB]
    exact hac (volume_map_inv_null hvol)

namespace LinearPMap

section InverseSpectralMapping

private lemma ker_eq_bot_of_zero_notMem_pointSpectrum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H}
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) : A.ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro x hAx
  apply Subtype.ext
  by_contra hx0
  exact hinj ⟨x, hx0, by rw [hAx, zero_smul]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Self-adjointness of the operator inverse**: if `A : H →ₗ.[ℂ] H` is self-adjoint and `0` is
not in `A.pointSpectrum`, then `A.inverse` is self-adjoint. -/
theorem isSelfAdjoint_inverse {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) : IsSelfAdjoint A.inverse := by
  have hker : A.ker = ⊥ := ker_eq_bot_of_zero_notMem_pointSpectrum hinj
  have hdense : Dense (A.inverse.domain : Set H) := by
    have hdom : (A.inverse.domain : Set H) = ((A.smulSub (0 : ℂ)).range : Set H) := by
      rw [A.inverse_domain]
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, smulSub_apply, zero_smul, zero_sub]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩
      · rw [A.map_neg, neg_neg]; exact hx
      · change A (-x) = y; rw [A.map_neg, hx]
    rw [hdom]
    exact hA.dense_range_smulSub_of_notMem_pointSpectrum (r := 0) (by simpa using hinj)
  have hsym : A.inverse.IsFormalAdjoint A.inverse := by
    intro y₁ y₂
    obtain ⟨x₁, hx₁⟩ : (y₁ : H) ∈ A.toFun.range := A.inverse_domain ▸ y₁.2
    obtain ⟨x₂, hx₂⟩ : (y₂ : H) ∈ A.toFun.range := A.inverse_domain ▸ y₂.2
    have inv₁ : A.inverse y₁ = (x₁ : H) := A.inverse_apply_eq hker hx₁
    have inv₂ : A.inverse y₂ = (x₂ : H) := A.inverse_apply_eq hker hx₂
    change ⟪A.inverse y₁, (y₂ : H)⟫_ℂ = ⟪(y₁ : H), A.inverse y₂⟫_ℂ
    rw [inv₁, inv₂, ← hx₁, ← hx₂]
    exact (hA.isFormalAdjoint x₁ x₂).symm
  have hle : A.inverse ≤ (A.inverse)† := hsym.le_adjoint hdense
  have hdom_le : (A.inverse)†.domain ≤ A.inverse.domain := by
    intro w hw
    set z : H := (A.inverse)† ⟨w, hw⟩
    have hpair : ∀ x : A.domain, ⟪w, (x : H)⟫_ℂ = ⟪z, A x⟫_ℂ := fun x ↦ by
      have hAx_mem : A x ∈ A.inverse.domain := by rw [A.inverse_domain]; exact ⟨x, rfl⟩
      have hinvAx : A.inverse ⟨A x, hAx_mem⟩ = (x : H) := A.inverse_apply_eq hker rfl
      have hadj := adjoint_isFormalAdjoint hdense ⟨w, hw⟩ ⟨A x, hAx_mem⟩
      change ⟪z, A x⟫_ℂ = ⟪w, A.inverse ⟨A x, hAx_mem⟩⟫_ℂ at hadj
      rw [hinvAx] at hadj
      exact hadj.symm
    have hz_adj : z ∈ A†.domain := mem_adjoint_domain_of_exists z ⟨w, hpair⟩
    have hz_dom : z ∈ A.domain := (LinearPMap.isSelfAdjoint_def.mp hA) ▸ hz_adj
    have hAz : A ⟨z, hz_dom⟩ = w := by
      have heq_adj : A† ⟨z, hz_adj⟩ = w := adjoint_apply_eq hA.dense_domain ⟨z, hz_adj⟩ hpair
      have hval : A† ⟨z, hz_adj⟩ = A ⟨z, hz_dom⟩ :=
        (LinearPMap.ext_iff.mp (LinearPMap.isSelfAdjoint_def.mp hA)).2 (x := z)
          (hf := hz_adj) (hg := hz_dom)
      exact hval.symm.trans heq_adj
    rw [A.inverse_domain]
    exact ⟨⟨z, hz_dom⟩, hAz⟩
  rw [LinearPMap.isSelfAdjoint_def]
  exact (eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_le)).symm

/-- **Spectral measure of `A.inverse`**: for an injective self-adjoint operator `A`, the real
spectral projection-valued measure of `A.inverse` is the pushforward of `A.realSpectralPVM hA`
along `t ↦ t⁻¹`. -/
theorem realSpectralPVM_inverse {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) :
    A.inverse.realSpectralPVM (isSelfAdjoint_inverse hA hinj) =
      (A.realSpectralPVM hA).map (fun t : ℝ ↦ t⁻¹) measurable_inv := by
  have hker : A.ker = ⊥ := ker_eq_bot_of_zero_notMem_pointSpectrum hinj
  set P := A.realSpectralPVM hA
  have hni : (-Complex.I).im ≠ 0 := by simp
  have hpi : Complex.I.im ≠ 0 := by simp
  have hproj0 : P.proj {0} (measurableSet_singleton 0) = 0 := by
    by_contra hne
    exact hinj ((mem_realPointSpectrum_iff_proj_singleton_ne_zero hA 0).mpr hne)
  have hae_ne : ∀ᶠ t : ℝ in P.ae, t ≠ 0 :=
    (P.proj_eq_zero_iff_compl_mem_ae {0} (measurableSet_singleton 0)).mp hproj0
  symm
  refine eq_realSpectralPVM_of_integral_resolvent (isSelfAdjoint_inverse hA hinj) (hz := hni) ?_
  rw [TauCeti.ProjValMeasure.integral_map]
  let g : TauCeti.BoundedBorelFunction ℝ :=
    Complex.I • 1 + TauCeti.ProjValMeasure.resolventSymbol Complex.I hpi
  have hae_eq : ⇑(TauCeti.BoundedBorelFunction.compStarAlgHom' (fun t : ℝ ↦ t⁻¹) measurable_inv
      (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hni)) =ᶠ[P.ae] ⇑g := by
    filter_upwards [hae_ne] with t ht0
    simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
      TauCeti.ProjValMeasure.resolventSymbol_apply, g, TauCeti.BoundedBorelFunction.add_apply,
      TauCeti.BoundedBorelFunction.smul_apply, TauCeti.BoundedBorelFunction.one_apply, mul_one]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1 : -Complex.I - (t⁻¹ : ℝ) ≠ 0 :=
      fun h ↦ hni (by simpa using congrArg Complex.im h)
    have h2 : Complex.I - (t : ℂ) ≠ 0 :=
      fun h ↦ hpi (by simpa using congrArg Complex.im h)
    rw [Complex.ofReal_inv] at h1 ⊢
    apply mul_right_cancel₀ h1
    rw [inv_mul_cancel₀ h1]
    apply mul_right_cancel₀ h2
    apply mul_right_cancel₀ htC
    have ha : (Complex.I + (Complex.I - (t : ℂ))⁻¹) * (Complex.I - (t : ℂ)) =
        Complex.I * (Complex.I - (t : ℂ)) + 1 := by
      rw [add_mul, inv_mul_cancel₀ h2]
    have hb : (-Complex.I - (t : ℂ)⁻¹) * (t : ℂ) = -Complex.I * (t : ℂ) - 1 := by
      rw [sub_mul, inv_mul_cancel₀ htC]
    calc 1 * (Complex.I - (t : ℂ)) * (t : ℂ)
        = Complex.I * (t : ℂ) - (t : ℂ) ^ 2 := by ring
      _ = (Complex.I * (Complex.I - (t : ℂ)) + 1) * (-Complex.I * (t : ℂ) - 1) := by
            have h1' : Complex.I * (Complex.I - (t : ℂ)) + 1 = -Complex.I * (t : ℂ) := by
              rw [mul_sub, Complex.I_mul_I]; ring
            rw [h1']; linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
      _ = ((Complex.I + (Complex.I - (t : ℂ))⁻¹) * (Complex.I - (t : ℂ))) *
            ((-Complex.I - (t : ℂ)⁻¹) * (t : ℂ)) := by rw [ha, hb]
      _ = (Complex.I + (Complex.I - (t : ℂ))⁻¹) * (-Complex.I - (t : ℂ)⁻¹) *
            (Complex.I - (t : ℂ)) * (t : ℂ) := by ring
  rw [P.integral_congr_ae hae_eq, _root_.map_add P.integral, _root_.map_smul P.integral,
    map_one P.integral, ← resolvent_eq_integral_realSpectralPVM hA hpi]
  set R : H →L[ℂ] H := Complex.I • 1 + A.resolvent Complex.I
  have hIp : Complex.I * (-Complex.I) = (1 : ℂ) := by simp [Complex.I_mul_I]
  have hIn : (-Complex.I) * Complex.I = (1 : ℂ) := by simp [Complex.I_mul_I]
  have hRy_eq (y : H) : R y = A ⟨A.resolvent Complex.I ((-Complex.I) • y),
      resolvent_mem_domain hA.I_mem_resolventSet ((-Complex.I) • y)⟩ := by
    rw [apply_resolvent hA.I_mem_resolventSet ((-Complex.I) • y), _root_.map_smul, smul_smul,
      hIp, one_smul]
    simp only [R, _root_.add_apply, _root_.smul_apply, one_apply_eq_self]
    module
  have hmem (y : H) : R y ∈ A.inverse.domain := by
    rw [A.inverse_domain, hRy_eq y]
    exact ⟨_, rfl⟩
  symm
  refine resolvent_eq_of_isResolventAt ⟨hmem, fun y ↦ ?_, fun w ↦ ?_⟩
  · have hinvR : A.inverse ⟨R y, hmem y⟩ = A.resolvent Complex.I ((-Complex.I) • y) :=
      A.inverse_apply_eq hker (y := ⟨R y, hmem y⟩)
        (x := ⟨A.resolvent Complex.I ((-Complex.I) • y),
          resolvent_mem_domain hA.I_mem_resolventSet ((-Complex.I) • y)⟩) (hRy_eq y).symm
    rw [hinvR, _root_.map_smul]
    simp only [R, _root_.add_apply, _root_.smul_apply, one_apply_eq_self, smul_add, smul_smul,
      hIn, one_smul]
    module
  · obtain ⟨x, hx⟩ : (w : H) ∈ A.toFun.range := A.inverse_domain ▸ w.2
    have hinv_w : A.inverse w = (x : H) := A.inverse_apply_eq hker hx
    have hAx_eq : A x = (w : H) := hx
    set v : H := (-Complex.I) • (w : H) - A.inverse w
    have hv_eq : v = (-Complex.I) • A x - (x : H) := by rw [← hinv_w, hAx_eq]
    have hw_eq : Complex.I • (x : H) - A x = (-Complex.I) • v := by
      rw [hv_eq, smul_sub, smul_smul]
      have hII : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp [Complex.I_mul_I]
      rw [hII]
      module
    have hres_v : A.resolvent Complex.I v = Complex.I • (x : H) := by
      have h1 := resolvent_smul_sub_apply hA.I_mem_resolventSet x
      rw [hw_eq, _root_.map_smul] at h1
      have h2 := congrArg (Complex.I • ·) h1
      rwa [smul_smul, hIp, one_smul] at h2
    change R v = (w : H)
    simp only [R, _root_.add_apply, _root_.smul_apply, one_apply_eq_self, hres_v]
    rw [hv_eq, smul_sub, smul_smul, hIp, one_smul, ← hAx_eq]
    module

/-- Cyclicity of a vector is preserved between `A.realSpectralPVM hA` and
`A.inverse.realSpectralPVM`. -/
theorem isCyclicVector_realSpectralPVM_inverse_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) (v : H) :
    (A.inverse.realSpectralPVM (isSelfAdjoint_inverse hA hinj)).IsCyclicVector v ↔
      (A.realSpectralPVM hA).IsCyclicVector v := by
  rw [realSpectralPVM_inverse hA hinj, TauCeti.ProjValMeasure.isCyclicVector_iff,
    TauCeti.ProjValMeasure.isCyclicVector_iff]
  have hset :
      {w : H | ∃ (B : Set ℝ) (hB : MeasurableSet B),
        w = ((A.realSpectralPVM hA).map (fun t : ℝ ↦ t⁻¹) measurable_inv).proj B hB v} =
      {w : H | ∃ (B : Set ℝ) (hB : MeasurableSet B),
        w = (A.realSpectralPVM hA).proj B hB v} := by
    ext w
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨(fun t : ℝ ↦ t⁻¹) ⁻¹' B, measurable_inv hB, by
        rw [TauCeti.ProjValMeasure.map_proj]⟩
    · rintro ⟨B, hB, rfl⟩
      refine ⟨(fun t : ℝ ↦ t⁻¹) ⁻¹' B, measurable_inv hB, ?_⟩
      rw [TauCeti.ProjValMeasure.map_proj]
      have hpre : (fun t : ℝ ↦ t⁻¹) ⁻¹' ((fun t : ℝ ↦ t⁻¹) ⁻¹' B) = B := by ext t; simp
      congr! 2
      exact hpre.symm
  rw [hset]

/-- `A.inverse` has simple spectrum if and only if `A` has simple spectrum. -/
theorem hasSimpleSpectrum_inverse_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) :
    A.inverse.HasSimpleSpectrum (isSelfAdjoint_inverse hA hinj) ↔ A.HasSimpleSpectrum hA := by
  simp only [hasSimpleSpectrum_iff, isCyclicVector_realSpectralPVM_inverse_iff hA hinj]

/-- **Eigenvalue spectral mapping for `A.inverse`**: `r ∈ A.inverse.realPointSpectrum` if and only
if `r ≠ 0` and `r⁻¹ ∈ A.realPointSpectrum`. -/
theorem mem_realPointSpectrum_inverse_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) (r : ℝ) :
    r ∈ A.inverse.realPointSpectrum ↔ r ≠ 0 ∧ r⁻¹ ∈ A.realPointSpectrum := by
  have hinv_sa := isSelfAdjoint_inverse hA hinj
  rw [mem_realPointSpectrum_iff_proj_singleton_ne_zero hinv_sa r,
    mem_realPointSpectrum_iff_proj_singleton_ne_zero hA r⁻¹]
  have hpvm := realSpectralPVM_inverse hA hinj
  have hproj : (A.inverse.realSpectralPVM hinv_sa).proj {r} (measurableSet_singleton r) =
      (A.realSpectralPVM hA).proj ((fun t : ℝ ↦ t⁻¹) ⁻¹' {r})
        (measurable_inv (measurableSet_singleton r)) := by
    rw [hpvm, TauCeti.ProjValMeasure.map_proj]
  rw [hproj]
  by_cases hr0 : r = 0
  · subst hr0
    have hpre0 : (fun t : ℝ ↦ t⁻¹) ⁻¹' ({0} : Set ℝ) = {0} := by ext t; simp
    have hproj0 : (A.realSpectralPVM hA).proj {0} (measurableSet_singleton 0) = 0 := by
      by_contra hne
      exact hinj ((mem_realPointSpectrum_iff_proj_singleton_ne_zero hA 0).mpr hne)
    have heq : (A.realSpectralPVM hA).proj ((fun t : ℝ ↦ t⁻¹) ⁻¹' {0})
        (measurable_inv (measurableSet_singleton 0)) = 0 := by
      rw [← hproj0]; congr! 2
    rw [heq]
    simp
  · have hpre : (fun t : ℝ ↦ t⁻¹) ⁻¹' ({r} : Set ℝ) = {r⁻¹} := by ext t; simp
    have heq : (A.realSpectralPVM hA).proj ((fun t : ℝ ↦ t⁻¹) ⁻¹' {r})
        (measurable_inv (measurableSet_singleton r)) =
        (A.realSpectralPVM hA).proj {r⁻¹} (measurableSet_singleton r⁻¹) := by
      congr! 2
    rw [heq]
    simp [hr0]

/-- **Spectral mapping for `A.inverse` away from `0`**: for every `z ≠ 0`,
`z ∈ A.inverse.spectrum ↔ z⁻¹ ∈ A.spectrum`. -/
theorem mem_spectrum_inverse_of_ne_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) {z : ℂ} (hz : z ≠ 0) :
    z ∈ A.inverse.spectrum ↔ z⁻¹ ∈ A.spectrum := by
  have hinv_sa := isSelfAdjoint_inverse hA hinj
  by_cases him : z.im ≠ 0
  · have him_inv : z⁻¹.im ≠ 0 := by simp [Complex.inv_im, him, hz]
    exact iff_of_false
      (fun h ↦ (A.inverse.mem_spectrum_iff z).mp h (hinv_sa.mem_resolventSet_of_im_ne_zero him))
      (fun h ↦ (A.mem_spectrum_iff z⁻¹).mp h (hA.mem_resolventSet_of_im_ne_zero him_inv))
  · rw [not_not] at him
    have hzr : z = (z.re : ℂ) := Complex.ext rfl him
    have hzre0 : z.re ≠ 0 := fun h0 ↦ hz (by rw [hzr, h0]; simp)
    rw [hzr, ← Complex.ofReal_inv, A.inverse.mem_spectrum_iff, A.mem_spectrum_iff, not_iff_not]
    have hker : A.ker = ⊥ := ker_eq_bot_of_zero_notMem_pointSpectrum hinj
    have hzc : (z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzre0
    constructor
    · intro hres
      let R : H →L[ℂ] H :=
        (z.re : ℂ) • (1 - (z.re : ℂ) • A.inverse.resolvent (z.re : ℂ))
      have hRy (y : H) : R y =
          -(z.re : ℂ) • A.inverse ⟨A.inverse.resolvent (z.re : ℂ) y,
            resolvent_mem_domain hres y⟩ := by
        rw [apply_resolvent hres y]
        simp only [R, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self]
        module
      have hmem (y : H) : R y ∈ A.domain := by
        rw [hRy y]
        obtain ⟨x, hx⟩ : (A.inverse.resolvent (z.re : ℂ) y) ∈ A.toFun.range :=
          A.inverse_domain ▸ resolvent_mem_domain hres y
        have hinv_eq : A.inverse ⟨A.inverse.resolvent (z.re : ℂ) y, resolvent_mem_domain hres y⟩ =
            (x : H) := A.inverse_apply_eq hker hx
        rw [hinv_eq]
        exact A.domain.smul_mem _ x.2
      refine IsResolventAt.mem_resolventSet (R := R) ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨u, hu⟩ : (A.inverse.resolvent (z.re : ℂ) y) ∈ A.toFun.range :=
          A.inverse_domain ▸ resolvent_mem_domain hres y
        have hAu : A u = A.inverse.resolvent (z.re : ℂ) y := hu
        have hinv_eq : A.inverse ⟨A.inverse.resolvent (z.re : ℂ) y, resolvent_mem_domain hres y⟩ =
            (u : H) := A.inverse_apply_eq hker hu
        have hsub : (⟨R y, hmem y⟩ : A.domain) = (-(z.re : ℂ)) • u :=
          Subtype.ext ((hRy y).trans (by rw [hinv_eq]; simp [neg_smul]))
        rw [hsub, LinearPMap.map_smul, hAu]
        simp only [R, Complex.ofReal_inv, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self]
        rw [smul_smul, inv_mul_cancel₀ hzc, one_smul]
        module
      · have hAx_mem : A x ∈ A.inverse.domain := by rw [A.inverse_domain]; exact ⟨x, rfl⟩
        have hinvAx : A.inverse ⟨A x, hAx_mem⟩ = (x : H) := A.inverse_apply_eq hker rfl
        set v : H := ((z.re⁻¹ : ℝ) : ℂ) • (x : H) - A x
        have hv_eq : (z.re : ℂ) • A x - (x : H) = (-(z.re : ℂ)) • v := by
          simp only [v, Complex.ofReal_inv, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hzc,
            neg_one_smul]
          module
        have hres_Ax : A.inverse.resolvent (z.re : ℂ) ((-(z.re : ℂ)) • v) = A x := by
          rw [← hv_eq, ← hinvAx]
          exact resolvent_smul_sub_apply hres ⟨A x, hAx_mem⟩
        have hres_v : A.inverse.resolvent (z.re : ℂ) v = -((z.re : ℂ)⁻¹ • A x) := by
          rw [_root_.map_smul, neg_smul] at hres_Ax
          have := congrArg ((z.re : ℂ)⁻¹ • ·) hres_Ax
          rw [smul_neg, smul_smul, inv_mul_cancel₀ hzc, one_smul] at this
          linear_combination (norm := module) -this
        change R v = (x : H)
        simp only [R, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self, hres_v, smul_neg,
          smul_smul, mul_inv_cancel₀ hzc, one_smul]
        simp only [v, Complex.ofReal_inv, smul_sub, smul_smul, mul_inv_cancel₀ hzc, one_smul]
        module
    · intro hres
      let S : H →L[ℂ] H :=
        (z.re : ℂ)⁻¹ • (1 - (z.re : ℂ)⁻¹ • A.resolvent ((z.re⁻¹ : ℝ) : ℂ))
      have hSy (y : H) : S y =
          -(z.re : ℂ)⁻¹ • A ⟨A.resolvent ((z.re⁻¹ : ℝ) : ℂ) y,
            resolvent_mem_domain hres y⟩ := by
        rw [apply_resolvent hres y]
        simp only [S, Complex.ofReal_inv, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self]
        module
      have hmem (y : H) : S y ∈ A.inverse.domain := by
        rw [A.inverse_domain, hSy y]
        refine ⟨(-(z.re : ℂ)⁻¹) • ⟨A.resolvent ((z.re⁻¹ : ℝ) : ℂ) y,
          resolvent_mem_domain hres y⟩, ?_⟩
        change A ((-(z.re : ℂ)⁻¹) • ⟨A.resolvent ((z.re⁻¹ : ℝ) : ℂ) y,
          resolvent_mem_domain hres y⟩) = _
        rw [LinearPMap.map_smul, neg_smul]
      refine IsResolventAt.mem_resolventSet (R := S) ⟨hmem, fun y ↦ ?_, fun w ↦ ?_⟩
      · have hinvS : A.inverse ⟨S y, hmem y⟩ =
            -(z.re : ℂ)⁻¹ • A.resolvent ((z.re⁻¹ : ℝ) : ℂ) y := by
          have heqA : A ((-(z.re : ℂ)⁻¹) • ⟨A.resolvent ((z.re⁻¹ : ℝ) : ℂ) y,
              resolvent_mem_domain hres y⟩) = S y := by
            rw [LinearPMap.map_smul, neg_smul, hSy y]
            module
          simpa [neg_smul] using A.inverse_apply_eq hker (y := ⟨S y, hmem y⟩) heqA
        rw [hinvS]
        simp only [S, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self]
        rw [smul_smul, mul_inv_cancel₀ hzc, one_smul]
        module
      · obtain ⟨x, hx⟩ : (w : H) ∈ A.toFun.range := A.inverse_domain ▸ w.2
        have hAx : A x = (w : H) := hx
        have hinv_w : A.inverse w = (x : H) := A.inverse_apply_eq hker hx
        set v : H := (z.re : ℂ) • (w : H) - A.inverse w
        have hv_eq : ((z.re⁻¹ : ℝ) : ℂ) • (x : H) - A x = (-(z.re : ℂ)⁻¹) • v := by
          simp only [v, hinv_w, ← hAx, Complex.ofReal_inv, smul_sub, smul_smul, neg_mul,
            inv_mul_cancel₀ hzc, neg_one_smul]
          module
        have hres_x : A.resolvent ((z.re⁻¹ : ℝ) : ℂ) ((-(z.re : ℂ)⁻¹) • v) = (x : H) := by
          rw [← hv_eq]
          exact resolvent_smul_sub_apply hres x
        have hres_v : A.resolvent ((z.re⁻¹ : ℝ) : ℂ) v = -((z.re : ℂ) • (x : H)) := by
          rw [_root_.map_smul, neg_smul] at hres_x
          have := congrArg ((z.re : ℂ) • ·) hres_x
          rw [smul_neg, smul_smul, mul_inv_cancel₀ hzc, one_smul] at this
          linear_combination (norm := module) -this
        change S v = (w : H)
        simp only [S, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self, hres_v, smul_neg,
          smul_smul, inv_mul_cancel₀ hzc, one_smul]
        simp only [v, hinv_w, smul_sub, smul_smul, inv_mul_cancel₀ hzc, one_smul]
        module

/-- **Characterization of `0 ∈ A.inverse.resolventSet`**: for an injective self-adjoint operator
`A`, `0` belongs to the resolvent set of `A.inverse` if and only if `A` is everywhere defined
(`A.domain = ⊤`); equivalently, `(0 : ℂ) ∈ A.inverse.spectrum ↔ A.domain ≠ ⊤`. -/
theorem zero_mem_resolventSet_inverse_iff_domain_eq_top {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) :
    (0 : ℂ) ∈ A.inverse.resolventSet ↔ A.domain = ⊤ := by
  have hker : A.ker = ⊥ := ker_eq_bot_of_zero_notMem_pointSpectrum hinj
  constructor
  · intro h0
    rw [Submodule.eq_top_iff']
    intro x
    have hmem : A.inverse.resolvent 0 (-x) ∈ A.inverse.domain := resolvent_mem_domain h0 (-x)
    obtain ⟨u, hu⟩ : A.inverse.resolvent 0 (-x) ∈ A.toFun.range := A.inverse_domain ▸ hmem
    have hinv_u : A.inverse ⟨A.inverse.resolvent 0 (-x), hmem⟩ = (u : H) :=
      A.inverse_apply_eq hker hu
    have hr := smul_sub_apply_resolvent h0 (-x)
    rw [zero_smul, zero_sub, hinv_u, neg_inj] at hr
    exact hr ▸ u.2
  · intro htop
    have hmem_top (x : H) : x ∈ A.domain := by rw [htop]; trivial
    let g : H →ₗ[ℂ] H :=
      { toFun := fun x ↦ A ⟨x, hmem_top x⟩
        map_add' := fun x y ↦ A.map_add ⟨x, hmem_top x⟩ ⟨y, hmem_top y⟩
        map_smul' := fun c x ↦ A.map_smul c ⟨x, hmem_top x⟩ }
    have hg_graph : (g.graph : Set (H × H)) = (A.graph : Set (H × H)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, A.mem_graph_iff]
      exact ⟨fun h ↦ ⟨⟨x, hmem_top x⟩, rfl, h.symm⟩,
        fun ⟨u, hu, hAu⟩ ↦ by
          have hux : u = ⟨x, hmem_top x⟩ := Subtype.ext hu
          rw [← hAu, hux]; rfl⟩
    have hg_closed : _root_.IsClosed (g.graph : Set (H × H)) := by
      rw [hg_graph]; exact hA.isClosed
    let G : H →L[ℂ] H := ContinuousLinearMap.ofIsClosedGraph hg_closed
    have hG_apply (x : H) : G x = A ⟨x, hmem_top x⟩ :=
      congrFun (ContinuousLinearMap.coeFn_ofIsClosedGraph hg_closed) x
    let R : H →L[ℂ] H := -G
    have hmem (y : H) : R y ∈ A.inverse.domain := by
      rw [A.inverse_domain]
      refine ⟨⟨-y, hmem_top (-y)⟩, ?_⟩
      change A ⟨-y, hmem_top (-y)⟩ = R y
      have hsub : (⟨-y, hmem_top (-y)⟩ : A.domain) = -⟨y, hmem_top y⟩ := rfl
      rw [hsub, A.map_neg, ← hG_apply y]
      rfl
    refine IsResolventAt.mem_resolventSet (R := R) ⟨hmem, fun y ↦ ?_, fun w ↦ ?_⟩
    · have hinvR : A.inverse ⟨R y, hmem y⟩ = -y := by
        have heqA : A ⟨-y, hmem_top (-y)⟩ = R y := by
          have hsub : (⟨-y, hmem_top (-y)⟩ : A.domain) = -⟨y, hmem_top y⟩ := rfl
          rw [hsub, A.map_neg, ← hG_apply y]; rfl
        exact A.inverse_apply_eq hker (y := ⟨R y, hmem y⟩) heqA
      rw [zero_smul, zero_sub, hinvR, neg_neg]
    · obtain ⟨x, hx⟩ : (w : H) ∈ A.toFun.range := A.inverse_domain ▸ w.2
      have hAx : A x = (w : H) := hx
      have hinv_w : A.inverse w = (x : H) := A.inverse_apply_eq hker hx
      have hsub : (⟨(x : H), hmem_top (x : H)⟩ : A.domain) = x := Subtype.ext rfl
      rw [zero_smul, zero_sub, hinv_w, _root_.map_neg]
      change -(-G (x : H)) = (w : H)
      rw [neg_neg, hG_apply, hsub, hAx]

/-- `0` lies in `A.inverse.spectrum` if and only if `A.domain ≠ ⊤`. -/
theorem zero_mem_spectrum_inverse_iff_domain_ne_top {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) :
    (0 : ℂ) ∈ A.inverse.spectrum ↔ A.domain ≠ ⊤ := by
  rw [A.inverse.mem_spectrum_iff, zero_mem_resolventSet_inverse_iff_domain_eq_top hA hinj]

/-- **Real spectrum of `A.inverse`**: `{r : ℝ | (r : ℂ) ∈ A.inverse.spectrum}` is the closure of
`{r⁻¹ | r ∈ σ_ℝ(A) \ {0}}`. -/
theorem realSpectrum_inverse {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) :
    {r : ℝ | (r : ℂ) ∈ A.inverse.spectrum} =
      _root_.closure ((fun r : ℝ ↦ r⁻¹) '' ({r : ℝ | (r : ℂ) ∈ A.spectrum} \ {0})) := by
  have hinv_sa := isSelfAdjoint_inverse hA hinj
  have hclosed_lhs : _root_.IsClosed {r : ℝ | (r : ℂ) ∈ A.inverse.spectrum} := by
    have heq : {r : ℝ | (r : ℂ) ∈ A.inverse.spectrum} =
        (Complex.ofReal ⁻¹' A.inverse.resolventSet)ᶜ := by
      ext r; simp [LinearPMap.mem_spectrum_iff]
    rw [heq]
    exact isClosed_compl_iff.mpr
      (A.inverse.isOpen_resolventSet.preimage Complex.continuous_ofReal)
  refine Subset.antisymm (fun s hs ↦ ?_) (closure_minimal ?_ hclosed_lhs)
  · by_cases hs0 : s = 0
    · subst hs0
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_contra hnot
      push Not at hnot
      let M : ℝ := ε⁻¹
      have hM_pos : 0 < M := inv_pos.mpr hε
      have hdisj : Disjoint (Ioi M ∪ Iio (-M)) (Complex.ofReal ⁻¹' A.spectrum) := by
        refine Set.disjoint_left.mpr fun t ht ht_spec ↦ ?_
        have ht_abs : M < |t| := by
          rcases ht with ht1 | ht2
          · exact ht1.trans_le (le_abs_self t)
          · exact lt_abs.mpr (Or.inr (by linarith [mem_Iio.mp ht2]))
        have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht_abs; linarith
        have hdist : dist (0 : ℝ) t⁻¹ < ε := by
          rw [Real.dist_eq, zero_sub, abs_neg, abs_inv]
          exact inv_lt_of_inv_lt₀ hε ht_abs
        exact not_lt_of_ge (hnot t⁻¹ ⟨t, ⟨ht_spec, ht0⟩, rfl⟩) hdist
      have hproj_tail0 : (A.realSpectralPVM hA).proj (Ioi M ∪ Iio (-M))
          (measurableSet_Ioi.union measurableSet_Iio) = 0 :=
        realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA _ hdisj
      have hdom_top : A.domain = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro x
        rw [mem_domain_iff_integrable_sq_realSpectralPVM hA]
        have hcompl0 : (A.realSpectralPVM hA).diag x (Icc (-M) M)ᶜ = 0 := by
          have hset : (Icc (-M) M)ᶜ = Ioi M ∪ Iio (-M) := by
            ext t
            simp only [mem_compl_iff, mem_Icc, mem_union, mem_Ioi, mem_Iio]
            constructor
            · intro h
              by_cases h1 : -M ≤ t
              · exact Or.inl (lt_of_not_ge fun h2 ↦ h ⟨h1, h2⟩)
              · exact Or.inr (lt_of_not_ge h1)
            · rintro (h | h) ⟨h1, h2⟩ <;> linarith
          rw [hset, (A.realSpectralPVM hA).diag_apply_eq_zero_iff
            (measurableSet_Ioi.union measurableSet_Iio), hproj_tail0]
          rfl
        have hae_mem : ∀ᵐ t ∂(A.realSpectralPVM hA).diag x, t ∈ Icc (-M) M :=
          mem_ae_iff.mpr hcompl0
        refine (integrable_const (M ^ 2)).mono' (continuous_pow 2).aestronglyMeasurable ?_
        filter_upwards [hae_mem] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg t)]
        exact sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self M))
      exact (zero_mem_spectrum_inverse_iff_domain_ne_top hA hinj).mp hs hdom_top
    · refine subset_closure ⟨s⁻¹, ⟨?_, inv_ne_zero hs0⟩, inv_inv s⟩
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      simpa [Complex.ofReal_inv] using (mem_spectrum_inverse_of_ne_zero hA hinj hsc).mp hs
  · rintro _ ⟨r, ⟨hr_spec, hr0⟩, rfl⟩
    have hrc : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0)
    exact (mem_spectrum_inverse_of_ne_zero hA hinj hrc).mpr
      (by simpa [Complex.ofReal_inv, inv_inv] using hr_spec)

/-- **Absolutely continuous spectral mapping for `A.inverse`**: for an injective self-adjoint
operator `A`, `A.inverse.realAcSpectrum = closure ((fun r ↦ r⁻¹) '' (A.realAcSpectrum \ {0}))`. -/
theorem realAcSpectrum_inverse {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hinj : (0 : ℂ) ∉ A.pointSpectrum) :
    A.inverse.realAcSpectrum (isSelfAdjoint_inverse hA hinj) =
      _root_.closure ((fun r : ℝ ↦ r⁻¹) '' (A.realAcSpectrum hA \ {0})) := by
  have hinv_sa := isSelfAdjoint_inverse hA hinj
  set P := A.realSpectralPVM hA
  set Q := A.inverse.realSpectralPVM hinv_sa
  have hQP : Q = P.map (fun t : ℝ ↦ t⁻¹) measurable_inv := realSpectralPVM_inverse hA hinj
  have hproj0 : P.proj {0} (measurableSet_singleton 0) = 0 := by
    by_contra hne
    exact hinj ((mem_realPointSpectrum_iff_proj_singleton_ne_zero hA 0).mpr hne)
  have hdiag0 (ψ : H) : P.diag ψ {0} = 0 := by
    rw [P.diag_apply_eq_zero_iff (measurableSet_singleton 0), hproj0]; rfl
  have hsub_eq : Q.absolutelyContinuousSubspace = P.absolutelyContinuousSubspace := by
    ext ψ
    rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff,
      TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, hQP,
      TauCeti.ProjValMeasure.map_diag]
    exact absolutelyContinuous_map_inv_iff
  have hacProj_eq : Q.acProjection = P.acProjection := by
    rw [TauCeti.ProjValMeasure.acProjection_def, TauCeti.ProjValMeasure.acProjection_def]
    have hmap : P.absolutelyContinuousSubspace.map
        (LinearIsometryEquiv.refl ℂ H).toLinearEquiv.toLinearMap =
        Q.absolutelyContinuousSubspace := by
      ext ξ
      rw [Submodule.mem_map, hsub_eq]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hξ ↦ ⟨ξ, hξ, rfl⟩⟩
    exact (starProjection_eq_conjStarAlgEquiv_of_map (LinearIsometryEquiv.refl ℂ H)
      P.absolutelyContinuousSubspace Q.absolutelyContinuousSubspace hmap).trans (by ext ξ; rfl)
  rw [realAcSpectrum_eq_pvm_acSpectrum, realAcSpectrum_eq_pvm_acSpectrum,
    TauCeti.ProjValMeasure.acSpectrum_def, TauCeti.ProjValMeasure.acSpectrum_def]
  have hsupp_eq (ψ : H) :
      (Q.diag (Q.acProjection ψ)).support =
        _root_.closure ((fun r : ℝ ↦ r⁻¹) '' ((P.diag (P.acProjection ψ)).support \ {0})) := by
    rw [hacProj_eq, hQP, TauCeti.ProjValMeasure.map_diag]
    exact support_map_inv_of_zero_null (hdiag0 (P.acProjection ψ))
  have hunion_eq :
      (⋃ ψ : H, (Q.diag (Q.acProjection ψ)).support) =
        ⋃ ψ : H, _root_.closure
          ((fun r : ℝ ↦ r⁻¹) '' ((P.diag (P.acProjection ψ)).support \ {0})) :=
    iUnion_congr hsupp_eq
  rw [hunion_eq]
  let S : Set ℝ := ⋃ ψ : H, (P.diag (P.acProjection ψ)).support
  have hunion :
      (⋃ ψ : H, _root_.closure
          ((fun r : ℝ ↦ r⁻¹) '' ((P.diag (P.acProjection ψ)).support \ {0}))) ⊆
        _root_.closure ((fun r : ℝ ↦ r⁻¹) '' (_root_.closure S \ {0})) :=
    iUnion_subset fun ψ ↦ closure_mono <| image_mono <| sdiff_subset_sdiff
      ((subset_iUnion (fun φ : H ↦ (P.diag (P.acProjection φ)).support) ψ).trans subset_closure)
      Subset.rfl
  refine Subset.antisymm (closure_minimal hunion isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨r, ⟨hr_cl, hr0⟩, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hr0) ε hε
  obtain ⟨t, htS, htr⟩ := Metric.mem_closure_iff.mp hr_cl (min δ |r|)
    (lt_min hδ (abs_pos.mpr hr0))
  obtain ⟨ψ, htψ⟩ := mem_iUnion.mp htS
  have ht0 : t ≠ 0 := fun h0 ↦ by
    have hlt : dist r 0 < |r| := (h0 ▸ htr).trans_le (min_le_right _ _)
    rw [Real.dist_eq, sub_zero] at hlt
    exact lt_irrefl _ hlt
  have hdist_inv : dist r⁻¹ t⁻¹ < ε :=
    dist_comm t⁻¹ r⁻¹ ▸ hδ_ball ((dist_comm t r).trans_lt (htr.trans_le (min_le_left _ _)))
  exact ⟨t⁻¹, mem_iUnion.mpr ⟨ψ, subset_closure ⟨t, ⟨htψ, ht0⟩, rfl⟩⟩, hdist_inv⟩

end InverseSpectralMapping

/-! ### 4. Multiplication-operator PVM bridge and concrete non-vacuity witnesses -/

section Witnesses

/-- For a measurable real function `f`, the real spectral projection-valued measure of
`MeasureTheory.mulRealLp μ f` coincides with `MeasureTheory.mulRealLpPVM μ f hf`. -/
theorem realSpectralPVM_mulRealLp {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : Measurable f) :
    (MeasureTheory.mulRealLp μ f).realSpectralPVM
        (MeasureTheory.isSelfAdjoint_mulRealLp μ f hf.aemeasurable) =
      MeasureTheory.mulRealLpPVM μ f hf := by
  have hni : (-Complex.I).im ≠ 0 := by simp
  exact (eq_realSpectralPVM_of_integral_resolvent
    (MeasureTheory.isSelfAdjoint_mulRealLp μ f hf.aemeasurable)
    (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM μ f hf hni).symm).symm

/-- Concrete non-vacuity witness on `L²((0, ∞), dx)` for the unbounded multiplication operator
`A = mulRealLp μ₀ (fun x ↦ -(x ^ 2))`: `0 ∉ A.pointSpectrum`, `A` has simple spectrum with
`A.realAcSpectrum = (-∞, 0]`, `A.domain ≠ ⊤`, and its inverse `A.inverse` is self-adjoint with
simple spectrum, `(0 : ℂ) ∈ A.inverse.spectrum`, and `A.inverse.realAcSpectrum = (-∞, 0]`. -/
theorem exists_unbounded_acSpectrum_witness :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let f₀ : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let A := MeasureTheory.mulRealLp μ₀ f₀
    ∃ (hA : IsSelfAdjoint A) (hinj : (0 : ℂ) ∉ A.pointSpectrum),
      A.HasSimpleSpectrum hA ∧
      A.realAcSpectrum hA = Set.Iic (0 : ℝ) ∧
      A.domain ≠ ⊤ ∧
      A.inverse.HasSimpleSpectrum (isSelfAdjoint_inverse hA hinj) ∧
      (0 : ℂ) ∈ A.inverse.spectrum ∧
      A.inverse.realAcSpectrum (isSelfAdjoint_inverse hA hinj) = Set.Iic (0 : ℝ) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let f₀ : ℝ → ℝ := fun x ↦ -(x ^ 2)
  let A := MeasureTheory.mulRealLp μ₀ f₀
  have hf₀ : Measurable f₀ := (continuous_neg.comp (continuous_pow 2)).measurable
  obtain ⟨_, hA, hspec, hpure_ac, _, _, hproj0, ⟨v, hv⟩⟩ :=
    MeasureTheory.exists_unbounded_mulRealLp_witness
  have hpvm : A.realSpectralPVM hA = MeasureTheory.mulRealLpPVM μ₀ f₀ hf₀ :=
    realSpectralPVM_mulRealLp μ₀ f₀ hf₀
  have hinj : (0 : ℂ) ∉ A.pointSpectrum := by
    intro h0
    have hne := (mem_realPointSpectrum_iff_proj_singleton_ne_zero hA 0).mp h0
    rw [hpvm] at hne
    exact hne (hproj0 0)
  have hvA : (A.realSpectralPVM hA).IsCyclicVector v := hpvm ▸ hv
  have hsimple : A.HasSimpleSpectrum hA := ⟨v, hvA⟩
  have hrspec : {r : ℝ | (r : ℂ) ∈ A.spectrum} = Set.Iic (0 : ℝ) := by
    rw [hspec]; ext r; simp
  have hacProj_v : (A.realSpectralPVM hA).acProjection v = v := by
    rw [TauCeti.ProjValMeasure.acProjection_def]
    have hmem : v ∈ (A.realSpectralPVM hA).absolutelyContinuousSubspace := by
      rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, hpvm]
      have h := (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp hpure_ac v
      rwa [Measure.restrict_univ] at h
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hac_eq : A.realAcSpectrum hA = Set.Iic (0 : ℝ) := by
    rw [realAcSpectrum_eq_pvm_acSpectrum,
      TauCeti.ProjValMeasure.acSpectrum_eq_support_diag_acProjection_of_isCyclicVector hvA,
      hacProj_v, ← realSpectrum_eq_support_diag_of_isCyclicVector hA hvA, hrspec]
  have himg_inv : _root_.closure ((fun r : ℝ ↦ r⁻¹) '' (Set.Iic (0 : ℝ) \ {0})) =
      Set.Iic (0 : ℝ) := by
    have heq_img : (fun r : ℝ ↦ r⁻¹) '' (Set.Iic (0 : ℝ) \ {0}) = Set.Iio (0 : ℝ) := by
      ext y
      simp only [mem_image, Set.mem_sdiff, mem_Iic, mem_singleton_iff, mem_Iio]
      constructor
      · rintro ⟨r, ⟨hrle, hr0⟩, rfl⟩
        exact inv_lt_zero.mpr (lt_of_le_of_ne hrle hr0)
      · intro hy
        exact ⟨y⁻¹, ⟨(inv_lt_zero.mpr hy).le, inv_ne_zero hy.ne⟩, inv_inv y⟩
    rw [heq_img, closure_Iio]
  have hac_inv : A.inverse.realAcSpectrum (isSelfAdjoint_inverse hA hinj) = Set.Iic (0 : ℝ) := by
    rw [realAcSpectrum_inverse hA hinj, hac_eq, himg_inv]
  have h0_spec : (0 : ℂ) ∈ A.inverse.spectrum := by
    have hmem0 : (0 : ℝ) ∈ {r : ℝ | (r : ℂ) ∈ A.inverse.spectrum} := by
      rw [realSpectrum_inverse hA hinj, hrspec, himg_inv]; simp
    simpa using hmem0
  refine ⟨hA, hinj, hsimple, hac_eq,
    (zero_mem_spectrum_inverse_iff_domain_ne_top hA hinj).mp h0_spec,
    (hasSimpleSpectrum_inverse_iff hA hinj).mpr hsimple, h0_spec, hac_inv⟩

/-- Concrete non-vacuity witness on `ℓ²(ℕ, ℂ)` for the compact diagonal self-adjoint operator
`invSuccDiagPMap`: `0 ∉ invSuccDiagPMap.pointSpectrum`, `invSuccDiagPMap.inverse` is an
unbounded self-adjoint operator whose resolvent set contains `0`, `1` lies in
`invSuccDiagPMap.inverse.realPointSpectrum`, and `0` does not lie in
`invSuccDiagPMap.inverse.pointSpectrum`. -/
theorem exists_inverse_invSuccDiagPMap_witness :
    let A := invSuccDiagPMap
    IsSelfAdjoint A.inverse ∧
      (0 : ℂ) ∈ A.inverse.resolventSet ∧
      (1 : ℝ) ∈ A.inverse.realPointSpectrum ∧
      (0 : ℂ) ∉ A.inverse.pointSpectrum := by
  have hA : IsSelfAdjoint invSuccDiagPMap := isSelfAdjoint_invSuccDiagPMap
  have hinj : (0 : ℂ) ∉ invSuccDiagPMap.pointSpectrum := zero_notMem_pointSpectrum_invSuccDiagPMap
  have hdom : invSuccDiagPMap.domain = ⊤ := invSuccDiagPMap_domain
  have h0_res : (0 : ℂ) ∈ invSuccDiagPMap.inverse.resolventSet :=
    (zero_mem_resolventSet_inverse_iff_domain_eq_top hA hinj).mpr hdom
  have h1_orig : (1 : ℝ)⁻¹ ∈ invSuccDiagPMap.realPointSpectrum := by
    rw [inv_one, mem_realPointSpectrum_iff, Complex.ofReal_one]
    exact one_mem_pointSpectrum_invSuccDiagPMap
  have h1_eig : (1 : ℝ) ∈ invSuccDiagPMap.inverse.realPointSpectrum :=
    (mem_realPointSpectrum_inverse_iff hA hinj 1).mpr ⟨one_ne_zero, h1_orig⟩
  have h0_not_eig : (0 : ℂ) ∉ invSuccDiagPMap.inverse.pointSpectrum := fun h0 ↦
    ((mem_realPointSpectrum_inverse_iff hA hinj 0).mp h0).1 rfl
  exact ⟨isSelfAdjoint_inverse hA hinj, h0_res, h1_eig, h0_not_eig⟩

end Witnesses

end LinearPMap

end
