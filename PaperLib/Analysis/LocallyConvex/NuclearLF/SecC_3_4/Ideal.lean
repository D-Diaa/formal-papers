/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.TraceNorm
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.Bases

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.Approximation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Trace-Class Two-Sided Ideal, Isometric Invariance, Tensor Identification, and Separability

This module develops the structural ideal, norm, trace, tensor-product, density, and separability
properties of nuclear and trace-class operators on Hilbert and Banach spaces:

* The trace-class endomorphisms of a complete Hilbert space `H` form a two-sided ideal
  `TauCeti.traceClassTwoSidedIdeal 𝕜 H` in the ring `H →L[𝕜] H`, coinciding with
  `TauCeti.nuclearOperators 𝕜 H H`, and `ContinuousLinearMap.traceNorm` satisfies the guarded
  norm axioms and agrees with the norms on both the trace-class carrier and `NuclearOperator`.
* `ContinuousLinearMap.traceNorm` satisfies the guarded two-sided ideal bounds
  `‖A ∘L T ∘L B‖₁ ≤ ‖A‖ * ‖T‖₁ * ‖B‖` and is invariant under left composition with Hilbert-space
  linear isometries and two-sided composition or conjugation by linear isometric equivalences.
  An explicit two-dimensional counterexample shows that `‖A ∘L T‖₁` and `‖T ∘L A‖₁` need not
  coincide in general.
* The canonical trace lifts to a continuous linear functional `TauCeti.nuclearOperatorTraceCLM 𝕜 H`
  on `NuclearOperator 𝕜 H H` of operator norm at most `1` (equal to `1` when `H` is nontrivial),
  satisfying `‖T.operatorTrace‖ ≤ T.traceNorm` for every trace-class endomorphism `T`.
* Using the metric approximation property of Hilbert spaces and their strong duals, the canonical
  map induces `𝕜`-linear isometric equivalences `E* ⊗̂π H ≃ₗᵢ[𝕜] NuclearOperator 𝕜 E H`,
  `H* ⊗̂π F ≃ₗᵢ[𝕜] NuclearOperator 𝕜 H F`, and
  `E* ⊗̂π F ≃ₗᵢ[𝕜] ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier`. Consequently,
  both algebraic projective tensors and finite-rank operators are dense in nuclear and trace-class
  spaces, and separability passes from `E` and `F` to `ProjectiveTensor 𝕜 E F`,
  `CompletedProjectiveTensor 𝕜 E F`, `StrongDual 𝕜 H`, `NuclearOperator 𝕜 E F`, and the
  trace-class Banach carrier.

## Main declarations

* `TauCeti.traceClassTwoSidedIdeal`, `TauCeti.mem_traceClassTwoSidedIdeal_iff`,
  `TauCeti.mem_traceClassTwoSidedIdeal_iff_mem_nuclearOperators`: the two-sided ideal of
  trace-class endomorphisms in `H →L[𝕜] H` and its characterization.
* `ContinuousLinearMap.norm_le_traceNorm`, `ContinuousLinearMap.traceNorm_add_le`,
  `ContinuousLinearMap.traceNorm_eq_zero_iff`, `TauCeti.norm_traceClassCarrier_eq_traceNorm`,
  `TauCeti.norm_nuclearOperator_eq_traceNorm`: guarded norm laws for `ContinuousLinearMap.traceNorm`
  and identification with the carrier norms.
* `ContinuousLinearMap.traceNorm_comp_comp_le`, `ContinuousLinearMap.traceNorm_comp_left_le`,
  `ContinuousLinearMap.traceNorm_comp_right_le`: guarded two-sided and one-sided ideal bounds.
* `ContinuousLinearMap.nuclearENorm_comp_linearIsometry_left`,
  `ContinuousLinearMap.nuclearENorm_comp_linearIsometryEquiv_left`,
  `ContinuousLinearMap.nuclearENorm_comp_linearIsometryEquiv_right`,
  `ContinuousLinearMap.traceNorm_comp_linearIsometry_left`,
  `ContinuousLinearMap.traceNorm_comp_linearIsometryEquiv_left`,
  `ContinuousLinearMap.traceNorm_comp_linearIsometryEquiv_right`,
  `ContinuousLinearMap.traceNorm_conj_linearIsometryEquiv`: invariance of the extended and real
  trace norms under linear isometries and linear isometric equivalences.
* `ContinuousLinearMap.exists_traceNorm_comp_ne_comp_traceNorm`: two-dimensional counterexample
  showing `(A ∘L T).traceNorm ≠ (T ∘L A).traceNorm` for a trace-class operator `T` and a bounded
  operator `A`.
* `TauCeti.nuclearOperatorTraceCLM`, `TauCeti.nuclearOperatorTraceCLM_apply`,
  `TauCeti.norm_nuclearOperatorTraceCLM_apply_le`, `TauCeti.norm_nuclearOperatorTraceCLM_le`,
  `TauCeti.norm_nuclearOperatorTraceCLM`, `ContinuousLinearMap.norm_operatorTrace_le_traceNorm`:
  continuous linear trace on `NuclearOperator 𝕜 H H`, its exact dual norm, and the trace-norm bound.
* `TauCeti.CompletedProjectiveTensor.equivNuclearOperatorOfInnerProductSpace`,
  `CompletedProjectiveTensor.toContinuousLinearMap_equivNuclearOperatorOfInnerProductSpace`,
  `TauCeti.CompletedProjectiveTensor.equivNuclearOperatorOfInnerProductSpaceLeft`,
  `CompletedProjectiveTensor.toContinuousLinearMap_equivNuclearOperatorOfInnerProductSpaceLeft`,
  `TauCeti.CompletedProjectiveTensor.equivTraceClass`,
  `TauCeti.CompletedProjectiveTensor.toContinuousLinearMap_equivTraceClass`: isometric
  identifications of completed projective tensor products with nuclear and trace-class operators.
* `TauCeti.denseRange_projectiveTensor_toNuclearOperator`,
  `TauCeti.denseRange_projectiveTensor_toTraceClass`,
  `TauCeti.dense_hasFiniteRange_nuclearOperator`, `TauCeti.dense_hasFiniteRange_traceClass`:
  density of algebraic projective tensors and finite-rank operators in nuclear and trace-class
  spaces.
* `TauCeti.separableSpace_projectiveTensor`, `TauCeti.separableSpace_completedProjectiveTensor`,
  `TauCeti.separableSpace_strongDual_of_innerProductSpace`,
  `TauCeti.separableSpace_nuclearOperator`,
  `TauCeti.separableSpace_nuclearOperator_of_innerProductSpace`,
  `TauCeti.separableSpace_traceClass_of_separableSpace`: separability permanence for projective
  tensor products, Hilbert strong duals, nuclear operators, and trace-class operators.

## References

* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math.
  Soc. **16** (1955).
* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, Chapters 2 & 4.
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapters 2–3.
* F. Treves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapters 47–48.
-/

public section

open InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct

/-! ### Two-sided ideal of trace-class endomorphisms and carrier norms -/

namespace TauCeti

section TraceClassIdeal

variable (𝕜 H : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The two-sided ideal of trace-class endomorphisms in the bounded operator ring `H →L[𝕜] H`. -/
noncomputable def traceClassTwoSidedIdeal : TwoSidedIdeal (H →L[𝕜] H) :=
  TwoSidedIdeal.mk'
    {T : H →L[𝕜] H | T ∈ ((OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule}
    (Submodule.zero_mem _)
    (fun hx hy ↦ Submodule.add_mem _ hx hy)
    (fun hx ↦ Submodule.neg_mem _ hx)
    (fun {A T} hT ↦ by
      rw [ContinuousLinearMap.mul_def]
      exact OperatorIdealFamily.comp_left_mem_finiteSubmodule A hT)
    (fun {T A} hT ↦ by
      rw [ContinuousLinearMap.mul_def]
      exact OperatorIdealFamily.comp_right_mem_finiteSubmodule hT A)

variable {𝕜 H}

@[simp]
theorem mem_traceClassTwoSidedIdeal_iff {T : H →L[𝕜] H} :
    T ∈ traceClassTwoSidedIdeal 𝕜 H ↔
      T ∈ ((OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T

/-- An endomorphism of a complete Hilbert space belongs to `traceClassTwoSidedIdeal 𝕜 H` if and
only if it belongs to `nuclearOperators 𝕜 H H`. -/
theorem mem_traceClassTwoSidedIdeal_iff_mem_nuclearOperators {T : H →L[𝕜] H} :
    T ∈ traceClassTwoSidedIdeal 𝕜 H ↔ T ∈ nuclearOperators 𝕜 H H := by
  rw [mem_traceClassTwoSidedIdeal_iff, ← mem_nuclearOperators_iff_mem_traceClass]

end TraceClassIdeal

section CarrierNorms

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp]
theorem norm_traceClassCarrier_eq_traceNorm
    (T : ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier) :
    ‖T‖ = T.toContinuousLinearMap.traceNorm := by
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.traceNorm_def]

@[simp]
theorem norm_nuclearOperator_eq_traceNorm (T : NuclearOperator 𝕜 E F) :
    ‖T‖ = T.toContinuousLinearMap.traceNorm := by
  rw [OperatorGauge.Carrier.norm_def, nuclearGauge_eq_nuclearENorm,
    ContinuousLinearMap.traceNorm_def]

end CarrierNorms

end TauCeti

/-! ### Guarded norm laws, two-sided ideal bounds, and isometric invariance for `traceNorm` -/

namespace ContinuousLinearMap

section GuardedNormLaws

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The real trace norm dominates the operator norm whenever the nuclear gauge is finite. -/
theorem norm_le_traceNorm {T : E →L[𝕜] F} (hT : T.nuclearENorm ≠ ∞) :
    ‖T‖ ≤ T.traceNorm := by
  rw [traceNorm_def, ← toReal_eNorm]
  exact ENNReal.toReal_mono hT T.enorm_le_nuclearENorm

/-- Guarded two-sided ideal inequality for the real trace norm:
`(A ∘L T ∘L B).traceNorm ≤ ‖A‖ * T.traceNorm * ‖B‖` whenever `T.nuclearENorm ≠ ∞`. -/
theorem traceNorm_comp_comp_le (A : G →L[𝕜] H) {T : F →L[𝕜] G}
    (hT : T.nuclearENorm ≠ ∞) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).traceNorm ≤ ‖A‖ * T.traceNorm * ‖B‖ := by
  have hfin : ‖A‖ₑ * T.nuclearENorm * ‖B‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top
  calc
    (A ∘L T ∘L B).traceNorm
        = (A ∘L T ∘L B).nuclearENorm.toReal := traceNorm_def _
    _ ≤ (‖A‖ₑ * T.nuclearENorm * ‖B‖ₑ).toReal :=
      ENNReal.toReal_mono hfin (nuclearENorm_comp_comp_le A T B)
    _ = ‖A‖ * T.traceNorm * ‖B‖ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm, traceNorm_def]

/-- Guarded left ideal inequality for the real trace norm:
`(A ∘L T).traceNorm ≤ ‖A‖ * T.traceNorm` whenever `T.nuclearENorm ≠ ∞`. -/
theorem traceNorm_comp_left_le (A : F →L[𝕜] G) {T : E →L[𝕜] F} (hT : T.nuclearENorm ≠ ∞) :
    (A ∘L T).traceNorm ≤ ‖A‖ * T.traceNorm := by
  calc
    (A ∘L T).traceNorm
        = (A ∘L T ∘L ContinuousLinearMap.id 𝕜 E).traceNorm := by rw [comp_id]
    _ ≤ ‖A‖ * T.traceNorm * ‖ContinuousLinearMap.id 𝕜 E‖ :=
      traceNorm_comp_comp_le A hT (ContinuousLinearMap.id 𝕜 E)
    _ ≤ ‖A‖ * T.traceNorm :=
      mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) (traceNorm_nonneg T)) norm_id_le

/-- Guarded right ideal inequality for the real trace norm:
`(T ∘L B).traceNorm ≤ T.traceNorm * ‖B‖` whenever `T.nuclearENorm ≠ ∞`. -/
theorem traceNorm_comp_right_le {T : F →L[𝕜] G} (hT : T.nuclearENorm ≠ ∞) (B : E →L[𝕜] F) :
    (T ∘L B).traceNorm ≤ T.traceNorm * ‖B‖ := by
  calc
    (T ∘L B).traceNorm
        = (ContinuousLinearMap.id 𝕜 G ∘L T ∘L B).traceNorm := by rw [id_comp]
    _ ≤ ‖ContinuousLinearMap.id 𝕜 G‖ * T.traceNorm * ‖B‖ :=
      traceNorm_comp_comp_le (ContinuousLinearMap.id 𝕜 G) hT B
    _ ≤ 1 * T.traceNorm * ‖B‖ := by
      gcongr
      · exact traceNorm_nonneg T
      · exact norm_id_le (𝕜 := 𝕜) (E := G)
    _ = T.traceNorm * ‖B‖ := by rw [one_mul]

private theorem nuclearENorm_comp_left_le_of_norm_le_one {A : F →L[𝕜] G} (hA : ‖A‖ ≤ 1)
    (T : E →L[𝕜] F) : (A ∘L T).nuclearENorm ≤ T.nuclearENorm := by
  have hA_enorm : ‖A‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hA
  have hid_enorm : ‖ContinuousLinearMap.id 𝕜 E‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (norm_id_le (𝕜 := 𝕜) (E := E))
  calc
    (A ∘L T).nuclearENorm
        = (A ∘L T ∘L ContinuousLinearMap.id 𝕜 E).nuclearENorm := by rw [comp_id]
    _ ≤ ‖A‖ₑ * T.nuclearENorm * ‖ContinuousLinearMap.id 𝕜 E‖ₑ :=
      nuclearENorm_comp_comp_le A T (ContinuousLinearMap.id 𝕜 E)
    _ ≤ 1 * T.nuclearENorm * 1 := by gcongr
    _ = T.nuclearENorm := by rw [one_mul, mul_one]

private theorem nuclearENorm_comp_right_le_of_norm_le_one (T : F →L[𝕜] G)
    {B : E →L[𝕜] F} (hB : ‖B‖ ≤ 1) : (T ∘L B).nuclearENorm ≤ T.nuclearENorm := by
  have hB_enorm : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hB
  have hid_enorm : ‖ContinuousLinearMap.id 𝕜 G‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (norm_id_le (𝕜 := 𝕜) (E := G))
  calc
    (T ∘L B).nuclearENorm
        = (ContinuousLinearMap.id 𝕜 G ∘L T ∘L B).nuclearENorm := by rw [id_comp]
    _ ≤ ‖ContinuousLinearMap.id 𝕜 G‖ₑ * T.nuclearENorm * ‖B‖ₑ :=
      nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 G) T B
    _ ≤ 1 * T.nuclearENorm * 1 := by gcongr
    _ = T.nuclearENorm := by rw [one_mul, mul_one]

/-- Left composition with a linear isometric equivalence preserves the extended nuclear gauge. -/
@[simp]
theorem nuclearENorm_comp_linearIsometryEquiv_left (e : F ≃ₗᵢ[𝕜] G) (T : E →L[𝕜] F) :
    ((e : F →L[𝕜] G) ∘L T).nuclearENorm = T.nuclearENorm := by
  refine le_antisymm
    (nuclearENorm_comp_left_le_of_norm_le_one
      e.toLinearIsometry.norm_toContinuousLinearMap_le T) ?_
  have hcancel : (e.symm : G →L[𝕜] F) ∘L ((e : F →L[𝕜] G) ∘L T) = T := by
    ext x
    simp
  conv_lhs => rw [← hcancel]
  exact nuclearENorm_comp_left_le_of_norm_le_one
    e.symm.toLinearIsometry.norm_toContinuousLinearMap_le ((e : F →L[𝕜] G) ∘L T)

/-- Right composition with a linear isometric equivalence preserves the extended nuclear gauge. -/
@[simp]
theorem nuclearENorm_comp_linearIsometryEquiv_right (T : F →L[𝕜] G) (e : E ≃ₗᵢ[𝕜] F) :
    (T ∘L (e : E →L[𝕜] F)).nuclearENorm = T.nuclearENorm := by
  refine le_antisymm
    (nuclearENorm_comp_right_le_of_norm_le_one T
      e.toLinearIsometry.norm_toContinuousLinearMap_le) ?_
  have hcancel : (T ∘L (e : E →L[𝕜] F)) ∘L (e.symm : F →L[𝕜] E) = T := by
    ext x
    simp
  conv_lhs => rw [← hcancel]
  exact nuclearENorm_comp_right_le_of_norm_le_one (T ∘L (e : E →L[𝕜] F))
    e.symm.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Left composition with a linear isometric equivalence preserves the real trace norm. -/
@[simp]
theorem traceNorm_comp_linearIsometryEquiv_left (e : F ≃ₗᵢ[𝕜] G) (T : E →L[𝕜] F) :
    ((e : F →L[𝕜] G) ∘L T).traceNorm = T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, nuclearENorm_comp_linearIsometryEquiv_left]

/-- Right composition with a linear isometric equivalence preserves the real trace norm. -/
@[simp]
theorem traceNorm_comp_linearIsometryEquiv_right (T : F →L[𝕜] G) (e : E ≃ₗᵢ[𝕜] F) :
    (T ∘L (e : E →L[𝕜] F)).traceNorm = T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, nuclearENorm_comp_linearIsometryEquiv_right]

/-- Conjugation by a linear isometric equivalence preserves the real trace norm. -/
theorem traceNorm_conj_linearIsometryEquiv {H' : Type*}
    [SeminormedAddCommGroup H'] [NormedSpace 𝕜 H']
    (e : H ≃ₗᵢ[𝕜] H') (T : H →L[𝕜] H) :
    ((e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H)).traceNorm = T.traceNorm := by
  rw [traceNorm_comp_linearIsometryEquiv_left, traceNorm_comp_linearIsometryEquiv_right]

end GuardedNormLaws

section GuardedSeparated

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For an operator into a separated normed space with finite nuclear gauge, the real trace norm
vanishes if and only if the operator is zero. -/
theorem traceNorm_eq_zero_iff {T : E →L[𝕜] F} (hT : T.nuclearENorm ≠ ∞) :
    T.traceNorm = 0 ↔ T = 0 := by
  rw [traceNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hT, nuclearENorm_eq_zero]

end GuardedSeparated

section GuardedSubadditivity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Guarded triangle inequality for the real trace norm on operators from a complete Hilbert space
into an inner product space. -/
theorem traceNorm_add_le {S T : E →L[𝕜] F}
    (hS : S.nuclearENorm ≠ ∞) (hT : T.nuclearENorm ≠ ∞) :
    (S + T).traceNorm ≤ S.traceNorm + T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, traceNorm_def, ← ENNReal.toReal_add hS hT]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS, hT⟩) (S.nuclearENorm_add_le T)

end GuardedSubadditivity

section LinearIsometryInvariance

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Left composition with a linear isometry between complete Hilbert spaces preserves the extended
nuclear gauge. -/
@[simp]
theorem nuclearENorm_comp_linearIsometry_left (U : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) :
    (U.toContinuousLinearMap ∘L T).nuclearENorm = T.nuclearENorm := by
  refine le_antisymm
    (nuclearENorm_comp_left_le_of_norm_le_one U.norm_toContinuousLinearMap_le T) ?_
  have hcancel : U.toContinuousLinearMap.adjoint ∘L (U.toContinuousLinearMap ∘L T) = T := by
    rw [← comp_assoc, U.adjoint_comp_self, one_def, id_comp]
  have hadj_norm : ‖U.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact U.norm_toContinuousLinearMap_le
  conv_lhs => rw [← hcancel]
  exact nuclearENorm_comp_left_le_of_norm_le_one hadj_norm (U.toContinuousLinearMap ∘L T)

/-- Left composition with a linear isometry between complete Hilbert spaces preserves the real
trace norm. -/
@[simp]
theorem traceNorm_comp_linearIsometry_left (U : F →ₗᵢ[𝕜] G) (T : E →L[𝕜] F) :
    (U.toContinuousLinearMap ∘L T).traceNorm = T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, nuclearENorm_comp_linearIsometry_left]

end LinearIsometryInvariance

section CommutativityCounterexample

/-- **Counterexample to trace-norm commutativity `(A ∘L T).traceNorm = (T ∘L A).traceNorm`.**
Over any `RCLike` scalar field `𝕜`, on `H = EuclideanSpace 𝕜 (Fin 2)`, the rank-one projection
`T = rankOne 𝕜 e₀ e₀` is trace-class and the shift `A = rankOne 𝕜 e₀ e₁` satisfies `A ∘L T = 0`
(trace norm `0`) whereas `T ∘L A = A` (trace norm `1`). -/
theorem exists_traceNorm_comp_ne_comp_traceNorm (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (T A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))).finiteSubmodule ∧
      (A ∘L T).traceNorm = 0 ∧
      (T ∘L A).traceNorm = 1 ∧
      (A ∘L T).traceNorm ≠ (T ∘L A).traceNorm := by
  let H := EuclideanSpace 𝕜 (Fin 2)
  let e : OrthonormalBasis (Fin 2) 𝕜 H := EuclideanSpace.basisFun (Fin 2) 𝕜
  let e₀ : H := e 0
  let e₁ : H := e 1
  have he₀ : ‖e₀‖ = 1 := e.orthonormal.1 0
  have he₁ : ‖e₁‖ = 1 := e.orthonormal.1 1
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let T : H →L[𝕜] H := rankOne 𝕜 e₀ e₀
  let A : H →L[𝕜] H := rankOne 𝕜 e₀ e₁
  have hAT_eq : A ∘L T = 0 := by
    ext x
    simp [A, T, rankOne_apply, h10]
  have hTA_eq : T ∘L A = A := by
    ext x
    simp [A, T, rankOne_apply, he₀]
  have hAT : (A ∘L T).traceNorm = 0 := by
    rw [hAT_eq, traceNorm_zero]
  have hTA : (T ∘L A).traceNorm = 1 := by
    rw [hTA_eq]
    change (rankOne 𝕜 e₀ e₁).traceNorm = 1
    rw [traceNorm_rankOne, he₀, he₁, mul_one]
  refine ⟨T, A, rankOne_mem_traceClass e₀ e₀, hAT, hTA, ?_⟩
  rw [hAT, hTA]
  exact zero_ne_one

end CommutativityCounterexample

section OperatorTraceBound

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The canonical operator trace of a trace-class endomorphism is bounded in norm by its real
trace norm. -/
theorem norm_operatorTrace_le_traceNorm {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    ‖T.operatorTrace‖ ≤ T.traceNorm := by
  rw [traceNorm_def]
  exact norm_operatorTrace_le_nuclearENorm hT

end OperatorTraceBound

end ContinuousLinearMap

/-! ### Continuous linear trace on `NuclearOperator 𝕜 H H` -/

namespace TauCeti

section NuclearOperatorTrace

variable (𝕜 H : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The canonical trace as a continuous linear functional on `NuclearOperator 𝕜 H H`, obtained
by pulling `traceClassTraceCLM 𝕜 H` back along `NuclearOperator.traceClassEquiv 𝕜 H H`. -/
noncomputable def nuclearOperatorTraceCLM : NuclearOperator 𝕜 H H →L[𝕜] 𝕜 :=
  (traceClassTraceCLM 𝕜 H).comp
    (NuclearOperator.traceClassEquiv 𝕜 H H).toLinearIsometry.toContinuousLinearMap

variable {𝕜 H}

@[simp]
theorem nuclearOperatorTraceCLM_apply (T : NuclearOperator 𝕜 H H) :
    nuclearOperatorTraceCLM 𝕜 H T = T.toContinuousLinearMap.operatorTrace := by
  change traceClassTraceCLM 𝕜 H (NuclearOperator.traceClassEquiv 𝕜 H H T) = _
  rw [traceClassTraceCLM_apply, NuclearOperator.toContinuousLinearMap_traceClassEquiv]

/-- Pointwise norm bound `‖nuclearOperatorTraceCLM 𝕜 H T‖ ≤ ‖T‖` on `NuclearOperator 𝕜 H H`. -/
theorem norm_nuclearOperatorTraceCLM_apply_le (T : NuclearOperator 𝕜 H H) :
    ‖nuclearOperatorTraceCLM 𝕜 H T‖ ≤ ‖T‖ := by
  calc
    ‖nuclearOperatorTraceCLM 𝕜 H T‖
        = ‖traceClassTraceCLM 𝕜 H (NuclearOperator.traceClassEquiv 𝕜 H H T)‖ := by
      rw [nuclearOperatorTraceCLM_apply, traceClassTraceCLM_apply,
        NuclearOperator.toContinuousLinearMap_traceClassEquiv]
    _ ≤ ‖NuclearOperator.traceClassEquiv 𝕜 H H T‖ := norm_traceClassTraceCLM_apply_le _
    _ = ‖T‖ := (NuclearOperator.traceClassEquiv 𝕜 H H).norm_map T

/-- The continuous linear trace functional on `NuclearOperator 𝕜 H H` is a contraction. -/
theorem norm_nuclearOperatorTraceCLM_le : ‖nuclearOperatorTraceCLM 𝕜 H‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa only [one_mul] using norm_nuclearOperatorTraceCLM_apply_le T

/-- On any nontrivial complete Hilbert space `H`, `‖nuclearOperatorTraceCLM 𝕜 H‖ = 1`. -/
@[simp]
theorem norm_nuclearOperatorTraceCLM [Nontrivial H] : ‖nuclearOperatorTraceCLM 𝕜 H‖ = 1 := by
  refine le_antisymm norm_nuclearOperatorTraceCLM_le ?_
  have hcomp : traceClassTraceCLM 𝕜 H =
      (nuclearOperatorTraceCLM 𝕜 H).comp
        (NuclearOperator.traceClassEquiv 𝕜 H H).symm.toLinearIsometry.toContinuousLinearMap := by
    ext T
    simp
  calc
    (1 : ℝ) = ‖traceClassTraceCLM 𝕜 H‖ := norm_traceClassTraceCLM.symm
    _ ≤ ‖nuclearOperatorTraceCLM 𝕜 H‖ *
        ‖(NuclearOperator.traceClassEquiv 𝕜 H H).symm.toLinearIsometry.toContinuousLinearMap‖ := by
      rw [hcomp]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖nuclearOperatorTraceCLM 𝕜 H‖ * 1 := by
      gcongr
      exact (NuclearOperator.traceClassEquiv
        𝕜 H H).symm.toLinearIsometry.norm_toContinuousLinearMap_le
    _ = ‖nuclearOperatorTraceCLM 𝕜 H‖ := mul_one _

end NuclearOperatorTrace

/-! ### Isometric tensor-product identifications -/

namespace CompletedProjectiveTensor

private theorem norm_quotient_mk_eq_of_eq_bot {R M : Type*} [Ring R]
    [SeminormedAddCommGroup M] [Module R M] {S : Submodule R M} (hS : S = ⊥) (u : M) :
    ‖(Submodule.Quotient.mk u : M ⧸ S)‖ = ‖u‖ := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le S u) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hlt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk u : M ⧸ S) hε
  have hvu : v = u := by
    have hmem : v - u ∈ S := (Submodule.Quotient.eq S).mp hv
    rw [hS, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  exact hvu ▸ hlt.le

private noncomputable def equivNuclearOperatorOfKerEqBot
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hker : (toContinuousLinearMap 𝕜 E F).ker = ⊥) :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃ₗᵢ[𝕜] NuclearOperator 𝕜 E F :=
  (LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toContinuousLinearMap 𝕜 E F).ker.mkQ
      norm_map' u := norm_quotient_mk_eq_of_eq_bot hker u }
    (Submodule.Quotient.mk_surjective _)).trans (NuclearOperator.quotKerEquiv 𝕜 E F)

private theorem toContinuousLinearMap_equivNuclearOperatorOfKerEqBot
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hker : (toContinuousLinearMap 𝕜 E F).ker = ⊥)
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    (equivNuclearOperatorOfKerEqBot hker u).toContinuousLinearMap =
      toContinuousLinearMap 𝕜 E F u := by
  change (NuclearOperator.quotKerEquiv 𝕜 E F (Submodule.Quotient.mk u)).toContinuousLinearMap = _
  exact NuclearOperator.toContinuousLinearMap_quotKerEquiv_mk u

section EquivTargetHilbert

variable (𝕜 E H : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Isometric identification `E* ⊗̂π H ≃ₗᵢ[𝕜] NuclearOperator 𝕜 E H` for a normed space `E` and a
complete Hilbert space `H`. -/
noncomputable def equivNuclearOperatorOfInnerProductSpace :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) H ≃ₗᵢ[𝕜] NuclearOperator 𝕜 E H :=
  equivNuclearOperatorOfKerEqBot ker_toContinuousLinearMap_eq_bot_of_innerProductSpace

variable {𝕜 E H}

@[simp]
theorem toContinuousLinearMap_equivNuclearOperatorOfInnerProductSpace
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) H) :
    (equivNuclearOperatorOfInnerProductSpace 𝕜 E H u).toContinuousLinearMap =
      toContinuousLinearMap 𝕜 E H u :=
  toContinuousLinearMap_equivNuclearOperatorOfKerEqBot _ u

end EquivTargetHilbert

section EquivSourceHilbert

variable (𝕜 H F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Isometric identification `H* ⊗̂π F ≃ₗᵢ[𝕜] NuclearOperator 𝕜 H F` for a complete Hilbert space
`H` and a Banach space `F`. -/
noncomputable def equivNuclearOperatorOfInnerProductSpaceLeft :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H) F ≃ₗᵢ[𝕜] NuclearOperator 𝕜 H F :=
  equivNuclearOperatorOfKerEqBot ker_toContinuousLinearMap_eq_bot_of_innerProductSpace_left

variable {𝕜 H F}

@[simp]
theorem toContinuousLinearMap_equivNuclearOperatorOfInnerProductSpaceLeft
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H) F) :
    (equivNuclearOperatorOfInnerProductSpaceLeft 𝕜 H F u).toContinuousLinearMap =
      toContinuousLinearMap 𝕜 H F u :=
  toContinuousLinearMap_equivNuclearOperatorOfKerEqBot _ u

end EquivSourceHilbert

section EquivTraceClass

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Isometric identification `E* ⊗̂π F ≃ₗᵢ[𝕜] TraceClass(E, F)` between complete Hilbert spaces
`E` and `F`. -/
noncomputable def equivTraceClass :
    CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃ₗᵢ[𝕜]
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier :=
  (equivNuclearOperatorOfInnerProductSpace 𝕜 E F).trans (NuclearOperator.traceClassEquiv 𝕜 E F)

variable {𝕜 E F}

@[simp]
theorem toContinuousLinearMap_equivTraceClass
    (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    (equivTraceClass 𝕜 E F u).toContinuousLinearMap = toContinuousLinearMap 𝕜 E F u := by
  change (NuclearOperator.traceClassEquiv 𝕜 E F
    (equivNuclearOperatorOfInnerProductSpace 𝕜 E F u)).toContinuousLinearMap = _
  rw [NuclearOperator.toContinuousLinearMap_traceClassEquiv,
    toContinuousLinearMap_equivNuclearOperatorOfInnerProductSpace]

end EquivTraceClass

end CompletedProjectiveTensor

/-! ### Density of algebraic projective tensors and finite-rank operators -/

private theorem hasFiniteRange_toContinuousLinearMap_coe
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (t : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :
    (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E F
      (t : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F)).toLinearMap.HasFiniteRange := by
  obtain ⟨w⟩ := t
  induction w with
  | tmul f y =>
    rw [CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul]
    have h : (f.smulRight y).toLinearMap =
        (ContinuousLinearMap.toSpanSingleton 𝕜 y).toLinearMap ∘ₗ f.toLinearMap := by
      ext x
      simp
    rw [h]
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  | add w₁ w₂ ih₁ ih₂ =>
    rw [ProjectiveTensor.mk_add, UniformSpace.Completion.coe_add, map_add,
      ContinuousLinearMap.toLinearMap_add]
    exact ih₁.add ih₂

section DensityNuclear

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Bounded finite-rank operators are dense in `NuclearOperator 𝕜 E F` for any normed space `E`
and Banach space `F`. -/
theorem dense_hasFiniteRange_nuclearOperator :
    Dense {T : NuclearOperator 𝕜 E F | T.toContinuousLinearMap.toLinearMap.HasFiniteRange} := by
  have hq : DenseRange fun u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ↦
      NuclearOperator.quotKerEquiv 𝕜 E F (Submodule.Quotient.mk u) :=
    ((NuclearOperator.quotKerEquiv 𝕜 E F).surjective.comp
      (Submodule.Quotient.mk_surjective _)).denseRange
  have hc : Continuous fun u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ↦
      NuclearOperator.quotKerEquiv 𝕜 E F (Submodule.Quotient.mk u) :=
    (NuclearOperator.quotKerEquiv 𝕜 E F).continuous.comp QuotientAddGroup.continuous_mk
  refine (hq.comp UniformSpace.Completion.denseRange_coe hc).mono ?_
  rintro _ ⟨t, rfl⟩
  change (NuclearOperator.quotKerEquiv 𝕜 E F
      (Submodule.Quotient.mk (t : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F))
    ).toContinuousLinearMap.toLinearMap.HasFiniteRange
  rw [NuclearOperator.toContinuousLinearMap_quotKerEquiv_mk]
  exact hasFiniteRange_toContinuousLinearMap_coe t

end DensityNuclear

section DensityTargetHilbert

variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The algebraic projective tensor product `E* ⊗_π H` has dense image in
`NuclearOperator 𝕜 E H`. -/
theorem denseRange_projectiveTensor_toNuclearOperator :
    DenseRange fun t : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) H ↦
      CompletedProjectiveTensor.equivNuclearOperatorOfInnerProductSpace 𝕜 E H
        (t : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) H) :=
  (CompletedProjectiveTensor.equivNuclearOperatorOfInnerProductSpace
    𝕜 E H).surjective.denseRange.comp
    UniformSpace.Completion.denseRange_coe
    (CompletedProjectiveTensor.equivNuclearOperatorOfInnerProductSpace 𝕜 E H).continuous

end DensityTargetHilbert

section DensityTraceClass

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The algebraic projective tensor product `E* ⊗_π F` has dense image in the trace-class Banach
space between complete Hilbert spaces `E` and `F`. -/
theorem denseRange_projectiveTensor_toTraceClass :
    DenseRange fun t : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ↦
      CompletedProjectiveTensor.equivTraceClass 𝕜 E F
        (t : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :=
  (CompletedProjectiveTensor.equivTraceClass 𝕜 E F).surjective.denseRange.comp
    UniformSpace.Completion.denseRange_coe
    (CompletedProjectiveTensor.equivTraceClass 𝕜 E F).continuous

/-- Bounded finite-rank operators are dense in the trace-class Banach space between complete
Hilbert spaces `E` and `F`. -/
theorem dense_hasFiniteRange_traceClass :
    Dense {T : ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier |
      T.toContinuousLinearMap.toLinearMap.HasFiniteRange} := by
  refine (denseRange_projectiveTensor_toTraceClass (𝕜 := 𝕜) (E := E) (F := F)).mono ?_
  rintro _ ⟨t, rfl⟩
  change (CompletedProjectiveTensor.equivTraceClass 𝕜 E F
      (t : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F)
    ).toContinuousLinearMap.toLinearMap.HasFiniteRange
  rw [CompletedProjectiveTensor.toContinuousLinearMap_equivTraceClass]
  exact hasFiniteRange_toContinuousLinearMap_coe t

end DensityTraceClass

/-! ### Separability permanence -/

section SeparabilityTensor

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The algebraic projective tensor product of two separable seminormed spaces is separable. -/
theorem separableSpace_projectiveTensor [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace (ProjectiveTensor 𝕜 E F) := by
  obtain ⟨sE, hsE_cnt, hsE_dense⟩ := exists_countable_dense E
  obtain ⟨sF, hsF_cnt, hsF_dense⟩ := exists_countable_dense F
  have : Countable sE := hsE_cnt.to_subtype
  have : Countable sF := hsF_cnt.to_subtype
  let mkSum : List (sE × sF) → ProjectiveTensor 𝕜 E F :=
    fun l ↦ l.foldr (fun p acc ↦ ProjectiveTensor.tmulL 𝕜 E F p.1.1 p.2.1 + acc) 0
  let D : Set (ProjectiveTensor 𝕜 E F) := Set.range mkSum
  have hD_cnt : D.Countable := Set.countable_range mkSum
  have hmkSum_append : ∀ l₁ l₂ : List (sE × sF), mkSum (l₁ ++ l₂) = mkSum l₁ + mkSum l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [mkSum]
    | cons p l ih =>
      change ProjectiveTensor.tmulL 𝕜 E F p.1.1 p.2.1 + mkSum (l ++ l₂) =
        (ProjectiveTensor.tmulL 𝕜 E F p.1.1 p.2.1 + mkSum l) + mkSum l₂
      rw [ih, add_assoc]
  have hadd_left : ∀ {a b : ProjectiveTensor 𝕜 E F}, a ∈ D → b ∈ closure D → a + b ∈ closure D := by
    rintro _ b ⟨l₁, rfl⟩ hb
    have hsub : (fun x ↦ mkSum l₁ + x) '' D ⊆ D := by
      rintro _ ⟨_, ⟨l₂, rfl⟩, rfl⟩
      exact ⟨l₁ ++ l₂, hmkSum_append l₁ l₂⟩
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_const_add (mkSum l₁)) ⟨b, hb, rfl⟩)
  have hadd_closure :
      ∀ {a b : ProjectiveTensor 𝕜 E F}, a ∈ closure D → b ∈ closure D → a + b ∈ closure D := by
    intro a b ha hb
    have hsub : (fun x ↦ x + b) '' D ⊆ closure D := by
      rintro _ ⟨x, hx, rfl⟩
      exact hadd_left hx hb
    exact closure_minimal hsub isClosed_closure
      (image_closure_subset_closure_image (continuous_add_const b) ⟨a, ha, rfl⟩)
  let f : E × F → ProjectiveTensor 𝕜 E F := fun p ↦ ProjectiveTensor.tmulL 𝕜 E F p.1 p.2
  have hf_cont : Continuous f := (ProjectiveTensor.tmulL 𝕜 E F).continuous₂
  have hf_sub : f '' (sE ×ˢ sF) ⊆ D := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨[(⟨x, hx⟩, ⟨y, hy⟩)], ?_⟩
    simp [mkSum, f]
  have htmul : ∀ (x : E) (y : F), (⟨x ⊗ₜ[𝕜] y⟩ : ProjectiveTensor 𝕜 E F) ∈ closure D := by
    intro x y
    have hmem : ProjectiveTensor.tmulL 𝕜 E F x y ∈ closure D :=
      closure_mono hf_sub
        (image_closure_subset_closure_image hf_cont
          ⟨(x, y), (hsE_dense.prod hsF_dense) (x, y), rfl⟩)
    simpa only [ProjectiveTensor.tmulL_apply] using hmem
  have hD_dense : Dense D := by
    intro t
    obtain ⟨w⟩ := t
    induction w with
    | tmul x y => exact htmul x y
    | add w₁ w₂ ih₁ ih₂ =>
      rw [ProjectiveTensor.mk_add]
      exact hadd_closure ih₁ ih₂
  exact ⟨⟨D, hD_cnt, hD_dense⟩⟩

/-- The completed projective tensor product of two separable seminormed spaces is separable. -/
theorem separableSpace_completedProjectiveTensor [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace (CompletedProjectiveTensor 𝕜 E F) := by
  have : SeparableSpace (ProjectiveTensor 𝕜 E F) := separableSpace_projectiveTensor
  exact UniformSpace.Completion.denseRange_coe.separableSpace
    (UniformSpace.Completion.continuous_coe (ProjectiveTensor 𝕜 E F))

end SeparabilityTensor

section SeparabilityDualAndNuclear

/-- The strong dual of a separable complete Hilbert space is separable. -/
theorem separableSpace_strongDual_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [SeparableSpace H] :
    SeparableSpace (StrongDual 𝕜 H) :=
  (InnerProductSpace.toDual 𝕜 H).surjective.denseRange.separableSpace
    (InnerProductSpace.toDual 𝕜 H).continuous

/-- If `StrongDual 𝕜 E` and the Banach space `F` are separable, then `NuclearOperator 𝕜 E F` is
separable. -/
theorem separableSpace_nuclearOperator {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [SeparableSpace (StrongDual 𝕜 E)] [SeparableSpace F] :
    SeparableSpace (NuclearOperator 𝕜 E F) := by
  have : SeparableSpace (CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F) :=
    separableSpace_completedProjectiveTensor
  have hsurj : Function.Surjective
      (fun u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ↦
        NuclearOperator.quotKerEquiv 𝕜 E F (Submodule.Quotient.mk u)) :=
    (NuclearOperator.quotKerEquiv 𝕜 E F).surjective.comp (Submodule.Quotient.mk_surjective _)
  have hcont : Continuous
      (fun u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ↦
        NuclearOperator.quotKerEquiv 𝕜 E F (Submodule.Quotient.mk u)) :=
    (NuclearOperator.quotKerEquiv 𝕜 E F).continuous.comp QuotientAddGroup.continuous_mk
  exact hsurj.denseRange.separableSpace hcont

/-- If `H` is a separable complete Hilbert space and `F` is a separable Banach space, then
`NuclearOperator 𝕜 H F` is separable. -/
theorem separableSpace_nuclearOperator_of_innerProductSpace {𝕜 H F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [SeparableSpace H] [SeparableSpace F] :
    SeparableSpace (NuclearOperator 𝕜 H F) := by
  have : SeparableSpace (StrongDual 𝕜 H) := separableSpace_strongDual_of_innerProductSpace
  exact separableSpace_nuclearOperator

/-- The trace-class Banach carrier between two separable complete Hilbert spaces is separable. -/
theorem separableSpace_traceClass_of_separableSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier := by
  have : SeparableSpace (NuclearOperator 𝕜 E F) :=
    separableSpace_nuclearOperator_of_innerProductSpace
  exact (NuclearOperator.traceClassEquiv 𝕜 E F).surjective.denseRange.separableSpace
    (NuclearOperator.traceClassEquiv 𝕜 E F).continuous

end SeparabilityDualAndNuclear

end TauCeti
