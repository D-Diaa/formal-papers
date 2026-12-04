/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.CompletionTensor
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.OperatorIdeal.PartialTrace
import TauCeti.Analysis.Normed.Operator.Nuclear

/-!
# Trace-Class Tensor Products and Partial Traces on Completed Hilbert Tensor Products

This module constructs the swap unitary, completed trace-class tensor product, and partial trace
superoperators on trace-class endomorphism spaces `PaperLib.OperatorIdeal.TraceClassEnd` over
completed complex Hilbert tensor products `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)` under standard
Lean axioms.

## Main declarations

* `PaperLib.OperatorDilation.completionTensorSwap`,
  `PaperLib.OperatorDilation.traceClassCompletionTensorSwap`, and associated `@[simp]` /
  conjugation / trace / positivity / density-state lemmas: unitary swap equivalence on completed
  Hilbert tensor products and bipartite trace-class endomorphisms.
* `PaperLib.OperatorDilation.traceClassCompletionTensor` and associated norm, rank-one, positivity,
  trace, and density-state lemmas: completed tensor product of trace-class endomorphisms.
* `PaperLib.OperatorDilation.partialTraceFirstCLM`,
  `PaperLib.OperatorDilation.partialTraceSecondCLM`, and Riesz, bounded-operator duality,
  trace-preservation, positivity, density-state, rank-one, product-state, and swap lemmas: partial
  trace superoperators over the second and first factors.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer London (2002),
  doi:10.1007/978-1-4471-3903-4.
* M. Takesaki, *Theory of Operator Algebras II*, Springer Berlin Heidelberg (2003),
  doi:10.1007/978-3-662-10451-4.
* V. Kaftal, D. R. Larson, and S. Zhang, *Operator-valued frames*, Trans. Amer. Math. Soc.
  **361** (2009), 6349–6385, doi:10.1090/s0002-9947-09-04915-0.
-/

public section

open Filter InnerProductSpace PaperLib.OperatorIdeal Topology
  UniformSpace
open _root_.ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace TensorProduct

namespace PaperLib.OperatorDilation

universe u v

/-! ### 1. Completed tensor swap unitary and trace-class swap equivalence -/

section SwapPrelim

private theorem nuclearENorm_conj_linearIsometryEquiv_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (V : E₁ ≃ₗᵢ[ℂ] E₂) (S : E₁ →L[ℂ] E₁) :
    (V.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
      V.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm ≤ S.nuclearENorm := by
  rw [← TauCeti.nuclearGauge_eq_nuclearENorm, ← TauCeti.nuclearGauge_eq_nuclearENorm]
  have hVL : ‖V.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 V.toLinearIsometry.norm_toContinuousLinearMap_le
  have hVR : ‖V.symm.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 V.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  calc TauCeti.nuclearGauge ℂ E₂ E₂ (V.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
        V.symm.toLinearIsometry.toContinuousLinearMap)
      ≤ ‖V.toLinearIsometry.toContinuousLinearMap‖ₑ * TauCeti.nuclearGauge ℂ E₁ E₁ S *
          ‖V.symm.toLinearIsometry.toContinuousLinearMap‖ₑ :=
        TauCeti.nuclearGauge_comp_comp_le _ _ _
    _ ≤ 1 * TauCeti.nuclearGauge ℂ E₁ E₁ S * 1 := by gcongr
    _ = TauCeti.nuclearGauge ℂ E₁ E₁ S := by simp

private theorem nuclearENorm_conj_linearIsometryEquiv {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (U : K₁ ≃ₗᵢ[ℂ] K₂) (T : K₁ →L[ℂ] K₁) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm = T.nuclearENorm := by
  refine le_antisymm (nuclearENorm_conj_linearIsometryEquiv_le U T) ?_
  have hinv : U.symm.toLinearIsometry.toContinuousLinearMap ∘L
      (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
      U.symm.symm.toLinearIsometry.toContinuousLinearMap = T := by ext x; simp
  calc T.nuclearENorm = (U.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
        U.symm.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm := by rw [hinv]
    _ ≤ _ := nuclearENorm_conj_linearIsometryEquiv_le U.symm _

end SwapPrelim

section Swap

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem ext_completion_tmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] E}
    (h : ∀ (x : H₁) (y : H₂), T₁ ((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) =
      T₂ ((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) : T₁ = T₂ := by
  ext Ψ; induction Ψ using Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih z => induction z with
    | tmul x y => exact h x y
    | add _ _ hz₁ hz₂ => simp only [Completion.coe_add, map_add, hz₁, hz₂]

private theorem commIsometry_completion_inv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] (Ψ : Completion (E₁ ⊗[ℂ] E₂)) :
    (TensorProduct.commIsometry ℂ E₂ E₁).toLinearIsometry.toContinuousLinearMap.completion
      ((TensorProduct.commIsometry ℂ E₁ E₂).toLinearIsometry.toContinuousLinearMap.completion Ψ) =
      Ψ := by
  let f := (TensorProduct.commIsometry ℂ E₁ E₂).toLinearIsometry.toContinuousLinearMap.completion
  let g := (TensorProduct.commIsometry ℂ E₂ E₁).toLinearIsometry.toContinuousLinearMap.completion
  change g (f Ψ) = Ψ
  induction Ψ using Completion.induction_on with
  | hp => exact isClosed_eq (g.continuous.comp f.continuous) continuous_id
  | ih z =>
    simp only [f, g, completion_apply_coe]
    exact congrArg ((↑) : (E₁ ⊗[ℂ] E₂) → Completion (E₁ ⊗[ℂ] E₂))
      ((TensorProduct.commIsometry ℂ E₁ E₂).symm_apply_apply z)

/-- Unitary swap equivalence on completed Hilbert tensor products sending `x ⊗ₜ y` to `y ⊗ₜ x`. -/
noncomputable def completionTensorSwap :
    Completion (H₁ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] Completion (H₂ ⊗[ℂ] H₁) where
  toFun := (TensorProduct.commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion
  invFun := (TensorProduct.commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap.completion
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := commIsometry_completion_inv
  right_inv := commIsometry_completion_inv
  norm_map' Ψ := by
    let f := (TensorProduct.commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion
    change ‖f Ψ‖ = ‖Ψ‖
    induction Ψ using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp f.continuous) continuous_norm
    | ih z =>
      simp only [f, completion_apply_coe, Completion.norm_coe]
      exact (TensorProduct.commIsometry ℂ H₁ H₂).norm_map z

/-- Definitional evaluation of `PaperLib.OperatorDilation.completionTensorSwap`. -/
theorem completionTensorSwap_def (Ψ : Completion (H₁ ⊗[ℂ] H₂)) :
    completionTensorSwap Ψ =
      (TensorProduct.commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion Ψ :=
  (rfl)

/-- Action of `completionTensorSwap` on an embedded pure tensor `x ⊗ₜ y`. -/
@[simp] theorem completionTensorSwap_coe_tmul (x : H₁) (y : H₂) :
    completionTensorSwap ((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) =
      ((y ⊗ₜ[ℂ] x : H₂ ⊗[ℂ] H₁) : Completion (H₂ ⊗[ℂ] H₁)) := by
  rw [completionTensorSwap_def, completion_apply_coe]; rfl

/-- The inverse of `completionTensorSwap` is `completionTensorSwap` with factors swapped. -/
@[simp] theorem completionTensorSwap_symm :
    (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).symm =
      completionTensorSwap (H₁ := H₂) (H₂ := H₁) := by ext Ψ; rfl

private theorem completionTensorSwap_swap (ξ : Completion (H₁ ⊗[ℂ] H₂)) :
    (completionTensorSwap (H₁ := H₂) (H₂ := H₁))
      ((completionTensorSwap (H₁ := H₁) (H₂ := H₂)) ξ) = ξ := by
  rw [← completionTensorSwap_symm (H₁ := H₁) (H₂ := H₂)]
  exact (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).symm_apply_apply ξ

/-- Hilbert-space adjoint of `completionTensorSwap` as a continuous linear map. -/
@[simp] theorem adjoint_completionTensorSwap :
    (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap.adjoint =
      (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap := by
  refine ext_completion_tmul (H₁ := H₂) (H₂ := H₁) fun y x ↦ ext_inner_left ℂ fun Ψ ↦ ?_
  induction Ψ using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.continuous_inner.comp (continuous_id.prodMk continuous_const))
      (Completion.continuous_inner.comp (continuous_id.prodMk continuous_const))
  | ih z => induction z with
    | tmul x' y' =>
      rw [adjoint_inner_right]
      change ⟪completionTensorSwap ((x' ⊗ₜ[ℂ] y' : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)),
          ((y ⊗ₜ[ℂ] x : H₂ ⊗[ℂ] H₁) : Completion (H₂ ⊗[ℂ] H₁))⟫_ℂ =
        ⟪((x' ⊗ₜ[ℂ] y' : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)),
          completionTensorSwap ((y ⊗ₜ[ℂ] x : H₂ ⊗[ℂ] H₁) : Completion (H₂ ⊗[ℂ] H₁))⟫_ℂ
      rw [completionTensorSwap_coe_tmul, completionTensorSwap_coe_tmul, Completion.inner_coe,
        Completion.inner_coe, TensorProduct.inner_tmul, TensorProduct.inner_tmul, mul_comm]
    | add _ _ hz₁ hz₂ => simp only [Completion.coe_add, inner_add_left, hz₁, hz₂]

/-- Conjugating `A.completionTensor B` by `completionTensorSwap` yields `B.completionTensor A`. -/
theorem completionTensorSwap_conj_completionTensor {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] (A : H₁ →L[ℂ] G₁) (B : H₂ →L[ℂ] G₂) :
    (completionTensorSwap (H₁ := G₁) (H₂ := G₂)).toLinearIsometry.toContinuousLinearMap ∘L
        A.completionTensor B ∘L
        (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).symm.toLinearIsometry.toContinuousLinearMap =
      B.completionTensor A := by
  refine ext_completion_tmul (H₁ := H₂) (H₂ := H₁) fun y x ↦ ?_
  change completionTensorSwap ((A.completionTensor B)
      ((completionTensorSwap (H₁ := H₁) (H₂ := H₂)).symm
        ((y ⊗ₜ[ℂ] x : H₂ ⊗[ℂ] H₁) : Completion (H₂ ⊗[ℂ] H₁)))) =
    (B.completionTensor A) ((y ⊗ₜ[ℂ] x : H₂ ⊗[ℂ] H₁) : Completion (H₂ ⊗[ℂ] H₁))
  rw [completionTensorSwap_symm, completionTensorSwap_coe_tmul,
    completionTensor_coe_tmul, completionTensorSwap_coe_tmul,
    completionTensor_coe_tmul]

private theorem swap_mem_traceClass (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    ((completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Completion (H₂ ⊗[ℂ] H₁)) (Completion (H₂ ⊗[ℂ] H₁))).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, ← completionTensorSwap_symm (H₁ := H₁) (H₂ := H₂),
    nuclearENorm_conj_linearIsometryEquiv (completionTensorSwap (H₁ := H₁) (H₂ := H₂)) _]
  simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] using ρ.gauge_lt_top

private noncomputable def swapTraceClassFun (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TraceClassEnd (Completion (H₂ ⊗[ℂ] H₁)) :=
  ⟨(completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap ∘L
      ρ.toContinuousLinearMap ∘L
      (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap,
    swap_mem_traceClass ρ⟩

private theorem toContinuousLinearMap_swapTraceClassFun
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    (swapTraceClassFun ρ).toContinuousLinearMap =
      (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap := (rfl)

private theorem swapTraceClassFun_add (ρ σ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    swapTraceClassFun (ρ + σ) = swapTraceClassFun ρ + swapTraceClassFun σ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp only [toContinuousLinearMap_swapTraceClassFun,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      comp_add, add_comp]

private theorem swapTraceClassFun_smul (c : ℂ)
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    swapTraceClassFun (c • ρ) = c • swapTraceClassFun ρ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp only [toContinuousLinearMap_swapTraceClassFun,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      comp_smul, smul_comp]

private theorem norm_swapTraceClassFun (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    ‖swapTraceClassFun ρ‖ = ‖ρ‖ := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorGauge.Carrier.norm_def,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, TauCeti.OperatorIdealFamily.gauge_traceClass,
    toContinuousLinearMap_swapTraceClassFun, ← completionTensorSwap_symm (H₁ := H₁) (H₂ := H₂),
    nuclearENorm_conj_linearIsometryEquiv (completionTensorSwap (H₁ := H₁) (H₂ := H₂)) _]

private theorem swapTraceClassFun_swapTraceClassFun
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    swapTraceClassFun (swapTraceClassFun ρ) = ρ := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext Ψ
  simp only [toContinuousLinearMap_swapTraceClassFun, comp_apply]
  change (completionTensorSwap (H₁ := H₂) (H₂ := H₁)) ((completionTensorSwap (H₁ := H₁) (H₂ := H₂))
      (ρ.toContinuousLinearMap ((completionTensorSwap (H₁ := H₂) (H₂ := H₁))
        ((completionTensorSwap (H₁ := H₁) (H₂ := H₂)) Ψ)))) = ρ.toContinuousLinearMap Ψ
  rw [completionTensorSwap_swap, completionTensorSwap_swap]

/-- Isometric swap equivalence on bipartite trace-class endomorphisms via `completionTensorSwap`. -/
noncomputable def traceClassCompletionTensorSwap :
    TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) ≃ₗᵢ[ℂ]
      TraceClassEnd (Completion (H₂ ⊗[ℂ] H₁)) where
  toFun := swapTraceClassFun (H₁ := H₁) (H₂ := H₂)
  invFun := swapTraceClassFun (H₁ := H₂) (H₂ := H₁)
  map_add' := swapTraceClassFun_add
  map_smul' := swapTraceClassFun_smul
  left_inv := swapTraceClassFun_swapTraceClassFun (H₁ := H₁) (H₂ := H₂)
  right_inv := swapTraceClassFun_swapTraceClassFun (H₁ := H₂) (H₂ := H₁)
  norm_map' := norm_swapTraceClassFun (H₁ := H₁) (H₂ := H₂)

/-- Underlying bounded operator of `traceClassCompletionTensorSwap ρ`. -/
@[simp] theorem toContinuousLinearMap_traceClassCompletionTensorSwap
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    (traceClassCompletionTensorSwap ρ).toContinuousLinearMap =
      (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap := (rfl)

/-- Definitional characterization of `traceClassCompletionTensorSwap`. -/
theorem traceClassCompletionTensorSwap_def
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    (traceClassCompletionTensorSwap ρ).toContinuousLinearMap =
      (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap ∘L
        ρ.toContinuousLinearMap ∘L
        (completionTensorSwap
          (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap.adjoint := by
  rw [toContinuousLinearMap_traceClassCompletionTensorSwap, adjoint_completionTensorSwap]

/-- The inverse of `traceClassCompletionTensorSwap` swaps the Hilbert-space factors. -/
@[simp] theorem traceClassCompletionTensorSwap_symm :
    (traceClassCompletionTensorSwap (H₁ := H₁) (H₂ := H₂)).symm =
      traceClassCompletionTensorSwap (H₁ := H₂) (H₂ := H₁) := by ext ρ; rfl

/-- Action of `traceClassCompletionTensorSwap` on a rank-one trace-class operator. -/
@[simp] theorem traceClassCompletionTensorSwap_traceClassRankOne
    (Ψ Φ : Completion (H₁ ⊗[ℂ] H₂)) :
    traceClassCompletionTensorSwap (traceClassRankOne Ψ Φ) =
      traceClassRankOne (completionTensorSwap Ψ) (completionTensorSwap Φ) := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext ξ
  rw [toContinuousLinearMap_traceClassCompletionTensorSwap,
    toContinuousLinearMap_traceClassRankOne,
    toContinuousLinearMap_traceClassRankOne, comp_apply,
    comp_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply]
  have h := adjoint_inner_right
    (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap Φ ξ
  rw [adjoint_completionTensorSwap] at h
  change completionTensorSwap
      (⟪Φ, (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap ξ⟫_ℂ
        • Ψ) =
    ⟪(completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap Φ, ξ⟫_ℂ •
      completionTensorSwap Ψ
  rw [map_smul, h]

/-- `traceClassCompletionTensorSwap` preserves the canonical operator trace. -/
theorem traceClassTraceCLM_traceClassCompletionTensorSwap
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ (Completion (H₂ ⊗[ℂ] H₁)) (traceClassCompletionTensorSwap ρ) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂)) ρ := by
  let S₁₂ := (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap
  let S₂₁ := (completionTensorSwap (H₁ := H₂) (H₂ := H₁)).toLinearIsometry.toContinuousLinearMap
  have hfin : (ρ.toContinuousLinearMap ∘L S₂₁).nuclearENorm < ∞ := by
    rw [← TauCeti.nuclearGauge_eq_nuclearENorm]
    have hle := TauCeti.nuclearGauge_comp_comp_le
      (_root_.ContinuousLinearMap.id ℂ (Completion (H₁ ⊗[ℂ] H₂))) ρ.toContinuousLinearMap S₂₁
    rw [id_comp] at hle
    have hρ : TauCeti.nuclearGauge ℂ (Completion (H₁ ⊗[ℂ] H₂)) (Completion (H₁ ⊗[ℂ] H₂))
        ρ.toContinuousLinearMap < ∞ := by
      rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]; exact ρ.gauge_lt_top
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hρ) eNorm_lt_top)
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    toContinuousLinearMap_traceClassCompletionTensorSwap]
  change (S₁₂ ∘L (ρ.toContinuousLinearMap ∘L S₂₁)).operatorTrace =
    ρ.toContinuousLinearMap.operatorTrace
  rw [operatorTrace_comp_comm hfin S₁₂, comp_assoc]
  have hid : S₂₁ ∘L S₁₂ = _root_.ContinuousLinearMap.id ℂ (Completion (H₁ ⊗[ℂ] H₂)) := by
    ext ξ; exact completionTensorSwap_swap ξ
  rw [hid, comp_id]

/-- `traceClassCompletionTensorSwap` preserves positivity of trace-class endomorphisms. -/
theorem isTraceClassPositive_traceClassCompletionTensorSwap
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))} (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (traceClassCompletionTensorSwap ρ) := by
  rw [isTraceClassPositive_iff, traceClassCompletionTensorSwap_def,
    isPositive_iff_complex]
  intro Ψ
  let S₁₂ := (completionTensorSwap (H₁ := H₁) (H₂ := H₂)).toLinearIsometry.toContinuousLinearMap
  have hpos := (isPositive_iff_complex ρ.toContinuousLinearMap).1
    (isTraceClassPositive_iff.1 hρ) (S₁₂.adjoint Ψ)
  have heq : ⟪(S₁₂ ∘L ρ.toContinuousLinearMap ∘L S₁₂.adjoint) Ψ, Ψ⟫_ℂ =
      ⟪ρ.toContinuousLinearMap (S₁₂.adjoint Ψ), S₁₂.adjoint Ψ⟫_ℂ :=
    (adjoint_inner_right S₁₂ _ Ψ).symm
  rwa [heq]

/-- `traceClassCompletionTensorSwap` preserves bipartite density states. -/
theorem isDensityState_traceClassCompletionTensorSwap
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))} (hρ : IsDensityState ρ) :
    IsDensityState (traceClassCompletionTensorSwap ρ) := by
  obtain ⟨hpos, htr⟩ := isDensityState_iff.1 hρ
  exact isDensityState_iff.2 ⟨isTraceClassPositive_traceClassCompletionTensorSwap hpos,
    by rw [traceClassTraceCLM_traceClassCompletionTensorSwap, htr]⟩

private theorem traceClassCompletionTensorSwap_mulRight_completionTensor
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    traceClassCompletionTensorSwap (mulRightCLM (A.completionTensor B) ρ) =
      mulRightCLM (B.completionTensor A) (traceClassCompletionTensorSwap ρ) := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_
  rw [toContinuousLinearMap_traceClassCompletionTensorSwap,
    toContinuousLinearMap_mulRightCLM, toContinuousLinearMap_mulRightCLM,
    toContinuousLinearMap_traceClassCompletionTensorSwap]
  have hconj := completionTensorSwap_conj_completionTensor A B
  rw [completionTensorSwap_symm] at hconj; rw [← hconj]
  ext Ψ; simp only [comp_apply]
  change (completionTensorSwap (H₁ := H₁) (H₂ := H₂))
      (ρ.toContinuousLinearMap ((A.completionTensor B)
        ((completionTensorSwap (H₁ := H₂) (H₂ := H₁)) Ψ))) =
    (completionTensorSwap (H₁ := H₁) (H₂ := H₂))
      (ρ.toContinuousLinearMap ((completionTensorSwap (H₁ := H₂) (H₂ := H₁))
        ((completionTensorSwap (H₁ := H₁) (H₂ := H₂)) ((A.completionTensor B)
          ((completionTensorSwap (H₁ := H₂) (H₂ := H₁)) Ψ)))))
  rw [completionTensorSwap_swap]

end Swap

/-! ### 2. Private rank-one nuclear decomposition and bilinear series helpers -/

section NuclearHelpers

private theorem smulRight_eq_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : StrongDual ℂ H) (v : H) :
    f.smulRight v = InnerProductSpace.rankOne ℂ v ((InnerProductSpace.toDual ℂ H).symm f) := by
  ext x; rw [smulRight_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.toDual_symm_apply]

private theorem norm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : StrongDual ℂ E) (y : F) :
    ‖f.smulRight y‖ ≤ ‖f‖ * ‖y‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [smulRight_apply, norm_smul]
    calc ‖f x‖ * ‖y‖ ≤ (‖f‖ * ‖x‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg y)
      _ = ‖f‖ * ‖y‖ * ‖x‖ := by ring

private theorem exists_hasSum_traceClassRankOne_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : TraceClassEnd H)
    {c : ℝ≥0∞} (hc : TauCeti.nuclearGauge ℂ H H ρ.toContinuousLinearMap < c) :
    ∃ (v u : ℕ → H), Summable (fun n ↦ ‖v n‖ * ‖u n‖) ∧ (∑' n, ‖v n‖ₑ * ‖u n‖ₑ) < c ∧
      HasSum (fun n ↦ traceClassRankOne (v n) (u n)) ρ := by
  obtain ⟨f, v, hsum_op, hsumm, hlt⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt hc
  let u : ℕ → H := fun n ↦ (InnerProductSpace.toDual ℂ H).symm (f n)
  have hu_norm : ∀ n, ‖u n‖ = ‖f n‖ := fun n ↦ LinearIsometryEquiv.norm_map _ (f n)
  have hu_enorm : ∀ n, ‖u n‖ₑ = ‖f n‖ₑ := fun n ↦ by rw [← ofReal_norm, ← ofReal_norm, hu_norm]
  have hsumm' : Summable (fun n ↦ ‖v n‖ * ‖u n‖) := hsumm.congr fun n ↦ by rw [hu_norm, mul_comm]
  have hlt' : (∑' n, ‖v n‖ₑ * ‖u n‖ₑ) < c := by
    have heq : (fun n ↦ ‖v n‖ₑ * ‖u n‖ₑ) = fun n ↦ ‖f n‖ₑ * ‖v n‖ₑ := by
      ext n; rw [hu_enorm, mul_comm]
    rwa [heq]
  have hsumm_tc : Summable (fun n ↦ traceClassRankOne (v n) (u n)) :=
    Summable.of_norm <| hsumm'.congr fun n ↦ (norm_traceClassRankOne (v n) (u n)).symm
  let σ : TraceClassEnd H := ∑' n, traceClassRankOne (v n) (u n)
  let incl := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  have hsum_incl : HasSum (fun n ↦ (f n).smulRight (v n)) σ.toContinuousLinearMap := by
    have h : HasSum (fun n ↦ incl (traceClassRankOne (v n) (u n))) (incl σ) :=
      hsumm_tc.hasSum.map incl incl.continuous
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at h
    refine h.congr_fun fun n ↦ ?_
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      toContinuousLinearMap_traceClassRankOne, smulRight_eq_rankOne]
  have hσ_eq : σ = ρ := TauCeti.OperatorGauge.Carrier.ext (hsum_incl.unique hsum_op)
  exact ⟨v, u, hsumm', hlt', hσ_eq ▸ hsumm_tc.hasSum⟩

private theorem ext_traceClassEnd {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {L₁ L₂ : TraceClassEnd H →L[ℂ] E}
    (h : ∀ v u : H, L₁ (traceClassRankOne v u) = L₂ (traceClassRankOne v u)) :
    L₁ = L₂ := by
  ext ρ; have hfin : TauCeti.nuclearGauge ℂ H H ρ.toContinuousLinearMap ≠ ∞ := by
    rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]; exact ρ.gauge_lt_top.ne
  obtain ⟨v, u, _, _, hsum⟩ :=
    exists_hasSum_traceClassRankOne_lt ρ (ENNReal.lt_add_right hfin one_ne_zero)
  exact (hsum.map L₁ L₁.continuous).unique <|
    (hsum.map L₂ L₂.continuous).congr_fun fun n ↦ h (v n) (u n)

end NuclearHelpers

/-! ### 3. Completed tensor product of trace-class endomorphisms -/

section CompletionTensorBilin

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem hasSum_completionTensor_right (A : H₁ →L[ℂ] H₁)
    {b : ℕ → H₂ →L[ℂ] H₂} {s₂ : H₂ →L[ℂ] H₂} (hb : HasSum b s₂) :
    HasSum (fun j ↦ A.completionTensor (b j)) (A.completionTensor s₂) := by
  have hb0 := tendsto_iff_norm_sub_tendsto_zero.1 hb
  have hdom : Tendsto (fun S : Finset ℕ ↦ ‖A‖ * ‖(∑ j ∈ S, b j) - s₂‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hb0
  have hlim : Tendsto (fun S : Finset ℕ ↦ A.completionTensor (∑ j ∈ S, b j)) atTop
      (𝓝 (A.completionTensor s₂)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun S ↦ by
        rw [← completionTensor_sub_right]
        exact norm_completionTensor_le A _) hdom
  exact hlim.congr fun S ↦ completionTensor_sum_right S A b

private theorem hasSum_completionTensor_left (B : H₂ →L[ℂ] H₂)
    {a : ℕ → H₁ →L[ℂ] H₁} {s₁ : H₁ →L[ℂ] H₁} (ha : HasSum a s₁) :
    HasSum (fun i ↦ (a i).completionTensor B) (s₁.completionTensor B) := by
  have ha0 := tendsto_iff_norm_sub_tendsto_zero.1 ha
  have hdom : Tendsto (fun S : Finset ℕ ↦ ‖(∑ i ∈ S, a i) - s₁‖ * ‖B‖) atTop (𝓝 0) := by
    simpa using ha0.mul tendsto_const_nhds
  have hlim : Tendsto (fun S : Finset ℕ ↦ (∑ i ∈ S, a i).completionTensor B) atTop
      (𝓝 (s₁.completionTensor B)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun S ↦ by
        rw [← completionTensor_sub_left]
        exact norm_completionTensor_le _ B) hdom
  exact hlim.congr fun S ↦ completionTensor_sum_left S a B

private theorem hasSum_completionTensor_prod
    {a : ℕ → H₁ →L[ℂ] H₁} {b : ℕ → H₂ →L[ℂ] H₂} {s₁ : H₁ →L[ℂ] H₁} {s₂ : H₂ →L[ℂ] H₂}
    (ha : HasSum a s₁) (hb : HasSum b s₂)
    (hna : Summable fun i ↦ ‖a i‖) (hnb : Summable fun j ↦ ‖b j‖) :
    HasSum (fun p : ℕ × ℕ ↦ (a p.1).completionTensor (b p.2)) (s₁.completionTensor s₂) := by
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖(a p.1).completionTensor (b p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ norm_completionTensor_le (a p.1) (b p.2))
      (hna.mul_of_nonneg hnb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hs : Summable (fun p : ℕ × ℕ ↦ (a p.1).completionTensor (b p.2)) := Summable.of_norm hnorm
  have htsum : (∑' p : ℕ × ℕ, (a p.1).completionTensor (b p.2)) = s₁.completionTensor s₂ := by
    rw [hs.tsum_prod' fun i ↦ Summable.of_norm (by simpa using hnorm.prod_factor i)]
    have hinner : ∀ i : ℕ, (∑' j : ℕ, (a i).completionTensor (b j)) =
        (a i).completionTensor s₂ := fun i ↦ (hasSum_completionTensor_right (a i) hb).tsum_eq
    simp_rw [hinner]; exact (hasSum_completionTensor_left s₂ ha).tsum_eq
  exact htsum ▸ hs.hasSum

private theorem completionTensor_rankOne (a c : H₁) (b d : H₂) :
    (InnerProductSpace.rankOne ℂ a c).completionTensor (InnerProductSpace.rankOne ℂ b d) =
      InnerProductSpace.rankOne ℂ ((a ⊗ₜ[ℂ] b : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))
        ((c ⊗ₜ[ℂ] d : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) := by
  refine ext_completion_tmul fun x y ↦ ?_
  rw [completionTensor_coe_tmul, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    Completion.inner_coe, TensorProduct.inner_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, Completion.coe_smul, Completion.coe_smul, smul_smul, mul_comm]

private theorem rTensor_completion_eq_completionTensor_one (A : H₁ →L[ℂ] H₁) :
    (A.rTensor H₂).completion = A.completionTensor (1 : H₂ →L[ℂ] H₂) := by
  refine ext_completion_tmul fun x y ↦ ?_
  rw [completion_apply_coe, rTensor_tmul,
    completionTensor_coe_tmul, one_apply_eq_self]

end CompletionTensorBilin

section TraceClassCompletionTensor

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private theorem nuclearGauge_completionTensor_le (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (h₁ : TauCeti.nuclearGauge ℂ H₁ H₁ T₁ < ∞) (h₂ : TauCeti.nuclearGauge ℂ H₂ H₂ T₂ < ∞) :
    TauCeti.nuclearGauge ℂ (Completion (H₁ ⊗[ℂ] H₂)) (Completion (H₁ ⊗[ℂ] H₂))
      (T₁.completionTensor T₂) ≤
      TauCeti.nuclearGauge ℂ H₁ H₁ T₁ * TauCeti.nuclearGauge ℂ H₂ H₂ T₂ := by
  let g₁ := TauCeti.nuclearGauge ℂ H₁ H₁ T₁
  let g₂ := TauCeti.nuclearGauge ℂ H₂ H₂ T₂
  have hstep : ∀ {c₁ c₂ : ℝ≥0∞}, g₁ < c₁ → g₂ < c₂ →
      TauCeti.nuclearGauge ℂ (Completion (H₁ ⊗[ℂ] H₂)) (Completion (H₁ ⊗[ℂ] H₂))
        (T₁.completionTensor T₂) ≤ c₁ * c₂ := by
    intro c₁ c₂ hc₁ hc₂
    obtain ⟨f₁, y₁, hsum₁, hsumm₁, hlt₁⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt hc₁
    obtain ⟨f₂, y₂, hsum₂, hsumm₂, hlt₂⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt hc₂
    let u₁ : ℕ → H₁ := fun i ↦ (InnerProductSpace.toDual ℂ H₁).symm (f₁ i)
    let u₂ : ℕ → H₂ := fun j ↦ (InnerProductSpace.toDual ℂ H₂).symm (f₂ j)
    let F : ℕ × ℕ → StrongDual ℂ (Completion (H₁ ⊗[ℂ] H₂)) := fun p ↦
      InnerProductSpace.toDual ℂ (Completion (H₁ ⊗[ℂ] H₂))
        ((u₁ p.1 ⊗ₜ[ℂ] u₂ p.2 : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))
    let Y : ℕ × ℕ → Completion (H₁ ⊗[ℂ] H₂) := fun p ↦
      ((y₁ p.1 ⊗ₜ[ℂ] y₂ p.2 : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))
    have hF_enorm : ∀ p : ℕ × ℕ, ‖F p‖ₑ = ‖f₁ p.1‖ₑ * ‖f₂ p.2‖ₑ := fun p ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map,
        Completion.norm_coe, TensorProduct.norm_tmul, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map, ENNReal.ofReal_mul (norm_nonneg _)]
    have hY_enorm : ∀ p : ℕ × ℕ, ‖Y p‖ₑ = ‖y₁ p.1‖ₑ * ‖y₂ p.2‖ₑ := fun p ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Completion.norm_coe,
        TensorProduct.norm_tmul, ENNReal.ofReal_mul (norm_nonneg _)]
    have hna : Summable (fun i ↦ ‖(f₁ i).smulRight (y₁ i)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun i ↦ norm_smulRight_le (f₁ i) (y₁ i)) hsumm₁
    have hnb : Summable (fun j ↦ ‖(f₂ j).smulRight (y₂ j)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ norm_smulRight_le (f₂ j) (y₂ j)) hsumm₂
    have hprod_sum : HasSum (fun p : ℕ × ℕ ↦ (F p).smulRight (Y p))
        (T₁.completionTensor T₂) := by
      refine (hasSum_completionTensor_prod hsum₁ hsum₂ hna hnb).congr_fun fun p ↦ ?_
      rw [smulRight_eq_rankOne, smulRight_eq_rankOne, smulRight_eq_rankOne,
        LinearIsometryEquiv.symm_apply_apply]
      exact (completionTensor_rankOne (y₁ p.1) (u₁ p.1) (y₂ p.2) (u₂ p.2)).symm
    have hsum_pt : ∀ Ψ : Completion (H₁ ⊗[ℂ] H₂),
        HasSum (fun p : ℕ × ℕ ↦ F p Ψ • Y p) ((T₁.completionTensor T₂) Ψ) := fun Ψ ↦
      (apply ℂ (Completion (H₁ ⊗[ℂ] H₂)) Ψ).hasSum hprod_sum
    calc TauCeti.nuclearGauge ℂ (Completion (H₁ ⊗[ℂ] H₂)) (Completion (H₁ ⊗[ℂ] H₂))
          (T₁.completionTensor T₂)
        ≤ ∑' p : ℕ × ℕ, ‖F p‖ₑ * ‖Y p‖ₑ := TauCeti.nuclearGauge_le_tsum_of_hasSum hsum_pt
      _ = ∑' p : ℕ × ℕ, (‖f₁ p.1‖ₑ * ‖y₁ p.1‖ₑ) * (‖f₂ p.2‖ₑ * ‖y₂ p.2‖ₑ) :=
          tsum_congr fun p ↦ by rw [hF_enorm, hY_enorm]; ring
      _ = (∑' i : ℕ, ‖f₁ i‖ₑ * ‖y₁ i‖ₑ) * (∑' j : ℕ, ‖f₂ j‖ₑ * ‖y₂ j‖ₑ) := by
          rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ c₁ * c₂ := mul_le_mul' hlt₁.le hlt₂.le
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ (g₁ + ENNReal.ofReal (1 / ((n : ℝ) + 1))) *
      (g₂ + ENNReal.ofReal (1 / ((n : ℝ) + 1)))) atTop (𝓝 (g₁ * g₂)) :=
    ENNReal.Tendsto.mul (by simpa using tendsto_const_nhds.add h0) (Or.inr h₂.ne)
      (by simpa using tendsto_const_nhds.add h0) (Or.inr h₁.ne)
  refine ge_of_tendsto hlim <| Filter.Eventually.of_forall fun n ↦ ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact hstep (ENNReal.lt_add_right h₁.ne (ENNReal.ofReal_pos.2 hpos).ne')
    (ENNReal.lt_add_right h₂.ne (ENNReal.ofReal_pos.2 hpos).ne')

/-- Completed Hilbert tensor product `ρ₁ ⊗̂ ρ₂` of two trace-class endomorphisms. -/
noncomputable def traceClassCompletionTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) :=
  ⟨ρ₁.toContinuousLinearMap.completionTensor ρ₂.toContinuousLinearMap, by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      ← TauCeti.nuclearGauge_eq_operatorGauge_traceClass]
    have h₁ : TauCeti.nuclearGauge ℂ H₁ H₁ ρ₁.toContinuousLinearMap < ∞ := by
      rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]; exact ρ₁.gauge_lt_top
    have h₂ : TauCeti.nuclearGauge ℂ H₂ H₂ ρ₂.toContinuousLinearMap < ∞ := by
      rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]; exact ρ₂.gauge_lt_top
    exact (nuclearGauge_completionTensor_le _ _ h₁ h₂).trans_lt (ENNReal.mul_lt_top h₁ h₂)⟩

/-- Underlying bounded operator of `traceClassCompletionTensor ρ₁ ρ₂`. -/
@[simp] theorem toContinuousLinearMap_traceClassCompletionTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    (traceClassCompletionTensor ρ₁ ρ₂).toContinuousLinearMap =
      ρ₁.toContinuousLinearMap.completionTensor ρ₂.toContinuousLinearMap := (rfl)

/-- Definitional characterization of `traceClassCompletionTensor`. -/
theorem traceClassCompletionTensor_def
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    (traceClassCompletionTensor ρ₁ ρ₂).toContinuousLinearMap =
      ρ₁.toContinuousLinearMap.completionTensor ρ₂.toContinuousLinearMap := (rfl)

/-- Submultiplicativity of the trace norm: `‖ρ₁ ⊗̂ ρ₂‖₁ ≤ ‖ρ₁‖₁ * ‖ρ₂‖₁`. -/
theorem norm_traceClassCompletionTensor_le
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    ‖traceClassCompletionTensor ρ₁ ρ₂‖ ≤ ‖ρ₁‖ * ‖ρ₂‖ := by
  have h₁ : TauCeti.nuclearGauge ℂ H₁ H₁ ρ₁.toContinuousLinearMap < ∞ := by
    rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]; exact ρ₁.gauge_lt_top
  have h₂ : TauCeti.nuclearGauge ℂ H₂ H₂ ρ₂.toContinuousLinearMap < ∞ := by
    rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]; exact ρ₂.gauge_lt_top
  have hg₁ : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₁)
      ρ₁.toContinuousLinearMap = TauCeti.nuclearGauge ℂ H₁ H₁ ρ₁.toContinuousLinearMap := by
    rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]
  have hg₂ : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₂ H₂)
      ρ₂.toContinuousLinearMap = TauCeti.nuclearGauge ℂ H₂ H₂ ρ₂.toContinuousLinearMap := by
    rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass]
  have hg₁₂ : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Completion (H₁ ⊗[ℂ] H₂)) (Completion (H₁ ⊗[ℂ] H₂)))
      (traceClassCompletionTensor ρ₁ ρ₂).toContinuousLinearMap =
      TauCeti.nuclearGauge ℂ (Completion (H₁ ⊗[ℂ] H₂)) (Completion (H₁ ⊗[ℂ] H₂))
        (ρ₁.toContinuousLinearMap.completionTensor ρ₂.toContinuousLinearMap) := by
    rw [toContinuousLinearMap_traceClassCompletionTensor,
      TauCeti.nuclearGauge_eq_operatorGauge_traceClass]
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorGauge.Carrier.norm_def,
    TauCeti.OperatorGauge.Carrier.norm_def, hg₁₂, hg₁, hg₂, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top h₁.ne h₂.ne)
    (nuclearGauge_completionTensor_le _ _ h₁ h₂)

@[simp] theorem traceClassCompletionTensor_zero_left (ρ₂ : TraceClassEnd H₂) :
    traceClassCompletionTensor (0 : TraceClassEnd H₁) ρ₂ = 0 :=
  TauCeti.OperatorGauge.Carrier.ext (by simp)

@[simp] theorem traceClassCompletionTensor_zero_right (ρ₁ : TraceClassEnd H₁) :
    traceClassCompletionTensor ρ₁ (0 : TraceClassEnd H₂) = 0 :=
  TauCeti.OperatorGauge.Carrier.ext (by simp)

/-- Additivity of `traceClassCompletionTensor` in the first factor. -/
theorem traceClassCompletionTensor_add_left (ρ₁ σ₁ : TraceClassEnd H₁)
    (ρ₂ : TraceClassEnd H₂) : traceClassCompletionTensor (ρ₁ + σ₁) ρ₂ =
      traceClassCompletionTensor ρ₁ ρ₂ + traceClassCompletionTensor σ₁ ρ₂ :=
  TauCeti.OperatorGauge.Carrier.ext (completionTensor_add_left _ _ _)

/-- Additivity of `traceClassCompletionTensor` in the second factor. -/
theorem traceClassCompletionTensor_add_right (ρ₁ : TraceClassEnd H₁)
    (ρ₂ σ₂ : TraceClassEnd H₂) : traceClassCompletionTensor ρ₁ (ρ₂ + σ₂) =
      traceClassCompletionTensor ρ₁ ρ₂ + traceClassCompletionTensor ρ₁ σ₂ :=
  TauCeti.OperatorGauge.Carrier.ext (completionTensor_add_right _ _ _)

@[simp] theorem traceClassCompletionTensor_smul_left (c : ℂ) (ρ₁ : TraceClassEnd H₁)
    (ρ₂ : TraceClassEnd H₂) :
    traceClassCompletionTensor (c • ρ₁) ρ₂ = c • traceClassCompletionTensor ρ₁ ρ₂ :=
  TauCeti.OperatorGauge.Carrier.ext (completionTensor_smul_left _ _ _)

@[simp] theorem traceClassCompletionTensor_smul_right (c : ℂ) (ρ₁ : TraceClassEnd H₁)
    (ρ₂ : TraceClassEnd H₂) :
    traceClassCompletionTensor ρ₁ (c • ρ₂) = c • traceClassCompletionTensor ρ₁ ρ₂ :=
  TauCeti.OperatorGauge.Carrier.ext (completionTensor_smul_right _ _ _)

private noncomputable def traceClassCompletionTensorLinear :
    TraceClassEnd H₁ →ₗ[ℂ] TraceClassEnd H₂ →ₗ[ℂ]
      TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) where
  toFun ρ₁ :=
    { toFun ρ₂ := traceClassCompletionTensor ρ₁ ρ₂
      map_add' := traceClassCompletionTensor_add_right ρ₁
      map_smul' c ρ₂ := traceClassCompletionTensor_smul_right c ρ₁ ρ₂ }
  map_add' ρ₁ σ₁ := LinearMap.ext fun ρ₂ ↦ traceClassCompletionTensor_add_left ρ₁ σ₁ ρ₂
  map_smul' c ρ₁ := LinearMap.ext fun ρ₂ ↦ traceClassCompletionTensor_smul_left c ρ₁ ρ₂

private theorem traceClassCompletionTensorLinear_bound
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    ‖traceClassCompletionTensorLinear ρ₁ ρ₂‖ ≤ 1 * ‖ρ₁‖ * ‖ρ₂‖ := by
  rw [one_mul]; exact norm_traceClassCompletionTensor_le ρ₁ ρ₂

private noncomputable def traceClassCompletionTensorCLM :
    TraceClassEnd H₁ →L[ℂ] TraceClassEnd H₂ →L[ℂ]
      TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) :=
  LinearMap.mkContinuous₂ traceClassCompletionTensorLinear 1 traceClassCompletionTensorLinear_bound

/-- Completed tensor product of two rank-one trace-class operators. -/
@[simp] theorem traceClassCompletionTensor_rankOne (a c : H₁) (b d : H₂) :
    traceClassCompletionTensor (traceClassRankOne a c) (traceClassRankOne b d) =
      traceClassRankOne ((a ⊗ₜ[ℂ] b : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))
        ((c ⊗ₜ[ℂ] d : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp only [toContinuousLinearMap_traceClassCompletionTensor,
      toContinuousLinearMap_traceClassRankOne, completionTensor_rankOne]

/-- Swapping `traceClassCompletionTensor ρ₁ ρ₂` yields `traceClassCompletionTensor ρ₂ ρ₁`. -/
@[simp] theorem traceClassCompletionTensorSwap_traceClassCompletionTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    traceClassCompletionTensorSwap (traceClassCompletionTensor ρ₁ ρ₂) =
      traceClassCompletionTensor ρ₂ ρ₁ := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_
  rw [toContinuousLinearMap_traceClassCompletionTensorSwap,
    toContinuousLinearMap_traceClassCompletionTensor,
    toContinuousLinearMap_traceClassCompletionTensor,
    ← completionTensorSwap_symm (H₁ := H₁) (H₂ := H₂)]
  exact completionTensorSwap_conj_completionTensor
    ρ₁.toContinuousLinearMap ρ₂.toContinuousLinearMap

/-- The completed tensor product of two positive trace-class operators is positive. -/
theorem isTraceClassPositive_traceClassCompletionTensor
    {ρ₁ : TraceClassEnd H₁} {ρ₂ : TraceClassEnd H₂}
    (h₁ : IsTraceClassPositive ρ₁) (h₂ : IsTraceClassPositive ρ₂) :
    IsTraceClassPositive (traceClassCompletionTensor ρ₁ ρ₂) := by
  rw [isTraceClassPositive_iff, toContinuousLinearMap_traceClassCompletionTensor]
  exact isPositive_completionTensor
    (isTraceClassPositive_iff.1 h₁) (isTraceClassPositive_iff.1 h₂)

/-- Multiplicativity of the canonical trace: `tr (ρ₁ ⊗̂ ρ₂) = tr ρ₁ * tr ρ₂`. -/
theorem traceClassTraceCLM_traceClassCompletionTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂)) (traceClassCompletionTensor ρ₁ ρ₂) =
      TauCeti.traceClassTraceCLM ℂ H₁ ρ₁ * TauCeti.traceClassTraceCLM ℂ H₂ ρ₂ := by
  have hrank (a c : H₁) (ρ₂' : TraceClassEnd H₂) :
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
          (traceClassCompletionTensor (traceClassRankOne a c) ρ₂') =
        TauCeti.traceClassTraceCLM ℂ H₁ (traceClassRankOne a c) *
          TauCeti.traceClassTraceCLM ℂ H₂ ρ₂' := by
    let L₁ : TraceClassEnd H₂ →L[ℂ] ℂ :=
      (TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))).comp
        (traceClassCompletionTensorCLM (traceClassRankOne a c))
    let L₂ : TraceClassEnd H₂ →L[ℂ] ℂ :=
      TauCeti.traceClassTraceCLM ℂ H₁ (traceClassRankOne a c) •
        TauCeti.traceClassTraceCLM ℂ H₂
    refine DFunLike.congr_fun (ext_traceClassEnd (L₁ := L₁) (L₂ := L₂) fun b d ↦ ?_) ρ₂'
    change TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (traceClassCompletionTensor (traceClassRankOne a c)
          (traceClassRankOne b d)) =
      TauCeti.traceClassTraceCLM ℂ H₁ (traceClassRankOne a c) *
        TauCeti.traceClassTraceCLM ℂ H₂ (traceClassRankOne b d)
    rw [traceClassCompletionTensor_rankOne, traceClassTraceCLM_traceClassRankOne,
      traceClassTraceCLM_traceClassRankOne, traceClassTraceCLM_traceClassRankOne,
      Completion.inner_coe, TensorProduct.inner_tmul]
  let M₁ : TraceClassEnd H₁ →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))).comp
      (traceClassCompletionTensorCLM.flip ρ₂)
  let M₂ : TraceClassEnd H₁ →L[ℂ] ℂ :=
    TauCeti.traceClassTraceCLM ℂ H₂ ρ₂ • TauCeti.traceClassTraceCLM ℂ H₁
  have hM : M₁ = M₂ := ext_traceClassEnd fun a c ↦ by
    change TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (traceClassCompletionTensor (traceClassRankOne a c) ρ₂) =
      TauCeti.traceClassTraceCLM ℂ H₂ ρ₂ *
        TauCeti.traceClassTraceCLM ℂ H₁ (traceClassRankOne a c)
    rw [hrank a c ρ₂, mul_comm]
  exact (DFunLike.congr_fun hM ρ₁).trans (mul_comm _ _)

/-- The completed tensor product of two density states is a density state. -/
theorem isDensityState_traceClassCompletionTensor
    {ρ₁ : TraceClassEnd H₁} {ρ₂ : TraceClassEnd H₂}
    (h₁ : IsDensityState ρ₁) (h₂ : IsDensityState ρ₂) :
    IsDensityState (traceClassCompletionTensor ρ₁ ρ₂) := by
  obtain ⟨hpos₁, htr₁⟩ := isDensityState_iff.1 h₁
  obtain ⟨hpos₂, htr₂⟩ := isDensityState_iff.1 h₂
  exact isDensityState_iff.2 ⟨isTraceClassPositive_traceClassCompletionTensor hpos₁ hpos₂,
    by rw [traceClassTraceCLM_traceClassCompletionTensor, htr₁, htr₂, mul_one]⟩

end TraceClassCompletionTensor

/-! ### 4. Partial trace superoperators -/

section PartialTrace

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem norm_rankOne_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : E) (u : F) :
    ‖InnerProductSpace.rankOne ℂ v u‖ ≤ ‖v‖ * ‖u‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [InnerProductSpace.rankOne_apply, norm_smul]
    calc ‖⟪u, x⟫_ℂ‖ * ‖v‖ ≤ (‖u‖ * ‖x‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm u x) (norm_nonneg v)
      _ = ‖v‖ * ‖u‖ * ‖x‖ := by ring

private theorem mulRight_completionTensor_one_add (A₁ A₂ : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    mulRightCLM ((A₁ + A₂).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ =
      mulRightCLM (A₁.completionTensor (1 : H₂ →L[ℂ] H₂)) ρ +
        mulRightCLM (A₂.completionTensor (1 : H₂ →L[ℂ] H₂)) ρ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp only [toContinuousLinearMap_mulRightCLM,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      completionTensor_add_left, comp_add]

private theorem mulRight_completionTensor_one_smul (c : ℂ) (A : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    mulRightCLM ((c • A).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ =
      c • mulRightCLM (A.completionTensor (1 : H₂ →L[ℂ] H₂)) ρ :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    simp only [toContinuousLinearMap_mulRightCLM,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      completionTensor_smul_left, comp_smul]

private noncomputable def rieszScalarFun
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (v u : H₁) : ℂ :=
  star (TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
    (mulRightCLM
      ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ))

private theorem rieszScalarFun_add_right
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (v u₁ u₂ : H₁) :
    rieszScalarFun ρ v (u₁ + u₂) = rieszScalarFun ρ v u₁ + rieszScalarFun ρ v u₂ := by
  dsimp only [rieszScalarFun]
  have hadd : InnerProductSpace.rankOne ℂ v (u₁ + u₂) =
      InnerProductSpace.rankOne ℂ v u₁ + InnerProductSpace.rankOne ℂ v u₂ := by
    ext x; simp only [InnerProductSpace.rankOne_apply, add_apply, inner_add_left, add_smul]
  rw [hadd, mulRight_completionTensor_one_add, map_add, star_add]

private theorem rieszScalarFun_smul_right
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (v : H₁) (c : ℂ) (u : H₁) :
    rieszScalarFun ρ v (c • u) = c • rieszScalarFun ρ v u := by
  dsimp only [rieszScalarFun]
  have hsmul : InnerProductSpace.rankOne ℂ v (c • u) =
      star c • InnerProductSpace.rankOne ℂ v u := by
    ext x; rw [InnerProductSpace.rankOne_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, smul_smul]; rfl
  rw [hsmul, mulRight_completionTensor_one_smul, map_smul, smul_eq_mul, star_mul', star_star,
    smul_eq_mul]

private theorem rieszScalarFun_bound
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (v u : H₁) :
    ‖rieszScalarFun ρ v u‖ ≤ (‖ρ‖ * ‖v‖) * ‖u‖ := by
  dsimp only [rieszScalarFun]; rw [norm_star]
  have hM : ‖(InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)‖ ≤ ‖v‖ * ‖u‖ :=
    calc ‖(InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)‖
        ≤ ‖InnerProductSpace.rankOne ℂ v u‖ * ‖(1 : H₂ →L[ℂ] H₂)‖ :=
          norm_completionTensor_le _ _
      _ ≤ (‖v‖ * ‖u‖) * 1 := mul_le_mul (norm_rankOne_le v u) norm_id_le
          (norm_nonneg _) (by positivity)
      _ = ‖v‖ * ‖u‖ := mul_one _
  calc ‖TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM
          ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ)‖
      ≤ ‖mulRightCLM
          ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ‖ :=
        TauCeti.norm_traceClassTraceCLM_apply_le _
    _ ≤ ‖mulRightCLM
          ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂))‖ * ‖ρ‖ :=
        le_opNorm _ ρ
    _ ≤ ‖(InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)‖ * ‖ρ‖ :=
        mul_le_mul_of_nonneg_right (norm_mulRightCLM_le _) (norm_nonneg ρ)
    _ ≤ (‖v‖ * ‖u‖) * ‖ρ‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg ρ)
    _ = (‖ρ‖ * ‖v‖) * ‖u‖ := by ring

private noncomputable def partialTraceRieszFunctional
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (v : H₁) : StrongDual ℂ H₁ :=
  LinearMap.mkContinuous
    { toFun := rieszScalarFun ρ v
      map_add' := rieszScalarFun_add_right ρ v
      map_smul' := rieszScalarFun_smul_right ρ v }
    (‖ρ‖ * ‖v‖) (rieszScalarFun_bound ρ v)

variable [CompleteSpace H₁]

private theorem inner_partialTraceRiesz (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)))
    (u v : H₁) :
    ⟪u, (InnerProductSpace.toDual ℂ H₁).symm (partialTraceRieszFunctional ρ v)⟫_ℂ =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM
          ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ) := by
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]; exact star_star _

private noncomputable def partialTraceFirstVec
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (v : H₁) : H₁ :=
  (InnerProductSpace.toDual ℂ H₁).symm (partialTraceRieszFunctional ρ v)

private theorem partialTraceFirstVec_add (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)))
    (v₁ v₂ : H₁) :
    partialTraceFirstVec ρ (v₁ + v₂) = partialTraceFirstVec ρ v₁ + partialTraceFirstVec ρ v₂ :=
  ext_inner_left ℂ fun u ↦ by
    dsimp only [partialTraceFirstVec]
    rw [inner_add_right, inner_partialTraceRiesz, inner_partialTraceRiesz, inner_partialTraceRiesz]
    have hadd : InnerProductSpace.rankOne ℂ (v₁ + v₂) u =
        InnerProductSpace.rankOne ℂ v₁ u + InnerProductSpace.rankOne ℂ v₂ u := by
      ext x; simp only [InnerProductSpace.rankOne_apply, add_apply, smul_add]
    rw [hadd, mulRight_completionTensor_one_add, map_add]

private theorem partialTraceFirstVec_smul (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)))
    (c : ℂ) (v : H₁) :
    partialTraceFirstVec ρ (c • v) = c • partialTraceFirstVec ρ v :=
  ext_inner_left ℂ fun u ↦ by
    dsimp only [partialTraceFirstVec]
    rw [inner_smul_right, inner_partialTraceRiesz, inner_partialTraceRiesz]
    have hsmul : InnerProductSpace.rankOne ℂ (c • v) u = c • InnerProductSpace.rankOne ℂ v u := by
      ext x; rw [InnerProductSpace.rankOne_apply, smul_apply, InnerProductSpace.rankOne_apply,
        smul_comm]
    rw [hsmul, mulRight_completionTensor_one_smul, map_smul, smul_eq_mul]

private theorem partialTraceFirstVec_bound (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)))
    (v : H₁) : ‖partialTraceFirstVec ρ v‖ ≤ ‖ρ‖ * ‖v‖ := by
  rw [partialTraceFirstVec, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private noncomputable def partialTraceFirstOp
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) : H₁ →L[ℂ] H₁ :=
  LinearMap.mkContinuous
    { toFun := partialTraceFirstVec ρ
      map_add' := partialTraceFirstVec_add ρ
      map_smul' := partialTraceFirstVec_smul ρ }
    ‖ρ‖ (partialTraceFirstVec_bound ρ)

private theorem inner_partialTraceFirstOp
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (u v : H₁) :
    ⟪u, partialTraceFirstOp ρ v⟫_ℂ =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM
          ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ) :=
  inner_partialTraceRiesz ρ u v

private theorem partialTraceFirstOp_add
    (ρ σ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstOp (ρ + σ) = partialTraceFirstOp ρ + partialTraceFirstOp σ :=
  _root_.ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ by
    rw [add_apply, inner_add_right, inner_partialTraceFirstOp, inner_partialTraceFirstOp,
      inner_partialTraceFirstOp, map_add, map_add]

private theorem partialTraceFirstOp_smul (c : ℂ)
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstOp (c • ρ) = c • partialTraceFirstOp ρ :=
  _root_.ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ by
    rw [smul_apply, inner_smul_right, inner_partialTraceFirstOp, inner_partialTraceFirstOp,
      map_smul, map_smul, smul_eq_mul]

private theorem partialTraceFirstOp_bound
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    ‖partialTraceFirstOp ρ‖ ≤ 1 * ‖ρ‖ := by
  rw [one_mul]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg ρ) _

private noncomputable def partialTraceFirstOpCLM :
    TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] (H₁ →L[ℂ] H₁) :=
  LinearMap.mkContinuous
    { toFun := partialTraceFirstOp
      map_add' := partialTraceFirstOp_add
      map_smul' := partialTraceFirstOp_smul }
    1 partialTraceFirstOp_bound

private theorem partialTraceFirstOpCLM_apply
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstOpCLM ρ = partialTraceFirstOp ρ := (rfl)

variable [CompleteSpace H₂]

private theorem partialTraceFirstOpCLM_rankOne (Ψ Φ : Completion (H₁ ⊗[ℂ] H₂)) :
    partialTraceFirstOpCLM (traceClassRankOne Ψ Φ) = partialTraceSnd Ψ Φ := by
  refine _root_.ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [partialTraceFirstOpCLM_apply, inner_partialTraceFirstOp]
  let M := (InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)
  have hmul : (mulRightCLM M (traceClassRankOne Ψ Φ)).toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ Ψ (M.adjoint Φ) := by
    ext ξ; simp only [toContinuousLinearMap_mulRightCLM,
      toContinuousLinearMap_traceClassRankOne, comp_apply,
      InnerProductSpace.rankOne_apply, adjoint_inner_left]
  rw [TauCeti.traceClassTraceCLM_apply, hmul, operatorTrace_rankOne,
    adjoint_inner_left]
  have hduality := operatorTrace_comp_partialTraceSnd
    (InnerProductSpace.rankOne ℂ v u) Ψ Φ
  have hcomp : InnerProductSpace.rankOne ℂ v u ∘L partialTraceSnd Ψ Φ =
      InnerProductSpace.rankOne ℂ v ((partialTraceSnd Ψ Φ).adjoint u) := by
    ext x; simp only [comp_apply, InnerProductSpace.rankOne_apply,
      adjoint_inner_left]
  rw [hcomp, operatorTrace_rankOne, adjoint_inner_left,
    rTensor_completion_eq_completionTensor_one] at hduality
  exact hduality.symm

private theorem exists_traceClass_eq_partialTraceFirstOp
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : TraceClassEnd H₁,
      σ.toContinuousLinearMap = partialTraceFirstOpCLM ρ ∧ ‖σ‖ ≤ ‖ρ‖ + δ := by
  let K := Completion (H₁ ⊗[ℂ] H₂)
  have hc : TauCeti.nuclearGauge ℂ K K ρ.toContinuousLinearMap < ENNReal.ofReal (‖ρ‖ + δ) := by
    rw [TauCeti.nuclearGauge_eq_operatorGauge_traceClass,
      ← TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge (T := ρ)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (lt_add_of_pos_right ‖ρ‖ hδ)
  obtain ⟨Ψ, Φ, hsumm, hlt, hsum⟩ := exists_hasSum_traceClassRankOne_lt ρ hc
  let σ_seq : ℕ → TraceClassEnd H₁ := fun n ↦
    ⟨partialTraceSnd (Ψ n) (Φ n),
      partialTraceSnd_mem_traceClass (Ψ n) (Φ n)⟩
  have hnorm_seq (n : ℕ) : ‖σ_seq n‖ ≤ ‖Ψ n‖ * ‖Φ n‖ := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (nuclearENorm_partialTraceSnd_le (Ψ n) (Φ n))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsumm_norm : Summable (fun n ↦ ‖σ_seq n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_seq hsumm
  have hsumm_σ : Summable σ_seq := Summable.of_norm hsumm_norm
  let σ : TraceClassEnd H₁ := ∑' n, σ_seq n
  let incl := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₁)
  have hsum_incl : HasSum (fun n ↦ partialTraceSnd (Ψ n) (Φ n))
      σ.toContinuousLinearMap := by
    have h : HasSum (fun n ↦ incl (σ_seq n)) (incl σ) := hsumm_σ.hasSum.map incl incl.continuous
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at h
    exact h.congr_fun fun n ↦
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (σ_seq n)).symm
  have hsum_op : HasSum (fun n ↦ partialTraceSnd (Ψ n) (Φ n))
      (partialTraceFirstOpCLM ρ) :=
    (hsum.map partialTraceFirstOpCLM partialTraceFirstOpCLM.continuous).congr_fun fun n ↦
      (partialTraceFirstOpCLM_rankOne (Ψ n) (Φ n)).symm
  have hofReal : ENNReal.ofReal (∑' n, ‖Ψ n‖ * ‖Φ n‖) = ∑' n, ‖Ψ n‖ₑ * ‖Φ n‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact tsum_congr fun n ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  refine ⟨σ, hsum_incl.unique hsum_op, (norm_tsum_le_tsum_norm hsumm_norm).trans <|
    (hsumm_norm.tsum_le_tsum hnorm_seq hsumm).trans
      (ENNReal.ofReal_le_ofReal_iff (by positivity) |>.1 (hofReal ▸ hlt.le))⟩

private theorem partialTraceFirstOp_mem_traceClass
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstOpCLM ρ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₁).finiteSubmodule := by
  obtain ⟨σ, heq, _⟩ := exists_traceClass_eq_partialTraceFirstOp ρ zero_lt_one
  exact heq ▸ σ.mem_finiteSubmodule

private noncomputable def partialTraceFirstFun
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) : TraceClassEnd H₁ :=
  ⟨partialTraceFirstOpCLM ρ, partialTraceFirstOp_mem_traceClass ρ⟩

private theorem partialTraceFirstFun_add
    (ρ σ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstFun (ρ + σ) = partialTraceFirstFun ρ + partialTraceFirstFun σ :=
  TauCeti.OperatorGauge.Carrier.ext (map_add partialTraceFirstOpCLM ρ σ)

private theorem partialTraceFirstFun_smul (c : ℂ)
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstFun (c • ρ) = c • partialTraceFirstFun ρ :=
  TauCeti.OperatorGauge.Carrier.ext (map_smul partialTraceFirstOpCLM c ρ)

private theorem partialTraceFirstFun_bound
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    ‖partialTraceFirstFun ρ‖ ≤ 1 * ‖ρ‖ := by
  rw [one_mul]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨σ, heq, hle⟩ := exists_traceClass_eq_partialTraceFirstOp ρ hδ
  rwa [show partialTraceFirstFun ρ = σ from TauCeti.OperatorGauge.Carrier.ext heq.symm]

/-- Partial trace superoperator `tr_{H₂}` over `H₂` onto the first marginal `TraceClassEnd H₁`. -/
noncomputable def partialTraceFirstCLM :
    TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] TraceClassEnd H₁ :=
  LinearMap.mkContinuous
    { toFun := partialTraceFirstFun
      map_add' := partialTraceFirstFun_add
      map_smul' := partialTraceFirstFun_smul }
    1 partialTraceFirstFun_bound

/-- Partial trace superoperator `tr_{H₁}` over `H₁` onto the second marginal `TraceClassEnd H₂`. -/
noncomputable def partialTraceSecondCLM :
    TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] TraceClassEnd H₂ :=
  (partialTraceFirstCLM (H₁ := H₂) (H₂ := H₁)).comp
    (traceClassCompletionTensorSwap
      (H₁ := H₁) (H₂ := H₂)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional relation for `partialTraceSecondCLM` via `traceClassCompletionTensorSwap`. -/
theorem partialTraceSecondCLM_def
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceSecondCLM ρ = partialTraceFirstCLM (traceClassCompletionTensorSwap ρ) := (rfl)

/-- `partialTraceFirstCLM` is a contraction in trace norm: `‖partialTraceFirstCLM ρ‖ ≤ ‖ρ‖`. -/
theorem norm_partialTraceFirstCLM_apply_le
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    ‖partialTraceFirstCLM ρ‖ ≤ ‖ρ‖ := by
  simpa using (partialTraceFirstCLM (H₁ := H₁) (H₂ := H₂)).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) ρ

/-- Operator norm bound `‖partialTraceFirstCLM‖ ≤ 1`. -/
theorem norm_partialTraceFirstCLM_le :
    ‖partialTraceFirstCLM (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `partialTraceSecondCLM` is a contraction in trace norm: `‖partialTraceSecondCLM ρ‖ ≤ ‖ρ‖`. -/
theorem norm_partialTraceSecondCLM_apply_le
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    ‖partialTraceSecondCLM ρ‖ ≤ ‖ρ‖ :=
  (norm_partialTraceFirstCLM_apply_le _).trans_eq (LinearIsometryEquiv.norm_map _ ρ)

/-- Operator norm bound `‖partialTraceSecondCLM‖ ≤ 1`. -/
theorem norm_partialTraceSecondCLM_le :
    ‖partialTraceSecondCLM (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun ρ ↦ by
    rw [one_mul]; exact norm_partialTraceSecondCLM_apply_le ρ

/-- Swap compatibility: `partialTraceFirstCLM` after swap equals `partialTraceSecondCLM`. -/
@[simp] theorem partialTraceFirstCLM_swap
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceFirstCLM (traceClassCompletionTensorSwap ρ) = partialTraceSecondCLM ρ := (rfl)

/-- Swap compatibility: `partialTraceSecondCLM` after swap equals `partialTraceFirstCLM`. -/
@[simp] theorem partialTraceSecondCLM_swap
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceSecondCLM (traceClassCompletionTensorSwap ρ) = partialTraceFirstCLM ρ := by
  rw [partialTraceSecondCLM_def]; congr 1
  exact (traceClassCompletionTensorSwap (H₁ := H₁) (H₂ := H₂)).symm_apply_apply ρ

/-- Riesz characterization: `⟪u, (partialTraceFirstCLM ρ) v⟫ = tr (ρ (|v⟩⟨u| ⊗̂ 1))`. -/
theorem inner_partialTraceFirstCLM
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (u v : H₁) :
    ⟪u, (partialTraceFirstCLM ρ).toContinuousLinearMap v⟫_ℂ =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM
          ((InnerProductSpace.rankOne ℂ v u).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ) :=
  inner_partialTraceFirstOp ρ u v

/-- Riesz characterization: `⟪u, (partialTraceSecondCLM ρ) v⟫ = tr (ρ (1 ⊗̂ |v⟩⟨u|))`. -/
theorem inner_partialTraceSecondCLM
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) (u v : H₂) :
    ⟪u, (partialTraceSecondCLM ρ).toContinuousLinearMap v⟫_ℂ =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM
          ((1 : H₁ →L[ℂ] H₁).completionTensor (InnerProductSpace.rankOne ℂ v u)) ρ) := by
  rw [partialTraceSecondCLM_def, inner_partialTraceFirstCLM,
    ← traceClassCompletionTensorSwap_mulRight_completionTensor
      (1 : H₁ →L[ℂ] H₁) (InnerProductSpace.rankOne ℂ v u) ρ,
    traceClassTraceCLM_traceClassCompletionTensorSwap]

private theorem toContinuousLinearMap_partialTraceFirstCLM_rankOne
    (Ψ Φ : Completion (H₁ ⊗[ℂ] H₂)) :
    (partialTraceFirstCLM (traceClassRankOne Ψ Φ)).toContinuousLinearMap =
      partialTraceSnd Ψ Φ :=
  partialTraceFirstOpCLM_rankOne Ψ Φ

/-- Left trace duality: `tr (A (tr_{H₂} ρ)) = tr ((A ⊗̂ 1) ρ)` for `A : H₁ →L[ℂ] H₁`. -/
theorem traceClassTraceCLM_mulLeft_partialTraceFirstCLM
    (A : H₁ →L[ℂ] H₁) (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM A (partialTraceFirstCLM ρ)) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM (A.completionTensor (1 : H₂ →L[ℂ] H₂)) ρ) := by
  let L₁ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ H₁).comp ((mulLeftCLM A).comp partialTraceFirstCLM)
  let L₂ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))).comp
      (mulLeftCLM (A.completionTensor (1 : H₂ →L[ℂ] H₂)))
  refine DFunLike.congr_fun (ext_traceClassEnd (L₁ := L₁) (L₂ := L₂) fun Ψ Φ ↦ ?_) ρ
  change TauCeti.traceClassTraceCLM ℂ H₁
      (mulLeftCLM A (partialTraceFirstCLM (traceClassRankOne Ψ Φ))) =
    TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
      (mulLeftCLM (A.completionTensor (1 : H₂ →L[ℂ] H₂))
        (traceClassRankOne Ψ Φ))
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_partialTraceFirstCLM_rankOne,
    operatorTrace_comp_partialTraceSnd,
    rTensor_completion_eq_completionTensor_one, toContinuousLinearMap_traceClassRankOne]
  have hcomp : A.completionTensor (1 : H₂ →L[ℂ] H₂) ∘L InnerProductSpace.rankOne ℂ Ψ Φ =
      InnerProductSpace.rankOne ℂ ((A.completionTensor (1 : H₂ →L[ℂ] H₂)) Ψ) Φ := by
    ext ξ; simp only [comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [hcomp, operatorTrace_rankOne]

/-- Right trace duality: `tr ((tr_{H₂} ρ) A) = tr (ρ (A ⊗̂ 1))` for `A : H₁ →L[ℂ] H₁`. -/
theorem traceClassTraceCLM_mulRight_partialTraceFirstCLM
    (A : H₁ →L[ℂ] H₁) (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (mulRightCLM A (partialTraceFirstCLM ρ)) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM (A.completionTensor (1 : H₂ →L[ℂ] H₂)) ρ) := by
  rw [← traceClassTraceCLM_mulLeft_eq_mulRight,
    ← traceClassTraceCLM_mulLeft_eq_mulRight,
    traceClassTraceCLM_mulLeft_partialTraceFirstCLM]

/-- Right trace duality: `tr ((tr_{H₁} ρ) B) = tr (ρ (1 ⊗̂ B))` for `B : H₂ →L[ℂ] H₂`. -/
theorem traceClassTraceCLM_mulRight_partialTraceSecondCLM
    (B : H₂ →L[ℂ] H₂) (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₂ (mulRightCLM B (partialTraceSecondCLM ρ)) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulRightCLM ((1 : H₁ →L[ℂ] H₁).completionTensor B) ρ) := by
  rw [partialTraceSecondCLM_def, traceClassTraceCLM_mulRight_partialTraceFirstCLM,
    ← traceClassCompletionTensorSwap_mulRight_completionTensor (1 : H₁ →L[ℂ] H₁) B ρ,
    traceClassTraceCLM_traceClassCompletionTensorSwap]

/-- Left trace duality: `tr (B (tr_{H₁} ρ)) = tr ((1 ⊗̂ B) ρ)` for `B : H₂ →L[ℂ] H₂`. -/
theorem traceClassTraceCLM_mulLeft_partialTraceSecondCLM
    (B : H₂ →L[ℂ] H₂) (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₂ (mulLeftCLM B (partialTraceSecondCLM ρ)) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM ((1 : H₁ →L[ℂ] H₁).completionTensor B) ρ) := by
  rw [traceClassTraceCLM_mulLeft_eq_mulRight,
    traceClassTraceCLM_mulLeft_eq_mulRight,
    traceClassTraceCLM_mulRight_partialTraceSecondCLM]

/-- `partialTraceFirstCLM` preserves the canonical operator trace. -/
theorem traceClassTraceCLM_partialTraceFirstCLM
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (partialTraceFirstCLM ρ) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂)) ρ := by
  simpa [mulLeftCLM_one] using
    traceClassTraceCLM_mulLeft_partialTraceFirstCLM (1 : H₁ →L[ℂ] H₁) ρ

/-- `partialTraceSecondCLM` preserves the canonical operator trace. -/
theorem traceClassTraceCLM_partialTraceSecondCLM
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₂ (partialTraceSecondCLM ρ) =
      TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂)) ρ := by
  rw [partialTraceSecondCLM_def, traceClassTraceCLM_partialTraceFirstCLM,
    traceClassTraceCLM_traceClassCompletionTensorSwap]

/-- `partialTraceFirstCLM` preserves positivity of trace-class endomorphisms. -/
theorem isTraceClassPositive_partialTraceFirstCLM
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))} (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (partialTraceFirstCLM ρ) := by
  rw [isTraceClassPositive_iff, isPositive_iff_complex]
  intro u; by_cases hu : u = 0
  · subst hu; simp
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    let c : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
    let S := c • (InnerProductSpace.rankOne ℂ u u).completionTensor (1 : H₂ →L[ℂ] H₂)
    have hr_adj : (InnerProductSpace.rankOne ℂ u u).adjoint = InnerProductSpace.rankOne ℂ u u := by
      ext x; refine ext_inner_left ℂ fun y ↦ ?_
      rw [adjoint_inner_right, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_left, inner_conj_symm,
        mul_comm]
    have h1_adj : (1 : H₂ →L[ℂ] H₂).adjoint = 1 := adjoint_id
    have hS_adj : S.adjoint = S := by
      dsimp only [S, c]
      rw [map_smulₛₗ, Complex.conj_ofReal, adjoint_completionTensor,
        hr_adj, h1_adj]
    have hS_sq : S ∘L S = (InnerProductSpace.rankOne ℂ u u).completionTensor (1 : H₂ →L[ℂ] H₂) := by
      have hr_sq : (c • InnerProductSpace.rankOne ℂ u u) ∘L (c • InnerProductSpace.rankOne ℂ u u) =
          InnerProductSpace.rankOne ℂ u u := by
        ext x
        change c • (InnerProductSpace.rankOne ℂ u u (c • (InnerProductSpace.rankOne ℂ u u x))) =
          InnerProductSpace.rankOne ℂ u u x
        rw [map_smul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
          inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          smul_smul, smul_smul]
        have h1 : c * c * (‖u‖ : ℂ) ^ 2 = 1 := by dsimp only [c]; push_cast; field_simp [hn]
        rw [show c * c * (⟪u, x⟫_ℂ * (‖u‖ : ℂ) ^ 2) = (c * c * (‖u‖ : ℂ) ^ 2) * ⟪u, x⟫_ℂ by ring,
          h1, one_mul]
      dsimp only [S]
      rw [← completionTensor_smul_left,
        ← completionTensor_comp, hr_sq, show (1 : H₂ →L[ℂ] H₂) ∘L 1 = 1 from
          _root_.ContinuousLinearMap.ext fun _ ↦ rfl]
    have hS_nonneg := ((isTraceClassCP_unitaryConjCLM S).map_isTraceClassPositive
      hρ).traceClassTraceCLM_nonneg
    have htr_eq : TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
        (unitaryConjCLM S ρ) = ⟪u, (partialTraceFirstCLM ρ).toContinuousLinearMap u⟫_ℂ := by
      rw [unitaryConjCLM_def, traceClassTraceCLM_sandwichCLM, hS_adj, hS_sq,
        traceClassTraceCLM_mulLeft_eq_mulRight, ← inner_partialTraceFirstCLM]
    rw [htr_eq] at hS_nonneg
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hS_nonneg
    have hz : ⟪u, (partialTraceFirstCLM ρ).toContinuousLinearMap u⟫_ℂ =
        ((⟪u, (partialTraceFirstCLM ρ).toContinuousLinearMap u⟫_ℂ).re : ℂ) :=
      Complex.ext rfl him.symm
    have hconj : ⟪(partialTraceFirstCLM ρ).toContinuousLinearMap u, u⟫_ℂ =
        ((⟪u, (partialTraceFirstCLM ρ).toContinuousLinearMap u⟫_ℂ).re : ℂ) := by
      rw [← inner_conj_symm ((partialTraceFirstCLM ρ).toContinuousLinearMap u) u, hz,
        Complex.conj_ofReal]
      simp
    exact ⟨by rw [hconj, RCLike.re_to_complex, Complex.ofReal_re],
      by rw [hconj, RCLike.re_to_complex, Complex.ofReal_re]; exact hre⟩

/-- `partialTraceSecondCLM` preserves positivity of trace-class endomorphisms. -/
theorem isTraceClassPositive_partialTraceSecondCLM
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))} (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (partialTraceSecondCLM ρ) :=
  isTraceClassPositive_partialTraceFirstCLM (isTraceClassPositive_traceClassCompletionTensorSwap hρ)

/-- `partialTraceFirstCLM` maps bipartite density states to marginal density states on `H₁`. -/
theorem isDensityState_partialTraceFirstCLM
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))} (hρ : IsDensityState ρ) :
    IsDensityState (partialTraceFirstCLM ρ) := by
  obtain ⟨hpos, htr⟩ := isDensityState_iff.1 hρ
  exact isDensityState_iff.2 ⟨isTraceClassPositive_partialTraceFirstCLM hpos,
    by rw [traceClassTraceCLM_partialTraceFirstCLM, htr]⟩

/-- `partialTraceSecondCLM` maps bipartite density states to marginal density states on `H₂`. -/
theorem isDensityState_partialTraceSecondCLM
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))} (hρ : IsDensityState ρ) :
    IsDensityState (partialTraceSecondCLM ρ) := by
  obtain ⟨hpos, htr⟩ := isDensityState_iff.1 hρ
  exact isDensityState_iff.2 ⟨isTraceClassPositive_partialTraceSecondCLM hpos,
    by rw [traceClassTraceCLM_partialTraceSecondCLM, htr]⟩

/-- Evaluation of `partialTraceFirstCLM` on a rank-one pure-tensor dyad `|a ⊗ₜ b⟩⟨c ⊗ₜ d|`. -/
@[simp] theorem partialTraceFirstCLM_traceClassRankOne_coe_tmul (a c : H₁) (b d : H₂) :
    partialTraceFirstCLM (traceClassRankOne
        ((a ⊗ₜ[ℂ] b : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))
        ((c ⊗ₜ[ℂ] d : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) =
      ⟪d, b⟫_ℂ • traceClassRankOne a c :=
  TauCeti.OperatorGauge.Carrier.ext <| by
    rw [toContinuousLinearMap_partialTraceFirstCLM_rankOne,
      partialTraceSnd_coe_tmul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne]

/-- Evaluation of `partialTraceSecondCLM` on a rank-one pure-tensor dyad `|a ⊗ₜ b⟩⟨c ⊗ₜ d|`. -/
@[simp] theorem partialTraceSecondCLM_traceClassRankOne_coe_tmul (a c : H₁) (b d : H₂) :
    partialTraceSecondCLM (traceClassRankOne
        ((a ⊗ₜ[ℂ] b : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))
        ((c ⊗ₜ[ℂ] d : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))) =
      ⟪c, a⟫_ℂ • traceClassRankOne b d := by
  rw [partialTraceSecondCLM_def, traceClassCompletionTensorSwap_traceClassRankOne,
    completionTensorSwap_coe_tmul, completionTensorSwap_coe_tmul,
    partialTraceFirstCLM_traceClassRankOne_coe_tmul]

/-- Evaluation of `partialTraceFirstCLM` on a completed product operator `ρ₁ ⊗̂ ρ₂`. -/
@[simp] theorem partialTraceFirstCLM_traceClassCompletionTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    partialTraceFirstCLM (traceClassCompletionTensor ρ₁ ρ₂) =
      TauCeti.traceClassTraceCLM ℂ H₂ ρ₂ • ρ₁ := by
  have hrank (a c : H₁) (ρ₂' : TraceClassEnd H₂) :
      partialTraceFirstCLM (traceClassCompletionTensor (traceClassRankOne a c) ρ₂') =
        TauCeti.traceClassTraceCLM ℂ H₂ ρ₂' • traceClassRankOne a c := by
    let L₁ : TraceClassEnd H₂ →L[ℂ] TraceClassEnd H₁ :=
      partialTraceFirstCLM.comp (traceClassCompletionTensorCLM (traceClassRankOne a c))
    let L₂ : TraceClassEnd H₂ →L[ℂ] TraceClassEnd H₁ :=
      (TauCeti.traceClassTraceCLM ℂ H₂).smulRight (traceClassRankOne a c)
    refine DFunLike.congr_fun (ext_traceClassEnd (L₁ := L₁) (L₂ := L₂) fun b d ↦ ?_) ρ₂'
    change partialTraceFirstCLM (traceClassCompletionTensor (traceClassRankOne a c)
        (traceClassRankOne b d)) =
      TauCeti.traceClassTraceCLM ℂ H₂ (traceClassRankOne b d) •
        traceClassRankOne a c
    rw [traceClassCompletionTensor_rankOne, partialTraceFirstCLM_traceClassRankOne_coe_tmul,
      traceClassTraceCLM_traceClassRankOne]
  let M₁ : TraceClassEnd H₁ →L[ℂ] TraceClassEnd H₁ :=
    partialTraceFirstCLM.comp (traceClassCompletionTensorCLM.flip ρ₂)
  let M₂ : TraceClassEnd H₁ →L[ℂ] TraceClassEnd H₁ :=
    TauCeti.traceClassTraceCLM ℂ H₂ ρ₂ • _root_.ContinuousLinearMap.id ℂ (TraceClassEnd H₁)
  exact DFunLike.congr_fun (ext_traceClassEnd (L₁ := M₁) (L₂ := M₂) fun a c ↦ hrank a c ρ₂) ρ₁

/-- Evaluation of `partialTraceSecondCLM` on a completed product operator `ρ₁ ⊗̂ ρ₂`. -/
@[simp] theorem partialTraceSecondCLM_traceClassCompletionTensor
    (ρ₁ : TraceClassEnd H₁) (ρ₂ : TraceClassEnd H₂) :
    partialTraceSecondCLM (traceClassCompletionTensor ρ₁ ρ₂) =
      TauCeti.traceClassTraceCLM ℂ H₁ ρ₁ • ρ₂ := by
  rw [partialTraceSecondCLM_def, traceClassCompletionTensorSwap_traceClassCompletionTensor,
    partialTraceFirstCLM_traceClassCompletionTensor]

end PartialTrace

/-! ### 5. Non-vacuity witness on two qubits -/

section Witness

private theorem traceClassRankOne_add_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ u : H) :
    traceClassRankOne (v₁ + v₂) u =
      traceClassRankOne v₁ u + traceClassRankOne v₂ u := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  simp only [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
    InnerProductSpace.rankOne_apply, smul_add]

private theorem traceClassRankOne_add_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v u₁ u₂ : H) :
    traceClassRankOne v (u₁ + u₂) =
      traceClassRankOne v u₁ + traceClassRankOne v u₂ := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  simp only [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, add_smul]

private theorem traceClassRankOne_smul_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) (v u : H) :
    traceClassRankOne (c • v) u = c • traceClassRankOne v u := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  rw [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne, smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, smul_comm]

private theorem traceClassRankOne_smul_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) (v u : H) :
    traceClassRankOne v (c • u) = star c • traceClassRankOne v u := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  rw [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne, smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  rfl

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the maximally entangled Bell state
`ρ = |Ψ⟩⟨Ψ|` with `Ψ = (1 / √2) • (e₀ ⊗̂ e₀ + e₁ ⊗̂ e₁)` is a pure bipartite density state whose
marginals `partialTraceFirstCLM ρ` and `partialTraceSecondCLM ρ` are nonzero density states with
trace `1` that are not rank-one operators. -/
private theorem exists_bipartite_partialTrace_witness :
    ∃ ρ : TraceClassEnd
        (Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))),
      IsDensityState ρ ∧
      (∃ Ψ : Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)),
        ‖Ψ‖ = 1 ∧ ρ = traceClassRankOne Ψ Ψ) ∧
      IsDensityState (partialTraceFirstCLM ρ) ∧
      IsDensityState (partialTraceSecondCLM ρ) ∧
      partialTraceFirstCLM ρ ≠ 0 ∧ partialTraceSecondCLM ρ ≠ 0 ∧
      (∀ v u : EuclideanSpace ℂ (Fin 2), partialTraceFirstCLM ρ ≠ traceClassRankOne v u) ∧
      (∀ v u : EuclideanSpace ℂ (Fin 2),
        partialTraceSecondCLM ρ ≠ traceClassRankOne v u) := by
  let E₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : E₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [EuclideanSpace.inner_single_right]; simp [e₀]
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [EuclideanSpace.inner_single_right]; simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [e₀]
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [e₁]
  let u₀₀ : Completion (E₂ ⊗[ℂ] E₂) := ((e₀ ⊗ₜ[ℂ] e₀ : E₂ ⊗[ℂ] E₂) : Completion (E₂ ⊗[ℂ] E₂))
  let u₁₁ : Completion (E₂ ⊗[ℂ] E₂) := ((e₁ ⊗ₜ[ℂ] e₁ : E₂ ⊗[ℂ] E₂) : Completion (E₂ ⊗[ℂ] E₂))
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let Ψ : Completion (E₂ ⊗[ℂ] E₂) := c • (u₀₀ + u₁₁)
  have hinner_sum : ⟪u₀₀ + u₁₁, u₀₀ + u₁₁⟫_ℂ = 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [u₀₀, u₁₁, Completion.inner_coe, TensorProduct.inner_tmul, he00, he11, he01, he10]
    norm_num
  have hΨ_norm : ‖Ψ‖ = 1 := by
    have hnorm_sum : ‖u₀₀ + u₁₁‖ = Real.sqrt 2 := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (u₀₀ + u₁₁), hinner_sum]; rfl
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_sum]
    exact one_div_mul_cancel (Real.sqrt_ne_zero'.2 zero_lt_two)
  let ρ := traceClassRankOne Ψ Ψ
  have hρ_dens : IsDensityState ρ := isDensityState_traceClassRankOne hΨ_norm
  have hρ_fst_dens : IsDensityState (partialTraceFirstCLM ρ) :=
    isDensityState_partialTraceFirstCLM hρ_dens
  have hρ_snd_dens : IsDensityState (partialTraceSecondCLM ρ) :=
    isDensityState_partialTraceSecondCLM hρ_dens
  have hc_mul : c * star c = (2⁻¹ : ℂ) := by
    dsimp only [c]; rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 2⁻¹ := by
      field_simp [Real.sqrt_ne_zero'.2 zero_lt_two]; rw [Real.sq_sqrt zero_le_two]
    rw [hsq]; push_cast; rfl
  have hexp : ρ = (2⁻¹ : ℂ) • (traceClassRankOne u₀₀ u₀₀ +
      traceClassRankOne u₀₀ u₁₁ + traceClassRankOne u₁₁ u₀₀ +
      traceClassRankOne u₁₁ u₁₁) := by
    dsimp only [ρ, Ψ]
    rw [traceClassRankOne_smul_left, traceClassRankOne_smul_right, smul_smul, hc_mul,
      traceClassRankOne_add_left, traceClassRankOne_add_right, traceClassRankOne_add_right]
    congr 1; abel
  have hmarg₁ : partialTraceFirstCLM ρ =
      (2⁻¹ : ℂ) • (traceClassRankOne e₀ e₀ + traceClassRankOne e₁ e₁) := by
    rw [hexp, map_smul, map_add, map_add, map_add]
    simp only [u₀₀, u₁₁, partialTraceFirstCLM_traceClassRankOne_coe_tmul,
      he00, he11, he01, he10, one_smul, zero_smul, add_zero]
  have hmarg₂ : partialTraceSecondCLM ρ =
      (2⁻¹ : ℂ) • (traceClassRankOne e₀ e₀ + traceClassRankOne e₁ e₁) := by
    rw [hexp, map_smul, map_add, map_add, map_add]
    simp only [u₀₀, u₁₁, partialTraceSecondCLM_traceClassRankOne_coe_tmul,
      he00, he11, he01, he10, one_smul, zero_smul, add_zero]
  have hnot_zero₁ : partialTraceFirstCLM ρ ≠ 0 := fun h0 ↦ by
    have htr := (isDensityState_iff.1 hρ_fst_dens).2
    rw [h0, map_zero] at htr; exact zero_ne_one htr
  have hnot_zero₂ : partialTraceSecondCLM ρ ≠ 0 := fun h0 ↦ by
    have htr := (isDensityState_iff.1 hρ_snd_dens).2
    rw [h0, map_zero] at htr; exact zero_ne_one htr
  have hnot_rankOne (v u : E₂) :
      (2⁻¹ : ℂ) • (traceClassRankOne e₀ e₀ + traceClassRankOne e₁ e₁) ≠
        traceClassRankOne v u := fun heq ↦ by
    have happ0 := DFunLike.congr_fun (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap
      heq) e₀
    have happ1 := DFunLike.congr_fun (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap
      heq) e₁
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      toContinuousLinearMap_traceClassRankOne, smul_apply, add_apply,
      InnerProductSpace.rankOne_apply, he00, he10, he01, he11,
      one_smul, zero_smul, add_zero, zero_add] at happ0 happ1
    have hi00 : (2⁻¹ : ℂ) = ⟪u, e₀⟫_ℂ * ⟪e₀, v⟫_ℂ := by
      have h := congrArg (fun w ↦ ⟪e₀, w⟫_ℂ) happ0
      rwa [inner_smul_right, inner_smul_right, he00, mul_one] at h
    have hi10 : (0 : ℂ) = ⟪u, e₀⟫_ℂ * ⟪e₁, v⟫_ℂ := by
      have h := congrArg (fun w ↦ ⟪e₁, w⟫_ℂ) happ0
      rwa [inner_smul_right, inner_smul_right, he10, mul_zero] at h
    have hu0 : ⟪u, e₀⟫_ℂ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hi00; norm_num at hi00
    have hv1 : ⟪e₁, v⟫_ℂ = 0 := (mul_eq_zero.1 hi10.symm).resolve_left hu0
    have hi11 : (2⁻¹ : ℂ) = 0 := by
      have h := congrArg (fun w ↦ ⟪e₁, w⟫_ℂ) happ1
      rwa [inner_smul_right, inner_smul_right, he11, hv1, mul_one, mul_zero] at h
    norm_num at hi11
  exact ⟨ρ, hρ_dens, ⟨Ψ, hΨ_norm, rfl⟩, hρ_fst_dens, hρ_snd_dens, hnot_zero₁, hnot_zero₂,
    fun v u ↦ hmarg₁ ▸ hnot_rankOne v u, fun v u ↦ hmarg₂ ▸ hnot_rankOne v u⟩

end Witness

end PaperLib.OperatorDilation
