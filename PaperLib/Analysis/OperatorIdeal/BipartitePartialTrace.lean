module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.Analysis.OperatorIdeal.PartialTrace

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Module.TensorProduct.Completion
import TauCeti.Analysis.Normed.Operator.Nuclear

/-!
# Bipartite Trace-Class Partial-Trace Superoperators

This module constructs the bipartite trace-class flip `PaperLib.HilbertTensor.commTraceClassLIE`
and the right and left Schrödinger-picture partial-trace superoperators
`PaperLib.HilbertTensor.partialTraceRightCLM` ($\mathrm{Tr}_{H_2}$) and
`PaperLib.HilbertTensor.partialTraceLeftCLM` ($\mathrm{Tr}_{H_1}$) on
`PaperLib.OperatorIdeal.TraceClassEnd (HilbertTensor ℂ H₁ H₂)` for universe-polymorphic complete
complex Hilbert spaces `H₁` and `H₂`, under standard Lean axioms.

## Main declarations

- `PaperLib.HilbertTensor.commTraceClassLIE`: linear isometric flip on bipartite trace-class
  endomorphisms.
- `PaperLib.HilbertTensor.partialTraceRightCLM`, `PaperLib.HilbertTensor.partialTraceLeftCLM`:
  contractive partial-trace superoperators with expectation duality, positivity, and Kraus
  pull-through laws.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, American Mathematical Society (2010), doi:10.1090/surv/120.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press (1972), doi:10.1016/b978-0-12-585001-8.x5001-6.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2003),
  doi:10.1017/cbo9780511546631.
- A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955), doi:10.1090/memo/0016.
-/

public section
noncomputable section

open InnerProductSpace PaperLib.OperatorIdeal TauCeti UniformSpace
open _root_.HilbertTensor
open scoped ComplexOrder ENNReal NNReal InnerProductSpace TensorProduct

namespace PaperLib.HilbertTensor

universe u v

section InternalHelpers
private theorem exists_unit_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by simp [norm_smul, norm_ne_zero_iff.2 hx]⟩

private def toTraceClassCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : CompletedProjectiveTensor ℂ (StrongDual ℂ E) E →L[ℂ] TraceClassEnd E :=
  (NuclearOperator.traceClassEquiv ℂ E E).toLinearIsometry.toContinuousLinearMap.comp
    ((NuclearOperator.quotKerEquiv ℂ E E).toLinearIsometry.toContinuousLinearMap.comp
      (CompletedProjectiveTensor.toContinuousLinearMap ℂ E E).ker.mkQL)

private theorem toTraceClassCLM_coe_tmul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (f : StrongDual ℂ E) (Ψ : E) :
    toTraceClassCLM E ((⟨f ⊗ₜ Ψ⟩ : ProjectiveTensor ℂ (StrongDual ℂ E) E) :
      CompletedProjectiveTensor ℂ (StrongDual ℂ E) E) =
      traceClassRankOne Ψ ((toDual ℂ E).symm f) := by
  apply OperatorGauge.Carrier.ext; ext ξ
  simp [toTraceClassCLM, CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul, rankOne_apply]

private theorem toTraceClassCLM_surjective (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : Function.Surjective (toTraceClassCLM E) :=
  (NuclearOperator.traceClassEquiv ℂ E E).surjective.comp
    ((NuclearOperator.quotKerEquiv ℂ E E).surjective.comp fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H u => exact ⟨u, rfl⟩)

private theorem traceClassEnd_hom_ext {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [T2Space M]
    {F G : TraceClassEnd E →L[ℂ] M}
    (h : ∀ Ψ Φ : E, F (traceClassRankOne Ψ Φ) = G (traceClassRankOne Ψ Φ)) : F = G := by
  have hcomp : F.comp (toTraceClassCLM E) = G.comp (toTraceClassCLM E) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun f Ψ ↦ by
      simp only [ContinuousLinearMap.comp_apply, toTraceClassCLM_coe_tmul]; exact h Ψ _
  ext ρ; obtain ⟨u, rfl⟩ := toTraceClassCLM_surjective E ρ; exact DFunLike.congr_fun hcomp u

private def traceClassRankOneLeftCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Φ : E) : E →L[ℂ] TraceClassEnd E :=
  LinearMap.mkContinuous
    { toFun Ψ := traceClassRankOne Ψ Φ
      map_add' _ _ := OperatorGauge.Carrier.ext <| by
        ext x; simp [OperatorGauge.Carrier.toContinuousLinearMap_add, rankOne_apply]
      map_smul' _ _ := OperatorGauge.Carrier.ext <| by
        ext x; rw [toContinuousLinearMap_traceClassRankOne,
          OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_traceClassRankOne,
          smul_apply, rankOne_apply, rankOne_apply, smul_comm]; rfl }
    ‖Φ‖ fun Ψ ↦ by
      change ‖traceClassRankOne Ψ Φ‖ ≤ ‖Φ‖ * ‖Ψ‖; rw [norm_traceClassRankOne, mul_comm]

private def traceClassRankOneRightSLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Ψ : E) : E →SL[starRingEnd ℂ] TraceClassEnd E :=
  LinearMap.mkContinuous
    { toFun Φ := traceClassRankOne Ψ Φ
      map_add' _ _ := OperatorGauge.Carrier.ext <| by
        ext x; simp [OperatorGauge.Carrier.toContinuousLinearMap_add, rankOne_apply]
      map_smul' _ _ := OperatorGauge.Carrier.ext <| by
        ext x; simp [OperatorGauge.Carrier.toContinuousLinearMap_smul, rankOne_apply] }
    ‖Ψ‖ fun Φ ↦ by change ‖traceClassRankOne Ψ Φ‖ ≤ ‖Ψ‖ * ‖Φ‖; rw [norm_traceClassRankOne]

private theorem traceClassEnd_bipartite_hom_ext {H₁ : Type u} {H₂ : Type v} {M : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [T2Space M]
    {F G : TraceClassEnd (HilbertTensor ℂ H₁ H₂) →L[ℂ] M}
    (h : ∀ (x₁ x₂ : H₁) (y₁ y₂ : H₂),
      F (traceClassRankOne (tmul ℂ x₁ y₁) (tmul ℂ x₂ y₂)) =
        G (traceClassRankOne (tmul ℂ x₁ y₁) (tmul ℂ x₂ y₂))) : F = G :=
  traceClassEnd_hom_ext fun Ψ Φ ↦ by
    have hΨ (x₂ : H₁) (y₂ : H₂) := DFunLike.congr_fun (hom_ext fun x₁ y₁ ↦ h x₁ x₂ y₁ y₂ :
      F.comp (traceClassRankOneLeftCLM (tmul ℂ x₂ y₂)) =
        G.comp (traceClassRankOneLeftCLM (tmul ℂ x₂ y₂))) Ψ
    exact DFunLike.congr_fun (hom_ext fun x₂ y₂ ↦ hΨ x₂ y₂ :
      F.comp (traceClassRankOneRightSLM Ψ) = G.comp (traceClassRankOneRightSLM Ψ)) Φ

private theorem sandwichCLM_traceClassRankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A B : E →L[ℂ] E) (Ψ Φ : E) :
    sandwichCLM A B (traceClassRankOne Ψ Φ) = traceClassRankOne (A Ψ) (B.adjoint Φ) := by
  apply OperatorGauge.Carrier.ext; ext ξ
  simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]

private theorem traceClassAdjointLIE_traceClassRankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Ψ Φ : E) :
    traceClassAdjointLIE (traceClassRankOne Ψ Φ) = traceClassRankOne Φ Ψ := by
  apply OperatorGauge.Carrier.ext; ext ξ; refine ext_inner_left ℂ fun η ↦ ?_
  rw [toContinuousLinearMap_traceClassAdjointLIE, ContinuousLinearMap.adjoint_inner_right,
    toContinuousLinearMap_traceClassRankOne, toContinuousLinearMap_traceClassRankOne, rankOne_apply,
    rankOne_apply, inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

private theorem mulLeftCLM_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : mulLeftCLM (.id ℂ E) = ContinuousLinearMap.id ℂ (TraceClassEnd E) := by
  ext; simp

private theorem mulRightCLM_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : mulRightCLM (.id ℂ E) = ContinuousLinearMap.id ℂ (TraceClassEnd E) := by
  ext; simp

private theorem mapL_id_right_eq_rTensor_completion {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (A : H₁ →L[ℂ] H₁) :
    mapL A (.id ℂ H₂) = (A.rTensor H₂).completion :=
  hom_ext fun x y ↦ by
    rw [mapL_tmul, ContinuousLinearMap.id_apply, tmul_def, tmul_def,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.rTensor_tmul]

private theorem commIsometry_eq_completionCommIsometry {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    commIsometry ℂ H₁ H₂ = ContinuousLinearMap.completionCommIsometry (𝕜 := ℂ) :=
  isometryEquiv_ext fun x y ↦ by
    rw [commIsometry_tmul, tmul_def, tmul_def, ContinuousLinearMap.completionCommIsometry_coe_tmul]
end InternalHelpers

section CommTraceClass
variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem nuclearGauge_conj_commIsometry_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (T : HilbertTensor ℂ E₁ E₂ →L[ℂ] HilbertTensor ℂ E₁ E₂) :
    nuclearGauge ℂ (HilbertTensor ℂ E₂ E₁) (HilbertTensor ℂ E₂ E₁)
        ((commIsometry ℂ E₁ E₂).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          (commIsometry ℂ E₂ E₁).toLinearIsometry.toContinuousLinearMap) ≤
      nuclearGauge ℂ (HilbertTensor ℂ E₁ E₂) (HilbertTensor ℂ E₁ E₂) T := by
  let U := (commIsometry ℂ E₁ E₂).toLinearIsometry.toContinuousLinearMap
  let V := (commIsometry ℂ E₂ E₁).toLinearIsometry.toContinuousLinearMap
  have hU : ‖U‖ₑ ≤ 1 := ENNReal.coe_le_one_iff.2 (LinearIsometry.norm_toContinuousLinearMap_le _)
  have hV : ‖V‖ₑ ≤ 1 := ENNReal.coe_le_one_iff.2 (LinearIsometry.norm_toContinuousLinearMap_le _)
  exact (nuclearGauge_comp_comp_le U T V).trans ((by gcongr :
    ‖U‖ₑ * nuclearGauge ℂ _ _ T * ‖V‖ₑ ≤ 1 * nuclearGauge ℂ _ _ T * 1).trans_eq (by simp))

private theorem nuclearGauge_conj_commIsometry
    (T : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    nuclearGauge ℂ (HilbertTensor ℂ H₂ H₁) (HilbertTensor ℂ H₂ H₁)
        ((commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap) =
      nuclearGauge ℂ (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ H₁ H₂) T := by
  refine le_antisymm (nuclearGauge_conj_commIsometry_le T) ?_
  have hrev : (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap ∘L
      ((commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap) ∘L
      (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap = T := by ext ξ; simp
  simpa only [hrev] using nuclearGauge_conj_commIsometry_le
    ((commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap)

private theorem conj_commIsometry_mem_traceClass
    {T : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hT : T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ H₁ H₂)).finiteSubmodule) :
    ((commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge
        (HilbertTensor ℂ H₂ H₁) (HilbertTensor ℂ H₂ H₁)).finiteSubmodule := by
  rwa [← mem_nuclearOperators_iff_mem_traceClass, ← nuclearGauge_lt_top_iff,
    nuclearGauge_conj_commIsometry, nuclearGauge_lt_top_iff,
    mem_nuclearOperators_iff_mem_traceClass]

/-- Linear isometric flip $\Sigma_*(\rho) = \Sigma \rho \Sigma^*$ on bipartite trace-class
endomorphisms. -/
def commTraceClassLIE :
    TraceClassEnd (HilbertTensor ℂ H₁ H₂) ≃ₗᵢ[ℂ] TraceClassEnd (HilbertTensor ℂ H₂ H₁) where
  toFun ρ := ⟨(commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L
    ρ.toContinuousLinearMap ∘L (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap,
    conj_commIsometry_mem_traceClass ρ.mem_finiteSubmodule⟩
  invFun σ := ⟨(commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap ∘L
    σ.toContinuousLinearMap ∘L (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap,
    conj_commIsometry_mem_traceClass σ.mem_finiteSubmodule⟩
  map_add' _ _ := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
  map_smul' _ _ := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]
  left_inv _ := OperatorGauge.Carrier.ext (by ext ξ; simp)
  right_inv _ := OperatorGauge.Carrier.ext (by ext ξ; simp)
  norm_map' ρ := by
    simp only [OperatorGauge.Carrier.norm_def, ← nuclearGauge_eq_operatorGauge_traceClass]
    change (nuclearGauge ℂ _ _ ((commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L
      ρ.toContinuousLinearMap ∘L
      (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap)).toReal = _
    rw [nuclearGauge_conj_commIsometry]

@[simp, grind =] theorem toContinuousLinearMap_commTraceClassLIE
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) : (commTraceClassLIE ρ).toContinuousLinearMap =
      (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap ∘L ρ.toContinuousLinearMap ∘L
        (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap := (rfl)

/-- The inverse of `commTraceClassLIE` is `commTraceClassLIE` with swapped factors. -/
@[simp] theorem commTraceClassLIE_symm :
    (commTraceClassLIE (H₁ := H₁) (H₂ := H₂)).symm = commTraceClassLIE := (rfl)

/-- Pointwise involutivity of `commTraceClassLIE`. -/
@[simp] theorem commTraceClassLIE_commTraceClassLIE (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    commTraceClassLIE (commTraceClassLIE ρ) = ρ :=
  (commTraceClassLIE (H₁ := H₁) (H₂ := H₂)).symm_apply_apply ρ

/-- On equal tensor factors, `commTraceClassLIE` agrees with
`PaperLib.OperatorIdeal.unitaryConjCLM`. -/
theorem commTraceClassLIE_eq_unitaryConjCLM {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : TraceClassEnd (HilbertTensor ℂ H H)) : commTraceClassLIE ρ =
      unitaryConjCLM (commIsometry ℂ H H).toLinearIsometry.toContinuousLinearMap ρ := by
  apply OperatorGauge.Carrier.ext
  have hadj : (commIsometry ℂ H H).toLinearIsometry.toContinuousLinearMap.adjoint =
      (commIsometry ℂ H H).toLinearIsometry.toContinuousLinearMap := adjoint_commIsometry
  rw [toContinuousLinearMap_commTraceClassLIE, toContinuousLinearMap_unitaryConjCLM, hadj]

/-- Action of `commTraceClassLIE` on rank-one trace-class operators. -/
@[simp] theorem commTraceClassLIE_traceClassRankOne (Ψ Φ : HilbertTensor ℂ H₁ H₂) :
    commTraceClassLIE (traceClassRankOne Ψ Φ) =
      traceClassRankOne (commIsometry ℂ H₁ H₂ Ψ) (commIsometry ℂ H₁ H₂ Φ) := by
  apply OperatorGauge.Carrier.ext; ext ξ
  rw [toContinuousLinearMap_commTraceClassLIE, toContinuousLinearMap_traceClassRankOne,
    toContinuousLinearMap_traceClassRankOne, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, rankOne_apply, rankOne_apply]
  change commIsometry ℂ H₁ H₂ (⟪Φ, commIsometry ℂ H₂ H₁ ξ⟫_ℂ • Ψ) =
    ⟪commIsometry ℂ H₁ H₂ Φ, ξ⟫_ℂ • commIsometry ℂ H₁ H₂ Ψ
  rw [map_smul, ← (commIsometry ℂ H₂ H₁).inner_map_map (commIsometry ℂ H₁ H₂ Φ) ξ,
    commIsometry_commIsometry]

/-- The bipartite trace-class flip preserves the operator trace. -/
@[grind =] theorem traceClassTraceCLM_commTraceClassLIE
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ (HilbertTensor ℂ H₂ H₁) (commTraceClassLIE ρ) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) ρ :=
  DFunLike.congr_fun (traceClassEnd_hom_ext fun Ψ Φ ↦ by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, commTraceClassLIE_traceClassRankOne,
      traceClassTraceCLM_traceClassRankOne, LinearIsometryEquiv.inner_map_map] :
    (traceClassTraceCLM ℂ (HilbertTensor ℂ H₂ H₁)).comp
      commTraceClassLIE.toLinearIsometry.toContinuousLinearMap =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂)) ρ

private theorem commTraceClassLIE_sandwichCLM_mapL (A₁ B₁ : H₁ →L[ℂ] H₁) (A₂ B₂ : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    commTraceClassLIE (sandwichCLM (mapL A₁ A₂) (mapL B₁ B₂) ρ) =
      sandwichCLM (mapL A₂ A₁) (mapL B₂ B₁) (commTraceClassLIE ρ) := by
  apply OperatorGauge.Carrier.ext
  let U := (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap
  let V := (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap
  have h₁ : U ∘L mapL A₁ A₂ = mapL A₂ A₁ ∘L U := commIsometry_comp_mapL (𝕜 := ℂ) A₁ A₂
  have h₂ : mapL B₁ B₂ ∘L V = V ∘L mapL B₂ B₁ := (commIsometry_comp_mapL (𝕜 := ℂ) B₂ B₁).symm
  simp only [toContinuousLinearMap_commTraceClassLIE, toContinuousLinearMap_sandwichCLM]
  calc U ∘L (mapL A₁ A₂ ∘L ρ.toContinuousLinearMap ∘L mapL B₁ B₂) ∘L V
      = (U ∘L mapL A₁ A₂) ∘L ρ.toContinuousLinearMap ∘L (mapL B₁ B₂ ∘L V) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = mapL A₂ A₁ ∘L (U ∘L ρ.toContinuousLinearMap ∘L V) ∘L mapL B₂ B₁ := by
          rw [h₁, h₂]; simp only [ContinuousLinearMap.comp_assoc]

/-- The bipartite trace-class flip preserves positivity. -/
theorem isTraceClassPositive_commTraceClassLIE {ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hρ : IsTraceClassPositive ρ) : IsTraceClassPositive (commTraceClassLIE ρ) := by
  rw [isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex] at hρ ⊢; intro ξ
  have heq : ⟪(commTraceClassLIE ρ).toContinuousLinearMap ξ, ξ⟫_ℂ =
      ⟪ρ.toContinuousLinearMap (commIsometry ℂ H₂ H₁ ξ), commIsometry ℂ H₂ H₁ ξ⟫_ℂ :=
    (((commIsometry ℂ H₂ H₁).inner_map_map _ ξ).symm).trans (by simp)
  rw [heq]; exact hρ (commIsometry ℂ H₂ H₁ ξ)

/-- The bipartite trace-class flip preserves density states. -/
theorem isDensityState_commTraceClassLIE {ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hρ : IsDensityState ρ) : IsDensityState (commTraceClassLIE ρ) := by
  obtain ⟨hpos, htr⟩ := isDensityState_iff.1 hρ
  exact isDensityState_iff.2 ⟨isTraceClassPositive_commTraceClassLIE hpos,
    (traceClassTraceCLM_commTraceClassLIE ρ).trans htr⟩
end CommTraceClass

section PartialTraceCLM
variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private def partialTraceRightInnerLM (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) :
    HilbertTensor ℂ H₁ H₂ →ₗ[ℂ] TraceClassEnd H₁ where
  toFun Ψ := ⟨ContinuousLinearMap.partialTraceSnd Ψ ((toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f),
    ContinuousLinearMap.partialTraceSnd_mem_traceClass _ _⟩
  map_add' Ψ₁ Ψ₂ := OperatorGauge.Carrier.ext <| by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_add]
    exact ContinuousLinearMap.partialTraceSnd_add_left Ψ₁ Ψ₂ _
  map_smul' c Ψ := OperatorGauge.Carrier.ext <| by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, RingHom.id_apply]
    exact ContinuousLinearMap.partialTraceSnd_smul_left c Ψ _

private theorem partialTraceRightInnerLM_toCLM
    (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) (Ψ : HilbertTensor ℂ H₁ H₂) :
    (partialTraceRightInnerLM f Ψ).toContinuousLinearMap =
      ContinuousLinearMap.partialTraceSnd Ψ ((toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f) := (rfl)

private def partialTraceRightInnerCLM (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) :
    HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁ :=
  LinearMap.mkContinuous (partialTraceRightInnerLM f) ‖f‖ fun Ψ ↦ by
    rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass]
    change (ContinuousLinearMap.partialTraceSnd Ψ
      ((toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f)).nuclearENorm.toReal ≤ ‖f‖ * ‖Ψ‖
    have hle := ContinuousLinearMap.nuclearENorm_partialTraceSnd_le Ψ
      ((toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f)
    have h0 : 0 ≤ ‖Ψ‖ * ‖(toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f‖ := by positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (by rw [ENNReal.toReal_ofReal h0, LinearIsometryEquiv.norm_map, mul_comm])

private theorem partialTraceRightInnerCLM_toCLM
    (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) (Ψ : HilbertTensor ℂ H₁ H₂) :
    (partialTraceRightInnerCLM f Ψ).toContinuousLinearMap =
      ContinuousLinearMap.partialTraceSnd Ψ ((toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f) := (rfl)

private theorem norm_partialTraceRightInnerCLM_le (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) :
    ‖partialTraceRightInnerCLM f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

private def partialTraceRightBilinLM :
    StrongDual ℂ (HilbertTensor ℂ H₁ H₂) →ₗ[ℂ] HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁ where
  toFun := partialTraceRightInnerCLM
  map_add' f₁ f₂ := ContinuousLinearMap.ext fun Ψ ↦ OperatorGauge.Carrier.ext <| by
    rw [add_apply, OperatorGauge.Carrier.toContinuousLinearMap_add,
      partialTraceRightInnerCLM_toCLM, partialTraceRightInnerCLM_toCLM,
      partialTraceRightInnerCLM_toCLM, map_add, ContinuousLinearMap.partialTraceSnd_add_right]
  map_smul' c f := ContinuousLinearMap.ext fun Ψ ↦ OperatorGauge.Carrier.ext <| by
    rw [RingHom.id_apply, smul_apply,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, partialTraceRightInnerCLM_toCLM,
      partialTraceRightInnerCLM_toCLM, map_smulₛₗ,
      ContinuousLinearMap.partialTraceSnd_smul_right, starRingEnd_self_apply]

private def partialTraceRightBilin :
    StrongDual ℂ (HilbertTensor ℂ H₁ H₂) →L[ℂ] HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁ :=
  let _inst1 : SeminormedAddCommGroup (HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁) :=
    inferInstance
  let _inst2 : NormedSpace ℂ (HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁) := inferInstance
  LinearMap.mkContinuous
    (E := StrongDual ℂ (HilbertTensor ℂ H₁ H₂))
    (F := HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁)
    partialTraceRightBilinLM 1 fun f ↦ by
      rw [one_mul]
      exact norm_partialTraceRightInnerCLM_le (H₁ := H₁) (H₂ := H₂) f

private theorem partialTraceRightBilin_toCLM
    (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) (Ψ : HilbertTensor ℂ H₁ H₂) :
    (partialTraceRightBilin f Ψ).toContinuousLinearMap =
      ContinuousLinearMap.partialTraceSnd Ψ ((toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f) := (rfl)

private def partialTraceRightLift :
    CompletedProjectiveTensor ℂ (StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) (HilbertTensor ℂ H₁ H₂) →L[ℂ]
      TraceClassEnd H₁ :=
  let _inst1 : SeminormedAddCommGroup (HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁) :=
    inferInstance
  let _inst2 : NormedSpace ℂ (HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁) := inferInstance
  CompletedProjectiveTensor.liftIsometry ℂ _ _ _ (partialTraceRightBilin (H₁ := H₁) (H₂ := H₂))

private theorem partialTraceRightLift_coe_tmul
    (f : StrongDual ℂ (HilbertTensor ℂ H₁ H₂)) (Ψ : HilbertTensor ℂ H₁ H₂) :
    partialTraceRightLift (H₁ := H₁) (H₂ := H₂)
        ((⟨f ⊗ₜ Ψ⟩ : ProjectiveTensor ℂ _ _) : CompletedProjectiveTensor ℂ _ _) =
      partialTraceRightBilin f Ψ :=
  (CompletedProjectiveTensor.liftIsometry_symm_apply_apply
    (partialTraceRightLift (H₁ := H₁) (H₂ := H₂)) f Ψ).symm.trans (by simp [partialTraceRightLift])

private theorem norm_partialTraceRightLift_le :
    ‖partialTraceRightLift (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 := by
  let _inst1 : SeminormedAddCommGroup (HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁) :=
    inferInstance
  let _inst2 : NormedSpace ℂ (HilbertTensor ℂ H₁ H₂ →L[ℂ] TraceClassEnd H₁) := inferInstance
  exact (LinearIsometryEquiv.norm_map _ _).trans_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one fun f ↦ by
      rw [one_mul]
      exact norm_partialTraceRightInnerCLM_le (H₁ := H₁) (H₂ := H₂) f)

private theorem trace_mulLeft_partialTraceRightLift_eq (A : H₁ →L[ℂ] H₁)
    (u : CompletedProjectiveTensor ℂ (StrongDual ℂ (HilbertTensor ℂ H₁ H₂))
      (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₁ (mulLeftCLM A (partialTraceRightLift u)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂)
        (mulLeftCLM (mapL A (.id ℂ H₂)) (toTraceClassCLM (HilbertTensor ℂ H₁ H₂) u)) := by
  have hext : ((traceClassTraceCLM ℂ H₁).comp (mulLeftCLM A)).comp
      (partialTraceRightLift (H₁ := H₁) (H₂ := H₂)) =
      ((traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂)).comp
        (mulLeftCLM (mapL A (.id ℂ H₂)))).comp (toTraceClassCLM (HilbertTensor ℂ H₁ H₂)) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun f Ψ ↦ by
      let Φ := (toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f
      simp only [ContinuousLinearMap.comp_apply, partialTraceRightLift_coe_tmul,
        toTraceClassCLM_coe_tmul, traceClassTraceCLM_apply, toContinuousLinearMap_mulLeftCLM,
        partialTraceRightBilin_toCLM]
      have hrk : mapL A (.id ℂ H₂) ∘L rankOne ℂ Ψ Φ = rankOne ℂ (mapL A (.id ℂ H₂) Ψ) Φ := by
        ext ξ; simp [rankOne_apply]
      rw [ContinuousLinearMap.operatorTrace_comp_partialTraceSnd,
        ← mapL_id_right_eq_rTensor_completion, toContinuousLinearMap_traceClassRankOne, hrk,
        ContinuousLinearMap.operatorTrace_rankOne]
  exact DFunLike.congr_fun hext u

private theorem ker_toContinuousLinearMap_le_ker_partialTraceRightLift :
    (CompletedProjectiveTensor.toContinuousLinearMap ℂ
      (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ H₁ H₂)).ker ≤
      (partialTraceRightLift (H₁ := H₁) (H₂ := H₂)).ker := by
  intro u hu; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu ⊢
  have hzero : toTraceClassCLM (HilbertTensor ℂ H₁ H₂) u = 0 :=
    OperatorGauge.Carrier.ext ((by simp [toTraceClassCLM] :
      (toTraceClassCLM _ u).toContinuousLinearMap = _).trans
      (hu.trans OperatorGauge.Carrier.toContinuousLinearMap_zero.symm))
  apply OperatorGauge.Carrier.ext; ext x; refine ext_inner_left ℂ fun y ↦ ?_
  have htr := trace_mulLeft_partialTraceRightLift_eq (rankOne ℂ x y) u
  rw [hzero, map_zero, map_zero, traceClassTraceCLM_apply, toContinuousLinearMap_mulLeftCLM] at htr
  have hrk : rankOne ℂ x y ∘L (partialTraceRightLift u).toContinuousLinearMap =
      rankOne ℂ x ((partialTraceRightLift u).toContinuousLinearMap.adjoint y) := by
    ext z; simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hrk, ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.adjoint_inner_left] at htr
  rw [OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply, inner_zero_right]; exact htr

/-- **Right partial-trace superoperator** $\mathrm{Tr}_{H_2}$ mapping a bipartite trace-class
endomorphism on `HilbertTensor ℂ H₁ H₂` to its reduced trace-class endomorphism on `H₁`. -/
def partialTraceRightCLM : TraceClassEnd (HilbertTensor ℂ H₁ H₂) →L[ℂ] TraceClassEnd H₁ :=
  (((CompletedProjectiveTensor.toContinuousLinearMap ℂ (HilbertTensor ℂ H₁ H₂)
      (HilbertTensor ℂ H₁ H₂)).ker.liftQL partialTraceRightLift
      ker_toContinuousLinearMap_le_ker_partialTraceRightLift).comp
    (NuclearOperator.quotKerEquiv ℂ (HilbertTensor ℂ H₁ H₂)
      (HilbertTensor ℂ H₁ H₂)).symm.toLinearIsometry.toContinuousLinearMap).comp
    (NuclearOperator.traceClassEquiv ℂ (HilbertTensor ℂ H₁ H₂)
      (HilbertTensor ℂ H₁ H₂)).symm.toLinearIsometry.toContinuousLinearMap

private theorem partialTraceRightCLM_toTraceClassCLM
    (u : CompletedProjectiveTensor ℂ (StrongDual ℂ (HilbertTensor ℂ H₁ H₂))
      (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM (toTraceClassCLM (HilbertTensor ℂ H₁ H₂) u) = partialTraceRightLift u := by
  simp [partialTraceRightCLM, toTraceClassCLM]

/-- **Left partial-trace superoperator** $\mathrm{Tr}_{H_1}$ mapping a bipartite trace-class
endomorphism on `HilbertTensor ℂ H₁ H₂` to its reduced trace-class endomorphism on `H₂`. -/
def partialTraceLeftCLM : TraceClassEnd (HilbertTensor ℂ H₁ H₂) →L[ℂ] TraceClassEnd H₂ :=
  partialTraceRightCLM.comp commTraceClassLIE.toLinearIsometry.toContinuousLinearMap

/-- Definitional factorization of `partialTraceLeftCLM` through `commTraceClassLIE`. -/
theorem partialTraceLeftCLM_def : partialTraceLeftCLM (H₁ := H₁) (H₂ := H₂) =
    partialTraceRightCLM.comp commTraceClassLIE.toLinearIsometry.toContinuousLinearMap := (rfl)

/-- Swap compatibility `Tr_{H₁}(ρ) = Tr_{H₂}(Σ ρ Σ*)`. -/
theorem partialTraceLeftCLM_eq_partialTraceRightCLM_comm
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceLeftCLM ρ = partialTraceRightCLM (commTraceClassLIE ρ) := (rfl)

/-- Symmetric swap compatibility `Tr_{H₂}(ρ) = Tr_{H₁}(Σ ρ Σ*)`. -/
theorem partialTraceRightCLM_eq_partialTraceLeftCLM_comm
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM ρ = partialTraceLeftCLM (commTraceClassLIE ρ) := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, commTraceClassLIE_commTraceClassLIE]

/-- Evaluation of `partialTraceRightCLM` on an arbitrary bipartite rank-one operator `|Ψ⟩⟨Φ|`. -/
theorem partialTraceRightCLM_traceClassRankOne (Ψ Φ : HilbertTensor ℂ H₁ H₂) :
    partialTraceRightCLM (traceClassRankOne Ψ Φ) = ⟨ContinuousLinearMap.partialTraceSnd Ψ Φ,
      ContinuousLinearMap.partialTraceSnd_mem_traceClass Ψ Φ⟩ := by
  let f := toDual ℂ (HilbertTensor ℂ H₁ H₂) Φ
  have hf : (toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm f = Φ :=
    (toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm_apply_apply Φ
  let t : CompletedProjectiveTensor ℂ (StrongDual ℂ (HilbertTensor ℂ H₁ H₂))
      (HilbertTensor ℂ H₁ H₂) := (⟨f ⊗ₜ Ψ⟩ : ProjectiveTensor ℂ _ _)
  calc partialTraceRightCLM (traceClassRankOne Ψ Φ)
      = partialTraceRightCLM (toTraceClassCLM (HilbertTensor ℂ H₁ H₂) t) := by
          rw [toTraceClassCLM_coe_tmul, hf]
    _ = partialTraceRightBilin f Ψ := by
          rw [partialTraceRightCLM_toTraceClassCLM, partialTraceRightLift_coe_tmul]
    _ = ⟨ContinuousLinearMap.partialTraceSnd Ψ Φ, _⟩ := by
          apply OperatorGauge.Carrier.ext; rw [partialTraceRightBilin_toCLM, hf]

@[simp] theorem toContinuousLinearMap_partialTraceRightCLM_traceClassRankOne
    (Ψ Φ : HilbertTensor ℂ H₁ H₂) :
    (partialTraceRightCLM (traceClassRankOne Ψ Φ)).toContinuousLinearMap =
      ContinuousLinearMap.partialTraceSnd Ψ Φ := by rw [partialTraceRightCLM_traceClassRankOne]

/-- Evaluation of `partialTraceLeftCLM` on an arbitrary bipartite rank-one operator `|Ψ⟩⟨Φ|`. -/
theorem partialTraceLeftCLM_traceClassRankOne (Ψ Φ : HilbertTensor ℂ H₁ H₂) :
    partialTraceLeftCLM (traceClassRankOne Ψ Φ) = ⟨ContinuousLinearMap.partialTraceFst Ψ Φ,
      ContinuousLinearMap.partialTraceFst_mem_traceClass Ψ Φ⟩ := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, commTraceClassLIE_traceClassRankOne,
    partialTraceRightCLM_traceClassRankOne]; apply OperatorGauge.Carrier.ext
  change ContinuousLinearMap.partialTraceSnd (commIsometry ℂ H₁ H₂ Ψ) (commIsometry ℂ H₁ H₂ Φ) =
    ContinuousLinearMap.partialTraceFst Ψ Φ
  rw [ContinuousLinearMap.partialTraceFst_def, ← commIsometry_eq_completionCommIsometry]

@[simp] theorem toContinuousLinearMap_partialTraceLeftCLM_traceClassRankOne
    (Ψ Φ : HilbertTensor ℂ H₁ H₂) :
    (partialTraceLeftCLM (traceClassRankOne Ψ Φ)).toContinuousLinearMap =
      ContinuousLinearMap.partialTraceFst Ψ Φ := by rw [partialTraceLeftCLM_traceClassRankOne]

/-- Pure-tensor rank-one formula `Tr_{H₂}(|x₁ ⊗ y₁⟩⟨x₂ ⊗ y₂|) = ⟪y₂, y₁⟫_ℂ • |x₁⟩⟨x₂|`. -/
@[simp, grind =] theorem partialTraceRightCLM_traceClassRankOne_tmul (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    partialTraceRightCLM (traceClassRankOne (tmul ℂ x₁ y₁) (tmul ℂ x₂ y₂)) =
      ⟪y₂, y₁⟫_ℂ • traceClassRankOne x₁ x₂ := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_partialTraceRightCLM_traceClassRankOne, tmul_def, tmul_def,
    ContinuousLinearMap.partialTraceSnd_coe_tmul, OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne]

/-- Pure-tensor rank-one formula `Tr_{H₁}(|x₁ ⊗ y₁⟩⟨x₂ ⊗ y₂|) = ⟪x₂, x₁⟫_ℂ • |y₁⟩⟨y₂|`. -/
@[simp, grind =] theorem partialTraceLeftCLM_traceClassRankOne_tmul (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    partialTraceLeftCLM (traceClassRankOne (tmul ℂ x₁ y₁) (tmul ℂ x₂ y₂)) =
      ⟪x₂, x₁⟫_ℂ • traceClassRankOne y₁ y₂ := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, commTraceClassLIE_traceClassRankOne,
    commIsometry_tmul, commIsometry_tmul, partialTraceRightCLM_traceClassRankOne_tmul]

/-- Operator-norm bound `‖partialTraceRightCLM‖ ≤ 1`. -/
theorem norm_partialTraceRightCLM_le : ‖partialTraceRightCLM (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 := by
  let H := HilbertTensor ℂ H₁ H₂
  let qlift := (CompletedProjectiveTensor.toContinuousLinearMap ℂ H H).ker.liftQL
    (partialTraceRightLift (H₁ := H₁) (H₂ := H₂))
    ker_toContinuousLinearMap_le_ker_partialTraceRightLift
  let e₁ := (NuclearOperator.quotKerEquiv ℂ H H).symm.toLinearIsometry.toContinuousLinearMap
  let e₂ := (NuclearOperator.traceClassEquiv ℂ H H).symm.toLinearIsometry.toContinuousLinearMap
  have hq : ‖qlift‖ ≤ 1 := (Submodule.norm_liftQL _ _ _).le.trans norm_partialTraceRightLift_le
  have he₁ : ‖e₁‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have he₂ : ‖e₂‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  exact ((ContinuousLinearMap.opNorm_comp_le (qlift.comp e₁) e₂).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    ((by gcongr : (‖qlift‖ * ‖e₁‖) * ‖e₂‖ ≤ (1 * 1) * 1).trans_eq (by norm_num))

/-- Pointwise trace-norm contraction `‖Tr_{H₂}(ρ)‖₁ ≤ ‖ρ‖₁`. -/
theorem norm_partialTraceRightCLM_apply_le (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    ‖partialTraceRightCLM ρ‖ ≤ ‖ρ‖ := (partialTraceRightCLM.le_opNorm ρ).trans
  (mul_le_of_le_one_left (norm_nonneg ρ) norm_partialTraceRightCLM_le)

/-- Exact operator norm `‖partialTraceRightCLM‖ = 1` on nontrivial factors. -/
@[simp] theorem norm_partialTraceRightCLM [Nontrivial H₁] [Nontrivial H₂] :
    ‖partialTraceRightCLM (H₁ := H₁) (H₂ := H₂)‖ = 1 := by
  refine le_antisymm norm_partialTraceRightCLM_le ?_
  obtain ⟨u, hu⟩ := exists_unit_vector (E := H₁); obtain ⟨v, hv⟩ := exists_unit_vector (E := H₂)
  simpa [norm_tmul, hu, hv, inner_self_eq_norm_sq_to_K] using
    partialTraceRightCLM.le_opNorm (traceClassRankOne (tmul ℂ u v) (tmul ℂ u v))

/-- Operator-norm bound `‖partialTraceLeftCLM‖ ≤ 1`. -/
theorem norm_partialTraceLeftCLM_le : ‖partialTraceLeftCLM (H₁ := H₁) (H₂ := H₂)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ ↦ by
    rw [one_mul, partialTraceLeftCLM_eq_partialTraceRightCLM_comm]
    exact (norm_partialTraceRightCLM_apply_le _).trans_eq (commTraceClassLIE.norm_map ρ)

/-- Pointwise trace-norm contraction `‖Tr_{H₁}(ρ)‖₁ ≤ ‖ρ‖₁`. -/
theorem norm_partialTraceLeftCLM_apply_le (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    ‖partialTraceLeftCLM ρ‖ ≤ ‖ρ‖ := (partialTraceLeftCLM.le_opNorm ρ).trans
  (mul_le_of_le_one_left (norm_nonneg ρ) norm_partialTraceLeftCLM_le)

/-- Exact operator norm `‖partialTraceLeftCLM‖ = 1` on nontrivial factors. -/
@[simp] theorem norm_partialTraceLeftCLM [Nontrivial H₁] [Nontrivial H₂] :
    ‖partialTraceLeftCLM (H₁ := H₁) (H₂ := H₂)‖ = 1 := by
  refine le_antisymm norm_partialTraceLeftCLM_le ?_
  obtain ⟨u, hu⟩ := exists_unit_vector (E := H₁); obtain ⟨v, hv⟩ := exists_unit_vector (E := H₂)
  simpa [norm_tmul, hu, hv, inner_self_eq_norm_sq_to_K] using
    partialTraceLeftCLM.le_opNorm (traceClassRankOne (tmul ℂ u v) (tmul ℂ u v))

/-- Left-multiplication expectation duality `tr(A ∘ Tr_{H₂}(ρ)) = tr((A ⊗ 1) ∘ ρ)`. -/
theorem traceClassTraceCLM_mulLeftCLM_partialTraceRightCLM (A : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₁ (mulLeftCLM A (partialTraceRightCLM ρ)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) (mulLeftCLM (mapL A (.id ℂ H₂)) ρ) := by
  obtain ⟨u, rfl⟩ := toTraceClassCLM_surjective (HilbertTensor ℂ H₁ H₂) ρ
  rw [partialTraceRightCLM_toTraceClassCLM]; exact trace_mulLeft_partialTraceRightLift_eq A u

/-- Right-multiplication expectation duality `tr(Tr_{H₂}(ρ) ∘ A) = tr(ρ ∘ (A ⊗ 1))`. -/
theorem traceClassTraceCLM_mulRightCLM_partialTraceRightCLM (A : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₁ (mulRightCLM A (partialTraceRightCLM ρ)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) (mulRightCLM (mapL A (.id ℂ H₂)) ρ) := by
  rw [← traceClassTraceCLM_mulLeft_eq_mulRight, ← traceClassTraceCLM_mulLeft_eq_mulRight,
    traceClassTraceCLM_mulLeftCLM_partialTraceRightCLM]

/-- Left-multiplication expectation duality `tr(B ∘ Tr_{H₁}(ρ)) = tr((1 ⊗ B) ∘ ρ)`. -/
theorem traceClassTraceCLM_mulLeftCLM_partialTraceLeftCLM (B : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₂ (mulLeftCLM B (partialTraceLeftCLM ρ)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) (mulLeftCLM (mapL (.id ℂ H₁) B) ρ) := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm,
    traceClassTraceCLM_mulLeftCLM_partialTraceRightCLM]
  have hmul : mulLeftCLM (mapL B (.id ℂ H₁)) (commTraceClassLIE ρ) =
      commTraceClassLIE (mulLeftCLM (mapL (.id ℂ H₁) B) ρ) := by
    simpa [sandwichCLM_def, mapL_id_id, mulRightCLM_id] using
      (commTraceClassLIE_sandwichCLM_mapL (.id ℂ H₁) (.id ℂ H₁) B (.id ℂ H₂) ρ).symm
  rw [hmul, traceClassTraceCLM_commTraceClassLIE]

/-- Right-multiplication expectation duality `tr(Tr_{H₁}(ρ) ∘ B) = tr(ρ ∘ (1 ⊗ B))`. -/
theorem traceClassTraceCLM_mulRightCLM_partialTraceLeftCLM (B : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₂ (mulRightCLM B (partialTraceLeftCLM ρ)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) (mulRightCLM (mapL (.id ℂ H₁) B) ρ) := by
  rw [← traceClassTraceCLM_mulLeft_eq_mulRight, ← traceClassTraceCLM_mulLeft_eq_mulRight,
    traceClassTraceCLM_mulLeftCLM_partialTraceLeftCLM]

/-- Trace preservation of `partialTraceRightCLM`: `tr(Tr_{H₂}(ρ)) = tr(ρ)`. -/
@[grind =] theorem traceClassTraceCLM_partialTraceRightCLM
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₁ (partialTraceRightCLM ρ) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) ρ := by
  simpa [mapL_id_id, mulLeftCLM_id] using
    traceClassTraceCLM_mulLeftCLM_partialTraceRightCLM (.id ℂ H₁) ρ

/-- Trace preservation of `partialTraceLeftCLM`: `tr(Tr_{H₁}(ρ)) = tr(ρ)`. -/
@[grind =] theorem traceClassTraceCLM_partialTraceLeftCLM
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassTraceCLM ℂ H₂ (partialTraceLeftCLM ρ) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) ρ := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, traceClassTraceCLM_partialTraceRightCLM,
    traceClassTraceCLM_commTraceClassLIE]

@[simp] theorem traceClassTraceCLM_comp_partialTraceRightCLM :
    (traceClassTraceCLM ℂ H₁).comp (partialTraceRightCLM (H₁ := H₁) (H₂ := H₂)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) :=
  ContinuousLinearMap.ext traceClassTraceCLM_partialTraceRightCLM

@[simp] theorem traceClassTraceCLM_comp_partialTraceLeftCLM :
    (traceClassTraceCLM ℂ H₂).comp (partialTraceLeftCLM (H₁ := H₁) (H₂ := H₂)) =
      traceClassTraceCLM ℂ (HilbertTensor ℂ H₁ H₂) :=
  ContinuousLinearMap.ext traceClassTraceCLM_partialTraceLeftCLM

/-- `partialTraceRightCLM` commutes with the trace-class adjoint involution. -/
@[simp] theorem traceClassAdjointLIE_partialTraceRightCLM
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassAdjointLIE (partialTraceRightCLM ρ) =
      partialTraceRightCLM (traceClassAdjointLIE ρ) := by
  let J₁ := (traceClassAdjointLIE (H := H₁)).toLinearIsometry.toContinuousLinearMap
  let J := (traceClassAdjointLIE
    (H := HilbertTensor ℂ H₁ H₂)).toLinearIsometry.toContinuousLinearMap
  have hcomp : J₁.comp (J₁.comp partialTraceRightCLM) = J₁.comp (partialTraceRightCLM.comp J) :=
    traceClassEnd_bipartite_hom_ext fun x₁ x₂ y₁ y₂ ↦ by
      simp [J₁, J, traceClassAdjointLIE_traceClassRankOne, map_smulₛₗ, inner_conj_symm]
  simpa [J₁, J, traceClassAdjointLIE_apply_apply] using
    congrArg (traceClassAdjointLIE (H := H₁)) (DFunLike.congr_fun hcomp ρ)

/-- `partialTraceLeftCLM` commutes with the trace-class adjoint involution. -/
@[simp] theorem traceClassAdjointLIE_partialTraceLeftCLM
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    traceClassAdjointLIE (partialTraceLeftCLM ρ) =
      partialTraceLeftCLM (traceClassAdjointLIE ρ) := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, traceClassAdjointLIE_partialTraceRightCLM,
    partialTraceLeftCLM_eq_partialTraceRightCLM_comm]; congr 1; apply OperatorGauge.Carrier.ext
  have hadj₁ : (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap.adjoint =
      (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap := adjoint_commIsometry
  have hadj₂ : (commIsometry ℂ H₂ H₁).toLinearIsometry.toContinuousLinearMap.adjoint =
      (commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap := adjoint_commIsometry
  rw [toContinuousLinearMap_traceClassAdjointLIE, toContinuousLinearMap_commTraceClassLIE,
    toContinuousLinearMap_commTraceClassLIE, toContinuousLinearMap_traceClassAdjointLIE,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hadj₂, hadj₁,
    ContinuousLinearMap.comp_assoc]

/-- Local Kraus-sandwich pull-through `Tr_{H₂}((A₁ ⊗ 1) ρ (A₂ ⊗ 1)) = A₁ Tr_{H₂}(ρ) A₂`. -/
theorem partialTraceRightCLM_sandwichCLM_mapL_id (A₁ A₂ : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM (sandwichCLM (mapL A₁ (.id ℂ H₂)) (mapL A₂ (.id ℂ H₂)) ρ) =
      sandwichCLM A₁ A₂ (partialTraceRightCLM ρ) :=
  DFunLike.congr_fun (traceClassEnd_bipartite_hom_ext fun x₁ x₂ y₁ y₂ ↦ by
    simp [sandwichCLM_traceClassRankOne, ContinuousLinearMap.adjoint_id] :
    partialTraceRightCLM.comp (sandwichCLM (mapL A₁ (.id ℂ H₂)) (mapL A₂ (.id ℂ H₂))) =
      (sandwichCLM A₁ A₂).comp partialTraceRightCLM) ρ

/-- Local Kraus-sandwich pull-through `Tr_{H₁}((1 ⊗ B₁) ρ (1 ⊗ B₂)) = B₁ Tr_{H₁}(ρ) B₂`. -/
theorem partialTraceLeftCLM_sandwichCLM_id_mapL (B₁ B₂ : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceLeftCLM (sandwichCLM (mapL (.id ℂ H₁) B₁) (mapL (.id ℂ H₁) B₂) ρ) =
      sandwichCLM B₁ B₂ (partialTraceLeftCLM ρ) := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, commTraceClassLIE_sandwichCLM_mapL,
    partialTraceRightCLM_sandwichCLM_mapL_id, ← partialTraceLeftCLM_eq_partialTraceRightCLM_comm]

/-- Left-module pull-through `Tr_{H₂}((A ⊗ 1) ∘ ρ) = A ∘ Tr_{H₂}(ρ)`. -/
theorem partialTraceRightCLM_mulLeftCLM_mapL_id (A : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM (mulLeftCLM (mapL A (.id ℂ H₂)) ρ) =
      mulLeftCLM A (partialTraceRightCLM ρ) := by
  simpa [sandwichCLM_def, mapL_id_id, mulRightCLM_id] using
    partialTraceRightCLM_sandwichCLM_mapL_id A (.id ℂ H₁) ρ

/-- Right-module pull-through `Tr_{H₂}(ρ ∘ (A ⊗ 1)) = Tr_{H₂}(ρ) ∘ A`. -/
theorem partialTraceRightCLM_mulRightCLM_mapL_id (A : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM (mulRightCLM (mapL A (.id ℂ H₂)) ρ) =
      mulRightCLM A (partialTraceRightCLM ρ) := by
  simpa [sandwichCLM_def, mapL_id_id, mulLeftCLM_id] using
    partialTraceRightCLM_sandwichCLM_mapL_id (.id ℂ H₁) A ρ

/-- Local Kraus conjugation pull-through `Tr_{H₂}((K ⊗ 1) ρ (K ⊗ 1)†) = K Tr_{H₂}(ρ) K†`. -/
theorem partialTraceRightCLM_unitaryConjCLM_mapL_id (K : H₁ →L[ℂ] H₁)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM (unitaryConjCLM (mapL K (.id ℂ H₂)) ρ) =
      unitaryConjCLM K (partialTraceRightCLM ρ) := by
  rw [unitaryConjCLM_def, unitaryConjCLM_def, adjoint_mapL_id_right]
  exact partialTraceRightCLM_sandwichCLM_mapL_id K K.adjoint ρ

/-- Left-module pull-through `Tr_{H₁}((1 ⊗ B) ∘ ρ) = B ∘ Tr_{H₁}(ρ)`. -/
theorem partialTraceLeftCLM_mulLeftCLM_id_mapL (B : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceLeftCLM (mulLeftCLM (mapL (.id ℂ H₁) B) ρ) =
      mulLeftCLM B (partialTraceLeftCLM ρ) := by
  simpa [sandwichCLM_def, mapL_id_id, mulRightCLM_id] using
    partialTraceLeftCLM_sandwichCLM_id_mapL B (.id ℂ H₂) ρ

/-- Right-module pull-through `Tr_{H₁}(ρ ∘ (1 ⊗ B)) = Tr_{H₁}(ρ) ∘ B`. -/
theorem partialTraceLeftCLM_mulRightCLM_id_mapL (B : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceLeftCLM (mulRightCLM (mapL (.id ℂ H₁) B) ρ) =
      mulRightCLM B (partialTraceLeftCLM ρ) := by
  simpa [sandwichCLM_def, mapL_id_id, mulLeftCLM_id] using
    partialTraceLeftCLM_sandwichCLM_id_mapL (.id ℂ H₂) B ρ

/-- Local Kraus conjugation pull-through `Tr_{H₁}((1 ⊗ K) ρ (1 ⊗ K)†) = K Tr_{H₁}(ρ) K†`. -/
theorem partialTraceLeftCLM_unitaryConjCLM_id_mapL (K : H₂ →L[ℂ] H₂)
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceLeftCLM (unitaryConjCLM (mapL (.id ℂ H₁) K) ρ) =
      unitaryConjCLM K (partialTraceLeftCLM ρ) := by
  rw [unitaryConjCLM_def, unitaryConjCLM_def, adjoint_mapL_id_left]
  exact partialTraceLeftCLM_sandwichCLM_id_mapL K K.adjoint ρ

/-- Unitary invariance of `partialTraceRightCLM` under unitary evolution on `H₂`. -/
theorem partialTraceRightCLM_unitaryConjCLM_id_mapL_of_mem_unitary
    {U : H₂ →L[ℂ] H₂} (hU : U ∈ unitary (H₂ →L[ℂ] H₂))
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceRightCLM (unitaryConjCLM (mapL (.id ℂ H₁) U) ρ) = partialTraceRightCLM ρ :=
  DFunLike.congr_fun (traceClassEnd_bipartite_hom_ext fun x₁ x₂ y₁ y₂ ↦ by
    have hUU : U.adjoint ∘L U = 1 := Unitary.coe_star_mul_self ⟨U, hU⟩
    have hin : ⟪U y₂, U y₁⟫_ℂ = ⟪y₂, y₁⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hUU]; simp
    simp [unitaryConjCLM_def, sandwichCLM_traceClassRankOne, ContinuousLinearMap.adjoint_id, hin] :
    partialTraceRightCLM.comp (unitaryConjCLM (mapL (.id ℂ H₁) U)) = partialTraceRightCLM) ρ

/-- Unitary invariance of `partialTraceLeftCLM` under unitary evolution on `H₁`. -/
theorem partialTraceLeftCLM_unitaryConjCLM_mapL_id_of_mem_unitary
    {U : H₁ →L[ℂ] H₁} (hU : U ∈ unitary (H₁ →L[ℂ] H₁))
    (ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)) :
    partialTraceLeftCLM (unitaryConjCLM (mapL U (.id ℂ H₂)) ρ) = partialTraceLeftCLM ρ := by
  rw [partialTraceLeftCLM_eq_partialTraceRightCLM_comm, unitaryConjCLM_def, adjoint_mapL_id_right,
    commTraceClassLIE_sandwichCLM_mapL, ← adjoint_mapL_id_left, ← unitaryConjCLM_def,
    partialTraceRightCLM_unitaryConjCLM_id_mapL_of_mem_unitary hU,
    ← partialTraceLeftCLM_eq_partialTraceRightCLM_comm]

/-- Positivity preservation of `partialTraceRightCLM`: if `ρ ≥ 0`, then `Tr_{H₂}(ρ) ≥ 0`. -/
theorem isTraceClassPositive_partialTraceRightCLM {ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hρ : IsTraceClassPositive ρ) : IsTraceClassPositive (partialTraceRightCLM ρ) := by
  rw [isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]; intro x
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_rankOne_self (𝕜 := ℂ) x))
  let K : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ := mapL C (.id ℂ H₂)
  have htr_nonneg : 0 ≤ traceClassTraceCLM ℂ _ (unitaryConjCLM K ρ) :=
    ((isTraceClassCP_unitaryConjCLM K).map_isTraceClassPositive hρ).traceClassTraceCLM_nonneg
  have hKK : K.adjoint ∘L K = mapL (rankOne ℂ x x) (.id ℂ H₂) := by
    rw [show K = mapL C (.id ℂ H₂) from rfl, adjoint_mapL_id_right, ← mapL_comp,
      ContinuousLinearMap.id_comp, show C.adjoint ∘L C = rankOne ℂ x x from hC.symm]
  have htr_eq : traceClassTraceCLM ℂ _ (unitaryConjCLM K ρ) =
      ⟪x, (partialTraceRightCLM ρ).toContinuousLinearMap x⟫_ℂ := by
    rw [unitaryConjCLM_def, traceClassTraceCLM_sandwichCLM, hKK,
      ← traceClassTraceCLM_mulLeftCLM_partialTraceRightCLM, traceClassTraceCLM_mulLeft_eq_mulRight,
      traceClassTraceCLM_apply, toContinuousLinearMap_mulRightCLM]
    have hrk : (partialTraceRightCLM ρ).toContinuousLinearMap ∘L rankOne ℂ x x =
        rankOne ℂ ((partialTraceRightCLM ρ).toContinuousLinearMap x) x := by
      ext z; simp [rankOne_apply]
    rw [hrk, ContinuousLinearMap.operatorTrace_rankOne]
  rw [htr_eq] at htr_nonneg; obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 htr_nonneg
  have hreal : ((⟪x, (partialTraceRightCLM ρ).toContinuousLinearMap x⟫_ℂ).re : ℂ) =
      ⟪x, (partialTraceRightCLM ρ).toContinuousLinearMap x⟫_ℂ :=
    Complex.ext rfl (by rw [Complex.ofReal_im, him])
  have hself : ⟪(partialTraceRightCLM ρ).toContinuousLinearMap x, x⟫_ℂ =
      ⟪x, (partialTraceRightCLM ρ).toContinuousLinearMap x⟫_ℂ := by
    rw [← inner_conj_symm, ← hreal, Complex.conj_ofReal]
  rw [hself]; exact ⟨hreal, hre⟩

/-- Positivity preservation of `partialTraceLeftCLM`: if `ρ ≥ 0`, then `Tr_{H₁}(ρ) ≥ 0`. -/
theorem isTraceClassPositive_partialTraceLeftCLM {ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hρ : IsTraceClassPositive ρ) : IsTraceClassPositive (partialTraceLeftCLM ρ) :=
  isTraceClassPositive_partialTraceRightCLM (isTraceClassPositive_commTraceClassLIE hρ)

/-- Density-state preservation of `partialTraceRightCLM`. -/
theorem isDensityState_partialTraceRightCLM {ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hρ : IsDensityState ρ) : IsDensityState (partialTraceRightCLM ρ) := by
  obtain ⟨hpos, htr⟩ := isDensityState_iff.1 hρ
  exact isDensityState_iff.2 ⟨isTraceClassPositive_partialTraceRightCLM hpos,
    (traceClassTraceCLM_partialTraceRightCLM ρ).trans htr⟩

/-- Density-state preservation of `partialTraceLeftCLM`. -/
theorem isDensityState_partialTraceLeftCLM {ρ : TraceClassEnd (HilbertTensor ℂ H₁ H₂)}
    (hρ : IsDensityState ρ) : IsDensityState (partialTraceLeftCLM ρ) := by
  obtain ⟨hpos, htr⟩ := isDensityState_iff.1 hρ
  exact isDensityState_iff.2 ⟨isTraceClassPositive_partialTraceLeftCLM hpos,
    (traceClassTraceCLM_partialTraceLeftCLM ρ).trans htr⟩
end PartialTraceCLM

/-- Asymmetric two-qubit pure density state on `EuclideanSpace ℂ (Fin 2)` whose right and left
partial traces are distinct orthogonal rank-one density states. -/
private theorem exists_partialTrace_densityState_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ ρ : TraceClassEnd (HilbertTensor ℂ H H), IsDensityState ρ ∧
      IsDensityState (partialTraceRightCLM ρ) ∧ IsDensityState (partialTraceLeftCLM ρ) ∧
      partialTraceRightCLM ρ = traceClassRankOne (e 0) (e 0) ∧
      partialTraceLeftCLM ρ = traceClassRankOne (e 1) (e 1) ∧
      partialTraceRightCLM ρ ≠ partialTraceLeftCLM ρ := by
  intro H e
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0; have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have he10 : ⟪e 1, e 0⟫_ℂ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let ρ := traceClassRankOne (tmul ℂ (e 0) (e 1)) (tmul ℂ (e 0) (e 1))
  have hstate : IsDensityState ρ := isDensityState_traceClassRankOne (by simp [norm_tmul, he0, he1])
  have hright : partialTraceRightCLM ρ = traceClassRankOne (e 0) (e 0) := by
    simp [ρ, inner_self_eq_norm_sq_to_K, he1]
  have hleft : partialTraceLeftCLM ρ = traceClassRankOne (e 1) (e 1) := by
    simp [ρ, inner_self_eq_norm_sq_to_K, he0]
  refine ⟨ρ, hstate, isDensityState_partialTraceRightCLM hstate,
    isDensityState_partialTraceLeftCLM hstate, hright, hleft, ?_⟩
  rw [hright, hleft]; intro hEq
  have happ := DFunLike.congr_fun (congrArg OperatorGauge.Carrier.toContinuousLinearMap hEq) (e 0)
  have he0_zero : e 0 = 0 := by
    simpa [rankOne_apply, inner_self_eq_norm_sq_to_K, he0, he10] using happ
  rw [he0_zero, norm_zero] at he0; norm_num at he0

end PaperLib.HilbertTensor
