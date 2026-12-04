module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.TensorProduct
public import TauCeti.Analysis.Normed.Module.Bases.Approximation
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Module.Bases.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Schatten–von Neumann Ideals, Nuclear Traces, and Basis Trace Formulas

This module establishes the operator-ideal, nuclear-operator, and nuclear-trace foundations
used in Section 4.1.1 of the periodic Schauder basis framework:

1. **Schatten–von Neumann scale & Riesz-basis trace formula**:
   - Inclusions `S_1 ⊆ S_2 ⊆ S_p` for `p ≥ 2` and the orthonormal-basis characterization of
     Hilbert–Schmidt operators (`S_2`), bridging `TauCeti.OperatorIdealFamily.{traceClass,
     hilbertSchmidt, schatten}` with `TauCeti.nuclearOperators` and
     `ContinuousLinearMap.IsHilbertSchmidt`.
   - The synthesis topological isomorphism `InnerProductSpace.IsRieszBasis.synthesisEquiv`
     mapping `ℓ²(ι, 𝕜)` onto a Hilbert space `E` with inverse given by the canonical dual analysis
     operator, yielding the Riesz-basis trace formula
     `∑' i, ⟪w i, T (v i)⟫_𝕜 = T.operatorTrace` for trace-class operators.
2. **Projective tensor trace & Banach-space nuclear trace under the Approximation Property**:
   - The contractive trace functional `TauCeti.CompletedProjectiveTensor.trace` on
     `E* ⊗̂π E`, lifting the evaluation pairing `(f, y) ↦ f y`.
   - Under `TauCeti.HasApproximationProperty 𝕜 E` on a Banach space `E`, the canonical isometric
     identification `TauCeti.NuclearOperator.tensorEquiv`, the nuclear trace functional
     `TauCeti.NuclearOperator.traceCLM` / `TauCeti.NuclearOperator.approxTrace`, series evaluation,
     commutativity `tr(A ∘ T) = tr(T ∘ A)`, and coincidence with `ContinuousLinearMap.operatorTrace`
     on Hilbert spaces (together with `InnerProductSpace.hasApproximationProperty`).
3. **Banach-space Schauder-basis trace theorem (Litvinov)**:
   - `SchauderBasis.hasSum_coord_apply_eq_nuclearTrace` (conditional `HasSum`) and
     `UnconditionalSchauderBasis.hasSum_coord_apply_eq_nuclearTrace` (unconditional `HasSum`).
4. **Locally convex nuclear operators & trace formula along equicontinuous projections**:
   - `LocallyConvex.IsNuclearRep`, `LocallyConvex.IsNuclearOperator`, absolute summability of the
     diagonal series, convergence `∑ i ∈ A, c i (T (b i)) → ∑' n, a n * f n (y n)` for
     equicontinuous pointwise-convergent biorthogonal projections, and representation independence.
5. **Non-vacuity witness**:
   - The concrete dyadic diagonal operator `x ↦ (n ↦ (1 / 2 : ℂ) ^ n * x n)` on `ℓ²(ℕ, ℂ)` is
     trace-class / nuclear with `operatorTrace`, `NuclearOperator.approxTrace`, and Schauder-basis
     trace all equal to `2`.

## Main declarations

- `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_imp_hilbertSchmidt`,
  `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_imp_schatten`,
  `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_imp_schatten`,
  `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff_summable_norm_sq`,
  `TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff_isHilbertSchmidt`,
  `TauCeti.mem_nuclearOperators_imp_isHilbertSchmidt`.
- `InnerProductSpace.IsRieszBasis.synthesisEquiv`,
  `ContinuousLinearMap.summable_norm_inner_dualFamily_apply`,
  `ContinuousLinearMap.tsum_inner_dualFamily_apply_eq_operatorTrace`.
- `TauCeti.CompletedProjectiveTensor.hasSum_trace_of_hasSum_tmul`,
  `TauCeti.NuclearOperator.tensorEquiv`,
  `TauCeti.NuclearOperator.traceCLM`,
  `TauCeti.NuclearOperator.approxTrace`,
  `TauCeti.NuclearOperator.norm_traceCLM_le`,
  `TauCeti.NuclearOperator.approxTrace_smulRight`,
  `TauCeti.NuclearOperator.hasSum_trace_of_hasSum`,
  `TauCeti.NuclearOperator.trace_comp_comm`,
  `InnerProductSpace.hasApproximationProperty`,
  `TauCeti.NuclearOperator.trace_eq_operatorTrace`.
- `SchauderBasis.hasSum_coord_apply_eq_nuclearTrace`,
  `UnconditionalSchauderBasis.hasSum_coord_apply_eq_nuclearTrace`.
- `LocallyConvex.IsNuclearRep`, `LocallyConvex.IsNuclearOperator`,
  `LocallyConvex.IsNuclearRep.summable_diag`,
  `LocallyConvex.IsNuclearRep.tendsto_sum_coord_apply`,
  `LocallyConvex.IsNuclearRep.tsum_diag_eq_of_equicontinuous_projections`.
- `TauCeti.dyadicDiagonalL2`, `TauCeti.dyadicDiagonalL2_mem_nuclearOperators`,
  `TauCeti.dyadicDiagonalL2_trace_eq_two`.
-/

@[expose] public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct lp

/-! ### Section 1: Schatten–von Neumann scale and Riesz-basis trace formula -/

namespace TauCeti

namespace OperatorIdealFamily

section SchattenScale

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every trace-class operator between complete Hilbert spaces belongs to the Hilbert–Schmidt
ideal (`S_1 ⊆ S_2`). -/
theorem mem_finiteSubmodule_traceClass_imp_hilbertSchmidt {T : E →L[𝕜] F}
    (hT : T ∈ ((traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule := by
  rw [← schatten_two]
  rw [← schatten_one] at hT
  exact finiteSubmodule_schatten_le_of_le E F le_rfl one_le_two one_le_two hT

/-- Every Hilbert–Schmidt operator between complete Hilbert spaces belongs to the Schatten `p`
ideal for every `p ≥ 2` (`S_2 ⊆ S_p`). -/
theorem mem_finiteSubmodule_hilbertSchmidt_imp_schatten {p : ℝ} (hp : 2 ≤ p) {T : E →L[𝕜] F}
    (hT : T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    T ∈ ((schatten.{u, v, w} 𝕜 p (one_le_two.trans hp)).operatorGauge E F).finiteSubmodule := by
  rw [← schatten_two] at hT
  exact finiteSubmodule_schatten_le_of_le E F one_le_two (one_le_two.trans hp) hp hT

/-- Every trace-class operator between complete Hilbert spaces belongs to the Schatten `p` ideal
for every `p ≥ 1` (`S_1 ⊆ S_p`). -/
theorem mem_finiteSubmodule_traceClass_imp_schatten {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F}
    (hT : T ∈ ((traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule) :
    T ∈ ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule := by
  rw [← schatten_one] at hT
  exact finiteSubmodule_schatten_le_of_le E F le_rfl hp hp hT

/-- **Orthonormal-basis characterization of Hilbert–Schmidt operators**: an operator belongs to the
Hilbert–Schmidt ideal `S_2(E, F)` if and only if `i ↦ ‖T (b i)‖ ^ 2` is summable for a Hilbert
basis `b` of `E`. -/
theorem mem_finiteSubmodule_hilbertSchmidt_iff_summable_norm_sq {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule ↔
      Summable (fun i ↦ ‖T (b i)‖ ^ 2) := by
  rw [mem_finiteSubmodule_hilbertSchmidt_iff T b, T.hilbertSchmidtEnergy_ne_top_iff_summable b]

/-- Membership in `OperatorIdealFamily.hilbertSchmidt` coincides with
`ContinuousLinearMap.IsHilbertSchmidt`. -/
theorem mem_finiteSubmodule_hilbertSchmidt_iff_isHilbertSchmidt (T : E →L[𝕜] F) :
    T ∈ ((hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule ↔ T.IsHilbertSchmidt := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [mem_finiteSubmodule_hilbertSchmidt_iff T b,
    T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b]

end SchattenScale

end OperatorIdealFamily

/-- Every projectively nuclear operator between complete Hilbert spaces is Hilbert–Schmidt. -/
theorem mem_nuclearOperators_imp_isHilbertSchmidt {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T ∈ nuclearOperators 𝕜 E F) : T.IsHilbertSchmidt :=
  (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff_isHilbertSchmidt T).1
    (OperatorIdealFamily.mem_finiteSubmodule_traceClass_imp_hilbertSchmidt
      (mem_nuclearOperators_iff_mem_traceClass.1 hT))

end TauCeti

namespace InnerProductSpace

section RieszSynthesisEquiv

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {v : ι → E} {A B : ℝ}

/-- The topological linear isomorphism `ℓ²(ι, 𝕜) ≃L[𝕜] E` given by the synthesis operator of an
`(A, B)`-Riesz basis `v`, with inverse given by the analysis operator of the canonical dual family
`hb.isHilbertFrame.dualFamily`. -/
noncomputable def IsRieszBasis.synthesisEquiv (hb : IsRieszBasis 𝕜 v A B) :
    lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] E :=
  ContinuousLinearEquiv.equivOfInverse
    hb.isHilbertFrame.isBesselFamily.synthesisCLM
    hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
    (fun c ↦ DFunLike.congr_fun hb.dualFamily_analysisCLM_comp_synthesisCLM c)
    (fun x ↦ hb.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM x)

@[simp]
theorem IsRieszBasis.synthesisEquiv_apply (hb : IsRieszBasis 𝕜 v A B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hb.synthesisEquiv c = hb.isHilbertFrame.isBesselFamily.synthesisCLM c := rfl

/-- The synthesis equivalence maps the `i`-th standard basis vector `lp.single 2 i c` to
`c • v i`. -/
theorem IsRieszBasis.synthesisEquiv_single [DecidableEq ι] (hb : IsRieszBasis 𝕜 v A B)
    (i : ι) (c : 𝕜) :
    hb.synthesisEquiv (lp.single 2 i c) = c • v i :=
  hb.isHilbertFrame.isBesselFamily.synthesisCLM_single i c

@[simp]
theorem IsRieszBasis.synthesisEquiv_symm_apply (hb : IsRieszBasis 𝕜 v A B) (x : E) (i : ι) :
    (hb.synthesisEquiv.symm x : ι → 𝕜) i = ⟪hb.isHilbertFrame.dualFamily i, x⟫_𝕜 :=
  hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM_apply x i

end RieszSynthesisEquiv

end InnerProductSpace

namespace ContinuousLinearMap

section RieszBasisTrace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {v : ι → E} {A B : ℝ}

private theorem inner_standardBasis_conj_synthesisEquiv
    (hb : InnerProductSpace.IsRieszBasis 𝕜 v A B) (T : E →L[𝕜] E) (i : ι) :
    ⟪(HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))) i,
        ((hb.synthesisEquiv.symm : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2).comp
          (T.comp (hb.synthesisEquiv : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E)))
          ((HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))) i)⟫_𝕜 =
      ⟪hb.isHilbertFrame.dualFamily i, T (v i)⟫_𝕜 := by
  classical
  let bL : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have hbL : bL i = lp.single 2 i (1 : 𝕜) := by
    have h := bL.repr_symm_single i
    exact h.symm
  change ⟪bL i, hb.synthesisEquiv.symm (T (hb.synthesisEquiv (bL i)))⟫_𝕜 = _
  rw [hbL, hb.synthesisEquiv_single, one_smul, lp.inner_single_left]
  simp

/-- **Absolute diagonal summability of a trace-class operator in a Riesz basis.** For any
`(A, B)`-Riesz basis `v` of a complete Hilbert space `E` with canonical dual
`w = hb.isHilbertFrame.dualFamily` and any trace-class operator `T : E →L[𝕜] E`, the diagonal
family `i ↦ ‖⟪w i, T (v i)⟫_𝕜‖` is summable. -/
theorem summable_norm_inner_dualFamily_apply
    (hb : InnerProductSpace.IsRieszBasis 𝕜 v A B) {T : E →L[𝕜] E}
    (hT : T.nuclearENorm < ∞) :
    Summable (fun i ↦ ‖⟪hb.isHilbertFrame.dualFamily i, T (v i)⟫_𝕜‖) := by
  classical
  let U : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] E := hb.synthesisEquiv
  let bL : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have hTU : (T.comp (U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E)).nuclearENorm < ∞ := by
    have hle := nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 E) T
      (U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E)
    simpa using hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
  have hmem := comp_left_mem_traceClass_of_nuclearENorm_lt_top hTU
    (U.symm : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
  have hsum := summable_norm_inner_apply_of_mem_traceClass hmem bL
  exact hsum.congr fun i ↦ congrArg norm (inner_standardBasis_conj_synthesisEquiv hb T i)

/-- **Riesz-basis trace formula.** For any `(A, B)`-Riesz basis `v` of a complete Hilbert space `E`
with canonical dual `w = hb.isHilbertFrame.dualFamily` and any trace-class operator `T : E →L[𝕜] E`,
`∑' i, ⟪w i, T (v i)⟫_𝕜 = T.operatorTrace`. -/
theorem tsum_inner_dualFamily_apply_eq_operatorTrace
    (hb : InnerProductSpace.IsRieszBasis 𝕜 v A B) {T : E →L[𝕜] E}
    (hT : T.nuclearENorm < ∞) :
    (∑' i, ⟪hb.isHilbertFrame.dualFamily i, T (v i)⟫_𝕜) = T.operatorTrace := by
  classical
  let U : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] E := hb.synthesisEquiv
  let bL : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have hTU : (T.comp (U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E)).nuclearENorm < ∞ := by
    have hle := nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 E) T
      (U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E)
    simpa using hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
  have hmem := comp_left_mem_traceClass_of_nuclearENorm_lt_top hTU
    (U.symm : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
  have hdiag :
      (∑' i, ⟪hb.isHilbertFrame.dualFamily i, T (v i)⟫_𝕜) =
        ((U.symm : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2).comp
          (T.comp (U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E))).operatorTrace := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem bL]
    exact tsum_congr fun i ↦ (inner_standardBasis_conj_synthesisEquiv hb T i).symm
  rw [hdiag, operatorTrace_comp_comm hTU (U.symm : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2)]
  have hid : (T.comp (U : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] E)).comp
      (U.symm : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2) = T := by
    ext x
    simp [U]
  rw [hid]

end RieszBasisTrace

end ContinuousLinearMap

/-! ### Section 2: Projective tensor trace and Banach-space nuclear trace under AP -/

namespace TauCeti

namespace CompletedProjectiveTensor

section Trace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Evaluation of `CompletedProjectiveTensor.trace` on a convergent series of pure tensors. -/
theorem hasSum_trace_of_hasSum_tmul {ι : Type*}
    {u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E}
    {f : ι → StrongDual 𝕜 E} {y : ι → E}
    (hu : HasSum (fun i ↦ ((⟨f i ⊗ₜ y i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
      CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E)) u) :
    HasSum (fun i ↦ f i (y i)) (trace 𝕜 E u) := by
  simpa only [trace_coe_tmul] using (trace 𝕜 E).hasSum hu

end Trace

end CompletedProjectiveTensor

namespace NuclearOperator

section ApproximationTrace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Under the approximation property `HasApproximationProperty 𝕜 E`, the canonical map
`E* ⊗̂π E → NuclearOperator 𝕜 E E` is an isometric isomorphism; `tensorEquiv hAP` is its inverse,
sending a nuclear operator to its unique representing projective tensor. -/
noncomputable def tensorEquiv (hAP : HasApproximationProperty 𝕜 E) :
    NuclearOperator 𝕜 E E ≃ₗᵢ[𝕜] CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E :=
  let hker : (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker = ⊥ :=
    LinearMap.ker_eq_bot.2
      (CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty hAP)
  let eQ : (CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E ⧸
      (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker) ≃ₗᵢ[𝕜]
      CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E :=
    { toLinearEquiv := Submodule.quotEquivOfEqBot _ hker
      norm_map' q := by
        induction q using Submodule.Quotient.induction_on with | H u =>
        have hmk_norm : ‖(Submodule.Quotient.mk u :
            CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E ⧸
              (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker)‖ = ‖u‖ := by
          refine le_antisymm (Submodule.Quotient.norm_mk_le _ u) ?_
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨v, hv, hlt⟩ := Submodule.Quotient.norm_mk_lt
            (Submodule.Quotient.mk u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E ⧸
              (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker) hε
          have hvu : v = u := by
            rw [Submodule.Quotient.eq, hker, Submodule.mem_bot, sub_eq_zero] at hv
            exact hv
          exact hvu ▸ hlt.le
        simpa [Submodule.quotEquivOfEqBot] using hmk_norm.symm }
  (quotKerEquiv 𝕜 E E).symm.trans eQ

@[simp]
theorem toContinuousLinearMap_tensorEquiv (hAP : HasApproximationProperty 𝕜 E)
    (T : NuclearOperator 𝕜 E E) :
    CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E (tensorEquiv hAP T) =
      T.toContinuousLinearMap := by
  have hker : (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).ker = ⊥ :=
    LinearMap.ker_eq_bot.2
      (CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty hAP)
  obtain ⟨q, rfl⟩ := (quotKerEquiv 𝕜 E E).surjective T
  induction q using Submodule.Quotient.induction_on with | H u =>
  have hq : tensorEquiv hAP (quotKerEquiv 𝕜 E E (Submodule.Quotient.mk u)) = u := by
    simp [tensorEquiv, Submodule.quotEquivOfEqBot]
  rw [hq, toContinuousLinearMap_quotKerEquiv_mk]

@[simp]
theorem tensorEquiv_eq_iff (hAP : HasApproximationProperty 𝕜 E)
    (T : NuclearOperator 𝕜 E E) (u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
    tensorEquiv hAP T = u ↔
      CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E u = T.toContinuousLinearMap := by
  constructor
  · rintro rfl; exact toContinuousLinearMap_tensorEquiv hAP T
  · intro hu
    exact CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty hAP
      ((toContinuousLinearMap_tensorEquiv hAP T).trans hu.symm)

@[simp]
theorem tensorEquiv_smulRight (hAP : HasApproximationProperty 𝕜 E)
    (f : StrongDual 𝕜 E) (y : E) :
    tensorEquiv hAP (smulRight f y) =
      (⟨f ⊗ₜ y⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :=
  (tensorEquiv_eq_iff hAP _ _).2 <| by
    rw [toContinuousLinearMap_smulRight, CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul]

/-- The canonical continuous linear trace functional on `NuclearOperator 𝕜 E E` under the
approximation property `hAP : HasApproximationProperty 𝕜 E`. -/
noncomputable def traceCLM (hAP : HasApproximationProperty 𝕜 E) :
    NuclearOperator 𝕜 E E →L[𝕜] 𝕜 :=
  (CompletedProjectiveTensor.trace 𝕜 E).comp
    (tensorEquiv hAP).toContinuousLinearEquiv.toContinuousLinearMap

/-- The canonical nuclear trace of a nuclear operator `T : NuclearOperator 𝕜 E E` under the
approximation property `hAP : HasApproximationProperty 𝕜 E`. -/
noncomputable def approxTrace (hAP : HasApproximationProperty 𝕜 E)
    (T : NuclearOperator 𝕜 E E) : 𝕜 :=
  traceCLM hAP T

@[simp]
theorem traceCLM_apply (hAP : HasApproximationProperty 𝕜 E) (T : NuclearOperator 𝕜 E E) :
    traceCLM hAP T = approxTrace hAP T := rfl

/-- The nuclear trace functional has operator norm at most `1`. -/
theorem norm_traceCLM_le (hAP : HasApproximationProperty 𝕜 E) :
    ‖traceCLM hAP‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖CompletedProjectiveTensor.trace 𝕜 E‖ *
          ‖(tensorEquiv hAP).toContinuousLinearEquiv.toContinuousLinearMap‖
      ≤ 1 * 1 := mul_le_mul CompletedProjectiveTensor.norm_trace_le
        (tensorEquiv hAP).toLinearIsometry.norm_toContinuousLinearMap_le
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The nuclear trace of a rank-one operator `x ↦ f x • y` equals `f y`. -/
@[simp]
theorem approxTrace_smulRight (hAP : HasApproximationProperty 𝕜 E) (f : StrongDual 𝕜 E) (y : E) :
    approxTrace hAP (smulRight f y) = f y := by
  simp [approxTrace, traceCLM]

/-- **Series formula for the nuclear trace under the Approximation Property.** For any family
`f : ι → StrongDual 𝕜 E`, `y : ι → E` with `Summable (fun i ↦ ‖f i‖ * ‖y i‖)` representing `T`
pointwise via `T x = ∑' i, f i x • y i`, the scalar series `∑' i, f i (y i)` converges to
`NuclearOperator.approxTrace hAP T`. -/
theorem hasSum_trace_of_hasSum (hAP : HasApproximationProperty 𝕜 E) {ι : Type*}
    {T : NuclearOperator 𝕜 E E} {f : ι → StrongDual 𝕜 E} {y : ι → E}
    (hfy : Summable (fun i ↦ ‖f i‖ * ‖y i‖))
    (hT : ∀ x, HasSum (fun i ↦ f i x • y i) (T.toContinuousLinearMap x)) :
    HasSum (fun i ↦ f i (y i)) (approxTrace hAP T) := by
  have hs : Summable fun i ↦ ((⟨f i ⊗ₜ y i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
      CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :=
    .of_norm_bounded hfy fun i ↦ CompletedProjectiveTensor.norm_coe_tmul_le (f i) (y i)
  let u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E :=
    ∑' i, ((⟨f i ⊗ₜ y i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
      CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E)
  have hu_op : CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E u =
      T.toContinuousLinearMap := by
    ext x
    have hx := (ContinuousLinearMap.apply 𝕜 E x ∘L
      CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E).hasSum hs.hasSum
    simp only [ContinuousLinearMap.comp_apply,
      CompletedProjectiveTensor.toContinuousLinearMap_coe_tmul,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply] at hx
    exact hx.unique (hT x)
  have hu_eq : tensorEquiv hAP T = u := (tensorEquiv_eq_iff hAP T u).2 hu_op
  have htr_u : approxTrace hAP T = CompletedProjectiveTensor.trace 𝕜 E u := by
    simp [approxTrace, traceCLM, hu_eq]
  rw [htr_u]
  exact CompletedProjectiveTensor.hasSum_trace_of_hasSum_tmul hs.hasSum

/-- **Traciality of the Banach-space nuclear trace.** Under `HasApproximationProperty 𝕜 E`,
`tr(A ∘ T) = tr(T ∘ A)` for every bounded `A : E →L[𝕜] E` and nuclear `T : NuclearOperator 𝕜 E E`.
-/
theorem trace_comp_comm (hAP : HasApproximationProperty 𝕜 E)
    (A : E →L[𝕜] E) (T : NuclearOperator 𝕜 E E) :
    approxTrace hAP (mk' (comp_left_mem_nuclearOperators A T.toContinuousLinearMap_mem)) =
      approxTrace hAP (mk' (comp_right_mem_nuclearOperators T.toContinuousLinearMap_mem A)) := by
  obtain ⟨f, y, hfy, hT⟩ := mem_nuclearOperators_iff_exists_hasSum.1 T.toContinuousLinearMap_mem
  have hAy : Summable (fun n ↦ ‖f n‖ * ‖A (y n)‖) := by
    refine (hfy.mul_left ‖A‖).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    calc ‖f n‖ * ‖A (y n)‖ ≤ ‖f n‖ * (‖A‖ * ‖y n‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm (y n)) (norm_nonneg _)
      _ = ‖A‖ * (‖f n‖ * ‖y n‖) := by ring
  have hAT : ∀ x, HasSum (fun n ↦ f n x • A (y n))
      ((mk' (comp_left_mem_nuclearOperators A T.toContinuousLinearMap_mem)).toContinuousLinearMap
        x) := fun x ↦ by
    rw [toContinuousLinearMap_mk', ContinuousLinearMap.comp_apply]
    simpa only [map_smul] using A.hasSum (hT x)
  have hfA : Summable (fun n ↦ ‖(f n).comp A‖ * ‖y n‖) := by
    refine (hfy.mul_left ‖A‖).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    calc ‖(f n).comp A‖ * ‖y n‖ ≤ (‖f n‖ * ‖A‖) * ‖y n‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le (f n) A) (norm_nonneg _)
      _ = ‖A‖ * (‖f n‖ * ‖y n‖) := by ring
  have hTA : ∀ x, HasSum (fun n ↦ ((f n).comp A) x • y n)
      ((mk' (comp_right_mem_nuclearOperators T.toContinuousLinearMap_mem A)).toContinuousLinearMap
        x) := fun x ↦ by
    rw [toContinuousLinearMap_mk', ContinuousLinearMap.comp_apply]
    simpa only [ContinuousLinearMap.comp_apply] using hT (A x)
  have h1 := hasSum_trace_of_hasSum hAP (T := mk' (comp_left_mem_nuclearOperators A
    T.toContinuousLinearMap_mem)) hAy hAT
  have h2 := hasSum_trace_of_hasSum hAP (T := mk' (comp_right_mem_nuclearOperators
    T.toContinuousLinearMap_mem A)) hfA hTA
  exact h1.unique h2

end ApproximationTrace

end NuclearOperator

end TauCeti

namespace InnerProductSpace

/-- Every complete Hilbert space over `ℝ` or `ℂ` has the approximation property. -/
theorem hasApproximationProperty (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    TauCeti.HasApproximationProperty 𝕜 E := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact b.toUnconditionalSchauderBasis.hasBoundedApproximationProperty.hasApproximationProperty

end InnerProductSpace

namespace TauCeti

namespace NuclearOperator

/-- **Coincidence of the Banach-space nuclear trace and the Hilbert-space canonical trace.**
On a complete Hilbert space `E`, `NuclearOperator.approxTrace hAP T` equals
`T.toContinuousLinearMap.operatorTrace`. -/
theorem trace_eq_operatorTrace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (hAP : HasApproximationProperty 𝕜 E) (T : NuclearOperator 𝕜 E E) :
    approxTrace hAP T = T.toContinuousLinearMap.operatorTrace := by
  obtain ⟨f, y, hfy, hT⟩ := mem_nuclearOperators_iff_exists_hasSum.1 T.toContinuousLinearMap_mem
  have h1 : HasSum (fun n ↦ f n (y n)) (approxTrace hAP T) :=
    hasSum_trace_of_hasSum hAP hfy hT
  have hR_sum : Summable (fun n ↦ smulRight (f n) (y n)) := by
    refine .of_norm_bounded hfy fun n ↦ ?_
    rw [norm_smulRight]
  have hR_eq : (∑' n, smulRight (f n) (y n)) = T := by
    refine OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun x ↦ ?_)
    have hclm := (OperatorGauge.Carrier.toContinuousLinearMapL (nuclearGauge 𝕜 E E)).hasSum
      hR_sum.hasSum
    have hx := (ContinuousLinearMap.apply 𝕜 E x).hasSum hclm
    have hx' : HasSum (fun n ↦ f n x • y n)
        ((∑' n, smulRight (f n) (y n)).toContinuousLinearMap x) := by
      simpa only [OperatorGauge.Carrier.toContinuousLinearMapL_apply,
        ContinuousLinearMap.apply_apply, toContinuousLinearMap_smulRight,
        ContinuousLinearMap.smulRight_apply] using hx
    exact hx'.unique (hT x)
  have hR_hasSum : HasSum (fun n ↦ smulRight (f n) (y n)) T := hR_eq ▸ hR_sum.hasSum
  let Φ : NuclearOperator 𝕜 E E →L[𝕜] 𝕜 :=
    (traceClassTraceCLM 𝕜 E).comp
      (traceClassEquiv 𝕜 E E).toContinuousLinearEquiv.toContinuousLinearMap
  have h2 : HasSum (fun n ↦ Φ (smulRight (f n) (y n))) (Φ T) := Φ.hasSum hR_hasSum
  have hΦ_apply (S : NuclearOperator 𝕜 E E) : Φ S = S.toContinuousLinearMap.operatorTrace := by
    simp [Φ]
  have hterm : ∀ n, Φ (smulRight (f n) (y n)) = f n (y n) := fun n ↦ by
    rw [hΦ_apply, toContinuousLinearMap_smulRight]
    let u : E := (InnerProductSpace.toDual 𝕜 E).symm (f n)
    have hfn : f n = innerSL 𝕜 u := by
      ext x
      simp [u, InnerProductSpace.toDual_symm_apply]
    rw [hfn]
    change (InnerProductSpace.rankOne 𝕜 (y n) u).operatorTrace = ⟪u, y n⟫_𝕜
    exact ContinuousLinearMap.operatorTrace_rankOne (y n) u
  simp_rw [hterm, hΦ_apply] at h2
  exact h1.unique h2

end NuclearOperator

end TauCeti

/-! ### Section 3: Banach-space Schauder-basis trace theorems (Litvinov) -/

section SchauderBasisTrace

variable {𝕜 E β : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem sum_coord_apply_eq_tsum_proj {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 E L) {T : E →L[𝕜] E}
    {f : ℕ → StrongDual 𝕜 E} {y : ℕ → E}
    (hT : ∀ x, HasSum (fun k ↦ f k x • y k) (T x)) (A : Finset β) :
    ∑ i ∈ A, b.coord i (T (b i)) = ∑' k, f k (b.proj A (y k)) := by
  have hsum_k (i : β) : HasSum (fun k ↦ f k (b i) * b.coord i (y k)) (b.coord i (T (b i))) := by
    have h := (b.coord i).hasSum (hT (b i))
    simpa only [map_smul, smul_eq_mul] using h
  have hsum_all : HasSum (fun k ↦ ∑ i ∈ A, f k (b i) * b.coord i (y k))
      (∑ i ∈ A, b.coord i (T (b i))) :=
    hasSum_sum fun i _ ↦ hsum_k i
  have hrew : (fun k ↦ ∑ i ∈ A, f k (b i) * b.coord i (y k)) =
      fun k ↦ f k (b.proj A (y k)) := by
    ext k
    rw [GeneralSchauderBasis.proj_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hrew] at hsum_all
  exact hsum_all.tsum_eq.symm

/-- **Schauder-basis trace formula (Litvinov [Lit-II, §4, Cor. 2]).** For any classical Schauder
basis `b` of a Banach space `E` and any nuclear operator `T : TauCeti.NuclearOperator 𝕜 E E`, the
diagonal series `∑ n, b.coord n (T (b n))` converges conditionally to the canonical nuclear trace
`TauCeti.NuclearOperator.approxTrace b.hasBoundedApproximationProperty.hasApproximationProperty T`.
-/
theorem SchauderBasis.hasSum_coord_apply_eq_nuclearTrace [CompleteSpace E]
    (b : SchauderBasis 𝕜 E) (T : TauCeti.NuclearOperator 𝕜 E E) :
    HasSum (fun n ↦ b.coord n (T.toContinuousLinearMap (b n)))
      (TauCeti.NuclearOperator.approxTrace
        b.hasBoundedApproximationProperty.hasApproximationProperty T)
      (SummationFilter.conditional ℕ) := by
  have hAP := b.hasBoundedApproximationProperty.hasApproximationProperty
  obtain ⟨f, y, hfy, hT⟩ :=
    TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 T.toContinuousLinearMap_mem
  have htr : (∑' k, f k (y k)) = TauCeti.NuclearOperator.approxTrace hAP T :=
    (TauCeti.NuclearOperator.hasSum_trace_of_hasSum hAP hfy hT).tsum_eq
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff, ← htr]
  have hfun : (fun n ↦ ∑ i ∈ Finset.range n, b.coord i (T.toContinuousLinearMap (b i))) =
      fun n ↦ ∑' k, f k (b.proj n (y k)) := by
    ext n
    exact sum_coord_apply_eq_tsum_proj b hT (Finset.range n)
  change Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b.coord i (T.toContinuousLinearMap (b i)))
    atTop (𝓝 (∑' k, f k (y k)))
  rw [hfun]
  let C : ℝ := (b.nnNormProjBound : ℝ)
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ C * (‖f k‖ * ‖y k‖))
    (hfy.mul_left C)
    (fun k ↦ ((f k).continuous.tendsto (y k)).comp (b.tendsto_proj (y k)))
    (Eventually.of_forall fun n k ↦ ?_)
  calc ‖f k (b.proj n (y k))‖ ≤ ‖f k‖ * ‖b.proj n (y k)‖ := (f k).le_opNorm _
    _ ≤ ‖f k‖ * (‖b.proj n‖ * ‖y k‖) :=
      mul_le_mul_of_nonneg_left ((b.proj n).le_opNorm (y k)) (norm_nonneg _)
    _ ≤ ‖f k‖ * (C * ‖y k‖) := by
      gcongr; exact b.norm_proj_le_nnNormProjBound n
    _ = C * (‖f k‖ * ‖y k‖) := by ring

/-- **Unconditional Schauder-basis trace formula.** For any unconditional Schauder basis `b` of a
Banach space `E` and any nuclear operator `T : TauCeti.NuclearOperator 𝕜 E E`, the diagonal series
`∑' i, b.coord i (T (b i))` converges unconditionally to the canonical nuclear trace. -/
theorem UnconditionalSchauderBasis.hasSum_coord_apply_eq_nuclearTrace [CompleteSpace E]
    (b : UnconditionalSchauderBasis β 𝕜 E) (T : TauCeti.NuclearOperator 𝕜 E E) :
    HasSum (fun i ↦ b.coord i (T.toContinuousLinearMap (b i)))
      (TauCeti.NuclearOperator.approxTrace
        b.hasBoundedApproximationProperty.hasApproximationProperty T) := by
  have hAP := b.hasBoundedApproximationProperty.hasApproximationProperty
  obtain ⟨f, y, hfy, hT⟩ :=
    TauCeti.mem_nuclearOperators_iff_exists_hasSum.1 T.toContinuousLinearMap_mem
  have htr : (∑' k, f k (y k)) = TauCeti.NuclearOperator.approxTrace hAP T :=
    (TauCeti.NuclearOperator.hasSum_trace_of_hasSum hAP hfy hT).tsum_eq
  rw [HasSum, ← htr]
  have hfun : (fun A : Finset β ↦ ∑ i ∈ A, b.coord i (T.toContinuousLinearMap (b i))) =
      fun A : Finset β ↦ ∑' k, f k (b.proj A (y k)) := by
    ext A
    exact sum_coord_apply_eq_tsum_proj b hT A
  change Tendsto (fun A : Finset β ↦ ∑ i ∈ A, b.coord i (T.toContinuousLinearMap (b i)))
    atTop (𝓝 (∑' k, f k (y k)))
  rw [hfun]
  let C : ℝ := (b.nnNormProjBound : ℝ)
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ C * (‖f k‖ * ‖y k‖))
    (hfy.mul_left C)
    (fun k ↦ ((f k).continuous.tendsto (y k)).comp (b.tendsto_proj (y k)))
    (Eventually.of_forall fun A k ↦ ?_)
  calc ‖f k (b.proj A (y k))‖ ≤ ‖f k‖ * ‖b.proj A (y k)‖ := (f k).le_opNorm _
    _ ≤ ‖f k‖ * (‖b.proj A‖ * ‖y k‖) :=
      mul_le_mul_of_nonneg_left ((b.proj A).le_opNorm (y k)) (norm_nonneg _)
    _ ≤ ‖f k‖ * (C * ‖y k‖) := by
      gcongr; exact b.norm_proj_le_nnNormProjBound A
    _ = C * (‖f k‖ * ‖y k‖) := by ring

end SchauderBasisTrace

/-! ### Section 4: Locally convex nuclear operators and equicontinuous basis trace formula -/

namespace LocallyConvex

section NuclearRepresentation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A nuclear representation `T x = ∑' n, a n • f n x • y n` of a continuous linear operator
`T : E →L[𝕜] F` between locally convex spaces, where `a ∈ ℓ¹(ℕ, 𝕜)`, `(f n)` is an equicontinuous
sequence in `StrongDual 𝕜 E` dominated by a continuous seminorm on `E`, and `{y n}` is von Neumann
bounded in `F`. -/
def IsNuclearRep (T : E →L[𝕜] F) (a : ℕ → 𝕜) (f : ℕ → StrongDual 𝕜 E) (y : ℕ → F) : Prop :=
  Summable (fun n ↦ ‖a n‖) ∧
    (∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ n x, ‖f n x‖ ≤ p x) ∧
    Bornology.IsVonNBounded 𝕜 (Set.range y) ∧
    ∀ x, HasSum (fun n ↦ a n • f n x • y n) (T x)

/-- A continuous linear map `T : E →L[𝕜] F` between locally convex spaces is **nuclear** if it
admits a nuclear representation `IsNuclearRep T a f y`. -/
def IsNuclearOperator (T : E →L[𝕜] F) : Prop :=
  ∃ (a : ℕ → 𝕜) (f : ℕ → StrongDual 𝕜 E) (y : ℕ → F), IsNuclearRep T a f y

private theorem exists_bound_seminorm_of_isVonNBounded [PolynormableSpace 𝕜 E]
    {s : Set E} (hs : Bornology.IsVonNBounded 𝕜 s)
    {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, p x ≤ M := by
  have hws := PolynormableSpace.withSeminorms 𝕜 E
  obtain ⟨r, hr, hbound⟩ := (hws.isVonNBounded_iff_seminorm_bounded.1 hs) ⟨p, hp⟩
  exact ⟨r, hr.le, fun x hx ↦ (hbound x hx).le⟩

/-- For a nuclear endomorphism `T : E →L[𝕜] E` of a locally convex space with nuclear
representation `(a, f, y)`, the diagonal scalar series `n ↦ ‖a n * f n (y n)‖` is summable. -/
theorem IsNuclearRep.summable_diag [PolynormableSpace 𝕜 E] {T : E →L[𝕜] E}
    {a : ℕ → 𝕜} {f : ℕ → StrongDual 𝕜 E} {y : ℕ → E}
    (hrep : IsNuclearRep T a f y) :
    Summable (fun n ↦ ‖a n * f n (y n)‖) := by
  obtain ⟨ha, ⟨p, hp, hf⟩, hy, -⟩ := hrep
  obtain ⟨M, hM, hpy⟩ := exists_bound_seminorm_of_isVonNBounded hy hp
  refine (ha.mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hf n (y n)).trans (hpy (y n) ⟨n, rfl⟩)) (norm_nonneg _)

/-- **Locally convex trace formula along equicontinuous Schauder projections.**
Let `E` be a polynormable locally convex space (`[PolynormableSpace 𝕜 E]`), let
`T : E →L[𝕜] E` have nuclear representation `(a, f, y)`, and let `(b, c)` be a family of vectors
`b : ι → E` and continuous functionals `c : ι → StrongDual 𝕜 E` whose finite projections
`P A x = ∑ i ∈ A, c i x • b i` converge pointwise to `x` along a filter `l : Filter (Finset ι)`
and are equicontinuous on `E` (every continuous seminorm `p` on `E` is uniformly dominated on
`{P A}` by `C * q` for some continuous seminorm `q` and `C ≥ 0`). Then
`∑ i ∈ A, c i (T (b i)) → ∑' n, a n * f n (y n)` along `l`. -/
theorem IsNuclearRep.tendsto_sum_coord_apply [PolynormableSpace 𝕜 E] {ι : Type*}
    {T : E →L[𝕜] E} {a : ℕ → 𝕜} {f : ℕ → StrongDual 𝕜 E} {y : ℕ → E}
    (hrep : IsNuclearRep T a f y)
    {b : ι → E} {c : ι → StrongDual 𝕜 E} {l : Filter (Finset ι)}
    (hconv : ∀ x : E, Tendsto (fun A : Finset ι ↦ ∑ i ∈ A, c i x • b i) l (𝓝 x))
    (hequi : ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ (q : Seminorm 𝕜 E) (C : ℝ), Continuous q ∧ 0 ≤ C ∧
        ∀ (A : Finset ι) (x : E), p (∑ i ∈ A, c i x • b i) ≤ C * q x) :
    Tendsto (fun A : Finset ι ↦ ∑ i ∈ A, c i (T (b i))) l (𝓝 (∑' n, a n * f n (y n))) := by
  obtain ⟨ha, ⟨p, hp, hf⟩, hy, hT⟩ := hrep
  obtain ⟨q, C, hq, hC, hP⟩ := hequi p hp
  obtain ⟨M, hM, hqy⟩ := exists_bound_seminorm_of_isVonNBounded hy hq
  have hfun : (fun A : Finset ι ↦ ∑ i ∈ A, c i (T (b i))) =
      fun A : Finset ι ↦ ∑' n, a n * f n (∑ i ∈ A, c i (y n) • b i) := by
    ext A
    have hsum_i (i : ι) :
        HasSum (fun n ↦ a n * f n (b i) * c i (y n)) (c i (T (b i))) := by
      have h := (c i).hasSum (hT (b i))
      simpa only [map_smul, smul_eq_mul, mul_assoc] using h
    have hsum_A :
        HasSum (fun n ↦ ∑ i ∈ A, a n * f n (b i) * c i (y n)) (∑ i ∈ A, c i (T (b i))) :=
      hasSum_sum fun i _ ↦ hsum_i i
    have hrew : (fun n ↦ ∑ i ∈ A, a n * f n (b i) * c i (y n)) =
        fun n ↦ a n * f n (∑ i ∈ A, c i (y n) • b i) := by
      ext n
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    rw [hrew] at hsum_A
    exact hsum_A.tsum_eq.symm
  rw [hfun]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ (C * M) * ‖a n‖)
    (ha.mul_left (C * M))
    (fun n ↦ tendsto_const_nhds.mul (((f n).continuous.tendsto (y n)).comp (hconv (y n))))
    (Eventually.of_forall fun A n ↦ ?_)
  rw [norm_mul]
  calc ‖a n‖ * ‖f n (∑ i ∈ A, c i (y n) • b i)‖
      ≤ ‖a n‖ * p (∑ i ∈ A, c i (y n) • b i) :=
        mul_le_mul_of_nonneg_left (hf n _) (norm_nonneg _)
    _ ≤ ‖a n‖ * (C * q (y n)) :=
        mul_le_mul_of_nonneg_left (hP A (y n)) (norm_nonneg _)
    _ ≤ ‖a n‖ * (C * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hqy (y n) ⟨n, rfl⟩) hC) (norm_nonneg _)
    _ = (C * M) * ‖a n‖ := mul_comm _ _

/-- **Representation independence of the locally convex nuclear trace.** If `E` admits an
equicontinuous net of pointwise-convergent finite-rank projections along a nontrivial filter `l`,
then any two nuclear representations `(a₁, f₁, y₁)` and `(a₂, f₂, y₂)` of the same operator
`T : E →L[𝕜] E` yield the same nuclear trace `∑' n, a₁ n * f₁ n (y₁ n) = ∑' n, a₂ n * f₂ n (y₂ n)`.
-/
theorem IsNuclearRep.tsum_diag_eq_of_equicontinuous_projections
    [PolynormableSpace 𝕜 E] {ι : Type*}
    {T : E →L[𝕜] E}
    {a₁ a₂ : ℕ → 𝕜} {f₁ f₂ : ℕ → StrongDual 𝕜 E} {y₁ y₂ : ℕ → E}
    (hrep₁ : IsNuclearRep T a₁ f₁ y₁) (hrep₂ : IsNuclearRep T a₂ f₂ y₂)
    {b : ι → E} {c : ι → StrongDual 𝕜 E} {l : Filter (Finset ι)} [l.NeBot]
    (hconv : ∀ x : E, Tendsto (fun A : Finset ι ↦ ∑ i ∈ A, c i x • b i) l (𝓝 x))
    (hequi : ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ (q : Seminorm 𝕜 E) (C : ℝ), Continuous q ∧ 0 ≤ C ∧
        ∀ (A : Finset ι) (x : E), p (∑ i ∈ A, c i x • b i) ≤ C * q x) :
    (∑' n, a₁ n * f₁ n (y₁ n)) = ∑' n, a₂ n * f₂ n (y₂ n) :=
  tendsto_nhds_unique
    (hrep₁.tendsto_sum_coord_apply hconv hequi)
    (hrep₂.tendsto_sum_coord_apply hconv hequi)

end NuclearRepresentation

end LocallyConvex

/-! ### Section 5: Concrete non-vacuity witness on `ℓ²(ℕ, ℂ)` -/

namespace TauCeti

section DyadicWitness

private theorem dyadicNNSeq_antitone : Antitone (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

/-- The concrete dyadic diagonal operator `D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` acting by
`D x n = (1 / 2 : ℂ) ^ n * x n`. -/
noncomputable def dyadicDiagonalL2 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ
    (show Antitone (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) from
      fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h))

@[simp]
theorem dyadicDiagonalL2_apply (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    dyadicDiagonalL2 x n = (1 / 2 : ℂ) ^ n * x n := by
  have hanti : Antitone (fun k : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ k) := dyadicNNSeq_antitone
  change (lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hanti) x) n = (1 / 2 : ℂ) ^ n * x n
  rw [lp.diagonalCLM_apply, lp.ofAntitone_apply]
  push_cast
  simp [one_div]

/-- The dyadic diagonal operator on `ℓ²(ℕ, ℂ)` is trace-class and projectively nuclear. -/
theorem dyadicDiagonalL2_mem_nuclearOperators :
    dyadicDiagonalL2 ∈ nuclearOperators ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) := by
  rw [mem_nuclearOperators_iff_summable_singularValue, ← NNReal.summable_coe]
  have hsing : ∀ n : ℕ, (dyadicDiagonalL2.singularValue n : ℝ) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hanti : Antitone (fun k : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ k) := dyadicNNSeq_antitone
    change ((lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hanti)).singularValue n : ℝ) =
      (1 / 2 : ℝ) ^ n
    rw [lp.singularValue_diagonalCLM_ofAntitone hanti n]
    simp [one_div]
  simp_rw [hsing]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Non-vacuity witness: the dyadic diagonal operator `D` on `ℓ²(ℕ, ℂ)` has `operatorTrace`,
`NuclearOperator.approxTrace`, and conditional Schauder-basis trace all equal to `2`. -/
theorem dyadicDiagonalL2_trace_eq_two :
    let hAP : HasApproximationProperty ℂ ℓ^2(ℕ, ℂ) :=
      InnerProductSpace.hasApproximationProperty ℂ ℓ^2(ℕ, ℂ)
    let T : NuclearOperator ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) :=
      NuclearOperator.mk' dyadicDiagonalL2_mem_nuclearOperators
    let b : SchauderBasis ℂ ℓ^2(ℕ, ℂ) :=
      (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ^2(ℕ, ℂ))).toSchauderBasis
    dyadicDiagonalL2.operatorTrace = 2 ∧
      NuclearOperator.approxTrace hAP T = 2 ∧
      HasSum (fun n ↦ b.coord n (T.toContinuousLinearMap (b n))) (2 : ℂ)
        (SummationFilter.conditional ℕ) := by
  intro hAP T b
  let bH : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ^2(ℕ, ℂ))
  have hmem : dyadicDiagonalL2 ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule :=
    mem_nuclearOperators_iff_mem_traceClass.1 dyadicDiagonalL2_mem_nuclearOperators
  have hdiag (n : ℕ) : ⟪bH n, dyadicDiagonalL2 (bH n)⟫_ℂ = (1 / 2 : ℂ) ^ n := by
    have hbHn : bH n = lp.single 2 n (1 : ℂ) := (bH.repr_symm_single n).symm
    rw [hbHn, lp.inner_single_left]
    simp [dyadicDiagonalL2_apply]
  have hgeo : HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) (2 : ℂ) := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℂ)) (by norm_num)
    convert h using 1
    norm_num
  have htr_op : dyadicDiagonalL2.operatorTrace = 2 := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem bH]
    simp_rw [hdiag]
    exact hgeo.tsum_eq
  have hT_eq : T.toContinuousLinearMap = dyadicDiagonalL2 :=
    NuclearOperator.toContinuousLinearMap_mk' dyadicDiagonalL2_mem_nuclearOperators
  have htr_nuc : NuclearOperator.approxTrace hAP T = 2 := by
    rw [NuclearOperator.trace_eq_operatorTrace hAP T, hT_eq]
    exact htr_op
  have htr_schauder :
      HasSum (fun n ↦ b.coord n (T.toContinuousLinearMap (b n))) (2 : ℂ)
        (SummationFilter.conditional ℕ) := by
    have hsb := b.hasSum_coord_apply_eq_nuclearTrace T
    have htr_b : NuclearOperator.approxTrace
        b.hasBoundedApproximationProperty.hasApproximationProperty T = 2 := by
      rw [NuclearOperator.trace_eq_operatorTrace _ T, hT_eq, htr_op]
    rwa [htr_b] at hsb
  exact ⟨htr_op, htr_nuc, htr_schauder⟩

end DyadicWitness

end TauCeti
