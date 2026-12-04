/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.OperatorIdeal.Family.Modulus

import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Trace Norm, Modulus Diagonal Formula, and Basis Independence of Positive Diagonal Sums

This module defines the real-valued trace norm `ContinuousLinearMap.traceNorm` as the real part
`T.nuclearENorm.toReal` of the singular-value nuclear gauge, proves the unconditional extended
diagonal formula `A.nuclearENorm = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜)` for every
positive bounded operator `A` (and hence for the modulus `|T| = T.modulus` of any bounded operator
`T` between complete Hilbert spaces), and establishes the trace-class membership characterizations,
countable support of diagonal entries, and basis independence of diagonal sums for trace-class
operators, positive trace-class operators, and moduli. It also records a two-dimensional
counterexample showing that the absolute diagonal sum `∑' i, ‖⟪b i, T (b i)⟫_𝕜‖` is not
basis-independent for general (non-positive) self-adjoint trace-class operators.

## Main declarations

- `ContinuousLinearMap.traceNorm`, `ContinuousLinearMap.traceNorm_def`,
  `ContinuousLinearMap.traceNorm_nonneg`, `ContinuousLinearMap.traceNorm_zero`,
  `ContinuousLinearMap.traceNorm_neg`, `ContinuousLinearMap.traceNorm_smul`,
  `ContinuousLinearMap.traceNorm_smulRight`, `ContinuousLinearMap.traceNorm_rankOne`,
  `ContinuousLinearMap.traceNorm_adjoint`, `ContinuousLinearMap.traceNorm_modulus`,
  `ContinuousLinearMap.ofReal_traceNorm`,
  `ContinuousLinearMap.ofReal_traceNorm_of_mem_traceClass`: the real-valued trace norm and its
  basic algebraic, rank-one, adjoint, and modulus identities.
- `ContinuousLinearMap.nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive`,
  `ContinuousLinearMap.nuclearENorm_eq_tsum_enorm_inner_of_isPositive`,
  `ContinuousLinearMap.nuclearENorm_eq_tsum_ofReal_re_inner_modulus`,
  `ContinuousLinearMap.nuclearENorm_eq_tsum_enorm_inner_modulus`: exact unconditional diagonal
  formulas in `ℝ≥0∞` for positive operators and for the modulus `T.modulus` in any Hilbert basis.
- `ContinuousLinearMap.countable_support_inner_apply_of_mem_traceClass`,
  `ContinuousLinearMap.tsum_inner_apply_eq_of_mem_traceClass`: countable support of the diagonal
  entries and basis independence of `∑' i, ⟪b i, T (b i)⟫_𝕜` for trace-class endomorphisms.
- `ContinuousLinearMap.mem_traceClass_iff_summable_re_inner_modulus`,
  `ContinuousLinearMap.mem_traceClass_iff_summable_norm_inner_modulus`,
  `ContinuousLinearMap.mem_nuclearOperators_iff_summable_re_inner_modulus`,
  `ContinuousLinearMap.traceNorm_eq_tsum_re_inner_modulus`,
  `ContinuousLinearMap.traceNorm_eq_tsum_norm_inner_modulus`,
  `ContinuousLinearMap.ofReal_traceNorm_eq_tsum_inner_modulus`,
  `ContinuousLinearMap.ofReal_traceNorm_eq_operatorTrace_modulus`: characterization of trace-class
  and nuclear operators via summability of `⟪b i, T.modulus (b i)⟫_𝕜` and exact real and scalar
  trace-norm formulas.
- `ContinuousLinearMap.tsum_norm_inner_of_isPositive_eq`,
  `ContinuousLinearMap.tsum_re_inner_of_isPositive_eq`,
  `ContinuousLinearMap.tsum_re_inner_modulus_eq`,
  `ContinuousLinearMap.tsum_norm_inner_modulus_eq`: basis independence of the diagonal sums for
  positive trace-class operators and for moduli of trace-class operators.
- `ContinuousLinearMap.exists_not_tsum_norm_inner_basis_indep`: two-dimensional counterexample
  showing that `∑' i, ‖⟪b i, T (b i)⟫_𝕜‖` depends on the choice of Hilbert basis `b` for a
  general trace-class operator `T`.

## References

- F. Treves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 47–48.
- B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2–3.
-/

public section

open InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ContinuousLinearMap

/-! ### Real-valued trace norm -/

section TraceNormBasic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The real-valued trace norm `‖T‖₁ = T.nuclearENorm.toReal` of a bounded linear operator
`T : E →L[𝕜] F`. For operators with infinite nuclear gauge, `ENNReal.toReal` totalizes this value
to `0`; combine with `T.nuclearENorm ≠ ∞` (or trace-class membership) to recover `T.nuclearENorm`
via `ContinuousLinearMap.ofReal_traceNorm`. -/
noncomputable def traceNorm (T : E →L[𝕜] F) : ℝ :=
  T.nuclearENorm.toReal

/-- Definitional unfolding of `ContinuousLinearMap.traceNorm`. -/
theorem traceNorm_def (T : E →L[𝕜] F) : T.traceNorm = T.nuclearENorm.toReal :=
  (rfl)

/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ T.traceNorm :=
  ENNReal.toReal_nonneg

@[simp]
theorem traceNorm_zero : (0 : E →L[𝕜] F).traceNorm = 0 := by
  rw [traceNorm_def, nuclearENorm_zero, ENNReal.toReal_zero]

@[simp]
theorem traceNorm_neg (T : E →L[𝕜] F) : (-T).traceNorm = T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, nuclearENorm_neg]

@[simp]
theorem traceNorm_smul (c : 𝕜) (T : E →L[𝕜] F) : (c • T).traceNorm = ‖c‖ * T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, nuclearENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

@[simp]
theorem traceNorm_smulRight (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).traceNorm = ‖f‖ * ‖y‖ := by
  rw [traceNorm_def, nuclearENorm_smulRight, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- Recovering the extended nuclear gauge from `traceNorm` when the nuclear gauge is finite. -/
theorem ofReal_traceNorm {T : E →L[𝕜] F} (hT : T.nuclearENorm ≠ ∞) :
    ENNReal.ofReal T.traceNorm = T.nuclearENorm :=
  ENNReal.ofReal_toReal hT

end TraceNormBasic

section TraceNormInner

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

@[simp]
theorem traceNorm_rankOne (v : F) (u : E) : (rankOne 𝕜 v u).traceNorm = ‖v‖ * ‖u‖ := by
  rw [traceNorm_def, nuclearENorm_rankOne, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

@[simp]
theorem traceNorm_adjoint [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) :
    (adjoint T).traceNorm = T.traceNorm := by
  rw [traceNorm_def, traceNorm_def, nuclearENorm_adjoint]

/-- Recovering the extended nuclear gauge from `traceNorm` for a trace-class operator. -/
theorem ofReal_traceNorm_of_mem_traceClass [CompleteSpace E] [CompleteSpace F] {T : E →L[𝕜] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule) :
    ENNReal.ofReal T.traceNorm = T.nuclearENorm := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] at hT
  exact ofReal_traceNorm hT

end TraceNormInner

section TraceNormModulus

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {E F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp]
theorem traceNorm_modulus (T : E →L[𝕜] F) : T.modulus.traceNorm = T.traceNorm := by
  have h := TauCeti.OperatorIdealFamily.gauge_modulus
    (TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜) T
  rw [TauCeti.OperatorIdealFamily.gauge_traceClass,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at h
  rw [traceNorm_def, traceNorm_def, h]

end TraceNormModulus

/-! ### Unconditional diagonal formula for positive operators and moduli -/

section DiagonalFormula

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem inner_eq_ofReal_re_of_isPositive {A : H →L[𝕜] H} (hA : A.IsPositive) (x : H) :
    ⟪x, A x⟫_𝕜 = ((RCLike.re ⟪x, A x⟫_𝕜 : ℝ) : 𝕜) := by
  have hconj : starRingEnd 𝕜 ⟪x, A x⟫_𝕜 = ⟪x, A x⟫_𝕜 := by
    rw [inner_conj_symm]
    exact hA.isSymmetric x x
  exact (RCLike.conj_eq_iff_re.mp hconj).symm

private theorem norm_inner_eq_re_inner_of_isPositive {A : H →L[𝕜] H} (hA : A.IsPositive) (x : H) :
    ‖⟪x, A x⟫_𝕜‖ = RCLike.re ⟪x, A x⟫_𝕜 := by
  nth_rw 1 [inner_eq_ofReal_re_of_isPositive hA x]
  rw [RCLike.norm_ofReal, abs_of_nonneg (hA.re_inner_nonneg_right x)]

private theorem enorm_inner_eq_ofReal_re_of_isPositive {A : H →L[𝕜] H} (hA : A.IsPositive)
    (x : H) : ‖⟪x, A x⟫_𝕜‖ₑ = ENNReal.ofReal (RCLike.re ⟪x, A x⟫_𝕜) := by
  rw [← ofReal_norm, norm_inner_eq_re_inner_of_isPositive hA x]

variable [CompleteSpace H]

private theorem nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive_aux
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {ι : Type*} {A : H →L[𝕜] H}
    (hA : A.IsPositive) (b : HilbertBasis ι 𝕜 H) :
    A.nuclearENorm = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜) := by
  let S : H →L[𝕜] H := CFC.sqrt A
  have hS_pos : S.IsPositive := nonneg_iff_isPositive.1 (CFC.sqrt_nonneg A)
  have hS_adj : adjoint S = S := hS_pos.isSelfAdjoint.adjoint_eq
  have hS_sq : S ∘L S = A := CFC.sqrt_mul_sqrt_self A (nonneg_iff_isPositive.2 hA)
  have hnorm_sq (i : ι) : ‖S (b i)‖ ^ 2 = RCLike.re ⟪b i, A (b i)⟫_𝕜 := by
    have hinner : ⟪S (b i), S (b i)⟫_𝕜 = ⟪b i, A (b i)⟫_𝕜 := by
      rw [← adjoint_inner_right, hS_adj, ← comp_apply, hS_sq]
    rw [← hinner, inner_self_eq_norm_sq]
  have hhs_eq : S.hilbertSchmidtEnergy b = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜) := by
    rw [hilbertSchmidtEnergy_def]
    refine tsum_congr fun i ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm_sq i]
  by_cases hfin : A.nuclearENorm = ∞
  · rw [hfin, ← hhs_eq]
    symm
    by_contra hne
    have hS_hs : S.IsHilbertSchmidt := (S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).2 hne
    have hlt : A.nuclearENorm < ∞ := hS_sq ▸ hS_hs.nuclearENorm_comp_lt_top hS_hs
    exact hlt.ne hfin
  · have hA_tc : A ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top]
      exact hfin
    have hsum_diag : Summable fun i ↦ ⟪b i, A (b i)⟫_𝕜 :=
      hasSummableDiagonalTrace_of_mem_traceClass hA_tc b
    have hsum_re : Summable fun i ↦ RCLike.re ⟪b i, A (b i)⟫_𝕜 :=
      RCLike.reCLM.summable hsum_diag
    rw [nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hA hA_tc,
      ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hA_tc b]
    change ENNReal.ofReal (RCLike.reCLM (∑' i, ⟪b i, A (b i)⟫_𝕜)) =
      ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜)
    rw [RCLike.reCLM.map_tsum hsum_diag]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hA.re_inner_nonneg_right (b i)) hsum_re

/-- **Unconditional diagonal formula for the nuclear gauge of a positive operator.** For every
positive bounded endomorphism `A : H →L[𝕜] H` on a complete Hilbert space `H` and every Hilbert
basis `b` of `H`,
`A.nuclearENorm = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜)` in `ℝ≥0∞`, valid both when
`A` is trace-class and when `A.nuclearENorm = ∞`. -/
theorem nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive {ι : Type*} {A : H →L[𝕜] H}
    (hA : A.IsPositive) (b : HilbertBasis ι 𝕜 H) :
    A.nuclearENorm = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, A (b i)⟫_𝕜) :=
  @nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive_aux 𝕜 H _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower ι A hA b

/-- **Unconditional extended-norm diagonal formula for a positive operator.** For every positive
bounded endomorphism `A : H →L[𝕜] H` and every Hilbert basis `b` of `H`,
`A.nuclearENorm = ∑' i, ‖⟪b i, A (b i)⟫_𝕜‖ₑ`. -/
theorem nuclearENorm_eq_tsum_enorm_inner_of_isPositive {ι : Type*} {A : H →L[𝕜] H}
    (hA : A.IsPositive) (b : HilbertBasis ι 𝕜 H) :
    A.nuclearENorm = ∑' i, ‖⟪b i, A (b i)⟫_𝕜‖ₑ := by
  rw [nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive hA b]
  exact tsum_congr fun i ↦ (enorm_inner_eq_ofReal_re_of_isPositive hA (b i)).symm

end DiagonalFormula

section DiagonalFormulaModulus

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {E F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem nuclearENorm_modulus (T : E →L[𝕜] F) :
    T.modulus.nuclearENorm = T.nuclearENorm := by
  have h := TauCeti.OperatorIdealFamily.gauge_modulus
    (TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜) T
  rwa [TauCeti.OperatorIdealFamily.gauge_traceClass,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at h

/-- **Unconditional modulus diagonal formula for the nuclear gauge.** For every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces and every Hilbert basis `b` of `E`,
`T.nuclearENorm = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜)` in `ℝ≥0∞`. -/
theorem nuclearENorm_eq_tsum_ofReal_re_inner_modulus {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T.nuclearENorm = ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜) := by
  rw [← nuclearENorm_modulus T]
  exact nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive T.isPositive_modulus b

/-- **Unconditional extended-norm modulus diagonal formula.** For every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces and every Hilbert basis `b` of `E`,
`T.nuclearENorm = ∑' i, ‖⟪b i, T.modulus (b i)⟫_𝕜‖ₑ` in `ℝ≥0∞`. -/
theorem nuclearENorm_eq_tsum_enorm_inner_modulus {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T.nuclearENorm = ∑' i, ‖⟪b i, T.modulus (b i)⟫_𝕜‖ₑ := by
  rw [← nuclearENorm_modulus T]
  exact nuclearENorm_eq_tsum_enorm_inner_of_isPositive T.isPositive_modulus b

end DiagonalFormulaModulus

/-! ### Diagonal support, trace-class characterizations, and basis independence -/

section TraceClassBasisIndependence

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Countable diagonal support for trace-class endomorphisms.** For every trace-class
endomorphism `T : H →L[𝕜] H` and every Hilbert basis `b` of `H`, only countably many diagonal
entries `⟪b i, T (b i)⟫_𝕜` are nonzero. -/
theorem countable_support_inner_apply_of_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) :
    (Function.support fun i ↦ ⟪b i, T (b i)⟫_𝕜).Countable := by
  have hsum : Summable fun i ↦ ‖⟪b i, T (b i)⟫_𝕜‖ :=
    summable_norm_inner_apply_of_mem_traceClass hT b
  have hsupp : (Function.support fun i ↦ ⟪b i, T (b i)⟫_𝕜) =
      Function.support fun i ↦ ENNReal.ofReal ‖⟪b i, T (b i)⟫_𝕜‖ := by
    ext i
    simp [Function.mem_support]
  rw [hsupp]
  exact Summable.countable_support_ennreal hsum.tsum_ofReal_ne_top

/-- **Basis independence of the diagonal trace sum.** For every trace-class endomorphism
`T : H →L[𝕜] H` and any two Hilbert bases `b₁`, `b₂` of `H`,
`∑' i, ⟪b₁ i, T (b₁ i)⟫_𝕜 = ∑' j, ⟪b₂ j, T (b₂ j)⟫_𝕜`. -/
theorem tsum_inner_apply_eq_of_mem_traceClass {ι₁ ι₂ : Type*} {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b₁ : HilbertBasis ι₁ 𝕜 H) (b₂ : HilbertBasis ι₂ 𝕜 H) :
    (∑' i, ⟪b₁ i, T (b₁ i)⟫_𝕜) = ∑' j, ⟪b₂ j, T (b₂ j)⟫_𝕜 := by
  rw [tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b₁,
    tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b₂]

/-- **Basis independence of the real diagonal sum for positive trace-class operators.** For every
positive trace-class endomorphism `A : H →L[𝕜] H` and any two Hilbert bases `b₁`, `b₂` of `H`,
`∑' i, RCLike.re ⟪b₁ i, A (b₁ i)⟫_𝕜 = ∑' j, RCLike.re ⟪b₂ j, A (b₂ j)⟫_𝕜`. -/
theorem tsum_re_inner_of_isPositive_eq {ι₁ ι₂ : Type*} {A : H →L[𝕜] H} (hA : A.IsPositive)
    (hA_tc : A ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b₁ : HilbertBasis ι₁ 𝕜 H) (b₂ : HilbertBasis ι₂ 𝕜 H) :
    (∑' i, RCLike.re ⟪b₁ i, A (b₁ i)⟫_𝕜) = ∑' j, RCLike.re ⟪b₂ j, A (b₂ j)⟫_𝕜 := by
  have hnonneg₁ : ∀ i, 0 ≤ RCLike.re ⟪b₁ i, A (b₁ i)⟫_𝕜 := fun i ↦
    hA.re_inner_nonneg_right (b₁ i)
  have hnonneg₂ : ∀ j, 0 ≤ RCLike.re ⟪b₂ j, A (b₂ j)⟫_𝕜 := fun j ↦
    hA.re_inner_nonneg_right (b₂ j)
  have hsum₁ : Summable fun i ↦ RCLike.re ⟪b₁ i, A (b₁ i)⟫_𝕜 :=
    RCLike.reCLM.summable (hasSummableDiagonalTrace_of_mem_traceClass hA_tc b₁)
  have hsum₂ : Summable fun j ↦ RCLike.re ⟪b₂ j, A (b₂ j)⟫_𝕜 :=
    RCLike.reCLM.summable (hasSummableDiagonalTrace_of_mem_traceClass hA_tc b₂)
  have h1 : ENNReal.ofReal (∑' i, RCLike.re ⟪b₁ i, A (b₁ i)⟫_𝕜) = A.nuclearENorm := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg₁ hsum₁,
      ← nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive hA b₁]
  have h2 : ENNReal.ofReal (∑' j, RCLike.re ⟪b₂ j, A (b₂ j)⟫_𝕜) = A.nuclearENorm := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg₂ hsum₂,
      ← nuclearENorm_eq_tsum_ofReal_re_inner_of_isPositive hA b₂]
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonneg₁), h1, ← h2,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg₂)]

/-- **Basis independence of the absolute diagonal sum for positive trace-class operators.** For
every positive trace-class endomorphism `A : H →L[𝕜] H` and any two Hilbert bases `b₁`, `b₂` of
`H`, `∑' i, ‖⟪b₁ i, A (b₁ i)⟫_𝕜‖ = ∑' j, ‖⟪b₂ j, A (b₂ j)⟫_𝕜‖`. -/
theorem tsum_norm_inner_of_isPositive_eq {ι₁ ι₂ : Type*} {A : H →L[𝕜] H} (hA : A.IsPositive)
    (hA_tc : A ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b₁ : HilbertBasis ι₁ 𝕜 H) (b₂ : HilbertBasis ι₂ 𝕜 H) :
    (∑' i, ‖⟪b₁ i, A (b₁ i)⟫_𝕜‖) = ∑' j, ‖⟪b₂ j, A (b₂ j)⟫_𝕜‖ := by
  simp_rw [norm_inner_eq_re_inner_of_isPositive hA]
  exact tsum_re_inner_of_isPositive_eq hA hA_tc b₁ b₂

end TraceClassBasisIndependence

section TraceClassCharacterizations

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {E F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i, ENNReal.ofReal (f i)) ≠ ∞) : Summable f := by
  have hnn : Summable fun i ↦ (f i).toNNReal :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hne
  exact (NNReal.summable_coe.2 hnn).congr fun i ↦ Real.coe_toNNReal (f i) (hf i)

/-- **Trace-class characterization via modulus diagonal summability (real part).** A bounded
operator `T : E →L[𝕜] F` between complete Hilbert spaces is trace-class if and only if
`i ↦ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜` is summable in any Hilbert basis `b` of `E`. -/
theorem mem_traceClass_iff_summable_re_inner_modulus {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule ↔
      Summable fun i ↦ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜 := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top,
    nuclearENorm_eq_tsum_ofReal_re_inner_modulus T b]
  refine ⟨fun hne ↦ summable_of_tsum_ofReal_ne_top
    (fun i ↦ T.isPositive_modulus.re_inner_nonneg_right (b i)) hne,
    fun hsum ↦ hsum.tsum_ofReal_ne_top⟩

/-- **Trace-class characterization via modulus diagonal summability (norm).** A bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces is trace-class if and only if
`i ↦ ‖⟪b i, T.modulus (b i)⟫_𝕜‖` is summable in any Hilbert basis `b` of `E`. -/
theorem mem_traceClass_iff_summable_norm_inner_modulus {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule ↔
      Summable fun i ↦ ‖⟪b i, T.modulus (b i)⟫_𝕜‖ := by
  simp_rw [norm_inner_eq_re_inner_of_isPositive T.isPositive_modulus]
  exact mem_traceClass_iff_summable_re_inner_modulus T b

/-- **Nuclear-operator characterization via modulus diagonal summability.** A bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces belongs to `TauCeti.nuclearOperators 𝕜 E F` if
and only if `i ↦ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜` is summable in any Hilbert basis `b` of `E`.
-/
theorem mem_nuclearOperators_iff_summable_re_inner_modulus {ι : Type*} (T : E →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) :
    T ∈ TauCeti.nuclearOperators 𝕜 E F ↔
      Summable fun i ↦ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜 := by
  rw [TauCeti.mem_nuclearOperators_iff_mem_traceClass]
  exact mem_traceClass_iff_summable_re_inner_modulus T b

/-- **Real diagonal trace-norm formula (real part).** For every trace-class operator
`T : E →L[𝕜] F` and every Hilbert basis `b` of `E`,
`T.traceNorm = ∑' i, RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜`. -/
theorem traceNorm_eq_tsum_re_inner_modulus {ι : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    T.traceNorm = ∑' i, RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜 := by
  have hsum : Summable fun i ↦ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜 :=
    (mem_traceClass_iff_summable_re_inner_modulus T b).1 hT
  have hnonneg : ∀ i, 0 ≤ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜 := fun i ↦
    T.isPositive_modulus.re_inner_nonneg_right (b i)
  rw [traceNorm_def, nuclearENorm_eq_tsum_ofReal_re_inner_modulus T b,
    ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

/-- **Real diagonal trace-norm formula (norm).** For every trace-class operator `T : E →L[𝕜] F`
and every Hilbert basis `b` of `E`, `T.traceNorm = ∑' i, ‖⟪b i, T.modulus (b i)⟫_𝕜‖`. -/
theorem traceNorm_eq_tsum_norm_inner_modulus {ι : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    T.traceNorm = ∑' i, ‖⟪b i, T.modulus (b i)⟫_𝕜‖ := by
  simp_rw [norm_inner_eq_re_inner_of_isPositive T.isPositive_modulus]
  exact traceNorm_eq_tsum_re_inner_modulus hT b

/-- **Scalar diagonal trace-norm formula.** For every trace-class operator `T : E →L[𝕜] F` and
every Hilbert basis `b` of `E`, `(T.traceNorm : 𝕜) = ∑' i, ⟪b i, T.modulus (b i)⟫_𝕜`. -/
theorem ofReal_traceNorm_eq_tsum_inner_modulus {ι : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 E) :
    (T.traceNorm : 𝕜) = ∑' i, ⟪b i, T.modulus (b i)⟫_𝕜 := by
  have hsum : Summable fun i ↦ RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜 :=
    (mem_traceClass_iff_summable_re_inner_modulus T b).1 hT
  rw [traceNorm_eq_tsum_re_inner_modulus hT b]
  change RCLike.ofRealCLM (∑' i, RCLike.re ⟪b i, T.modulus (b i)⟫_𝕜) =
    ∑' i, ⟪b i, T.modulus (b i)⟫_𝕜
  rw [RCLike.ofRealCLM.map_tsum hsum]
  exact tsum_congr fun i ↦
    (inner_eq_ofReal_re_of_isPositive T.isPositive_modulus (b i)).symm

/-- **Operator-trace formula for the trace norm.** For every trace-class operator `T : E →L[𝕜] F`,
`(T.traceNorm : 𝕜) = T.modulus.operatorTrace`. -/
theorem ofReal_traceNorm_eq_operatorTrace_modulus {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule) :
    (T.traceNorm : 𝕜) = T.modulus.operatorTrace := by
  have hmod_tc : T.modulus ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule :=
    (TauCeti.OperatorIdealFamily.modulus_mem_finiteSubmodule_iff T).2 hT
  let b := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  rw [ofReal_traceNorm_eq_tsum_inner_modulus hT b,
    tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmod_tc b]

/-- **Basis independence of the modulus diagonal sum (real part).** For every trace-class operator
`T : E →L[𝕜] F` and any two Hilbert bases `b₁`, `b₂` of `E`,
`∑' i, RCLike.re ⟪b₁ i, T.modulus (b₁ i)⟫_𝕜 = ∑' j, RCLike.re ⟪b₂ j, T.modulus (b₂ j)⟫_𝕜`. -/
theorem tsum_re_inner_modulus_eq {ι₁ ι₂ : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule)
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 E) :
    (∑' i, RCLike.re ⟪b₁ i, T.modulus (b₁ i)⟫_𝕜) =
      ∑' j, RCLike.re ⟪b₂ j, T.modulus (b₂ j)⟫_𝕜 := by
  rw [← traceNorm_eq_tsum_re_inner_modulus hT b₁, ← traceNorm_eq_tsum_re_inner_modulus hT b₂]

/-- **Basis independence of the modulus diagonal sum (norm).** For every trace-class operator
`T : E →L[𝕜] F` and any two Hilbert bases `b₁`, `b₂` of `E`,
`∑' i, ‖⟪b₁ i, T.modulus (b₁ i)⟫_𝕜‖ = ∑' j, ‖⟪b₂ j, T.modulus (b₂ j)⟫_𝕜‖`. -/
theorem tsum_norm_inner_modulus_eq {ι₁ ι₂ : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E F).finiteSubmodule)
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 E) :
    (∑' i, ‖⟪b₁ i, T.modulus (b₁ i)⟫_𝕜‖) = ∑' j, ‖⟪b₂ j, T.modulus (b₂ j)⟫_𝕜‖ := by
  rw [← traceNorm_eq_tsum_norm_inner_modulus hT b₁, ← traceNorm_eq_tsum_norm_inner_modulus hT b₂]

end TraceClassCharacterizations

/-! ### Counterexample to basis independence of absolute diagonal sums -/

section ErratumCounterexample

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Counterexample to basis independence of absolute diagonal sums.** Over any `RCLike` scalar
field `𝕜`, on `H = EuclideanSpace 𝕜 (Fin 2)`, the self-adjoint trace-class operator
`T = rankOne 𝕜 e₀ e₀ - rankOne 𝕜 e₁ e₁` satisfies `∑' i, ‖⟪b₁ i, T (b₁ i)⟫_𝕜‖ = 2` in the
standard Hilbert basis `b₁` and `∑' i, ‖⟪b₂ i, T (b₂ i)⟫_𝕜‖ = 0` in the rotated Hilbert basis
`b₂ = ((e₀ + e₁) / √2, (e₀ - e₁) / √2)`. -/
theorem exists_not_tsum_norm_inner_basis_indep :
    ∃ (T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (b₁ b₂ : HilbertBasis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2))),
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))).finiteSubmodule ∧
      (∑' i, ‖⟪b₁ i, T (b₁ i)⟫_𝕜‖) = 2 ∧
      (∑' i, ‖⟪b₂ i, T (b₂ i)⟫_𝕜‖) = 0 ∧
      (∑' i, ‖⟪b₁ i, T (b₁ i)⟫_𝕜‖) ≠ ∑' i, ‖⟪b₂ i, T (b₂ i)⟫_𝕜‖ := by
  let H := EuclideanSpace 𝕜 (Fin 2)
  let e : OrthonormalBasis (Fin 2) 𝕜 H := EuclideanSpace.basisFun (Fin 2) 𝕜
  let b₁ : HilbertBasis (Fin 2) 𝕜 H := e.toHilbertBasis
  let e₀ : H := e 0
  let e₁ : H := e 1
  have he₀ : ‖e₀‖ = 1 := e.orthonormal.1 0
  have he₁ : ‖e₁‖ = 1 := e.orthonormal.1 1
  have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  have h00 : ⟪e₀, e₀⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, he₀]
  have h11 : ⟪e₁, e₁⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, he₁]
  let c : 𝕜 := ((√(2 : ℝ))⁻¹ : ℝ)
  have hc_conj : starRingEnd 𝕜 c = c := RCLike.conj_ofReal _
  have hc_sq : c * c = (2 : 𝕜)⁻¹ := by
    have hmul : ((√(2 : ℝ))⁻¹ : ℝ) * (√(2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    calc c * c = ((((√(2 : ℝ))⁻¹ : ℝ) * (√(2 : ℝ))⁻¹ : ℝ) : 𝕜) := by
          rw [← RCLike.ofReal_mul]
      _ = (((2 : ℝ)⁻¹ : ℝ) : 𝕜) := by rw [hmul]
      _ = (2 : 𝕜)⁻¹ := by rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat]
  let v : Fin 2 → H := ![c • (e₀ + e₁), c • (e₀ - e₁)]
  have hv0_inner : ⟪v 0, v 0⟫_𝕜 = 1 := by
    change ⟪c • (e₀ + e₁), c • (e₀ + e₁)⟫_𝕜 = 1
    rw [inner_smul_left, inner_smul_right, hc_conj, ← mul_assoc, hc_sq,
      inner_add_left, inner_add_right, inner_add_right, h00, h01, h10, h11]
    norm_num
  have hv1_inner : ⟪v 1, v 1⟫_𝕜 = 1 := by
    change ⟪c • (e₀ - e₁), c • (e₀ - e₁)⟫_𝕜 = 1
    rw [inner_smul_left, inner_smul_right, hc_conj, ← mul_assoc, hc_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, h00, h01, h10, h11]
    norm_num
  have hv01_inner : ⟪v 0, v 1⟫_𝕜 = 0 := by
    change ⟪c • (e₀ + e₁), c • (e₀ - e₁)⟫_𝕜 = 0
    rw [inner_smul_left, inner_smul_right, hc_conj,
      inner_add_left, inner_sub_right, inner_sub_right, h00, h01, h10, h11]
    ring
  have hv_ortho : Orthonormal 𝕜 v := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa using hv0_inner
    · simpa using hv01_inner
    · have hv10 : ⟪v 1, v 0⟫_𝕜 = 0 := by rw [← inner_conj_symm, hv01_inner, map_zero]
      simpa using hv10
    · simpa using hv1_inner
  have hv_span : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : ⟪v 0, x⟫_𝕜 = 0 := hx (v 0) (Submodule.subset_span ⟨0, rfl⟩)
    have hx1 : ⟪v 1, x⟫_𝕜 = 0 := hx (v 1) (Submodule.subset_span ⟨1, rfl⟩)
    have hc_ne : c ≠ 0 := by
      have hpos : (0 : ℝ) < (√(2 : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
      exact RCLike.ofReal_ne_zero.2 hpos.ne'
    have hadd : ⟪e₀, x⟫_𝕜 + ⟪e₁, x⟫_𝕜 = 0 := by
      have h0' : c * (⟪e₀, x⟫_𝕜 + ⟪e₁, x⟫_𝕜) = 0 := by
        rw [mul_add]
        simpa [v, inner_smul_left, hc_conj, inner_add_left] using hx0
      exact (mul_eq_zero.1 h0').resolve_left hc_ne
    have hsub : ⟪e₀, x⟫_𝕜 - ⟪e₁, x⟫_𝕜 = 0 := by
      have h1' : c = 0 ∨ ⟪e₀, x⟫_𝕜 - ⟪e₁, x⟫_𝕜 = 0 := by
        simpa [v, inner_smul_left, hc_conj, inner_sub_left] using hx1
      exact h1'.resolve_left hc_ne
    have h2 : (2 : 𝕜) * ⟪e₀, x⟫_𝕜 = 0 := by
      calc (2 : 𝕜) * ⟪e₀, x⟫_𝕜 = (⟪e₀, x⟫_𝕜 + ⟪e₁, x⟫_𝕜) + (⟪e₀, x⟫_𝕜 - ⟪e₁, x⟫_𝕜) := by ring
        _ = 0 := by rw [hadd, hsub, add_zero]
    have he0x : ⟪e₀, x⟫_𝕜 = 0 := (mul_eq_zero.1 h2).resolve_left (by norm_num)
    have he1x : ⟪e₁, x⟫_𝕜 = 0 := by
      rw [he0x, zero_add] at hadd
      exact hadd
    apply e.repr.injective
    ext i
    rw [map_zero, PiLp.zero_apply, e.repr_apply_apply]
    fin_cases i
    · exact he0x
    · exact he1x
  let b₂ : HilbertBasis (Fin 2) 𝕜 H := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span
  let T : H →L[𝕜] H := rankOne 𝕜 e₀ e₀ - rankOne 𝕜 e₁ e₁
  have hT_tc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    Submodule.sub_mem _ (rankOne_mem_traceClass e₀ e₀) (rankOne_mem_traceClass e₁ e₁)
  have hT_e₀ : T e₀ = e₀ := by
    simp [T, rankOne_apply, h10, he₀]
  have hT_e₁ : T e₁ = -e₁ := by
    simp [T, rankOne_apply, h01, he₁]
  have hb₁_sum : (∑' i, ‖⟪b₁ i, T (b₁ i)⟫_𝕜‖) = 2 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    have hb₁_eq (i : Fin 2) : b₁ i = e i := congrFun e.coe_toHilbertBasis i
    rw [hb₁_eq 0, hb₁_eq 1, show e 0 = e₀ from rfl, show e 1 = e₁ from rfl, hT_e₀, hT_e₁,
      inner_neg_right, norm_neg, h00, h11, norm_one]
    norm_num
  have hb₂_sum : (∑' i, ‖⟪b₂ i, T (b₂ i)⟫_𝕜‖) = 0 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    have hb₂_eq (i : Fin 2) : b₂ i = v i := by
      simp [b₂, HilbertBasis.coe_mkOfOrthogonalEqBot]
    rw [hb₂_eq 0, hb₂_eq 1]
    have hdiag0 : ⟪v 0, T (v 0)⟫_𝕜 = 0 := by
      change ⟪c • (e₀ + e₁), T (c • (e₀ + e₁))⟫_𝕜 = 0
      rw [map_smul, map_add, hT_e₀, hT_e₁, inner_smul_left, inner_smul_right, hc_conj,
        inner_add_left, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
        h00, h01, h10, h11]
      ring
    have hdiag1 : ⟪v 1, T (v 1)⟫_𝕜 = 0 := by
      change ⟪c • (e₀ - e₁), T (c • (e₀ - e₁))⟫_𝕜 = 0
      rw [map_smul, map_sub, hT_e₀, hT_e₁, sub_neg_eq_add, inner_smul_left, inner_smul_right,
        hc_conj, inner_sub_left, inner_add_right, inner_add_right, h00, h01, h10, h11]
      ring
    rw [hdiag0, hdiag1, norm_zero, add_zero]
  refine ⟨T, b₁, b₂, hT_tc, hb₁_sum, hb₂_sum, ?_⟩
  rw [hb₁_sum, hb₂_sum]
  norm_num

end ErratumCounterexample

end ContinuousLinearMap
