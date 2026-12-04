/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schatten
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schmidt
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.SingularValues
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.StrongConvergence
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

/-!
# Schatten–von Neumann Classes, Compact-Operator Structure, and Strong-to-Schatten Continuity

This module assembles the reusable theory of compact operators and finite-exponent
Schatten–von Neumann operator ideals $\mathcal{S}_p(E, F)$ ($1 \le p < \infty$, with emphasis on
the trace-class endpoint $p = 1$ and the Hilbert–Schmidt endpoint $p = 2$) between real or complex
Hilbert spaces, building directly on `TauCeti.Analysis.OperatorIdeal.*`,
`PaperLib.Analysis.OperatorIdeal.{NuclearTraceClass,SchattenHolder,MultilinearHilbertSchmidt}`,
and `PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace`:

1. **Compact operator ideal and Schmidt decomposition** (`SecC_3_6.Schmidt`,
   `SecC_3_6.SingularValues`):
   - `ContinuousLinearMap.compactOperatorsSubmodule` packages the compact operators
     $\mathcal{K}(E, F)$ as a norm-closed two-sided operator ideal containing every
     $\mathcal{S}_p(E, F)$ (`isClosed_compactOperatorsSubmodule`,
     `comp_left_mem_compactOperatorsSubmodule`, `comp_right_mem_compactOperatorsSubmodule`,
     `finiteSubmodule_schatten_le_compactOperatorsSubmodule`).
   - Characterization of compact operators via $\mathbb{N}$-indexed Schmidt series
     (`ContinuousLinearMap.isCompactOperator_iff_exists_schmidt_nat`,
     `ContinuousLinearMap.isCompactOperator_iff_exists_orthonormal_schmidt_nat`), automatic
     upgrade from pointwise convergence to unconditional operator-norm convergence
     (`hasSum_rankOne_of_tendsto_pointwise`), Pythagorean norm identity
     (`hasSum_norm_sq_apply_of_tendsto_pointwise`), exact operator norm and attainment
     (`norm_eq_zero_term_of_tendsto_pointwise_rankOne`,
     `norm_apply_zero_term_eq_norm_of_tendsto_pointwise_rankOne`), and uniqueness of singular
     values (`singularValue_eq_of_tendsto_pointwise_rankOne`,
     `eq_of_two_tendsto_pointwise_rankOne`).
2. **Singular-value calculus and Schatten–von Neumann Banach ideals** (`SecC_3_6.Schatten`,
   `SecC_3_6.SingularValues`):
   - Exact Gram singular values $a_n(T^\dagger T) = a_n(T T^\dagger) = a_n(T)^2$
     (`singularValue_adjoint_comp_self`, `singularValue_comp_self_adjoint`) and the general
     Schatten $2p$ square law (`gauge_schatten_adjoint_comp_self`,
     `gauge_schatten_comp_self_adjoint`, `adjoint_comp_self_mem_schatten_iff`,
     `comp_self_adjoint_mem_schatten_iff`), specializing at $p = 1$ to
     $\|T^\dagger T\|_1 = \|T T^\dagger\|_1 = \|T\|_2^2$ (`gauge_traceClass_adjoint_comp_self`,
     `gauge_traceClass_comp_self_adjoint`).
   - Complete Schatten–von Neumann Banach spaces with real norm formula
     `norm_schatten_carrier_eq`, rank-one exact norms `gauge_schatten_rankOne` /
     `schattenRankOne`, cross-universe adjoint isometric equivalence `schattenAdjointEquiv`,
     contractive bimodule maps `schattenCompLeftCLM` and `schattenCompRightCLM`, contractive
     scale inclusions `schattenInclusionCLM` ($1 \le p \le q$), and contractive Schatten–Hölder
     bilinear composition `schattenCompCLM` ($1 / r = 1 / p + 1 / q$).
   - Bridges at the endpoints $p = 1, 2$ to projective nuclear operators
     (`mem_schatten_one_iff_mem_nuclearOperators`), the Hilbert–Schmidt Hilbert space
     (`TauCeti.HilbertSchmidtOp`, `mem_schatten_two_iff_isHilbertSchmidt`), $L^2$-kernel integral
     operators (`MeasureTheory.hilbertSchmidtIntegralCLM`), and orthogonal-projection Pythagorean
     identities (`hasSum_hilbertSchmidtNorm_sq_comp_left_of_isStarProjection`,
     `hasSum_hilbertSchmidtNorm_sq_comp_right_of_isStarProjection`).
3. **Finite-rank density, strong-to-Schatten continuity, and trace continuity**
   (`SecC_3_6.StrongConvergence`):
   - Unconditional Schmidt convergence in $\mathcal{S}_p$
     (`hasSum_schattenRankOne_of_tendsto_pointwise`, `exists_schmidt_hasSum_schatten`,
     `exists_orthonormal_schmidt_hasSum_schatten`) and density of finite-rank / rank-one spans
     (`exists_hasFiniteRange_norm_sub_lt`, `dense_setOf_hasFiniteRange_schatten`,
     `topologicalClosure_span_schattenRankOne_eq_top`).
   - Left, right (under strong convergence of adjoints), and two-sided strong-to-Schatten
     convergence for uniformly bounded nets (`tendsto_schattenCompLeftCLM_of_eventually_norm_le`,
     `tendsto_schattenCompRightCLM_of_eventually_norm_le`,
     `tendsto_schattenCompLeft_compRight_of_eventually_norm_le`) and sequences via
     Banach–Steinhaus (`tendsto_schattenCompLeftCLM_of_tendsto_pointwise`,
     `tendsto_schattenCompRightCLM_of_tendsto_adjoint_pointwise`,
     `tendsto_schattenCompLeft_compRight_of_tendsto_pointwise`, and self-adjoint /
     `PointwiseConvergenceCLM` versions).
   - Unconditional orthogonal-projection and Hilbert-sum resolutions in $\mathcal{S}_p$
     (`hasSum_schattenCompLeftCLM_of_isStarProjection`,
     `hasSum_schattenCompRightCLM_of_isStarProjection`,
     `tendsto_finset_sum_schattenCompLeft_compRight_of_isStarProjection`,
     `hasSum_schattenCompLeftCLM_of_isHilbertSum`, `hasSum_schattenCompRightCLM_of_isHilbertSum`)
     and canonical trace additivity and continuity
     (`hasSum_operatorTrace_comp_left_of_isStarProjection`,
     `hasSum_operatorTrace_sandwich_of_isStarProjection`,
     `hasSum_operatorTrace_compress_of_isHilbertSum`,
     `tendsto_operatorTrace_comp_right_of_isSelfAdjoint_tendsto_id`,
     `tendsto_operatorTrace_sandwich_of_isSelfAdjoint_tendsto_id`).
4. **Infinite-dimensional non-vacuity and sharpness witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$**
   (`SecC_3_6.SingularValues`):
   - `exists_mem_schatten_one_and_two_on_l2`, `exists_mem_schatten_two_notMem_one_on_l2`,
     `exists_compact_notMem_schatten_two_on_l2` (strict chain
     $\mathcal{S}_1 \subsetneq \mathcal{S}_2 \subsetneq \mathcal{K}$), and
     `exists_strongly_null_right_not_tendsto_schatten` (unilateral left shifts witnessing
     sharpness of the adjoint strong-convergence hypothesis for right multiplication).

## Main declarations

- `TauCeti.OperatorIdealFamily.schattenOneEquivTraceClass`,
  `TauCeti.OperatorIdealFamily.schattenTwoEquivHilbertSchmidt`: canonical linear isometric
  equivalences identifying the Schatten carriers at $p = 1, 2$ with the trace-class and
  Hilbert–Schmidt carriers (`TauCeti.HilbertSchmidtOp`).
- Re-exports all declarations from `SecC_3_6.{Schmidt,Schatten,SingularValues,StrongConvergence}`.
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace OperatorIdealFamily

section EndpointEquivs

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Canonical isometric identification at `p = 1`.** The Schatten `1` Banach carrier is
canonically linearly isometrically equivalent to the trace-class carrier. -/
noncomputable def schattenOneEquivTraceClass :
    ((schatten.{u, v, w} 𝕜 1 le_rfl).operatorGauge E F).Carrier ≃ₗᵢ[𝕜]
      ((traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier where
  toFun A := ⟨A.toContinuousLinearMap, by simpa only [schatten_one] using A.mem_finiteSubmodule⟩
  invFun A := ⟨A.toContinuousLinearMap, by simpa only [schatten_one] using A.mem_finiteSubmodule⟩
  map_add' _ _ := OperatorGauge.Carrier.ext rfl
  map_smul' _ _ := OperatorGauge.Carrier.ext rfl
  left_inv _ := OperatorGauge.Carrier.ext rfl
  right_inv _ := OperatorGauge.Carrier.ext rfl
  norm_map' A := by
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def, operatorGauge_apply,
      operatorGauge_apply]
    exact congrArg (fun Φ : OperatorIdealFamily.{u, v, w} 𝕜 ↦
      (Φ.gauge A.toContinuousLinearMap).toReal) (schatten_one (𝕜 := 𝕜)).symm

/-- Definitional characterization of `schattenOneEquivTraceClass`. -/
theorem schattenOneEquivTraceClass_def
    (A : ((schatten.{u, v, w} 𝕜 1 le_rfl).operatorGauge E F).Carrier) :
    schattenOneEquivTraceClass A =
      ⟨A.toContinuousLinearMap, by simpa only [schatten_one] using A.mem_finiteSubmodule⟩ := (rfl)

/-- `schattenOneEquivTraceClass` preserves the underlying bounded operator. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenOneEquivTraceClass
    (A : ((schatten.{u, v, w} 𝕜 1 le_rfl).operatorGauge E F).Carrier) :
    (schattenOneEquivTraceClass A).toContinuousLinearMap = A.toContinuousLinearMap := (rfl)

/-- The inverse of `schattenOneEquivTraceClass` preserves the underlying bounded operator. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenOneEquivTraceClass_symm
    (A : ((traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier) :
    (schattenOneEquivTraceClass.symm A).toContinuousLinearMap = A.toContinuousLinearMap := (rfl)

/-- **Canonical isometric identification at `p = 2`.** The Schatten `2` Banach carrier is
canonically linearly isometrically equivalent to the Hilbert–Schmidt Hilbert space
`TauCeti.HilbertSchmidtOp 𝕜 E F`. -/
noncomputable def schattenTwoEquivHilbertSchmidt :
    ((schatten.{u, v, w} 𝕜 2 one_le_two).operatorGauge E F).Carrier ≃ₗᵢ[𝕜]
      HilbertSchmidtOp 𝕜 E F where
  toFun A := ⟨A.toContinuousLinearMap, by simpa only [schatten_two] using A.mem_finiteSubmodule⟩
  invFun A := ⟨A.toContinuousLinearMap, by simpa only [schatten_two] using A.mem_finiteSubmodule⟩
  map_add' _ _ := OperatorGauge.Carrier.ext rfl
  map_smul' _ _ := OperatorGauge.Carrier.ext rfl
  left_inv _ := OperatorGauge.Carrier.ext rfl
  right_inv _ := OperatorGauge.Carrier.ext rfl
  norm_map' A := by
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def, operatorGauge_apply,
      operatorGauge_apply]
    exact congrArg (fun Φ : OperatorIdealFamily.{u, v, w} 𝕜 ↦
      (Φ.gauge A.toContinuousLinearMap).toReal) (schatten_two (𝕜 := 𝕜)).symm

/-- Definitional characterization of `schattenTwoEquivHilbertSchmidt`. -/
theorem schattenTwoEquivHilbertSchmidt_def
    (A : ((schatten.{u, v, w} 𝕜 2 one_le_two).operatorGauge E F).Carrier) :
    schattenTwoEquivHilbertSchmidt A =
      ⟨A.toContinuousLinearMap, by simpa only [schatten_two] using A.mem_finiteSubmodule⟩ := (rfl)

/-- `schattenTwoEquivHilbertSchmidt` preserves the underlying bounded operator. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenTwoEquivHilbertSchmidt
    (A : ((schatten.{u, v, w} 𝕜 2 one_le_two).operatorGauge E F).Carrier) :
    (schattenTwoEquivHilbertSchmidt A).toContinuousLinearMap = A.toContinuousLinearMap := (rfl)

/-- The inverse of `schattenTwoEquivHilbertSchmidt` preserves the underlying bounded operator. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenTwoEquivHilbertSchmidt_symm
    (A : HilbertSchmidtOp 𝕜 E F) :
    (schattenTwoEquivHilbertSchmidt.symm A).toContinuousLinearMap = A.toContinuousLinearMap := (rfl)

end EndpointEquivs

end OperatorIdealFamily

end TauCeti
