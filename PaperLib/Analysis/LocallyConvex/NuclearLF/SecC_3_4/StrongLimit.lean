/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.Normed.Operator.Nuclear
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology
import TauCeti.Analysis.Normed.Module.TensorProduct.Approximable
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Strong Operator Convergence Composed with Compact and Finite-Rank Operators

This module establishes operator-norm and trace-norm convergence theorems for strong limits of
bounded linear operators composed on the left with compact or finite-rank operators, together with
the rank bound on the nuclear gauge and a concrete separation witness between the strong operator
topology and the operator-norm topology on `ℓ²(ℕ, 𝕜)`.

Specifically:
- If a family `(Q i)` of bounded operators converges strongly to `Q₀` and is eventually uniformly
  norm-bounded, then `Q i ∘L A → Q₀ ∘L A` in operator norm for every compact operator `A`. For
  sequences on a Banach intermediate space `F`, the uniform bound is automatic from
  Banach–Steinhaus.
- When `T` has finite rank, `P i ∘L T → P₀ ∘L T` in operator norm for *every* strongly convergent
  filter `(P i)`, with neither a uniform norm bound nor completeness.
- Every bounded operator of rank at most `k` satisfies `T.nuclearENorm ≤ k * ‖T‖ₑ` and
  `T.nuclearENorm.toReal ≤ k * ‖T‖`; consequently, finite-rank operators belong to both the
  projective nuclear ideal and the Hilbert-space trace-class ideal.
- If a filter `(P i)` converges strongly to `0` (with no uniform norm bound) and `T` has finite
  rank, then `P i ∘L T → 0` in the projective nuclear norm (into any Banach space), in the
  Hilbert-space trace-class carrier norm, and in `nuclearENorm.toReal`.
- On `ℓ²(ℕ, 𝕜)`, the rank-one projections `P n = |eₙ⟩⟨eₙ|` onto the standard basis vectors satisfy
  `P n → 0` in the strong operator topology while `‖P n‖ = 1` for every `n`, strictly separating
  the strong operator topology from the operator-norm topology.

## Main declarations

- `ContinuousLinearMap.tendsto_comp_of_isCompactOperator_of_eventually_norm_le`: an eventually
  uniformly norm-bounded, strongly convergent filter composed on the left with a compact operator
  converges in operator norm.
- `ContinuousLinearMap.tendsto_comp_of_isCompactOperator_of_tendsto_pointwise`: a strongly
  convergent sequence on a Banach intermediate space composed with a compact operator converges in
  operator norm.
- `ContinuousLinearMap.tendsto_comp_of_isCompactOperator_of_tendsto_pointwiseConvergenceCLM`: the
  same sequential theorem stated directly in `PointwiseConvergenceCLM`.
- `ContinuousLinearMap.tendsto_comp_of_hasFiniteRange_of_tendsto_pointwise`: an arbitrary strongly
  convergent filter composed with a finite-rank operator converges in operator norm without any
  norm bound or completeness assumption.
- `ContinuousLinearMap.nuclearENorm_le_rank_mul_enorm`,
  `ContinuousLinearMap.nuclearENorm_toReal_le_rank_mul_norm`: upper bounds on the extended and real
  nuclear gauges in terms of operator rank and operator norm.
- `ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators`,
  `ContinuousLinearMap.hasFiniteRange_mem_traceClass`: finite-rank bounded operators lie in the
  projective nuclear and trace-class ideals.
- `TauCeti.tendsto_comp_zero_nuclearOperator_of_hasFiniteRange`,
  `TauCeti.tendsto_comp_zero_traceClass_of_hasFiniteRange`,
  `ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_zero_of_hasFiniteRange`,
  `TauCeti.tendsto_comp_zero_traceClass_of_tendsto_pointwiseConvergenceCLM_zero`: an arbitrary
  strongly null filter composed with a finite-rank operator converges to `0` in projective nuclear
  norm and in trace norm.
- `ContinuousLinearMap.exists_tendsto_pointwise_zero_not_tendsto_norm`: explicit separation witness
  on `ℓ²(ℕ, 𝕜)` between strong convergence to `0` and operator-norm convergence to `0`.

## References

- B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
- F. Treves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 47–48.
- R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*, §2.4.
-/

public section

open Filter Topology
open scoped ENNReal NNReal TensorProduct

namespace ContinuousLinearMap

/-! ### Strong convergence composed with a compact operator -/

section CompactStrongLimit

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- An eventually uniformly norm-bounded filter of operators converging strongly to `Q₀` converges
in operator norm to `Q₀ ∘L A` after composition with any compact operator `A`. -/
theorem tendsto_comp_of_isCompactOperator_of_eventually_norm_le {l : Filter ι}
    {Q : ι → F →L[𝕜] G} {Q₀ : F →L[𝕜] G} {A : E →L[𝕜] F} {C : ℝ}
    (hA : IsCompactOperator A)
    (hQ_bdd : ∀ᶠ i in l, ‖Q i‖ ≤ C)
    (hQ : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 (Q₀ y))) :
    Tendsto (fun i ↦ Q i ∘L A) l (𝓝 (Q₀ ∘L A)) := by
  classical
  let Q' : ι → F →L[𝕜] G := fun i ↦ if ‖Q i‖ ≤ C then Q i - Q₀ else 0
  have hQ'_bdd : ∀ i, ‖Q' i‖ ≤ max C 0 + ‖Q₀‖ := by
    intro i
    by_cases hi : ‖Q i‖ ≤ C
    · simp only [Q', hi, ↓reduceIte]
      exact (norm_sub_le (Q i) Q₀).trans (add_le_add (hi.trans (le_max_left C 0)) le_rfl)
    · simp only [Q', hi, ↓reduceIte, norm_zero]
      exact add_nonneg (le_max_right C 0) (norm_nonneg Q₀)
  have hQ'_zero : ∀ y, Tendsto (fun i ↦ Q' i y) l (𝓝 0) := by
    intro y
    refine (tendsto_sub_nhds_zero_iff.mpr (hQ y)).congr' ?_
    filter_upwards [hQ_bdd] with i hi
    simp [Q', hi]
  have hcomp := tendsto_comp_zero_of_isCompactOperator hQ'_bdd hQ'_zero A hA
  refine tendsto_sub_nhds_zero_iff.mp (hcomp.congr' ?_)
  filter_upwards [hQ_bdd] with i hi
  simp [Q', hi, sub_comp]

/-- On a Banach intermediate space `F`, a strongly convergent sequence of bounded operators
converges in operator norm after composition with any compact operator `A`. -/
theorem tendsto_comp_of_isCompactOperator_of_tendsto_pointwise [CompleteSpace F]
    {Q : ℕ → F →L[𝕜] G} {Q₀ : F →L[𝕜] G} {A : E →L[𝕜] F}
    (hA : IsCompactOperator A)
    (hQ : ∀ y, Tendsto (fun m ↦ Q m y) atTop (𝓝 (Q₀ y))) :
    Tendsto (fun m ↦ Q m ∘L A) atTop (𝓝 (Q₀ ∘L A)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hQ
  exact tendsto_comp_of_isCompactOperator_of_eventually_norm_le hA (Eventually.of_forall hC) hQ

/-- On a Banach intermediate space `F`, a sequence converging in `PointwiseConvergenceCLM`
(the strong operator topology) converges in operator norm after composition with any compact
operator `A`. -/
theorem tendsto_comp_of_isCompactOperator_of_tendsto_pointwiseConvergenceCLM [CompleteSpace F]
    {Q : ℕ → F →L[𝕜] G} {Q₀ : F →L[𝕜] G} {A : E →L[𝕜] F}
    (hA : IsCompactOperator A)
    (hQ : Tendsto (fun m ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G (Q m)) atTop
      (𝓝 (toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G Q₀))) :
    Tendsto (fun m ↦ Q m ∘L A) atTop (𝓝 (Q₀ ∘L A)) :=
  tendsto_comp_of_isCompactOperator_of_tendsto_pointwise hA
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hQ)

end CompactStrongLimit

/-! ### Strong convergence composed with a finite-rank operator -/

section FiniteRankStrongLimit

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private theorem comp_smulRight (P : F →L[𝕜] G) (f : StrongDual 𝕜 E) (y : F) :
    P ∘L f.smulRight y = f.smulRight (P y) := by
  ext x
  simp

private theorem smulRight_sub_smulRight (f : StrongDual 𝕜 E) (y₁ y₂ : G) :
    f.smulRight y₁ - f.smulRight y₂ = f.smulRight (y₁ - y₂) := by
  ext x
  simp [smul_sub]

private theorem tendsto_comp_toOperator_of_tendsto_pointwise {l : Filter ι}
    {P : ι → F →L[𝕜] G} {P₀ : F →L[𝕜] G}
    (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 (P₀ y)))
    (w : StrongDual 𝕜 E ⊗[𝕜] F) :
    Tendsto (fun i ↦ P i ∘L TensorProduct.toOperator w) l
      (𝓝 (P₀ ∘L TensorProduct.toOperator w)) := by
  induction w with
  | tmul f y =>
    refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hnorm : ∀ i, ‖P i ∘L TensorProduct.toOperator (f ⊗ₜ[𝕜] y) -
        P₀ ∘L TensorProduct.toOperator (f ⊗ₜ[𝕜] y)‖ = ‖f‖ * ‖P i y - P₀ y‖ := by
      intro i
      rw [TensorProduct.toOperator_tmul, comp_smulRight, comp_smulRight, smulRight_sub_smulRight,
        norm_smulRight_apply]
    simp_rw [hnorm]
    simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hP y))).const_mul ‖f‖
  | add w₁ w₂ ih₁ ih₂ =>
    simpa only [map_add, comp_add] using ih₁.add ih₂

/-- Any strongly convergent filter of bounded operators converges in operator norm after
composition with a finite-rank operator `T`, with neither a uniform norm bound nor completeness. -/
theorem tendsto_comp_of_hasFiniteRange_of_tendsto_pointwise {l : Filter ι}
    {P : ι → F →L[𝕜] G} {P₀ : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange)
    (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 (P₀ y))) :
    Tendsto (fun i ↦ P i ∘L T) l (𝓝 (P₀ ∘L T)) := by
  obtain ⟨⟨w⟩, hw⟩ := (TauCeti.InjectiveTensor.mem_range_toOperator_iff T).2 hT
  have hTw : TensorProduct.toOperator w = T := by
    simpa only [LinearIsometry.coe_toLinearMap, TauCeti.InjectiveTensor.toOperator_mk] using hw
  simpa only [hTw] using tendsto_comp_toOperator_of_tendsto_pointwise hP w

end FiniteRankStrongLimit

/-! ### Rank bound on the nuclear gauge and finite-rank ideal membership -/

section NuclearRankBound

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The extended nuclear gauge of an operator of rank at most `k` is bounded by `k * ‖T‖ₑ`. -/
theorem nuclearENorm_le_rank_mul_enorm (T : E →L[𝕜] F) {k : ℕ} (hT : T.rank ≤ k) :
    T.nuclearENorm ≤ (k : ℝ≥0∞) * ‖T‖ₑ := by
  rw [T.nuclearENorm_eq_kyFanGauge_of_rank_le hT, eNorm_eq_nnNorm]
  exact_mod_cast T.kyFanGauge_le_mul_nnnorm k

/-- The real nuclear gauge of an operator of rank at most `k` is bounded by `k * ‖T‖`. -/
theorem nuclearENorm_toReal_le_rank_mul_norm (T : E →L[𝕜] F) {k : ℕ} (hT : T.rank ≤ k) :
    T.nuclearENorm.toReal ≤ (k : ℝ) * ‖T‖ := by
  have hfin : (k : ℝ≥0∞) * ‖T‖ₑ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) eNorm_ne_top
  calc
    T.nuclearENorm.toReal ≤ ((k : ℝ≥0∞) * ‖T‖ₑ).toReal :=
      ENNReal.toReal_mono hfin (T.nuclearENorm_le_rank_mul_enorm hT)
    _ = (k : ℝ) * ‖T‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_eNorm]

end NuclearRankBound

section FiniteRankIdealMembership

private theorem toOperator_mem_nuclearOperators {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (w : StrongDual 𝕜 E ⊗[𝕜] F) :
    TensorProduct.toOperator w ∈ TauCeti.nuclearOperators 𝕜 E F := by
  induction w with
  | tmul f y =>
    rw [TensorProduct.toOperator_tmul]
    exact TauCeti.smulRight_mem_nuclearOperators f y
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add]
    exact (TauCeti.nuclearOperators 𝕜 E F).add_mem ih₁ ih₂

/-- Every finite-rank bounded operator into a Banach space over `ℝ` or `ℂ` is projectively
nuclear. -/
theorem hasFiniteRange_mem_nuclearOperators {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.toLinearMap.HasFiniteRange) :
    T ∈ TauCeti.nuclearOperators 𝕜 E F := by
  obtain ⟨⟨w⟩, hw⟩ := (TauCeti.InjectiveTensor.mem_range_toOperator_iff T).2 hT
  have hTw : TensorProduct.toOperator w = T := by
    simpa only [LinearIsometry.coe_toLinearMap, TauCeti.InjectiveTensor.toOperator_mk] using hw
  rw [← hTw]
  exact toOperator_mem_nuclearOperators w

/-- Every finite-rank bounded operator between complete Hilbert spaces belongs to the trace-class
operator ideal. -/
theorem hasFiniteRange_mem_traceClass {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.toLinearMap.HasFiniteRange) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule :=
  TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp (hasFiniteRange_mem_nuclearOperators hT)

end FiniteRankIdealMembership

end ContinuousLinearMap

/-! ### Strong null nets composed with finite-rank operators in nuclear and trace norm -/

namespace TauCeti

section NuclearStrongNullLimit

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

private theorem tendsto_comp_toOperator_zero_nuclearOperator {l : Filter ι}
    {P : ι → F →L[𝕜] G} (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 0))
    (w : StrongDual 𝕜 E ⊗[𝕜] F) :
    Tendsto
      (fun i ↦ NuclearOperator.mk'
        (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators
          (T := P i ∘L InjectiveTensor.toOperator 𝕜 E F ⟨w⟩)
          ((InjectiveTensor.hasFiniteRange_toOperator ⟨w⟩).comp_left (P i).toLinearMap)))
      l (𝓝 0) := by
  induction w with
  | tmul f y =>
    have hEq : ∀ i,
        NuclearOperator.mk'
          (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators
            (T := P i ∘L InjectiveTensor.toOperator 𝕜 E F ⟨f ⊗ₜ[𝕜] y⟩)
            ((InjectiveTensor.hasFiniteRange_toOperator ⟨f ⊗ₜ[𝕜] y⟩).comp_left
              (P i).toLinearMap)) =
          NuclearOperator.smulRight f (P i y) := by
      intro i
      apply OperatorGauge.Carrier.ext
      rw [NuclearOperator.toContinuousLinearMap_mk',
        NuclearOperator.toContinuousLinearMap_smulRight]
      ext x
      simp [InjectiveTensor.toOperator_mk]
    simp_rw [hEq]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [NuclearOperator.norm_smulRight]
    simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp (hP y)).const_mul ‖f‖
  | add w₁ w₂ ih₁ ih₂ =>
    have hEq : ∀ i,
        NuclearOperator.mk'
          (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators
            (T := P i ∘L InjectiveTensor.toOperator 𝕜 E F ⟨w₁ + w₂⟩)
            ((InjectiveTensor.hasFiniteRange_toOperator ⟨w₁ + w₂⟩).comp_left
              (P i).toLinearMap)) =
          NuclearOperator.mk'
            (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators
              (T := P i ∘L InjectiveTensor.toOperator 𝕜 E F ⟨w₁⟩)
              ((InjectiveTensor.hasFiniteRange_toOperator ⟨w₁⟩).comp_left (P i).toLinearMap)) +
          NuclearOperator.mk'
            (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators
              (T := P i ∘L InjectiveTensor.toOperator 𝕜 E F ⟨w₂⟩)
              ((InjectiveTensor.hasFiniteRange_toOperator ⟨w₂⟩).comp_left
                (P i).toLinearMap)) := by
      intro i
      apply OperatorGauge.Carrier.ext
      simp [InjectiveTensor.toOperator_mk, ContinuousLinearMap.comp_add]
    simp_rw [hEq]
    simpa only [add_zero] using ih₁.add ih₂

/-- Any strongly null filter of bounded operators into a Banach space `G` (without a uniform norm
bound) converges to `0` in projective nuclear norm after composition with any finite-rank operator
`T`. -/
theorem tendsto_comp_zero_nuclearOperator_of_hasFiniteRange {l : Filter ι}
    {P : ι → F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange)
    (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 0)) :
    Tendsto
      (fun i ↦ NuclearOperator.mk'
        (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators (T := P i ∘L T)
          (hT.comp_left (P i).toLinearMap)))
      l (𝓝 0) := by
  obtain ⟨⟨w⟩, hw⟩ := (InjectiveTensor.mem_range_toOperator_iff T).2 hT
  have hEq : ∀ i,
      NuclearOperator.mk'
        (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators (T := P i ∘L T)
          (hT.comp_left (P i).toLinearMap)) =
      NuclearOperator.mk'
        (ContinuousLinearMap.hasFiniteRange_mem_nuclearOperators
          (T := P i ∘L InjectiveTensor.toOperator 𝕜 E F ⟨w⟩)
          ((InjectiveTensor.hasFiniteRange_toOperator ⟨w⟩).comp_left (P i).toLinearMap)) := by
    intro i
    apply OperatorGauge.Carrier.ext
    simp only [NuclearOperator.toContinuousLinearMap_mk']
    congr 1
    simpa only [LinearIsometry.coe_toLinearMap] using hw.symm
  simp_rw [hEq]
  exact tendsto_comp_toOperator_zero_nuclearOperator hP w

end NuclearStrongNullLimit

section TraceClassStrongNullLimit

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Any strongly null filter of bounded operators from a normed space `F` into a complete Hilbert
space `G` (without a uniform norm bound) converges to `0` in the trace-class carrier norm after
composition with any finite-rank operator `T` from a complete Hilbert space `E` to `F`. -/
theorem tendsto_comp_zero_traceClass_of_hasFiniteRange {l : Filter ι}
    {P : ι → F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange)
    (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 0)) :
    Tendsto
      (fun i ↦ (⟨P i ∘L T,
          ContinuousLinearMap.hasFiniteRange_mem_traceClass (T := P i ∘L T)
            (hT.comp_left (P i).toLinearMap)⟩ :
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E G).Carrier))
      l (𝓝 0) := by
  have h := ((NuclearOperator.traceClassEquiv 𝕜 E G).continuous.tendsto 0).comp
    (tendsto_comp_zero_nuclearOperator_of_hasFiniteRange hT hP)
  rw [map_zero] at h
  refine h.congr fun i ↦ ?_
  apply OperatorGauge.Carrier.ext
  simp only [Function.comp_apply, NuclearOperator.toContinuousLinearMap_traceClassEquiv,
    NuclearOperator.toContinuousLinearMap_mk']

/-- Any filter converging to `0` in `PointwiseConvergenceCLM` (the strong operator topology) from a
normed space `F` into a complete Hilbert space `G` converges to `0` in the trace-class carrier norm
after composition with any finite-rank operator `T` from a complete Hilbert space `E` to `F`. -/
theorem tendsto_comp_zero_traceClass_of_tendsto_pointwiseConvergenceCLM_zero {l : Filter ι}
    {P : ι → F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange)
    (hP : Tendsto (fun i ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) F G (P i))
      l (𝓝 0)) :
    Tendsto
      (fun i ↦ (⟨P i ∘L T,
          ContinuousLinearMap.hasFiniteRange_mem_traceClass (T := P i ∘L T)
            (hT.comp_left (P i).toLinearMap)⟩ :
        ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E G).Carrier))
      l (𝓝 0) :=
  tendsto_comp_zero_traceClass_of_hasFiniteRange hT
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hP)

end TraceClassStrongNullLimit

end TauCeti

namespace ContinuousLinearMap

section NuclearENormStrongNullLimit

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Any strongly null filter of bounded operators composed on the left with a finite-rank operator
`T` has real nuclear gauge `(P i ∘L T).nuclearENorm.toReal → 0`, with no uniform norm bound and no
completeness or Hilbert-space assumptions. -/
theorem tendsto_nuclearENorm_toReal_comp_zero_of_hasFiniteRange {l : Filter ι}
    {P : ι → F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange)
    (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 0)) :
    Tendsto (fun i ↦ (P i ∘L T).nuclearENorm.toReal) l (𝓝 0) := by
  have : Module.Finite 𝕜 T.toLinearMap.range := Module.Finite.iff_fg.mpr hT
  set k : ℕ := Module.finrank 𝕜 T.toLinearMap.range
  have hrank : ∀ i, (P i ∘L T).rank ≤ k := by
    intro i
    have hle := LinearMap.lift_rank_comp_le_right T.toLinearMap (P i).toLinearMap
    have hTrank : T.toLinearMap.rank = (k : Cardinal) :=
      (Module.finrank_eq_rank 𝕜 T.toLinearMap.range).symm
    rw [hTrank, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
    exact hle
  have hnorm : Tendsto (fun i ↦ ‖P i ∘L T‖) l (𝓝 0) := by
    have hcomp := tendsto_comp_of_hasFiniteRange_of_tendsto_pointwise hT (P₀ := 0) hP
    rw [zero_comp] at hcomp
    exact tendsto_zero_iff_norm_tendsto_zero.mp hcomp
  refine squeeze_zero (fun i ↦ ENNReal.toReal_nonneg)
    (fun i ↦ (P i ∘L T).nuclearENorm_toReal_le_rank_mul_norm (hrank i)) ?_
  simpa only [mul_zero] using hnorm.const_mul (k : ℝ)

end NuclearENormStrongNullLimit

/-! ### Strict separation of the strong operator topology from the operator-norm topology -/

section SOTvsNT

/-- On the Hilbert space `ℓ²(ℕ, 𝕜)`, the sequence of rank-one orthogonal projections onto the
standard basis vectors converges to `0` in the strong operator topology while having operator norm
`1` at every index, and therefore fails to converge to `0` in operator norm. -/
theorem exists_tendsto_pointwise_zero_not_tendsto_norm (𝕜 : Type*) [RCLike 𝕜] :
    ∃ P : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2,
      (∀ x, Tendsto (fun n ↦ P n x) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
        (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) (P n)) atTop (𝓝 0) ∧
      (∀ n, ‖P n‖ = 1) ∧
      ¬ Tendsto P atTop (𝓝 0) := by
  let H := lp (fun _ : ℕ ↦ 𝕜) 2
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : 𝕜)
  let P : ℕ → H →L[𝕜] H := fun n ↦ InnerProductSpace.rankOne 𝕜 (e n) (e n)
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    have h := lp.norm_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) (by norm_num) n (1 : 𝕜)
    simpa only [norm_one] using h
  have hP_norm : ∀ n, ‖P n‖ = 1 := fun n ↦ by
    simp [P, InnerProductSpace.norm_rankOne, he_norm]
  have hP_pw : ∀ x : H, Tendsto (fun n ↦ P n x) atTop (𝓝 0) := by
    intro x
    have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.hasSum_norm (by norm_num) x).summable
    have hsq : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
      simpa using hsum.tendsto_atTop_zero
    have hcoord : Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n ↦ ?_
      exact Real.sqrt_sq (norm_nonneg (x n))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine hcoord.congr fun n ↦ ?_
    change ‖x n‖ = ‖InnerProductSpace.rankOne 𝕜 (e n) (e n) x‖
    rw [InnerProductSpace.rankOne_apply, norm_smul, he_norm, mul_one,
      lp.inner_single_left (𝕜 := 𝕜) n (1 : 𝕜) x]
    simp
  have hP_sot : Tendsto
      (fun n ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (P n)) atTop (𝓝 0) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr hP_pw
  have hP_not_norm : ¬ Tendsto P atTop (𝓝 0) := by
    intro h
    have hzero : Tendsto (fun n ↦ ‖P n‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp h
    have hone : Tendsto (fun n ↦ ‖P n‖) atTop (𝓝 (1 : ℝ)) := by
      simpa only [hP_norm] using tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hone hzero)
  exact ⟨P, hP_pw, hP_sot, hP_norm, hP_not_norm⟩

end SOTvsNT

end ContinuousLinearMap
