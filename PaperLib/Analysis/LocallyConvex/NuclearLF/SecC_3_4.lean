/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.Ideal
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.TraceNorm
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_4.StrongLimit
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Trace-Class Diagonal Operators and Trace-Norm Strong Limits on Hilbert Spaces

This module establishes trace-norm strong-limit convergence for finite-rank operators, the
finite-dimensional characterization of trace-class identity operators on Hilbert spaces, and exact
finite-rank, trace-class, nuclear-operator, extended nuclear-gauge, trace-norm, and operator-trace
formulas for positive antitone diagonal operators on `ℓ²(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`). All results are
proved under standard Lean axioms.

## Main results

- `PaperLib.ContinuousLinearMap.tendsto_traceNorm_comp_zero_of_hasFiniteRange`: any strongly null
  filter of bounded operators composed on the left with a finite-rank operator converges to `0` in
  real trace norm, with no uniform norm bound or completeness hypothesis.
- `PaperLib.ContinuousLinearMap.id_mem_traceClassTwoSidedIdeal_iff_finiteDimensional`: the identity
  operator on a complete Hilbert space `H` belongs to the trace-class two-sided ideal if and only
  if `H` is finite-dimensional.
- `PaperLib.lp.hasFiniteRange_diagonalCLM_ofAntitone_iff`,
  `PaperLib.lp.not_hasFiniteRange_diagonalCLM_ofAntitone_of_pos`: an antitone diagonal operator on
  `ℓ²(ℕ, 𝕜)` has finite rank if and only if its defining sequence eventually vanishes.
- `PaperLib.lp.nuclearENorm_diagonalCLM_ofAntitone`,
  `PaperLib.lp.mem_traceClass_diagonalCLM_ofAntitone_iff`,
  `PaperLib.lp.mem_traceClassTwoSidedIdeal_diagonalCLM_ofAntitone_iff`,
  `PaperLib.lp.mem_nuclearOperators_diagonalCLM_ofAntitone_iff`: exact extended nuclear gauge and
  trace-class / nuclear membership characterizations for antitone diagonal operators on `ℓ²(ℕ, 𝕜)`.
- `PaperLib.lp.traceNorm_diagonalCLM_ofAntitone`,
  `PaperLib.lp.operatorTrace_diagonalCLM_ofAntitone`: exact real trace-norm and scalar
  operator-trace formulas `∑' n, (c n : ℝ)` for summable antitone diagonal operators on `ℓ²(ℕ, 𝕜)`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace PaperLib

namespace ContinuousLinearMap

section TraceNormStrongLimit

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Any strongly null filter of bounded operators composed on the left with a finite-rank operator
`T` converges to `0` in real trace norm `(P i ∘L T).traceNorm`, with no uniform norm bound and no
completeness or Hilbert-space assumptions. -/
theorem tendsto_traceNorm_comp_zero_of_hasFiniteRange {l : Filter ι}
    {P : ι → F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.toLinearMap.HasFiniteRange)
    (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 0)) :
    Tendsto (fun i ↦ (P i ∘L T).traceNorm) l (𝓝 0) := by
  simp_rw [_root_.ContinuousLinearMap.traceNorm_def]
  exact _root_.ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_zero_of_hasFiniteRange hT hP

end TraceNormStrongLimit

section TraceClassIdentity

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The identity operator on a complete Hilbert space `H` belongs to the trace-class two-sided
ideal if and only if `H` is finite-dimensional. -/
theorem id_mem_traceClassTwoSidedIdeal_iff_finiteDimensional :
    _root_.ContinuousLinearMap.id 𝕜 H ∈ TauCeti.traceClassTwoSidedIdeal 𝕜 H ↔
      FiniteDimensional 𝕜 H := by
  constructor
  · intro hid
    by_contra hinf
    rw [TauCeti.mem_traceClassTwoSidedIdeal_iff, TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass,
      _root_.ContinuousLinearMap.nuclearENorm_id_eq_top hinf] at hid
    exact lt_irrefl ∞ hid
  · intro hfd
    rw [TauCeti.mem_traceClassTwoSidedIdeal_iff]
    exact _root_.ContinuousLinearMap.hasFiniteRange_mem_traceClass
      (LinearMap.HasFiniteRange.of_finite_dom
        (f := (_root_.ContinuousLinearMap.id 𝕜 H).toLinearMap))

end TraceClassIdentity

end ContinuousLinearMap

namespace lp

section DiagonalTraceClass

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An antitone diagonal operator on `ℓ²(ℕ, 𝕜)` has finite rank if and only if its defining
sequence vanishes at some index `N : ℕ` (and hence for all `n ≥ N`). -/
theorem hasFiniteRange_diagonalCLM_ofAntitone_iff {c : ℕ → ℝ≥0} (hc : Antitone c) :
    (_root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)).toLinearMap.HasFiniteRange ↔
      ∃ N : ℕ, c N = 0 := by
  let D := _root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)
  constructor
  · intro hfin
    have : Module.Finite 𝕜 D.toLinearMap.range := Module.Finite.iff_fg.mpr hfin
    set k : ℕ := Module.finrank 𝕜 D.toLinearMap.range
    have hrank : D.rank ≤ k := by
      have hEq : D.toLinearMap.rank = (k : Cardinal) :=
        (Module.finrank_eq_rank 𝕜 D.toLinearMap.range).symm
      exact hEq.le
    have hzero : D.singularValue k = 0 :=
      _root_.ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrank
    rw [_root_.lp.singularValue_diagonalCLM_ofAntitone hc k] at hzero
    exact ⟨k, hzero⟩
  · rintro ⟨N, hN⟩
    let S : Submodule 𝕜 (ℓ^2(ℕ, 𝕜)) :=
      Submodule.span 𝕜 (Set.range fun i : Fin N ↦
        _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i.1 (1 : 𝕜))
    have hle : D.toLinearMap.range ≤ S := by
      rintro _ ⟨x, rfl⟩
      have hsum : D x = ∑ i : Fin N,
          (D x i.1) • _root_.lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i.1 (1 : 𝕜) := by
        ext n
        rw [_root_.lp.coeFn_sum, Finset.sum_apply]
        by_cases hn : n < N
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp [_root_.lp.single_apply]
          · intro i _ hne
            have hne' : n ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [_root_.lp.single_apply, hne']
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
        · have hge : N ≤ n := Nat.le_of_not_lt hn
          have hcn : c n = 0 := le_antisymm ((hc hge).trans hN.le) zero_le
          have hDx : D x n = 0 := by
            simp [D, _root_.lp.diagonalCLM_apply, _root_.lp.ofAntitone_apply, hcn]
          rw [hDx, Finset.sum_eq_zero]
          intro i _
          have hne' : n ≠ i.1 := by omega
          simp [_root_.lp.single_apply, hne']
      change D x ∈ S
      rw [hsum]
      exact Submodule.sum_mem S fun i _ ↦
        Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩)
    have hS : Module.Finite 𝕜 S :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
    have hR : Module.Finite 𝕜 D.toLinearMap.range :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact Module.Finite.iff_fg.mp hR

/-- A strictly positive antitone diagonal operator on `ℓ²(ℕ, 𝕜)` does not have finite rank. -/
theorem not_hasFiniteRange_diagonalCLM_ofAntitone_of_pos {c : ℕ → ℝ≥0} (hc : Antitone c)
    (hpos : ∀ n, 0 < c n) :
    ¬ (_root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)).toLinearMap.HasFiniteRange := by
  rw [hasFiniteRange_diagonalCLM_ofAntitone_iff hc]
  rintro ⟨N, hN⟩
  exact (hpos N).ne' hN

/-- Exact extended nuclear gauge of an antitone diagonal operator on `ℓ²(ℕ, 𝕜)`. -/
theorem nuclearENorm_diagonalCLM_ofAntitone {c : ℕ → ℝ≥0} (hc : Antitone c) :
    (_root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)).nuclearENorm =
      ∑' n : ℕ, (c n : ℝ≥0∞) := by
  rw [_root_.ContinuousLinearMap.nuclearENorm_def]
  simp_rw [_root_.lp.singularValue_diagonalCLM_ofAntitone hc]

/-- An antitone diagonal operator on `ℓ²(ℕ, 𝕜)` belongs to the trace-class finite submodule if and
only if its defining sequence is summable. -/
theorem mem_traceClass_diagonalCLM_ofAntitone_iff {c : ℕ → ℝ≥0} (hc : Antitone c) :
    _root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
          ℓ^2(ℕ, 𝕜) ℓ^2(ℕ, 𝕜)).finiteSubmodule ↔
      Summable c := by
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
  exact summable_congr fun n ↦ _root_.lp.singularValue_diagonalCLM_ofAntitone hc n

/-- An antitone diagonal operator on `ℓ²(ℕ, 𝕜)` belongs to the trace-class two-sided ideal if and
only if its defining sequence is summable. -/
theorem mem_traceClassTwoSidedIdeal_diagonalCLM_ofAntitone_iff {c : ℕ → ℝ≥0} (hc : Antitone c) :
    _root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc) ∈
        TauCeti.traceClassTwoSidedIdeal 𝕜 ℓ^2(ℕ, 𝕜) ↔
      Summable c := by
  rw [TauCeti.mem_traceClassTwoSidedIdeal_iff, mem_traceClass_diagonalCLM_ofAntitone_iff hc]

/-- An antitone diagonal operator on `ℓ²(ℕ, 𝕜)` is a projective nuclear operator if and only if
its defining sequence is summable. -/
theorem mem_nuclearOperators_diagonalCLM_ofAntitone_iff {c : ℕ → ℝ≥0} (hc : Antitone c) :
    _root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc) ∈
        TauCeti.nuclearOperators 𝕜 ℓ^2(ℕ, 𝕜) ℓ^2(ℕ, 𝕜) ↔
      Summable c := by
  rw [← TauCeti.mem_traceClassTwoSidedIdeal_iff_mem_nuclearOperators,
    mem_traceClassTwoSidedIdeal_diagonalCLM_ofAntitone_iff hc]

/-- Exact real trace norm of a summable antitone diagonal operator on `ℓ²(ℕ, 𝕜)`. -/
theorem traceNorm_diagonalCLM_ofAntitone {c : ℕ → ℝ≥0} (hc : Antitone c) (hsum : Summable c) :
    (_root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)).traceNorm =
      ∑' n : ℕ, (c n : ℝ) := by
  rw [_root_.ContinuousLinearMap.traceNorm_def, nuclearENorm_diagonalCLM_ofAntitone hc]
  have hsum_r : Summable fun n : ℕ ↦ (c n : ℝ) := NNReal.summable_coe.2 hsum
  simp_rw [← ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ NNReal.coe_nonneg _) hsum_r,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ NNReal.coe_nonneg _)]

/-- Exact scalar operator trace of a summable antitone diagonal operator on `ℓ²(ℕ, 𝕜)`. -/
theorem operatorTrace_diagonalCLM_ofAntitone {c : ℕ → ℝ≥0} (hc : Antitone c) (hsum : Summable c) :
    (_root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)).operatorTrace =
      ((∑' n : ℕ, (c n : ℝ) : ℝ) : 𝕜) := by
  let D := _root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone 𝕜 hc)
  have hpos : D.IsPositive := _root_.lp.isPositive_diagonalCLM_ofAntitone hc
  have htc : D ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
      ℓ^2(ℕ, 𝕜) ℓ^2(ℕ, 𝕜)).finiteSubmodule :=
    (mem_traceClass_diagonalCLM_ofAntitone_iff (𝕜 := 𝕜) hc).2 hsum
  have htr := _root_.ContinuousLinearMap.ofReal_traceNorm_eq_operatorTrace_modulus htc
  rw [hpos.modulus_eq, traceNorm_diagonalCLM_ofAntitone hc hsum] at htr
  exact htr.symm

end DiagonalTraceClass

end lp

section NonVacuity

private noncomputable def geomHalfNNSeq : ℕ → ℝ≥0 :=
  fun n ↦ (2⁻¹ : ℝ≥0) ^ n

private theorem geomHalfNNSeq_antitone : Antitone geomHalfNNSeq :=
  antitone_nat_of_succ_le fun n ↦ by
    simp only [geomHalfNNSeq, pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)

/-- Non-vacuity check on `ℓ²(ℕ, ℂ)` exhibiting a positive non-finite-rank trace-class diagonal
operator of trace norm and operator trace `2`, separability of the trace-class Banach carrier,
non-membership of `id`, and a strongly null sequence not converging in operator norm. -/
example :
    ∃ D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      D.IsPositive ∧
      ¬ D.toLinearMap.HasFiniteRange ∧
      D ∈ TauCeti.traceClassTwoSidedIdeal ℂ ℓ^2(ℕ, ℂ) ∧
      D ∈ TauCeti.nuclearOperators ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) ∧
      D.traceNorm = 2 ∧
      D.operatorTrace = 2 ∧
      Nonempty (TopologicalSpace.SeparableSpace
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).Carrier) ∧
      _root_.ContinuousLinearMap.id ℂ ℓ^2(ℕ, ℂ) ∉
        TauCeti.traceClassTwoSidedIdeal ℂ ℓ^2(ℕ, ℂ) ∧
      ∃ P : ℕ → ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
        (∀ x, Tendsto (fun n ↦ P n x) atTop (𝓝 0)) ∧ ¬ Tendsto P atTop (𝓝 0) := by
  let H := ℓ^2(ℕ, ℂ)
  let D : H →L[ℂ] H :=
    _root_.lp.diagonalCLM (p := 2) (_root_.lp.ofAntitone ℂ geomHalfNNSeq_antitone)
  have hpos : D.IsPositive := _root_.lp.isPositive_diagonalCLM_ofAntitone geomHalfNNSeq_antitone
  have hnotfin : ¬ D.toLinearMap.HasFiniteRange :=
    PaperLib.lp.not_hasFiniteRange_diagonalCLM_ofAntitone_of_pos geomHalfNNSeq_antitone
      fun n ↦ pow_pos (by norm_num) n
  have hsum_real : HasSum (fun n : ℕ ↦ ((geomHalfNNSeq n : ℝ≥0) : ℝ)) 2 := by
    have h := hasSum_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    simpa [geomHalfNNSeq, show (1 - (2⁻¹ : ℝ))⁻¹ = 2 by norm_num] using h
  have hsum_nn : Summable geomHalfNNSeq := NNReal.summable_coe.1 hsum_real.summable
  have hD_ideal : D ∈ TauCeti.traceClassTwoSidedIdeal ℂ H :=
    (PaperLib.lp.mem_traceClassTwoSidedIdeal_diagonalCLM_ofAntitone_iff
      geomHalfNNSeq_antitone).2 hsum_nn
  have hD_nuc : D ∈ TauCeti.nuclearOperators ℂ H H :=
    (PaperLib.lp.mem_nuclearOperators_diagonalCLM_ofAntitone_iff
      geomHalfNNSeq_antitone).2 hsum_nn
  have hD_tnorm : D.traceNorm = 2 := by
    rw [PaperLib.lp.traceNorm_diagonalCLM_ofAntitone geomHalfNNSeq_antitone hsum_nn,
      hsum_real.tsum_eq]
  have hD_trace : D.operatorTrace = 2 := by
    rw [PaperLib.lp.operatorTrace_diagonalCLM_ofAntitone geomHalfNNSeq_antitone hsum_nn,
      hsum_real.tsum_eq]
    norm_num
  have hsepH : TopologicalSpace.SeparableSpace H :=
    _root_.lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hsepTC : TopologicalSpace.SeparableSpace
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
    TauCeti.separableSpace_traceClass_of_separableSpace
  have hinf : ¬ FiniteDimensional ℂ H := fun _ ↦
    hnotfin (LinearMap.HasFiniteRange.of_finite_dom (f := D.toLinearMap))
  have hnot_id : _root_.ContinuousLinearMap.id ℂ H ∉ TauCeti.traceClassTwoSidedIdeal ℂ H := by
    rwa [PaperLib.ContinuousLinearMap.id_mem_traceClassTwoSidedIdeal_iff_finiteDimensional]
  obtain ⟨P, hP_pw, -, -, hP_not_norm⟩ :=
    _root_.ContinuousLinearMap.exists_tendsto_pointwise_zero_not_tendsto_norm ℂ
  exact ⟨D, hpos, hnotfin, hD_ideal, hD_nuc, hD_tnorm, hD_trace, ⟨hsepTC⟩, hnot_id,
    ⟨P, hP_pw, hP_not_norm⟩⟩

end NonVacuity

end PaperLib
