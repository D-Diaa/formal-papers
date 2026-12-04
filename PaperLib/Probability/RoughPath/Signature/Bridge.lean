/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RoughPath.Signature.Basic
public import PaperLib.Probability.RoughPath.Signature.ControlODE
public import PaperLib.Probability.RoughPath.Signature.Shuffle

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled Signature ODE and Young Signature Bridge

This module establishes the canonical identification between Picard Young signatures
`RoughPath.truncatedSignature` and Carathéodory controlled signature ODE solutions
`RoughPath.sigControlSol`, together with left-multiplication decomposition and shuffle-group
invariance along arbitrary $L^2([s_0, t_0], E)$ controls.

## Main declarations

- `RoughPath.sigControlSol_one_eq_truncatedSignature`: along $x \in H^1([s_0, t_0], E)$ with
  derivative $a$, `sigControlSol N a s₀ t₀ 1 t = truncatedSignature N x s₀ t`
  for $t \in [s_0, t_0]$.
- `RoughPath.sigControlSol_eq_left_mul_truncatedSignature`: general initial-value decomposition
  `sigControlSol N a s₀ t₀ g₀ t = g₀ * truncatedSignature N (fun r ↦ ∫ u in s₀..r, a u) s₀ t`.
- `RoughPath.sigControlSol_hasShuffleRelations`, `RoughPath.sigControlSol_mem_shuffleUnitsSubgroup`,
  `RoughPath.sigControlSol_one_mem_shuffleUnitsSubgroup`: Ree shuffle-relation and Carnot
  group invariance along arbitrary $L^2$-controlled signature flows.
-/

@[expose] public section

open MeasureTheory Set

namespace RoughPath

section SignatureControlBridge

variable {ι : Type*} [Fintype ι]

private lemma integrableOn_of_memLp_two {E : Type*} [NormedAddCommGroup E] {a : ℝ → E}
    {s₀ t₀ : ℝ} (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀))) :
    IntegrableOn a (Icc s₀ t₀) := by
  let _ : Fact (volume (Icc s₀ t₀) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact memLp_one_iff_integrable.mp (ha.mono_exponent one_le_two)

private lemma isSobolevH1On_primitive_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ → E} {s₀ t₀ : ℝ} (hs₀t₀ : s₀ ≤ t₀)
    (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀))) :
    IsSobolevH1On (fun r ↦ ∫ u in s₀..r, a u) a s₀ t₀ := by
  have ha₁ : IntegrableOn a (Icc s₀ t₀) := integrableOn_of_memLp_two ha
  have ha_iv : IntervalIntegrable a volume s₀ t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀t₀).mpr ha₁
  have hy_cont : ContinuousOn (fun r ↦ ∫ u in s₀..r, a u) (Icc s₀ t₀) :=
    uIcc_of_le hs₀t₀ ▸ intervalIntegral.continuousOn_primitive_interval' ha_iv left_mem_uIcc
  refine ⟨hs₀t₀, hy_cont, ha, fun r _ ↦ ?_⟩
  simp

/-- **Identification of Young signatures with controlled Carathéodory ODE solutions.** Along any
Sobolev $H^1$ path `IsSobolevH1On x a s₀ t₀` with
$x : \mathbb{R} \to \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$,
`sigControlSol N a s₀ t₀ 1 t = truncatedSignature N x s₀ t` for all $t \in [s_0, t_0]$. -/
theorem sigControlSol_one_eq_truncatedSignature (N : ℕ) {x a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ t : ℝ} (hx : IsSobolevH1On x a s₀ t₀) (ht : t ∈ Icc s₀ t₀) :
    sigControlSol N a s₀ t₀ 1 t = truncatedSignature N x s₀ t := by
  have hs₀ : s₀ ∈ Icc s₀ t₀ := left_mem_Icc.mpr hx.le
  have hS_cont : ContinuousOn (truncatedSignature N x s₀) (Icc s₀ t₀) :=
    continuousOn_truncatedSignature hx.continuousOn hx.boundedVariationOn hs₀
  have hS_eq : ∀ r ∈ Icc s₀ t₀,
      truncatedSignature N x s₀ r =
        1 + ∫ τ in s₀..r, sigControlDrift N a τ (truncatedSignature N x s₀ τ) := fun r hr ↦ by
    simpa only [sigControlDrift_apply] using
      truncatedSignature_eq_one_add_intervalIntegral_of_isSobolevH1On hx hr
  exact (eqOn_sigControlSol_of_eq_add_intervalIntegral hx.le hx.integrableOn hS_cont hS_eq ht).symm

/-- **General initial-state decomposition of controlled signature flows.** For any
$a \in L^2([s_0, t_0], \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota)$, initial tensor $g_0$, and
$t \in [s_0, t_0]$,
`sigControlSol N a s₀ t₀ g₀ t = g₀ * truncatedSignature N (fun r ↦ ∫ u in s₀..r, a u) s₀ t`. -/
theorem sigControlSol_eq_left_mul_truncatedSignature (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ t : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    (g₀ : TruncatedTensor ℝ ι N) (ht : t ∈ Icc s₀ t₀) :
    sigControlSol N a s₀ t₀ g₀ t =
      g₀ * truncatedSignature N (fun r ↦ ∫ u in s₀..r, a u) s₀ t := by
  have hy_h1 := isSobolevH1On_primitive_of_memLp_two hs₀t₀ ha
  calc
    sigControlSol N a s₀ t₀ g₀ t = sigControlSol N a s₀ t₀ (g₀ * 1) t := by rw [mul_one]
    _ = g₀ * sigControlSol N a s₀ t₀ 1 t := sigControlSol_left_mul N a s₀ t₀ g₀ 1 t
    _ = g₀ * truncatedSignature N (fun r ↦ ∫ u in s₀..r, a u) s₀ t := by
      rw [sigControlSol_one_eq_truncatedSignature N hy_h1 ht]

/-- **Shuffle-locus invariance of controlled signature flows.** If `g₀.HasShuffleRelations` and
$a \in L^2([s_0, t_0], E)$, then `sigControlSol N a s₀ t₀ g₀ t` satisfies Ree's shuffle relations
for all $t \in [s_0, t_0]$. -/
theorem sigControlSol_hasShuffleRelations (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ t : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    {g₀ : TruncatedTensor ℝ ι N} (hg₀ : g₀.HasShuffleRelations) (ht : t ∈ Icc s₀ t₀) :
    (sigControlSol N a s₀ t₀ g₀ t).HasShuffleRelations := by
  have hy_h1 := isSobolevH1On_primitive_of_memLp_two hs₀t₀ ha
  rw [sigControlSol_eq_left_mul_truncatedSignature N hs₀t₀ ha g₀ ht]
  exact hg₀.mul (hasShuffleRelations_truncatedSignature hy_h1.continuousOn hy_h1.boundedVariationOn
    (left_mem_Icc.mpr hs₀t₀) ht)

/-- **Shuffle-unit subgroup invariance of `sigControlSol`.** Whenever
$g_0 \in G^N_{\mathrm{shuf}}(E)$ and $a \in L^2([s_0, t_0], E)$, `sigControlSol N a s₀ t₀ g₀ t`
belongs to `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N` for all $t \in [s_0, t_0]$. -/
theorem sigControlSol_mem_shuffleUnitsSubgroup (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ t : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    {g₀ : (TruncatedTensor ℝ ι N)ˣ} (hg₀ : g₀ ∈ TruncatedTensor.shuffleUnitsSubgroup ℝ ι N)
    (ht : t ∈ Icc s₀ t₀) :
    (sigControlSol_hasShuffleRelations N hs₀t₀ ha hg₀ ht).toShuffleUnits.1 ∈
      TruncatedTensor.shuffleUnitsSubgroup ℝ ι N :=
  sigControlSol_hasShuffleRelations N hs₀t₀ ha hg₀ ht

/-- Starting at the identity $1$, every controlled signature trajectory
`sigControlSol N a s₀ t₀ 1 t` lies in `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N`
on $[s_0, t_0]$. -/
theorem sigControlSol_one_mem_shuffleUnitsSubgroup (N : ℕ) {a : ℝ → EuclideanSpace ℝ ι}
    {s₀ t₀ t : ℝ} (hs₀t₀ : s₀ ≤ t₀) (ha : MemLp a 2 (volume.restrict (Icc s₀ t₀)))
    (ht : t ∈ Icc s₀ t₀) :
    (sigControlSol_hasShuffleRelations N hs₀t₀ ha TruncatedTensor.hasShuffleRelations_one
      ht).toShuffleUnits.1 ∈ TruncatedTensor.shuffleUnitsSubgroup ℝ ι N :=
  sigControlSol_hasShuffleRelations N hs₀t₀ ha TruncatedTensor.hasShuffleRelations_one ht

end SignatureControlBridge

end RoughPath
