/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ContinuityClosed
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.LinearInvertibility
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.MongeAmpereDeriv

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Continuity-Method Existence of Cheng–Yau Potentials on Smooth Strictly Convex Domains

We assemble the continuity method on the unit interval `Icc (0 : ℝ) 1` in the Blaschke-weighted
Hölder Banach spaces `WeightedC2Alpha D r₀` and `WeightedC0Alpha D r₀`:

- **Initial point (`t = 0`)**: `ψ = 0` solves `mongeAmpereMap D hr₀ 0 = -logF₀Weighted D r₀`.
- **Closedness**: `isClosed_continuitySet` from `ContinuityClosed.lean` (uniform `C^0`, `C^2`,
  Calabi `C^3`, and Schauder `C^{2,1/2}` a priori estimates + Arzelà–Ascoli).
- **Relative openness**: at any admissible solution `ψ₀`, `hasStrictFDerivAt_mongeAmpereMap`
  computes the strict Fréchet derivative as `linearOpCLM D hr₀ ψ₀ hψ₀ 2 (2 * (n + 1))`,
  `linearOpCLE` proves it is a Banach-space linear isomorphism, Mathlib's inverse function theorem
  (`HasStrictFDerivAt.map_nhds_eq_of_equiv`) yields admissible solutions for nearby `t`, and
  `contDiffOn_weightedPotential_of_continuityPDE` bootstraps them to `C^∞`.
- **Endpoint (`t = 1`)**: connectedness of `[0, 1]` yields `1 ∈ S`, and
  `isChengYauPotential_of_mongeAmpereMap_zero` produces a classical Cheng–Yau Monge–Ampère
  potential `IsChengYauPotential D.domain u`.

## Main results

- `TauCeti.exists_isChengYauPotential_smoothStrictlyConvexDomain`: every smooth strictly convex
  bounded domain `D ⊆ ℝⁿ` (`n ≥ 1`) admits a classical Cheng–Yau Monge–Ampère potential.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

/-- **Existence of classical Cheng–Yau Monge–Ampère potentials on smooth strictly convex bounded
domains**: for every `n ≥ 1` and every `D : SmoothStrictlyConvexDomain n`, there exists
`u : EuclideanSpace ℝ (Fin n) → ℝ` satisfying `IsChengYauPotential D.domain u`. -/
theorem exists_isChengYauPotential_smoothStrictlyConvexDomain {n : ℕ} (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsChengYauPotential D.domain u := by
  obtain ⟨r₀, hr₀⟩ := D.exists_uniformChartRadius
  let S : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
    ∃ ψ : WeightedC2Alpha D r₀, IsAdmissibleWeight D r₀ ψ ∧
      ContDiffOn ℝ ∞ (weightedPotential D ψ) D.domain ∧
      mongeAmpereMap D hr₀ ψ = -(1 - t) • logF₀Weighted D r₀}
  have hS_zero : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one, 0, isAdmissibleWeight_zero D r₀, ?_, ?_⟩
    · have heq0 : weightedPotential D (0 : WeightedC2Alpha D r₀) = D.u₀ :=
        funext (weightedPotential_zero D)
      rw [heq0]
      exact D.contDiffOn_u₀
    · rw [mongeAmpereMap_zero D hr₀]
      simp
  have hS_closed : IsClosed S := isClosed_continuitySet hn D hr₀
  let T : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' S
  have hT_closed : IsClosed T := hS_closed.preimage continuous_subtype_val
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t₀, ht₀_Icc⟩ ht₀
    obtain ⟨-, ψ₀, hψ₀_adm, -, hψ₀_MA⟩ := ht₀
    have hc : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    let e : WeightedC2Alpha D r₀ ≃L[ℝ] WeightedC0Alpha D r₀ :=
      linearOpCLE D hr₀ ψ₀ hψ₀_adm 2 hc
    have hfderiv : HasStrictFDerivAt (mongeAmpereMap D hr₀)
        (e : WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀) ψ₀ := by
      rw [linearOpCLE_toContinuousLinearMap]
      exact hasStrictFDerivAt_mongeAmpereMap D hr₀ hψ₀_adm
    have hmap_nhds : map (mongeAmpereMap D hr₀) (𝓝 ψ₀) = 𝓝 (mongeAmpereMap D hr₀ ψ₀) :=
      hfderiv.map_nhds_eq_of_equiv
    let W : Set (WeightedC2Alpha D r₀) := {ψ | IsAdmissibleWeight D r₀ ψ}
    have hW_nhds : W ∈ 𝓝 ψ₀ := (isOpen_admissibleWeight D hr₀).mem_nhds hψ₀_adm
    have himg_nhds : mongeAmpereMap D hr₀ '' W ∈ 𝓝 (mongeAmpereMap D hr₀ ψ₀) := by
      rw [← hmap_nhds]
      exact Filter.image_mem_map hW_nhds
    let γ : ℝ → WeightedC0Alpha D r₀ := fun t ↦ -(1 - t) • logF₀Weighted D r₀
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).neg).smul continuous_const
    have hγ_nhds : γ ⁻¹' (mongeAmpereMap D hr₀ '' W) ∈ 𝓝 t₀ :=
      hγ_cont.continuousAt.preimage_mem_nhds (by simpa [γ, hψ₀_MA] using himg_nhds)
    have hsub_nhds : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹'
        (γ ⁻¹' (mongeAmpereMap D hr₀ '' W)) ∈ 𝓝 (⟨t₀, ht₀_Icc⟩ : Icc (0 : ℝ) 1) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hγ_nhds
    refine Filter.mem_of_superset hsub_nhds ?_
    rintro ⟨t, ht_Icc⟩ ⟨ψ, hψ_adm, hψ_eq⟩
    refine ⟨ht_Icc, ψ, hψ_adm, ?_, hψ_eq⟩
    exact contDiffOn_weightedPotential_of_continuityPDE hn D hr₀ hψ_adm hψ_eq
  have hconn : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hT_univ : T = Set.univ := by
    rcases (@isClopen_iff _ _ hconn.toPreconnectedSpace T).mp ⟨hT_closed, hT_open⟩ with
      hEmpty | hUniv
    · exfalso
      have h0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T := hS_zero
      rw [hEmpty] at h0
      exact h0
    · exact hUniv
  have h1_mem : (1 : ℝ) ∈ S := by
    have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T := by
      rw [hT_univ]
      exact Set.mem_univ _
    exact h1
  obtain ⟨-, ψ, hψ_adm, hψ_cd, hψ_MA⟩ := h1_mem
  have hMA0 : mongeAmpereMap D hr₀ ψ = 0 := by simpa using hψ_MA
  exact ⟨weightedPotential D ψ,
    isChengYauPotential_of_mongeAmpereMap_zero D hr₀ hψ_adm hψ_cd hMA0⟩

end TauCeti
