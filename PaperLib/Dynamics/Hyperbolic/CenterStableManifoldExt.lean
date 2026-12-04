/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.UnitCircleSplitting

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Center-Stable Manifolds and Unconditional Saddle Avoidance

This module proves the local center-stable Hadamard graph transform theorem for maps on
finite-dimensional real normed spaces decomposed via `Dynamics.UnitCircleSplitting`, establishes
additive Haar nullity of continuous graphs over nontrivial factors and preimages of Haar-null sets
under globally locally invertible `C¹` maps, and deduces the unconditional discrete-time
saddle-avoidance theorem (Lee, Panageas, Piliouras, Simchowitz, Jordan, and Recht, 2019): for
every `C¹` map `F : E → E` with everywhere invertible Fréchet derivative on a finite-dimensional
real normed Borel space `E`, the set of initial states whose forward orbits converge to fixed points
with at least one complex eigenvalue of modulus strictly greater than `1` has Haar (and Lebesgue)
measure zero. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Dynamics.exists_centerStableGraph_of_unitCircleSplitting`: local `1`-Lipschitz center-stable
  graph `τ_b : BoundedContinuousFunction S.Ecs S.Eu` (`τ_b 0 = 0`) capturing every forward orbit
  remaining in a small closed ball around `p`.
* `MeasureTheory.addHaar_graph_eq_zero_of_continuous`,
  `MeasureTheory.volume_graph_eq_zero_of_continuous`: additive Haar and canonical `volume` nullity
  of the graph `{z : Es × Eu | z.2 = τ z.1}` of a continuous map into a nontrivial factor `Eu`.
* `MeasureTheory.addHaar_preimage_eq_zero_of_contDiff_isInvertible`,
  `MeasureTheory.volume_preimage_eq_zero_of_contDiff_isInvertible`: preimages of Haar-null and
  `volume`-null sets under `C¹` maps with everywhere invertible Fréchet derivative are null.
* `Dynamics.addHaar_tendsto_unstableFixedPoints_eq_zero`,
  `Dynamics.volume_tendsto_unstableFixedPoints_eq_zero`,
  `Dynamics.addHaar_tendsto_realUnstableFixedPoints_eq_zero`,
  `Dynamics.volume_tendsto_realUnstableFixedPoints_eq_zero`,
  `MeasureTheory.measure_tendsto_unstableFixedPoints_eq_zero_of_absolutelyContinuous`:
  unconditional discrete-time saddle-avoidance measure-zero theorems for complex-eigenvalue and
  real-eigenvector strictly unstable fixed points, plus the absolutely continuous measure corollary.
* `Dynamics.exists_nontrivial_addHaar_tendsto_unstableFixedPoints`,
  `Dynamics.not_addHaar_tendsto_fixedPoints_id`: concrete non-vacuity and unit-circle sharpness
  theorems on `ℝ × ℝ` and `ℝ`.

## References

* J. D. Lee, I. Panageas, G. Piliouras, M. Simchowitz, M. I. Jordan, and B. Recht,
  *First-order methods almost always avoid strict saddle points*, Math. Program. **176** (2019),
  311–337, `doi:10.1007/s10107-019-01374-3`.
* M. Shub, *Global Stability of Dynamical Systems*, Springer-Verlag, New York, 1987,
  `doi:10.1007/978-1-4757-1947-5`, `ISBN 978-0-387-96395-2`.
* M. W. Hirsch, C. C. Pugh, and M. Shub, *Invariant Manifolds*, Lecture Notes in Mathematics
  **583**, Springer-Verlag, Berlin, 1977, `doi:10.1007/bfb0092042`, `ISBN 978-3-540-08148-7`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill Book Company, New York, 1987,
  `ISBN 0-07-100276-6`.

## Tags

center-stable manifold, Hadamard graph transform, saddle avoidance, Haar measure, diffeomorphism
-/

public section

open Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal

/-! ### 1. Local Center-Stable Hadamard Graph Transform -/

namespace Dynamics

universe u v

private lemma approximates_zero_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : E → F}
    (hN : HasStrictFDerivAt N (0 : E →L[ℝ] F) 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ LipschitzOnWith η N (closedBall 0 r) := by
  obtain ⟨s, hs_nhds, hs_app⟩ := hN.approximates_deriv_on_nhds (Or.inr hη)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  refine ⟨r₁ / 2, half_pos hr₁, ?_⟩
  have hsub : closedBall (0 : E) (r₁ / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  simpa using (hs_app.mono_set hsub).lipschitzOnWith

private noncomputable def radialCutoff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : E → F) (r : ℝ) : E → F :=
  fun z ↦ N (TauCeti.radialRetraction r z)

private lemma radialCutoff_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Zero F] {N : E → F} {r : ℝ} (hr : 0 ≤ r) (hN0 : N 0 = 0) :
    radialCutoff N r 0 = 0 := by
  change N (TauCeti.radialRetraction r 0) = 0
  rw [TauCeti.radialRetraction_of_norm_le (by simpa only [norm_zero] using hr), hN0]

private lemma radialCutoff_eq_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → F} {r : ℝ} {z : E} (hz : z ∈ closedBall (0 : E) r) :
    radialCutoff N r z = N z := by
  change N (TauCeti.radialRetraction r z) = N z
  rw [TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp hz)]

private lemma norm_radialCutoff_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {N : E → F} {r : ℝ} (hr : 0 ≤ r) (hN0 : N 0 = 0) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) (z : E) :
    ‖radialCutoff N r z‖ ≤ (η : ℝ) * r := by
  have hmem : TauCeti.radialRetraction r z ∈ closedBall (0 : E) r :=
    TauCeti.radialRetraction_mem_closedBall hr z
  have hd := hN.dist_le_mul _ hmem _ (mem_closedBall_self hr)
  rw [hN0, dist_zero_right, dist_zero_right, TauCeti.norm_radialRetraction hr] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) η.coe_nonneg)

private lemma lipschitzWith_radialCutoff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {N : E → F} {r : ℝ} (hr : 0 ≤ r) {η : ℝ≥0}
    (hN : LipschitzOnWith η N (closedBall 0 r)) :
    LipschitzWith (2 * η) (radialCutoff N r) := by
  change LipschitzWith (2 * η) (N ∘ TauCeti.radialRetraction r)
  rw [mul_comm]
  exact hN.comp_radialRetraction hr

private lemma lipschitzWith_prod_fst_snd_le {α β γ : Type*}
    [NormedAddCommGroup α] [NormedAddCommGroup β] [NormedAddCommGroup γ]
    {f : α → β × γ} {ε : ℝ≥0} (hf : LipschitzWith ε f) {x₁ x₂ : α} {d : ℝ}
    (hd : ‖x₁ - x₂‖ ≤ d) :
    ‖(f x₁).1 - (f x₂).1‖ ≤ (ε : ℝ) * d ∧ ‖(f x₁).2 - (f x₂).2‖ ≤ (ε : ℝ) * d := by
  have hdiff : ‖f x₁ - f x₂‖ ≤ (ε : ℝ) * d := by
    have hlip := hf.dist_le_mul x₁ x₂
    rw [dist_eq_norm, dist_eq_norm] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hd ε.coe_nonneg)
  exact ⟨(norm_fst_le _).trans hdiff, (norm_snd_le _).trans hdiff⟩

private def centerStableGraphSet (Ecs : Type u) (Eu : Type v) [NormedAddCommGroup Ecs]
    [NormedAddCommGroup Eu] : Set (BoundedContinuousFunction Ecs Eu) :=
  {τ : BoundedContinuousFunction Ecs Eu | τ 0 = 0 ∧ LipschitzWith 1 ⇑τ}

private lemma isClosed_centerStableGraphSet (Ecs : Type u) (Eu : Type v) [NormedAddCommGroup Ecs]
    [NormedAddCommGroup Eu] : IsClosed (centerStableGraphSet Ecs Eu) := by
  have h1 : IsClosed {τ : BoundedContinuousFunction Ecs Eu | τ 0 = 0} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  have h2 : IsClosed {τ : BoundedContinuousFunction Ecs Eu | LipschitzWith 1 ⇑τ} := by
    simp_rw [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]
    have heq : {τ : BoundedContinuousFunction Ecs Eu | ∀ x y, dist (τ x) (τ y) ≤ dist x y} =
        ⋂ x : Ecs, ⋂ y : Ecs, {τ : BoundedContinuousFunction Ecs Eu |
          dist (τ x) (τ y) ≤ dist x y} := by
      ext τ; simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
    exact isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  exact h1.inter h2

private noncomputable def centerStableTransformRaw {Ecs : Type u} {Eu : Type v}
    [NormedAddCommGroup Ecs] [NormedSpace ℝ Ecs] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    (Acs : Ecs →L[ℝ] Ecs) (Au : Eu ≃L[ℝ] Eu) (Ncut : Ecs × Eu → Ecs × Eu)
    (C_N : ℝ) (hN_bd : ∀ z, ‖Ncut z‖ ≤ C_N) {ε₀ : ℝ≥0} (hN_lip : LipschitzWith ε₀ Ncut)
    (τ : BoundedContinuousFunction Ecs Eu) : BoundedContinuousFunction Ecs Eu :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ Au.symm (τ (Acs x + (Ncut (x, τ x)).1) - (Ncut (x, τ x)).2))
    (Au.symm.continuous.comp <|
      (τ.continuous.comp (Acs.continuous.add
        (continuous_fst.comp (hN_lip.continuous.comp (continuous_id.prodMk τ.continuous))))).sub
        (continuous_snd.comp (hN_lip.continuous.comp (continuous_id.prodMk τ.continuous))))
    (‖(Au.symm : Eu →L[ℝ] Eu)‖ * (‖τ‖ + C_N))
    fun x ↦ by
      calc ‖Au.symm (τ (Acs x + (Ncut (x, τ x)).1) - (Ncut (x, τ x)).2)‖
          ≤ ‖(Au.symm : Eu →L[ℝ] Eu)‖ *
              ‖τ (Acs x + (Ncut (x, τ x)).1) - (Ncut (x, τ x)).2‖ :=
            Au.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖(Au.symm : Eu →L[ℝ] Eu)‖ * (‖τ‖ + C_N) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖τ (Acs x + (Ncut (x, τ x)).1) - (Ncut (x, τ x)).2‖
                ≤ ‖τ (Acs x + (Ncut (x, τ x)).1)‖ + ‖(Ncut (x, τ x)).2‖ := norm_sub_le _ _
              _ ≤ ‖τ‖ + C_N := add_le_add (τ.norm_coe_le_norm _)
                  ((norm_snd_le _).trans (hN_bd _))

private lemma centerStableTransformRaw_apply {Ecs : Type u} {Eu : Type v}
    [NormedAddCommGroup Ecs] [NormedSpace ℝ Ecs] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    (Acs : Ecs →L[ℝ] Ecs) (Au : Eu ≃L[ℝ] Eu) (Ncut : Ecs × Eu → Ecs × Eu)
    (C_N : ℝ) (hN_bd : ∀ z, ‖Ncut z‖ ≤ C_N) {ε₀ : ℝ≥0} (hN_lip : LipschitzWith ε₀ Ncut)
    (τ : BoundedContinuousFunction Ecs Eu) (x : Ecs) :
    centerStableTransformRaw Acs Au Ncut C_N hN_bd hN_lip τ x =
      Au.symm (τ (Acs x + (Ncut (x, τ x)).1) - (Ncut (x, τ x)).2) := rfl

private lemma mapsTo_centerStableTransformRaw {Ecs : Type u} {Eu : Type v}
    [NormedAddCommGroup Ecs] [NormedSpace ℝ Ecs] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {Acs : Ecs →L[ℝ] Ecs} {Au : Eu ≃L[ℝ] Eu} {ρ β : ℝ}
    (hβ_pos : 0 < β) (hAcs : ‖Acs‖ ≤ ρ) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹)
    {Ncut : Ecs × Eu → Ecs × Eu} (hN0 : Ncut 0 = 0)
    {C_N : ℝ} (hN_bd : ∀ z, ‖Ncut z‖ ≤ C_N) {ε₀ : ℝ≥0} (hN_lip : LipschitzWith ε₀ Ncut)
    (hslope : β⁻¹ * (ρ + 2 * (ε₀ : ℝ)) ≤ 1) :
    MapsTo (centerStableTransformRaw Acs Au Ncut C_N hN_bd hN_lip)
      (centerStableGraphSet Ecs Eu) (centerStableGraphSet Ecs Eu) := by
  rintro τ ⟨hτ0, hτ_lip⟩
  refine ⟨?_, ?_⟩
  · rw [centerStableTransformRaw_apply, map_zero, hτ0]
    have h0 : (0, (0 : Eu)) = (0 : Ecs × Eu) := rfl
    rw [h0, hN0, Prod.fst_zero, Prod.snd_zero, add_zero, hτ0, sub_zero, map_zero]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp only [NNReal.coe_one, one_mul, centerStableTransformRaw_apply, dist_eq_norm]
    have hpair_norm : ‖((x₁, τ x₁) : Ecs × Eu) - (x₂, τ x₂)‖ ≤ ‖x₁ - x₂‖ := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub]
      refine max_le le_rfl ?_
      have hd := hτ_lip.dist_le_mul x₁ x₂
      rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd
    obtain ⟨hN1, hN2⟩ := lipschitzWith_prod_fst_snd_le hN_lip hpair_norm
    have hτ_diff : ‖τ (Acs x₁ + (Ncut (x₁, τ x₁)).1) - τ (Acs x₂ + (Ncut (x₂, τ x₂)).1)‖ ≤
        (ρ + (ε₀ : ℝ)) * ‖x₁ - x₂‖ := by
      have hd := hτ_lip.dist_le_mul (Acs x₁ + (Ncut (x₁, τ x₁)).1) (Acs x₂ + (Ncut (x₂, τ x₂)).1)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd
      refine hd.trans ?_
      calc ‖(Acs x₁ + (Ncut (x₁, τ x₁)).1) - (Acs x₂ + (Ncut (x₂, τ x₂)).1)‖
          = ‖Acs (x₁ - x₂) + ((Ncut (x₁, τ x₁)).1 - (Ncut (x₂, τ x₂)).1)‖ := by
            congr 1; rw [map_sub]; abel
        _ ≤ ‖Acs (x₁ - x₂)‖ + ‖(Ncut (x₁, τ x₁)).1 - (Ncut (x₂, τ x₂)).1‖ := norm_add_le _ _
        _ ≤ ρ * ‖x₁ - x₂‖ + (ε₀ : ℝ) * ‖x₁ - x₂‖ :=
            add_le_add ((Acs.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hAcs (norm_nonneg _))) hN1
        _ = (ρ + (ε₀ : ℝ)) * ‖x₁ - x₂‖ := (add_mul _ _ _).symm
    let u₁ := τ (Acs x₁ + (Ncut (x₁, τ x₁)).1) - (Ncut (x₁, τ x₁)).2
    let u₂ := τ (Acs x₂ + (Ncut (x₂, τ x₂)).1) - (Ncut (x₂, τ x₂)).2
    have hu_diff : ‖u₁ - u₂‖ ≤ (ρ + 2 * (ε₀ : ℝ)) * ‖x₁ - x₂‖ := by
      calc ‖u₁ - u₂‖
          = ‖(τ (Acs x₁ + (Ncut (x₁, τ x₁)).1) - τ (Acs x₂ + (Ncut (x₂, τ x₂)).1)) -
              ((Ncut (x₁, τ x₁)).2 - (Ncut (x₂, τ x₂)).2)‖ := by dsimp [u₁, u₂]; congr 1; abel
        _ ≤ ‖τ (Acs x₁ + (Ncut (x₁, τ x₁)).1) - τ (Acs x₂ + (Ncut (x₂, τ x₂)).1)‖ +
              ‖(Ncut (x₁, τ x₁)).2 - (Ncut (x₂, τ x₂)).2‖ := norm_sub_le _ _
        _ ≤ (ρ + (ε₀ : ℝ)) * ‖x₁ - x₂‖ + (ε₀ : ℝ) * ‖x₁ - x₂‖ := add_le_add hτ_diff hN2
        _ = (ρ + 2 * (ε₀ : ℝ)) * ‖x₁ - x₂‖ := by ring
    calc ‖Au.symm u₁ - Au.symm u₂‖
        = ‖Au.symm (u₁ - u₂)‖ := by rw [← map_sub]
      _ ≤ ‖(Au.symm : Eu →L[ℝ] Eu)‖ * ‖u₁ - u₂‖ := Au.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ β⁻¹ * ((ρ + 2 * (ε₀ : ℝ)) * ‖x₁ - x₂‖) :=
          mul_le_mul hAu hu_diff (norm_nonneg _) (inv_nonneg.mpr hβ_pos.le)
      _ = (β⁻¹ * (ρ + 2 * (ε₀ : ℝ))) * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm
      _ ≤ 1 * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hslope (norm_nonneg _)
      _ = ‖x₁ - x₂‖ := one_mul _

private lemma contractingWith_centerStableTransform {Ecs : Type u} {Eu : Type v}
    [NormedAddCommGroup Ecs] [NormedSpace ℝ Ecs] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    {Acs : Ecs →L[ℝ] Ecs} {Au : Eu ≃L[ℝ] Eu} {ρ β : ℝ}
    (hβ_pos : 0 < β) (hAcs : ‖Acs‖ ≤ ρ) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹)
    {Ncut : Ecs × Eu → Ecs × Eu} (hN0 : Ncut 0 = 0)
    {C_N : ℝ} (hN_bd : ∀ z, ‖Ncut z‖ ≤ C_N) {ε₀ : ℝ≥0} (hN_lip : LipschitzWith ε₀ Ncut)
    (hslope : β⁻¹ * (ρ + 2 * (ε₀ : ℝ)) ≤ 1)
    (hK : β⁻¹ * (1 + 2 * (ε₀ : ℝ)) < 1) :
    ContractingWith (Real.toNNReal (β⁻¹ * (1 + 2 * (ε₀ : ℝ))))
      ((mapsTo_centerStableTransformRaw hβ_pos hAcs hAu hN0 hN_bd hN_lip hslope).restrict
        (centerStableTransformRaw Acs Au Ncut C_N hN_bd hN_lip)
        (centerStableGraphSet Ecs Eu) (centerStableGraphSet Ecs Eu)) := by
  have hK_nn : 0 ≤ β⁻¹ * (1 + 2 * (ε₀ : ℝ)) := by positivity
  refine ⟨?_, ?_⟩
  · change (Real.toNNReal (β⁻¹ * (1 + 2 * (ε₀ : ℝ))) : ℝ) < 1
    rwa [Real.coe_toNNReal _ hK_nn]
  · rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨τ₁, _, hτ₁_lip⟩ ⟨τ₂, _, _⟩
    change dist (centerStableTransformRaw Acs Au Ncut C_N hN_bd hN_lip τ₁)
        (centerStableTransformRaw Acs Au Ncut C_N hN_bd hN_lip τ₂) ≤
      (Real.toNNReal (β⁻¹ * (1 + 2 * (ε₀ : ℝ))) : ℝ) * dist τ₁ τ₂
    rw [Real.coe_toNNReal _ hK_nn]
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
    rw [dist_eq_norm]
    simp only [centerStableTransformRaw_apply]
    have hpair : ‖((x, τ₁ x) : Ecs × Eu) - (x, τ₂ x)‖ ≤ dist τ₁ τ₂ := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, sub_self, norm_zero, Prod.snd_sub, ← dist_eq_norm]
      exact max_le dist_nonneg (BoundedContinuousFunction.dist_coe_le_dist x)
    obtain ⟨hN1, hN2⟩ := lipschitzWith_prod_fst_snd_le hN_lip hpair
    let w₁ := Acs x + (Ncut (x, τ₁ x)).1
    let w₂ := Acs x + (Ncut (x, τ₂ x)).1
    have hw : ‖w₁ - w₂‖ ≤ (ε₀ : ℝ) * dist τ₁ τ₂ := by
      have heq : w₁ - w₂ = (Ncut (x, τ₁ x)).1 - (Ncut (x, τ₂ x)).1 := by dsimp [w₁, w₂]; abel
      rw [heq]; exact hN1
    have hτ_val : ‖τ₁ w₁ - τ₂ w₂‖ ≤ (1 + (ε₀ : ℝ)) * dist τ₁ τ₂ := by
      calc ‖τ₁ w₁ - τ₂ w₂‖
          = ‖(τ₁ w₁ - τ₁ w₂) + (τ₁ w₂ - τ₂ w₂)‖ := by congr 1; abel
        _ ≤ ‖τ₁ w₁ - τ₁ w₂‖ + ‖τ₁ w₂ - τ₂ w₂‖ := norm_add_le _ _
        _ ≤ ‖w₁ - w₂‖ + dist τ₁ τ₂ := by
            refine add_le_add ?_
              (by simpa only [dist_eq_norm] using
                (BoundedContinuousFunction.dist_coe_le_dist w₂ : dist (τ₁ w₂) (τ₂ w₂) ≤ _))
            have hd := hτ₁_lip.dist_le_mul w₁ w₂
            rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd
        _ ≤ (ε₀ : ℝ) * dist τ₁ τ₂ + dist τ₁ τ₂ := add_le_add hw le_rfl
        _ = (1 + (ε₀ : ℝ)) * dist τ₁ τ₂ := by ring
    let v₁ := τ₁ w₁ - (Ncut (x, τ₁ x)).2
    let v₂ := τ₂ w₂ - (Ncut (x, τ₂ x)).2
    have hv : ‖v₁ - v₂‖ ≤ (1 + 2 * (ε₀ : ℝ)) * dist τ₁ τ₂ := by
      calc ‖v₁ - v₂‖
          = ‖(τ₁ w₁ - τ₂ w₂) - ((Ncut (x, τ₁ x)).2 - (Ncut (x, τ₂ x)).2)‖ := by
            dsimp [v₁, v₂]; congr 1; abel
        _ ≤ ‖τ₁ w₁ - τ₂ w₂‖ + ‖(Ncut (x, τ₁ x)).2 - (Ncut (x, τ₂ x)).2‖ := norm_sub_le _ _
        _ ≤ (1 + (ε₀ : ℝ)) * dist τ₁ τ₂ + (ε₀ : ℝ) * dist τ₁ τ₂ := add_le_add hτ_val hN2
        _ = (1 + 2 * (ε₀ : ℝ)) * dist τ₁ τ₂ := by ring
    calc ‖Au.symm v₁ - Au.symm v₂‖
        = ‖Au.symm (v₁ - v₂)‖ := by rw [← map_sub]
      _ ≤ ‖(Au.symm : Eu →L[ℝ] Eu)‖ * ‖v₁ - v₂‖ := Au.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ β⁻¹ * ((1 + 2 * (ε₀ : ℝ)) * dist τ₁ τ₂) :=
          mul_le_mul hAu hv (norm_nonneg _) (inv_nonneg.mpr hβ_pos.le)
      _ = (β⁻¹ * (1 + 2 * (ε₀ : ℝ))) * dist τ₁ τ₂ := (mul_assoc _ _ _).symm

private lemma eq_zero_of_exp_growth_bdd {δ : ℕ → ℝ} {γ C : ℝ} (hγ : 1 < γ)
    (hnn : ∀ n, 0 ≤ δ n) (hbd : ∀ n, δ n ≤ C) (hstep : ∀ n, γ * δ n ≤ δ (n + 1)) :
    ∀ n, δ n = 0 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hpow : ∀ k n, γ ^ k * δ n ≤ δ (n + k) := fun k ↦ by
    induction k with
    | zero => intro n; simp only [pow_zero, one_mul, add_zero, le_refl]
    | succ k ih =>
      intro n
      calc γ ^ (k + 1) * δ n
          = γ ^ k * (γ * δ n) := by rw [pow_succ]; ring
        _ ≤ γ ^ k * δ (n + 1) := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hγ0.le k)
        _ ≤ δ (n + 1 + k) := ih (n + 1)
        _ = δ (n + (k + 1)) := by congr 1; omega
  intro n
  by_contra hne
  have hpos : 0 < δ n := lt_of_le_of_ne (hnn n) (Ne.symm hne)
  have htend : Tendsto (fun k : ℕ ↦ γ ^ k * δ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hpos
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop C).exists
  exact hk.not_ge ((hpow k n).trans (hbd (n + k)))

private lemma hasStrictFDerivAt_conj_sub_linear {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {p : E} {A : E →L[ℝ] E} {ρ β : ℝ}
    (S : UnitCircleSplitting A ρ β) (hFD : HasStrictFDerivAt F A p) :
    HasStrictFDerivAt
      (fun z : S.Ecs × S.Eu ↦
        S.equiv.symm (F (p + S.equiv z) - p) - S.Acs.prodMap (S.Au : S.Eu →L[ℝ] S.Eu) z)
      (0 : (S.Ecs × S.Eu) →L[ℝ] (S.Ecs × S.Eu)) 0 := by
  let L : (S.Ecs × S.Eu) →L[ℝ] (S.Ecs × S.Eu) := S.Acs.prodMap (S.Au : S.Eu →L[ℝ] S.Eu)
  have htrans : HasStrictFDerivAt (fun z : S.Ecs × S.Eu ↦ p + S.equiv z)
      (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E) 0 := by
    simpa using (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E).hasStrictFDerivAt.const_add p
  have hF_comp : HasStrictFDerivAt (fun z : S.Ecs × S.Eu ↦ F (p + S.equiv z))
      (A.comp (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E)) 0 := by
    have hp0 : p + S.equiv (0 : S.Ecs × S.Eu) = p := by simp only [map_zero, add_zero]
    exact (hp0 ▸ hFD).comp 0 htrans
  have hconj := (S.equiv.symm : E →L[ℝ] (S.Ecs × S.Eu)).hasStrictFDerivAt.comp 0
    (hF_comp.sub_const p)
  have hL_eq : (S.equiv.symm : E →L[ℝ] (S.Ecs × S.Eu)).comp
      (A.comp (S.equiv : (S.Ecs × S.Eu) →L[ℝ] E)) = L := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [L, S.equiv_symm_apply_map]
  have hsub := (hL_eq ▸ hconj).sub L.hasStrictFDerivAt
  rwa [sub_self] at hsub

/-- **Local center-stable Hadamard graph transform theorem**: given a unit-circle spectral splitting
`S : UnitCircleSplitting A ρ β` at a fixed point `F p = p` with strict Fréchet derivative `A`, there
exist a radius `r > 0` and a bounded `1`-Lipschitz center-stable graph
`τ_b : BoundedContinuousFunction S.Ecs S.Eu` with `τ_b 0 = 0` such that every forward `F`-orbit
`u : ℕ → E` whose splitting coordinates `S.equiv.symm (u n - p)` remain in `Metric.closedBall 0 r`
lies entirely on the graph of `τ_b`. -/
theorem exists_centerStableGraph_of_unitCircleSplitting
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {p : E} {A : E →L[ℝ] E} {ρ β : ℝ}
    (S : UnitCircleSplitting A ρ β) (hFp : F p = p) (hFD : HasStrictFDerivAt F A p) :
    ∃ (r : ℝ) (τ_b : BoundedContinuousFunction S.Ecs S.Eu),
      0 < r ∧
      τ_b 0 = 0 ∧
      LipschitzWith 1 ⇑τ_b ∧
      ∀ u : ℕ → E,
        (∀ n : ℕ, F (u n) = u (n + 1)) →
        (∀ n : ℕ, S.equiv.symm (u n - p) ∈ closedBall (0 : S.Ecs × S.Eu) r) →
        ∀ n : ℕ, (S.equiv.symm (u n - p)).2 = τ_b (S.equiv.symm (u n - p)).1 := by
  -- Step 1: Conjugate `F` to splitting coordinates and truncate the nonlinearity `N` on a ball.
  have h1_lt_ρ : 1 < ρ := S.one_lt_rho
  have hρ_lt_β : ρ < β := S.rho_lt_beta
  have h1_lt_β : 1 < β := S.one_lt_beta
  have hβ_pos : 0 < β := zero_lt_one.trans h1_lt_β
  let ε_real : ℝ := (β - ρ) / 4
  have hε_pos : 0 < ε_real := by dsimp [ε_real]; linarith
  let η₀ : ℝ≥0 := Real.toNNReal (ε_real / 2)
  have hη₀_pos : 0 < η₀ := Real.toNNReal_pos.mpr (half_pos hε_pos)
  let ε₀ : ℝ≥0 := 2 * η₀
  have hε₀_eq : (ε₀ : ℝ) = ε_real := by
    change 2 * (Real.toNNReal (ε_real / 2) : ℝ) = ε_real
    rw [Real.coe_toNNReal _ (half_pos hε_pos).le]
    ring
  let L : (S.Ecs × S.Eu) →L[ℝ] (S.Ecs × S.Eu) := S.Acs.prodMap (S.Au : S.Eu →L[ℝ] S.Eu)
  let Fc : S.Ecs × S.Eu → S.Ecs × S.Eu := fun z ↦ S.equiv.symm (F (p + S.equiv z) - p)
  let N : S.Ecs × S.Eu → S.Ecs × S.Eu := fun z ↦ Fc z - L z
  have hN0 : N 0 = 0 := by
    simp only [N, Fc, L, map_zero, add_zero, hFp, sub_self]
  obtain ⟨r, hr, hN_lip_ball⟩ :=
    approximates_zero_on_closedBall (hasStrictFDerivAt_conj_sub_linear S hFD) hη₀_pos
  let Ncut := radialCutoff N r
  have hNcut0 : Ncut 0 = 0 := radialCutoff_zero hr.le hN0
  have hNcut_bd : ∀ z, ‖Ncut z‖ ≤ (η₀ : ℝ) * r := norm_radialCutoff_le hr.le hN0 hN_lip_ball
  have hNcut_lip : LipschitzWith ε₀ Ncut := lipschitzWith_radialCutoff hr.le hN_lip_ball
  -- Step 2: Apply Banach's contraction theorem to the Hadamard graph transform on `1`-Lip graphs.
  have hslope : β⁻¹ * (ρ + 2 * (ε₀ : ℝ)) ≤ 1 := by
    rw [hε₀_eq, inv_mul_le_iff₀ hβ_pos, mul_one]
    dsimp [ε_real]; linarith
  have hK : β⁻¹ * (1 + 2 * (ε₀ : ℝ)) < 1 := by
    rw [hε₀_eq, inv_mul_lt_iff₀ hβ_pos, mul_one]
    dsimp [ε_real]; linarith
  have hcomp_Eu : CompleteSpace S.Eu := FiniteDimensional.completeSpace ℝ S.Eu
  have hclosed : IsComplete (centerStableGraphSet S.Ecs S.Eu) :=
    (isClosed_centerStableGraphSet S.Ecs S.Eu).isComplete
  have hmaps := mapsTo_centerStableTransformRaw hβ_pos S.norm_Acs_le S.norm_Au_symm_le hNcut0
    hNcut_bd hNcut_lip hslope
  have hcontr := contractingWith_centerStableTransform hβ_pos S.norm_Acs_le S.norm_Au_symm_le
    hNcut0 hNcut_bd hNcut_lip hslope hK
  have h0_mem : (0 : BoundedContinuousFunction S.Ecs S.Eu) ∈ centerStableGraphSet S.Ecs S.Eu := by
    refine ⟨rfl, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp only [FunLike.coe_zero, Pi.zero_apply, dist_self, NNReal.coe_one,
      one_mul, dist_nonneg]
  obtain ⟨τ_b, hτ_mem, hτ_fix, _⟩ :=
    ContractingWith.exists_fixedPoint'
      (f := centerStableTransformRaw S.Acs S.Au Ncut ((η₀ : ℝ) * r) hNcut_bd hNcut_lip)
      hclosed hmaps hcontr h0_mem (edist_ne_top _ _)
  rcases hτ_mem with ⟨hτ0, hτ_lip⟩
  have hτ_norm_le : ∀ x : S.Ecs, ‖τ_b x‖ ≤ ‖x‖ := fun x ↦ by
    have hd := hτ_lip.dist_le_mul x 0
    simpa only [hτ0, dist_zero_right, NNReal.coe_one, one_mul] using hd
  -- Step 3: Orbits staying in `closedBall 0 r` expand off `τ_b`, forcing `δ n = 0`.
  refine ⟨r, τ_b, hr, hτ0, hτ_lip, fun u hu_step hu_ball ↦ ?_⟩
  let z : ℕ → S.Ecs × S.Eu := fun n ↦ S.equiv.symm (u n - p)
  let δ : ℕ → ℝ := fun n ↦ ‖(z n).2 - τ_b (z n).1‖
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ norm_nonneg _
  have hδ_bd : ∀ n, δ n ≤ 2 * r := fun n ↦ by
    have hz_r : ‖z n‖ ≤ r := mem_closedBall_zero_iff.mp (hu_ball n)
    calc ‖(z n).2 - τ_b (z n).1‖
        ≤ ‖(z n).2‖ + ‖τ_b (z n).1‖ := norm_sub_le _ _
      _ ≤ r + ‖(z n).1‖ := add_le_add ((norm_snd_le (z n)).trans hz_r) (hτ_norm_le (z n).1)
      _ ≤ r + r := add_le_add le_rfl ((norm_fst_le (z n)).trans hz_r)
      _ = 2 * r := (two_mul r).symm
  have hδ_step : ∀ n, (β - 2 * ε_real) * δ n ≤ δ (n + 1) := fun n ↦ by
    have hz_step : z (n + 1) = L (z n) + Ncut (z n) := by
      have hN_eq : Ncut (z n) = N (z n) := radialCutoff_eq_self (hu_ball n)
      rw [hN_eq]
      dsimp only [N, Fc]
      rw [add_sub_cancel]
      have hu_eq : p + S.equiv (z n) = u n := by
        dsimp only [z]
        rw [S.equiv.apply_symm_apply, add_sub_cancel]
      rw [hu_eq, hu_step n]
    let x_n := (z n).1
    have hz1_next : (z (n + 1)).1 = S.Acs x_n + (Ncut (z n)).1 := congrArg Prod.fst hz_step
    have hz2_next : (z (n + 1)).2 = S.Au (z n).2 + (Ncut (z n)).2 := congrArg Prod.snd hz_step
    have hτ_eq : S.Au (τ_b x_n) =
        τ_b (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1) - (Ncut (x_n, τ_b x_n)).2 := by
      have h1 := congrArg S.Au (DFunLike.congr_fun hτ_fix x_n)
      rw [centerStableTransformRaw_apply, S.Au.apply_symm_apply] at h1
      exact h1.symm
    have hpair_diff : ‖z n - (x_n, τ_b x_n)‖ ≤ δ n := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, x_n, sub_self, norm_zero, Prod.snd_sub]
      exact (max_eq_right (norm_nonneg _)).le
    obtain ⟨hN1, hN2⟩ := lipschitzWith_prod_fst_snd_le hNcut_lip hpair_diff
    rw [hε₀_eq] at hN1 hN2
    have hτ_diff :
        ‖τ_b (S.Acs x_n + (Ncut (z n)).1) - τ_b (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1)‖ ≤
          ε_real * δ n := by
      have hd := hτ_lip.dist_le_mul (S.Acs x_n + (Ncut (z n)).1)
        (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd
      refine hd.trans ?_
      have heq : (S.Acs x_n + (Ncut (z n)).1) - (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1) =
          (Ncut (z n)).1 - (Ncut (x_n, τ_b x_n)).1 := by abel
      rw [heq]; exact hN1
    have hAu_diff : ‖S.Au ((z n).2 - τ_b x_n)‖ ≤ δ (n + 1) + 2 * ε_real * δ n := by
      have hdecomp : S.Au ((z n).2 - τ_b x_n) =
          ((z (n + 1)).2 - τ_b (z (n + 1)).1) +
            (τ_b (S.Acs x_n + (Ncut (z n)).1) - τ_b (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1)) -
            ((Ncut (z n)).2 - (Ncut (x_n, τ_b x_n)).2) := by
        rw [map_sub, hz1_next, hz2_next, hτ_eq]
        abel
      rw [hdecomp]
      calc ‖((z (n + 1)).2 - τ_b (z (n + 1)).1) +
              (τ_b (S.Acs x_n + (Ncut (z n)).1) - τ_b (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1)) -
              ((Ncut (z n)).2 - (Ncut (x_n, τ_b x_n)).2)‖
          ≤ ‖((z (n + 1)).2 - τ_b (z (n + 1)).1) +
              (τ_b (S.Acs x_n + (Ncut (z n)).1) - τ_b (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1))‖ +
            ‖(Ncut (z n)).2 - (Ncut (x_n, τ_b x_n)).2‖ := norm_sub_le _ _
        _ ≤ δ (n + 1) +
              ‖τ_b (S.Acs x_n + (Ncut (z n)).1) - τ_b (S.Acs x_n + (Ncut (x_n, τ_b x_n)).1)‖ +
            ‖(Ncut (z n)).2 - (Ncut (x_n, τ_b x_n)).2‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ ≤ δ (n + 1) + ε_real * δ n + ε_real * δ n :=
              add_le_add (add_le_add le_rfl hτ_diff) hN2
        _ = δ (n + 1) + 2 * ε_real * δ n := by ring
    have hAu_low : β * δ n ≤ ‖S.Au ((z n).2 - τ_b x_n)‖ :=
      S.beta_mul_norm_le_norm_Au ((z n).2 - τ_b x_n)
    linarith
  have hγ_gt : 1 < β - 2 * ε_real := by dsimp [ε_real]; linarith
  have hδ_zero := eq_zero_of_exp_growth_bdd hγ_gt hδ_nn hδ_bd hδ_step
  intro n
  exact sub_eq_zero.mp (norm_eq_zero.mp (hδ_zero n))

end Dynamics

/-! ### 2. Haar Measure Zero for Continuous Graphs and Local Diffeomorphism Preimages -/

namespace MeasureTheory

/-- **Additive Haar measure zero for continuous graphs over nontrivial codomain**: if `Es` and `Eu`
are finite-dimensional real normed Borel spaces with `Nontrivial Eu`, `τ : Es → Eu` is continuous,
and `μ` is any additive Haar measure on `Es × Eu`, then `μ {z : Es × Eu | z.2 = τ z.1} = 0`. -/
theorem addHaar_graph_eq_zero_of_continuous
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    [MeasurableSpace Es] [BorelSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu] [Nontrivial Eu]
    [MeasurableSpace Eu] [BorelSpace Eu]
    (μ : Measure (Es × Eu)) [μ.IsAddHaarMeasure] {τ : Es → Eu} (hτ : Continuous τ) :
    μ {z : Es × Eu | z.2 = τ z.1} = 0 := by
  let b_s := Module.finBasis ℝ Es
  let b_u := Module.finBasis ℝ Eu
  have hclosed : IsClosed {z : Es × Eu | z.2 = τ z.1} :=
    isClosed_eq continuous_snd (hτ.comp continuous_fst)
  refine Measure.addHaar_eq_zero_of_prod_mk_preimage_image_eq_zero μ b_s.addHaar b_u.addHaar
    (ContinuousLinearEquiv.refl ℝ (Es × Eu)) hclosed.measurableSet ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hslice : Prod.mk x ⁻¹' ((ContinuousLinearEquiv.refl ℝ (Es × Eu)) ''
      {z : Es × Eu | z.2 = τ z.1}) = {τ x} := by
    ext y
    simp
  rw [hslice]
  exact measure_singleton (τ x)

/-- **Canonical `volume` zero for continuous graphs over nontrivial codomain**: when `Es` and `Eu`
are finite-dimensional real normed Borel `MeasureSpace`s whose canonical `volume`s are additive
Haar measures and `Nontrivial Eu`, the graph of any continuous map `τ : Es → Eu` has `volume`
zero. -/
theorem volume_graph_eq_zero_of_continuous
    {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    [MeasureSpace Es] [BorelSpace Es] [(volume : Measure Es).IsAddHaarMeasure]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu] [Nontrivial Eu]
    [MeasureSpace Eu] [BorelSpace Eu] [(volume : Measure Eu).IsAddHaarMeasure]
    {τ : Es → Eu} (hτ : Continuous τ) :
    volume {z : Es × Eu | z.2 = τ z.1} = 0 := by
  rw [Measure.volume_eq_prod]
  exact addHaar_graph_eq_zero_of_continuous (volume.prod volume) hτ

/-- **Preimages of Haar-null sets under `C¹` locally invertible maps are Haar-null**: if `E` is a
finite-dimensional real normed Borel space, `F : E → E` is `ContDiff ℝ 1 F` with
`∀ x, IsUnit (fderiv ℝ F x)`, and `μ S = 0` for an additive Haar measure `μ` on `E`, then
`μ (F ⁻¹' S) = 0`. -/
theorem addHaar_preimage_eq_zero_of_contDiff_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) {S : Set E} (hS : μ S = 0) :
    μ (F ⁻¹' S) = 0 := by
  -- Step 1: Build local inverse-function-theorem charts around every `x : E` and extract a cover.
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hbij : ∀ x : E, Bijective (fderiv ℝ F x) := fun x ↦
    ContinuousLinearMap.isUnit_iff_bijective.mp (hUnit x)
  let A : E → E ≃L[ℝ] E := fun x ↦
    ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
      (LinearMap.ker_eq_bot.mpr (hbij x).injective)
      (LinearMap.range_eq_top.mpr (hbij x).surjective)
  have hstrict : ∀ x : E, HasStrictFDerivAt F (A x : E →L[ℝ] E) x := fun x ↦ by
    have hA_coe : (A x : E →L[ℝ] E) = fderiv ℝ F x := rfl
    rw [hA_coe]
    exact hF.hasStrictFDerivAt one_ne_zero
  let φ : E → OpenPartialHomeomorph E E := fun x ↦ (hstrict x).toOpenPartialHomeomorph F
  obtain ⟨T, hT_cnt, hT_union⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x ↦ (φ x).source) (fun x ↦ (φ x).open_source)
  have huniv : (⋃ x : E, (φ x).source) = univ :=
    eq_univ_iff_forall.mpr fun x ↦
      mem_iUnion.mpr ⟨x, (hstrict x).mem_toOpenPartialHomeomorph_source⟩
  have hcover : F ⁻¹' S ⊆ ⋃ x ∈ T, F ⁻¹' S ∩ (φ x).source := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, (φ x).source := by rw [hT_union, huniv]; exact mem_univ y
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.mp hyU
    exact mem_iUnion₂.mpr ⟨x, hxT, hy, hyx⟩
  -- Step 2: On each chart, `F ⁻¹' S ∩ (φ x).source` is a differentiable image of `S ∩ target`.
  have hpiece : ∀ x : E, μ (F ⁻¹' S ∩ (φ x).source) = 0 := fun x ↦ by
    have hdiff_symm : DifferentiableOn ℝ (φ x).symm (φ x).target := fun y hy ↦ by
      let z := (φ x).symm y
      have hz_src : z ∈ (φ x).source := (φ x).map_target hy
      have hFz : F z = y := by
        have h1 := (φ x).right_inv hy
        rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
      have hleft_nhds : ∀ᶠ w in 𝓝 z, (φ x).symm (F w) = w := by
        filter_upwards [(φ x).open_source.mem_nhds hz_src] with w hw
        have h1 := (φ x).left_inv hw
        rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
      have hstrict_inv : HasStrictFDerivAt (φ x).symm ((A z).symm : E →L[ℝ] E) (F z) :=
        (hstrict z).to_local_left_inverse hleft_nhds
      rw [hFz] at hstrict_inv
      exact hstrict_inv.differentiableAt.differentiableWithinAt
    have hsub_img : F ⁻¹' S ∩ (φ x).source ⊆ (φ x).symm '' (S ∩ (φ x).target) := by
      rintro z ⟨hzS, hz_src⟩
      have hFz_tgt : F z ∈ (φ x).target := by
        have h1 := (φ x).map_source hz_src
        rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
      refine ⟨F z, ⟨hzS, hFz_tgt⟩, ?_⟩
      have h1 := (φ x).left_inv hz_src
      rwa [(hstrict x).toOpenPartialHomeomorph_coe] at h1
    have hS_inter0 : μ (S ∩ (φ x).target) = 0 := measure_mono_null inter_subset_left hS
    have himg0 : μ ((φ x).symm '' (S ∩ (φ x).target)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        (hdiff_symm.mono inter_subset_right) hS_inter0
    exact measure_mono_null hsub_img himg0
  -- Step 3: Conclude by countable subadditivity over `T`.
  exact measure_mono_null hcover ((measure_biUnion_null_iff hT_cnt).mpr fun x _ ↦ hpiece x)

/-- **Canonical `volume` version of `addHaar_preimage_eq_zero_of_contDiff_isInvertible`**. -/
theorem volume_preimage_eq_zero_of_contDiff_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x))
    {S : Set E} (hS : volume S = 0) :
    volume (F ⁻¹' S) = 0 :=
  addHaar_preimage_eq_zero_of_contDiff_isInvertible volume hF hUnit hS

end MeasureTheory

/-! ### 3. Unconditional Saddle-Avoidance Measure-Zero Theorems -/

namespace Dynamics

universe u'

private lemma addHaar_iterate_preimage_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    ∀ (N : ℕ) {S : Set E}, μ S = 0 → μ (F^[N] ⁻¹' S) = 0
  | 0, _, hS => hS
  | N + 1, S, hS => by
      have heq : F^[N + 1] ⁻¹' S = F ⁻¹' (F^[N] ⁻¹' S) := by
        rw [Function.iterate_succ, preimage_comp]
      rw [heq]
      exact MeasureTheory.addHaar_preimage_eq_zero_of_contDiff_isInvertible μ hF hUnit
        (addHaar_iterate_preimage_eq_zero μ hF hUnit N hS)

private lemma addHaar_local_centerStable_eq_zero
    {E : Type u'} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (p : E) (hp : F p = p)
    (hζ : ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      μ {y : E | ∀ k : ℕ, F^[k] y ∈ U} = 0 := by
  -- Step 1: Construct the local Lipschitz center-stable graph over `S.Ecs` with nontrivial `S.Eu`.
  obtain ⟨ρ, β, S, hnt_imp⟩ := exists_unitCircleSplitting (fderiv ℝ F p)
  have _ : Nontrivial S.Eu := hnt_imp hζ
  have hFD : HasStrictFDerivAt F (fderiv ℝ F p) p := hF.hasStrictFDerivAt one_ne_zero
  obtain ⟨r, τ_b, hr, _, _, horbit⟩ :=
    exists_centerStableGraph_of_unitCircleSplitting S hp hFD
  -- Step 2: Show the continuous graph `z.2 = τ_b z.1` is Haar-null in `S.Ecs × S.Eu`.
  let mEcs : MeasurableSpace S.Ecs := borel S.Ecs
  have hBEcs : @BorelSpace S.Ecs _ mEcs := ⟨rfl⟩
  let mEu : MeasurableSpace S.Eu := borel S.Eu
  have hBEu : @BorelSpace S.Eu _ mEu := ⟨rfl⟩
  have hBProd : BorelSpace (S.Ecs × S.Eu) := Prod.borelSpace
  let b_prod := (Module.finBasis ℝ S.Ecs).prod (Module.finBasis ℝ S.Eu)
  have hgraph_null : b_prod.addHaar {z : S.Ecs × S.Eu | z.2 = τ_b z.1} = 0 :=
    MeasureTheory.addHaar_graph_eq_zero_of_continuous b_prod.addHaar τ_b.continuous
  -- Step 3: Push forward nullity under the affine chart `z ↦ p + S.equiv z` covering `U`.
  let ψ : E → S.Ecs × S.Eu := fun y ↦ S.equiv.symm (y - p)
  have hψ_cont : Continuous ψ := S.equiv.symm.continuous.comp (continuous_id.sub continuous_const)
  let U : Set E := ψ ⁻¹' ball 0 r
  have hU_open : IsOpen U := isOpen_ball.preimage hψ_cont
  have hp_mem : p ∈ U := by
    change S.equiv.symm (p - p) ∈ ball 0 r
    simpa only [sub_self, map_zero, mem_ball, dist_self] using hr
  have hsub : {y : E | ∀ k : ℕ, F^[k] y ∈ U} ⊆
      (fun z : S.Ecs × S.Eu ↦ p + S.equiv z) '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1} := by
    intro y hy
    have hball : ∀ n : ℕ, S.equiv.symm (F^[n] y - p) ∈ closedBall (0 : S.Ecs × S.Eu) r := fun n ↦
      ball_subset_closedBall (hy n)
    have hstep : ∀ n : ℕ, F (F^[n] y) = F^[n + 1] y := fun n ↦
      (Function.iterate_succ_apply' F n y).symm
    have h0 := horbit (fun n ↦ F^[n] y) hstep hball 0
    simp only [Function.iterate_zero_apply] at h0
    refine ⟨S.equiv.symm (y - p), h0, ?_⟩
    dsimp only
    rw [S.equiv.apply_symm_apply, add_sub_cancel]
  have htrans_img : (fun z : S.Ecs × S.Eu ↦ p + S.equiv z) ''
        {z : S.Ecs × S.Eu | z.2 = τ_b z.1} =
      (p + ·) '' (⇑S.equiv '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1}) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and]
  have hlin_null : μ (⇑S.equiv '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1}) = 0 := by
    have hdim : Module.finrank ℝ (S.Ecs × S.Eu) ≤ Module.finrank ℝ E :=
      (S.equiv.toLinearEquiv.finrank_eq).le
    have hlip : LipschitzOnWith ‖(S.equiv : (S.Ecs × S.Eu) →L[ℝ] E)‖₊
        (⇑S.equiv) {z : S.Ecs × S.Eu | z.2 = τ_b z.1} :=
      S.equiv.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
    exact hlip.addHaar_image_eq_zero b_prod.addHaar μ hdim hgraph_null
  have himg_null :
      μ ((fun z : S.Ecs × S.Eu ↦ p + S.equiv z) '' {z : S.Ecs × S.Eu | z.2 = τ_b z.1}) = 0 := by
    rw [htrans_img, image_add_left, measure_preimage_add]
    exact hlin_null
  exact ⟨U, hU_open, hp_mem, measure_mono_null hsub himg_null⟩

/-- **Unconditional discrete-time saddle-avoidance theorem (additive Haar version)**: on any
finite-dimensional real normed Borel space `E` equipped with an additive Haar measure `μ`, if
`F : E → E` is `ContDiff ℝ 1 F` and `fderiv ℝ F x` is invertible at every `x : E`, then the set of
initial points `x₀ : E` whose forward orbits `n ↦ F^[n] x₀` converge to some strictly unstable
fixed point `p` (`F p = p` and `minpoly ℝ (fderiv ℝ F p)` has a complex root `ζ` with `1 < ‖ζ‖`)
has `μ`-measure zero. -/
theorem addHaar_tendsto_unstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let Crit := {p : E | F p = p ∧ ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    μ {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 := by
  intro Crit
  classical
  -- Step 1: Cover `Crit` by countably many local center-stable neighborhoods `U_of q` (`q ∈ T`).
  let U_of : Crit → Set E := fun q ↦
    (addHaar_local_centerStable_eq_zero μ hF q.1 q.2.1 q.2.2).choose
  have hU_spec : ∀ q : Crit, IsOpen (U_of q) ∧ q.1 ∈ U_of q ∧
      μ {y : E | ∀ k : ℕ, F^[k] y ∈ U_of q} = 0 := fun q ↦
    (addHaar_local_centerStable_eq_zero μ hF q.1 q.2.1 q.2.2).choose_spec
  obtain ⟨T, hT_cnt, hT_union⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U_of (fun q ↦ (hU_spec q).1)
  -- Step 2: Cover the convergent basin by `⋃ q ∈ T, ⋃ N : ℕ, F^[N] ⁻¹' W q`.
  let W : Crit → Set E := fun q ↦ {y : E | ∀ k : ℕ, F^[k] y ∈ U_of q}
  have hsub : {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} ⊆
      ⋃ q ∈ T, ⋃ N : ℕ, F^[N] ⁻¹' W q := by
    rintro x₀ ⟨p, hpCrit, hconv⟩
    have hp_mem_all : p ∈ ⋃ q : Crit, U_of q :=
      mem_iUnion.mpr ⟨⟨p, hpCrit⟩, (hU_spec ⟨p, hpCrit⟩).2.1⟩
    rw [← hT_union] at hp_mem_all
    obtain ⟨q, hqT, hp_in_Uq⟩ := mem_iUnion₂.mp hp_mem_all
    have hev : ∀ᶠ n : ℕ in atTop, F^[n] x₀ ∈ U_of q :=
      hconv.eventually ((hU_spec q).1.mem_nhds hp_in_Uq)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine mem_iUnion₂.mpr ⟨q, hqT, mem_iUnion.mpr ⟨N, fun k ↦ ?_⟩⟩
    rw [← Function.iterate_add_apply]
    exact hN (k + N) (Nat.le_add_left N k)
  -- Step 3: Pull back `μ (W q) = 0` along `F^[N]` and apply countable subadditivity.
  refine measure_mono_null hsub ((measure_biUnion_null_iff hT_cnt).mpr fun q _ ↦ ?_)
  refine measure_iUnion_null fun N ↦ ?_
  exact addHaar_iterate_preimage_eq_zero μ hF hUnit N (hU_spec q).2.2

/-- **Unconditional discrete-time saddle-avoidance theorem (canonical `volume` version)**: when
`volume` on `E` is an additive Haar measure, the set of initial states converging under `F` to any
fixed point whose linearization has a complex eigenvalue of modulus `> 1` has `volume` zero. -/
theorem volume_tendsto_unstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let Crit := {p : E | F p = p ∧ ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    volume {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 :=
  addHaar_tendsto_unstableFixedPoints_eq_zero volume hF hUnit

private lemma exists_complex_unstable_root_of_real_eigenvector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {v : E} (hv : v ≠ 0) {μ : ℝ} (hAv : A v = μ • v) (hμ : 1 < |μ|) :
    ∃ ζ : ℂ, aeval ζ (minpoly ℝ A) = 0 ∧ 1 < ‖ζ‖ := by
  refine ⟨(μ : ℂ), ?_, by simpa only [Complex.norm_real, Real.norm_eq_abs] using hμ⟩
  have hpow : ∀ n : ℕ, (A ^ n) v = μ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hAv, smul_smul, mul_comm, ← pow_succ']
  have haeval : aeval A (minpoly ℝ A) v = (aeval μ (minpoly ℝ A)) • v := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, hpow, smul_smul, ← Finset.sum_smul]
    rfl
  rw [minpoly.aeval ℝ A, zero_apply] at haeval
  have hμ0 : aeval μ (minpoly ℝ A) = 0 := (smul_eq_zero.mp haeval.symm).resolve_right hv
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hμ0, map_zero]

/-- **Real-eigenvector saddle-avoidance corollary (additive Haar version)**: the set of initial
points whose forward `F`-orbits converge to fixed points `p` possessing a nonzero real eigenvector
`fderiv ℝ F p v = lam • v` with `1 < |lam|` has `μ`-measure zero. -/
theorem addHaar_tendsto_realUnstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → E} (hF : ContDiff ℝ 1 F)
    (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let CritReal := {p : E | F p = p ∧
      ∃ (v : E) (lam : ℝ), v ≠ 0 ∧ fderiv ℝ F p v = lam • v ∧ 1 < |lam|}
    μ {x₀ : E | ∃ p ∈ CritReal, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 := by
  intro CritReal
  refine measure_mono_null ?_ (addHaar_tendsto_unstableFixedPoints_eq_zero μ hF hUnit)
  rintro x₀ ⟨p, ⟨hp, v, lam, hv, hAv, hlam⟩, hconv⟩
  exact ⟨p, ⟨hp, exists_complex_unstable_root_of_real_eigenvector (fderiv ℝ F p) hv hAv hlam⟩,
    hconv⟩

/-- **Real-eigenvector saddle-avoidance corollary (canonical `volume` version)**. -/
theorem volume_tendsto_realUnstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let CritReal := {p : E | F p = p ∧
      ∃ (v : E) (lam : ℝ), v ≠ 0 ∧ fderiv ℝ F p v = lam • v ∧ 1 < |lam|}
    volume {x₀ : E | ∃ p ∈ CritReal, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 :=
  addHaar_tendsto_realUnstableFixedPoints_eq_zero volume hF hUnit

end Dynamics

namespace MeasureTheory

/-- **Absolutely continuous saddle-avoidance corollary**: if a measure `ν` on `E` is absolutely
continuous with respect to an additive Haar measure `μ` (`ν ≪ μ`, in particular `ν ≪ volume` when
`volume` is an additive Haar measure), then the basin of convergence to strictly unstable fixed
points of any locally invertible `C¹` map `F : E → E` has `ν`-measure zero. -/
theorem measure_tendsto_unstableFixedPoints_eq_zero_of_absolutelyContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν μ : Measure E} [μ.IsAddHaarMeasure] (hν : ν ≪ μ)
    {F : E → E} (hF : ContDiff ℝ 1 F) (hUnit : ∀ x : E, IsUnit (fderiv ℝ F x)) :
    let Crit := {p : E | F p = p ∧ ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    ν {x₀ : E | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 :=
  hν (Dynamics.addHaar_tendsto_unstableFixedPoints_eq_zero μ hF hUnit)

end MeasureTheory

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Dynamics

/-- **Positive saddle-avoidance witness on `ℝ × ℝ`**: the linear hyperbolic saddle map
`F (x, y) = (x / 2, 2 * y)` is `C¹` with everywhere invertible derivative, has `(0, 0)` as a
strictly unstable fixed point (eigenvalue `2`), sends the nonzero point `(1, 0)` to `(0, 0)` as
`n → ∞`, and yet its unstable-fixed-point basin has Lebesgue `volume` equal to `0`. -/
theorem exists_nontrivial_addHaar_tendsto_unstableFixedPoints :
    let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 / 2, 2 * z.2)
    let Crit := {p : ℝ × ℝ | F p = p ∧
      ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ F p)) = 0 ∧ 1 < ‖ζ‖}
    ContDiff ℝ 1 F ∧
    (∀ z : ℝ × ℝ, IsUnit (fderiv ℝ F z)) ∧
    (0 : ℝ × ℝ) ∈ Crit ∧
    Tendsto (fun n : ℕ ↦ F^[n] (1, 0)) atTop (𝓝 (0 : ℝ × ℝ)) ∧
    volume {x₀ : ℝ × ℝ | ∃ p ∈ Crit, Tendsto (fun n ↦ F^[n] x₀) atTop (𝓝 p)} = 0 := by
  dsimp only
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ (z.1 / 2, 2 * z.2)
      invFun := fun z ↦ (2 * z.1, z.2 / 2)
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> dsimp <;> ring
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun c ⟨x, y⟩ ↦ by ext <;> dsimp <;> ring
      continuous_toFun := (continuous_fst.div_const 2).prodMk (continuous_const.mul continuous_snd)
      continuous_invFun :=
        (continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const 2) }
  have hFL : (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2)) = ⇑L := rfl
  have hContDiff : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2)) := by
    rw [hFL]; exact L.contDiff
  have hfderiv : ∀ z : ℝ × ℝ,
      fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 / 2, 2 * w.2)) z = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun z ↦ by
    rw [hFL]; exact L.toContinuousLinearMap.fderiv
  have hUnit : ∀ z : ℝ × ℝ, IsUnit (fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 / 2, 2 * w.2)) z) := fun z ↦ by
    rw [hfderiv z, ContinuousLinearMap.isUnit_iff_bijective]
    exact L.bijective
  have h0_crit : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | (p.1 / 2, 2 * p.2) = p ∧
      ∃ ζ : ℂ, aeval ζ (minpoly ℝ (fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 / 2, 2 * w.2)) p)) = 0 ∧
        1 < ‖ζ‖} := by
    refine ⟨by ext <;> norm_num, ?_⟩
    rw [hfderiv 0]
    refine exists_complex_unstable_root_of_real_eigenvector (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (v := (0, 1)) (by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_false,
        not_false_eq_true])
      (μ := 2) ?_ (by norm_num)
    ext <;> simp [L]
  have hiter : ∀ n : ℕ, (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2))^[n] (1, 0) = ((1 / 2 : ℝ) ^ n, 0) := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero_apply, pow_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext <;> simp [pow_succ, div_eq_mul_inv]
  have hconv : Tendsto (fun n : ℕ ↦ (fun z : ℝ × ℝ ↦ (z.1 / 2, 2 * z.2))^[n] (1, 0))
      atTop (𝓝 (0 : ℝ × ℝ)) := by
    simp_rw [hiter]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).prodMk_nhds
      tendsto_const_nhds
  have _ : ((volume : Measure (ℝ × ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hvol0 := volume_tendsto_unstableFixedPoints_eq_zero hContDiff hUnit
  exact ⟨hContDiff, hUnit, h0_crit, hconv, hvol0⟩

/-- **Sharpness of the strict instability hypothesis (`1 < ‖ζ‖`)**: for the identity diffeomorphism
`id : ℝ → ℝ` (whose eigenvalue `1` lies on the unit circle), every point `x : ℝ` converges to a
fixed point, so the basin of all fixed points has infinite Lebesgue measure `⊤ ≠ 0`. -/
theorem not_addHaar_tendsto_fixedPoints_id :
    volume {x₀ : ℝ | ∃ p : ℝ, id p = p ∧ Tendsto (fun n : ℕ ↦ (id : ℝ → ℝ)^[n] x₀) atTop (𝓝 p)} =
      ⊤ ∧
    volume {x₀ : ℝ | ∃ p : ℝ, id p = p ∧ Tendsto (fun n : ℕ ↦ (id : ℝ → ℝ)^[n] x₀) atTop (𝓝 p)} ≠
      0 := by
  have heq : {x₀ : ℝ | ∃ p : ℝ, id p = p ∧
      Tendsto (fun n : ℕ ↦ (id : ℝ → ℝ)^[n] x₀) atTop (𝓝 p)} = univ := by
    ext x₀
    simp only [mem_univ, iff_true, id_eq, Function.iterate_id]
    exact ⟨x₀, trivial, tendsto_const_nhds⟩
  rw [heq, Real.volume_univ]
  exact ⟨rfl, ENNReal.top_ne_zero⟩

end Dynamics

