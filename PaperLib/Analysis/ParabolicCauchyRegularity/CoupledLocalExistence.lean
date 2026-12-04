/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.LinearParabolicFlow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local regular existence for coupled parabolic–ODE Cauchy problems

Constructs uniform-horizon local regular coupled solutions
`IsRegularParabolicODESolutionOn U A B u₀ y₀ τ u y` for initial data `(u₀, y₀)` with `y₀ ∈ K`
(a compact subset of the open set `U`) and `weightedSpaceLNorm 1 u₀ ≤ M₀`, via Banach fixed-point
iteration on Lipschitz curves in `C([0, τ], ℝ^m)` coupled with the linear parabolic flow
(`exists_linearParabolicFlow`) and its `L_y`- and `H¹`-independent stability estimate
(`linearParabolicFlow_weightedSpaceLNorm_sub_le`).

## Main declarations

- `TauCeti.PDE.exists_odeField_lipschitz_and_bound`: simultaneous uniform Lipschitz and norm bounds
  for a locally Lipschitz ODE field `B` on a compact parameter subset `K' ⊆ U` and a
  `weightedSpaceLNorm 1` ball.
- `TauCeti.PDE.exists_uniform_local_regular_parabolicODE_solution`: uniform-horizon local regular
  existence on `[0, τ)` for initial data in a compact subset `K ⊆ U` with bounded
  `weightedSpaceLNorm 1`.
- `TauCeti.PDE.exists_local_regular_parabolicODE_solution_proof`: local regular existence for any
  admissible initial datum `(u₀, y₀)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace PaperLib.PDE
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace Matrix BoundedContinuousFunction

/-! ### 1. Compact thickening, uniform diffusion bounds, and uniform ODE bounds -/

private lemma exists_compact_cthickening_subset_open {m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    (hU_open : IsOpen U) (hK_sub : K ⊆ U) (hK : IsCompact K) :
    ∃ r > 0, Metric.cthickening r K ⊆ U ∧ IsCompact (Metric.cthickening r K) := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hK.exists_cthickening_subset_open hU_open hK_sub
  obtain ⟨δ₂, hδ₂, hcomp₂⟩ := hK.exists_isCompact_cthickening
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (Metric.cthickening_mono (min_le_left _ _) K).trans hsub₁,
    hcomp₂.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) K)⟩

private lemma exists_uniform_ball_diffusionBounds {d m : ℕ}
    {U K' : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUniformlyEllipticDiffusion U A) (hK'U : K' ⊆ U) (hK'_comp : IsCompact K') :
    ∃ lam Lam C_A : ℝ, 0 < lam ∧ lam ≤ Lam ∧ 0 ≤ C_A ∧
      ∀ (y₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ), Metric.closedBall y₀ r ⊆ K' →
        DiffusionBoundsOn U (Metric.closedBall y₀ r) A lam Lam C_A := by
  obtain ⟨lam, Lam, hlam, hle, hell⟩ := hA.2.2.1 K' hK'U hK'_comp
  obtain ⟨C_A, hCA0, hCA⟩ := hA.2.2.2 K' hK'U hK'_comp
  refine ⟨lam, Lam, C_A, hlam, hle, hCA0, fun y₀ r hball ↦
    ⟨hA, hball.trans hK'U, isCompact_closedBall y₀ r, convex_closedBall y₀ r,
      hlam, hle, hCA0, fun z hz v ξ ↦ hell z (hball hz) v ξ,
      fun i j z hz v ↦ hCA i j z (hball hz) v⟩⟩

/-- On any compact subset `K' ⊆ U` and `weightedSpaceLNorm 1` ball of radius `M ≥ 0`, a locally
Lipschitz ODE vector field `B` admits simultaneous nonnegative Lipschitz and uniform norm bounds
`L_B` and `M_B`. -/
theorem exists_odeField_lipschitz_and_bound {d m : ℕ}
    {U K' : Set (EuclideanSpace ℝ (Fin m))}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hB : IsLocallyLipschitzODEField U B) (hK'U : K' ⊆ U) (hK'_comp : IsCompact K')
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L_B M_B : ℝ, 0 ≤ L_B ∧ 0 ≤ M_B ∧
      (∀ u₁ u₂, MemWeightedSpaceL 1 u₁ → MemWeightedSpaceL 1 u₂ →
        weightedSpaceLNorm 1 u₁ ≤ M → weightedSpaceLNorm 1 u₂ ≤ M →
        ∀ y₁ ∈ K', ∀ y₂ ∈ K',
          ‖B u₁ y₁ - B u₂ y₂‖ ≤ L_B * (weightedSpaceLNorm 1 (u₁ - u₂) + ‖y₁ - y₂‖)) ∧
      (∀ u, MemWeightedSpaceL 1 u → weightedSpaceLNorm 1 u ≤ M →
        ∀ z ∈ K', ‖B u z‖ ≤ M_B) := by
  obtain ⟨L_B, hLB0, hLip⟩ := hB.2 K' hK'U hK'_comp M hM
  rcases K'.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨L_B, 0, hLB0, le_rfl, hLip, fun _ _ _ z hz ↦ hz.elim⟩
  · obtain ⟨D, hD⟩ := hK'_comp.isBounded.subset_closedBall z₀
    set D' : ℝ := max D 0
    have hD'_nn : 0 ≤ D' := le_max_right _ _
    set M_B : ℝ := L_B * (M + D') + ‖B 0 z₀‖
    have hMB0 : 0 ≤ M_B := add_nonneg (mul_nonneg hLB0 (add_nonneg hM hD'_nn)) (norm_nonneg _)
    refine ⟨L_B, M_B, hLB0, hMB0, hLip, fun u hu huM z hz ↦ ?_⟩
    have h0_mem : MemWeightedSpaceL 1 (0 : EuclideanSpace ℝ (Fin d) → ℝ) := memWeightedSpaceL_zero 1
    have h0_norm : weightedSpaceLNorm 1 (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ M := by
      rw [weightedSpaceLNorm_zero]; exact hM
    have hdiff := hLip u 0 hu h0_mem huM h0_norm z hz z₀ hz₀
    have hz_dist : ‖z - z₀‖ ≤ D' := by
      have hmem : dist z z₀ ≤ D := hD hz
      rw [dist_eq_norm] at hmem
      exact hmem.trans (le_max_left _ _)
    rw [sub_zero] at hdiff
    calc ‖B u z‖ = ‖(B u z - B 0 z₀) + B 0 z₀‖ := by abel_nf
      _ ≤ ‖B u z - B 0 z₀‖ + ‖B 0 z₀‖ := norm_add_le _ _
      _ ≤ L_B * (weightedSpaceLNorm 1 u + ‖z - z₀‖) + ‖B 0 z₀‖ := by linarith
      _ ≤ L_B * (M + D') + ‖B 0 z₀‖ := by
          linarith [mul_le_mul_of_nonneg_left (add_le_add huM hz_dist) hLB0]

/-! ### 2. Continuity of `t ↦ B (flow.u t) (y t)` and Picard integral properties -/

private lemma continuousOn_odeField_comp_flow {d m : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L_B R_u : ℝ}
    (hLip : ∀ u₁ u₂, MemWeightedSpaceL 1 u₁ → MemWeightedSpaceL 1 u₂ →
      weightedSpaceLNorm 1 u₁ ≤ R_u → weightedSpaceLNorm 1 u₂ ≤ R_u →
      ∀ y₁ ∈ K', ∀ y₂ ∈ K',
        ‖B u₁ y₁ - B u₂ y₂‖ ≤ L_B * (weightedSpaceLNorm 1 (u₁ - u₂) + ‖y₁ - y₂‖))
    {τ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Icc 0 τ)) (hyK' : ∀ t ∈ Icc 0 τ, y t ∈ K')
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (flow : LinearParabolicFlow A y 0 τ u₀)
    (hu_bd : ∀ t ∈ Icc 0 τ, weightedSpaceLNorm 1 (flow.u t) ≤ R_u) :
    ContinuousOn (fun t ↦ B (flow.u t) (y t)) (Icc 0 τ) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hu_tend : Tendsto (fun t ↦ weightedSpaceLNorm 1 (flow.u t - flow.u t₀))
      (𝓝[Icc 0 τ] t₀) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ weightedSpaceLNorm_nonneg _ _)
      (Eventually.of_forall fun t ↦
        weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm (flow.u t - flow.u t₀))
      (flow.cont_X t₀ ht₀)
  have hy_tend : Tendsto (fun t ↦ ‖y t - y t₀‖) (𝓝[Icc 0 τ] t₀) (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (hy_cont t₀ ht₀).tendsto
  have hsum : Tendsto
      (fun t ↦ L_B * (weightedSpaceLNorm 1 (flow.u t - flow.u t₀) + ‖y t - y t₀‖))
      (𝓝[Icc 0 τ] t₀) (𝓝 0) := by
    simpa [add_zero, mul_zero] using (hu_tend.add hy_tend).const_mul L_B
  filter_upwards [hsum.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t hlt ht
  rw [dist_eq_norm]
  exact (hLip (flow.u t) (flow.u t₀) (flow.mem_X t ht).1 (flow.mem_X t₀ ht₀).1
    (hu_bd t ht) (hu_bd t₀ ht₀) (y t) (hyK' t ht) (y t₀) (hyK' t₀ ht₀)).trans_lt hlt

private lemma picard_integral_lipschitz {m : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} {τ M_B : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 τ)) (hf_bd : ∀ s ∈ Icc 0 τ, ‖f s‖ ≤ M_B)
    (y₀ : EuclideanSpace ℝ (Fin m)) {t s : ℝ} (ht : t ∈ Icc 0 τ) (hs : s ∈ Icc 0 τ) :
    ‖(y₀ + ∫ r in (0 : ℝ)..t, f r) - (y₀ + ∫ r in (0 : ℝ)..s, f r)‖ ≤ M_B * |t - s| := by
  have hint_0t : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable
  have hint_0s : IntervalIntegrable f volume 0 s :=
    (hf_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr (hs.1.trans hs.2)) hs)).intervalIntegrable
  have hint_st : IntervalIntegrable f volume s t :=
    (hf_cont.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hsub : (y₀ + ∫ r in (0 : ℝ)..t, f r) - (y₀ + ∫ r in (0 : ℝ)..s, f r) =
      ∫ r in s..t, f r := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0s hint_st
    rw [← hadj]
    abel
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M_B)
    (f := f) fun r hr ↦ hf_bd r ((Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs ht)) hr)
  simpa [mul_comm, abs_sub_comm] using hnorm

/-! ### 3. Uniform-horizon local regular existence via Banach fixed point -/

/-- Uniform-horizon local regular existence: for every admissible coupled parabolic–ODE system
`(U, A, B)`, every compact subset `K ⊆ U`, and every `M₀ ≥ 0`, there exists a uniform positive
horizon `τ > 0` such that every admissible initial datum `(u₀, y₀)` with `y₀ ∈ K` and
`weightedSpaceLNorm 1 u₀ ≤ M₀` admits a regular coupled solution on `[0, τ)`. -/
theorem exists_uniform_local_regular_parabolicODE_solution {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hKU : K ⊆ U) (hK : IsCompact K)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ τ > 0, ∀ (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)),
      IsAdmissibleParabolicODEInitialData U u₀ y₀ →
      y₀ ∈ K → weightedSpaceLNorm 1 u₀ ≤ M₀ →
      ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ τ u y := by
  obtain ⟨hU_open, _, hA_ell, hB_lip⟩ := hsys
  obtain ⟨r, hr_pos, hK'U, hK'_comp⟩ := exists_compact_cthickening_subset_open hU_open hKU hK
  set K' : Set (EuclideanSpace ℝ (Fin m)) := Metric.cthickening r K
  obtain ⟨lam, Lam, C_A, hlam, hlam_Lam, hCA0, hB_ball⟩ :=
    exists_uniform_ball_diffusionBounds hA_ell hK'U hK'_comp
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hlam hlam_Lam).le
  set R_u : ℝ := weightedFlowBoundConst d Lam C_A 1 * M₀
  have hRu0 : 0 ≤ R_u := mul_nonneg (weightedFlowBoundConst_pos ..).le hM₀
  obtain ⟨L_B, M_B, hLB0, hMB0, hB_Lip_K', hB_bd_K'⟩ :=
    exists_odeField_lipschitz_and_bound hB_lip hK'U hK'_comp hRu0
  set C_stab : ℝ := L_B * (weightedFlowStabConst d lam Lam C_A 1 * M₀ + 1)
  have hWstab1_nn : 0 ≤ weightedFlowStabConst d lam Lam C_A 1 :=
    weightedFlowStabConst_nonneg d hlam hLam0 hCA0 zero_le_one
  have hCstab0 : 0 ≤ C_stab := mul_nonneg hLB0 (by positivity)
  set τ : ℝ := min 1 (min (r / (M_B + 1)) (1 / (2 * (C_stab + 1))))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hτ_le_one : τ ≤ 1 := min_le_left _ _
  have hτ_MB : τ * M_B ≤ r := by
    have h1 : τ ≤ r / (M_B + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc τ * M_B ≤ τ * (M_B + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      _ ≤ (r / (M_B + 1)) * (M_B + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = r := div_mul_cancel₀ r (by positivity)
  have hτ_stab : τ * C_stab ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * (C_stab + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc τ * C_stab ≤ τ * (C_stab + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      _ ≤ (1 / (2 * (C_stab + 1))) * (C_stab + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨τ, hτ_pos, fun u₀ y₀ hinit hy₀K hu₀M₀ ↦ ?_⟩
  obtain ⟨hu₀_mem, hu₀_nn, _⟩ := hinit
  have hball_sub : Metric.closedBall y₀ r ⊆ K' := Metric.closedBall_subset_cthickening hy₀K r
  have hB₀ : DiffusionBoundsOn U (Metric.closedBall y₀ r) A lam Lam C_A :=
    hB_ball y₀ r hball_sub
  -- Complete metric space `C_b([0, τ], ℝ^m)` and closed Lipschitz ball `S`.
  let t0 : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ_pos.le⟩
  let S : Set ((Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m)) :=
    {y | y t0 = y₀ ∧
         (∀ t : Icc (0 : ℝ) τ, y t ∈ Metric.closedBall y₀ r) ∧
         (∀ t s : Icc (0 : ℝ) τ, ‖y t - y s‖ ≤ M_B * |t.1 - s.1|)}
  have hS_closed : IsClosed S := by
    have heval_cont : ∀ t : Icc (0 : ℝ) τ,
        Continuous (fun y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) ↦ y t) := fun t ↦
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
        simpa using
          BoundedContinuousFunction.dist_coe_le_dist (x := t) (f := f) (g := g)).continuous
    have h1 : IsClosed {y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) | y t0 = y₀} :=
      isClosed_eq (heval_cont t0) continuous_const
    have h2 : IsClosed {y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) |
        ∀ t : Icc (0 : ℝ) τ, y t ∈ Metric.closedBall y₀ r} := by
      have heq : {y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) |
          ∀ t : Icc (0 : ℝ) τ, y t ∈ Metric.closedBall y₀ r} =
          ⋂ t : Icc (0 : ℝ) τ, (fun y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) ↦ y t) ⁻¹'
            Metric.closedBall y₀ r := by
        ext y; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ Metric.isClosed_closedBall.preimage (heval_cont t)
    have h3 : IsClosed {y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) |
        ∀ t s : Icc (0 : ℝ) τ, ‖y t - y s‖ ≤ M_B * |t.1 - s.1|} := by
      have heq : {y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) |
          ∀ t s : Icc (0 : ℝ) τ, ‖y t - y s‖ ≤ M_B * |t.1 - s.1|} =
          ⋂ t : Icc (0 : ℝ) τ, ⋂ s : Icc (0 : ℝ) τ,
            {y : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) |
              ‖y t - y s‖ ≤ M_B * |t.1 - s.1|} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [heq]
      exact isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
        isClosed_le (((heval_cont t).sub (heval_cont s)).norm) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_comp : IsComplete S := hS_closed.isComplete
  let y_const : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) :=
    BoundedContinuousFunction.const (Icc (0 : ℝ) τ) y₀
  have hy_const_mem : y_const ∈ S :=
    ⟨rfl, fun _ ↦ Metric.mem_closedBall_self hr_pos.le,
      fun t s ↦ by simpa [y_const] using mul_nonneg hMB0 (abs_nonneg _)⟩
  -- Extension of a curve on `[0, τ]` to `ℝ` via projection.
  let extY : ((Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m)) →
      ℝ → EuclideanSpace ℝ (Fin m) :=
    fun y t ↦ y (Set.projIcc 0 τ hτ_pos.le t)
  have hextY_eq : ∀ y (t : ℝ) (ht : t ∈ Icc 0 τ), extY y t = y ⟨t, ht⟩ := fun y t ht ↦ by
    simp [extY, Set.projIcc_of_mem hτ_pos.le ht]
  have hextY_cont : ∀ y, ContinuousOn (extY y) (Icc 0 τ) := fun y ↦
    (y.continuous.comp continuous_projIcc).continuousOn
  have hextY_ball : ∀ {y}, y ∈ S → ∀ t ∈ Icc 0 τ, extY y t ∈ Metric.closedBall y₀ r :=
    fun {y} hy t ht ↦ by rw [hextY_eq y t ht]; exact hy.2.1 ⟨t, ht⟩
  have hextY_lip : ∀ {y}, y ∈ S → ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ,
      ‖extY y t - extY y s‖ ≤ M_B * |t - s| := fun {y} hy t ht s hs ↦ by
    rw [hextY_eq y t ht, hextY_eq y s hs]; exact hy.2.2 ⟨t, ht⟩ ⟨s, hs⟩
  -- For each `y ∈ S`, pick its linear parabolic flow and `L¹₁ ∩ L²` bound `≤ R_u`.
  have hflow_ex : ∀ y ∈ S, ∃ flow : LinearParabolicFlow A (extY y) 0 τ u₀,
      ∀ t ∈ Icc 0 τ, weightedSpaceLNorm 1 (flow.u t) ≤ R_u := fun y hy ↦ by
    obtain ⟨flow, hbd⟩ := exists_linearParabolicFlow hB₀ hU_open hτ_pos hMB0
      (hextY_ball hy) (hextY_lip hy) hu₀_mem hu₀_nn
    refine ⟨flow, fun t ht ↦ (hbd t ht).trans ?_⟩
    rw [sub_zero]
    exact mul_le_mul (weightedFlowBoundConst_mono d hLam0 hCA0 hτ_le_one) hu₀M₀
      (weightedSpaceLNorm_nonneg _ _) (weightedFlowBoundConst_pos ..).le
  classical
  let flowOf : ∀ y, y ∈ S → LinearParabolicFlow A (extY y) 0 τ u₀ :=
    fun y hy ↦ (hflow_ex y hy).choose
  have hflow_bd : ∀ y (hy : y ∈ S), ∀ t ∈ Icc 0 τ,
      weightedSpaceLNorm 1 ((flowOf y hy).u t) ≤ R_u :=
    fun y hy ↦ (hflow_ex y hy).choose_spec
  have hB_cont : ∀ y (hy : y ∈ S),
      ContinuousOn (fun t ↦ B ((flowOf y hy).u t) (extY y t)) (Icc 0 τ) := fun y hy ↦
    continuousOn_odeField_comp_flow hB_Lip_K' (hextY_cont y)
      (fun t ht ↦ hball_sub (hextY_ball hy t ht)) (flowOf y hy) (hflow_bd y hy)
  have hB_bd : ∀ y (hy : y ∈ S), ∀ t ∈ Icc 0 τ,
      ‖B ((flowOf y hy).u t) (extY y t)‖ ≤ M_B := fun y hy t ht ↦
    hB_bd_K' ((flowOf y hy).u t) ((flowOf y hy).mem_X t ht).1 (hflow_bd y hy t ht)
      (extY y t) (hball_sub (hextY_ball hy t ht))
  -- Picard integral operator `Φ` on `S`.
  let picardMap : ∀ y, y ∈ S → ((Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m)) := fun y hy ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ y₀ + ∫ s in (0 : ℝ)..t.1, B ((flowOf y hy).u s) (extY y s), by
        rw [Metric.continuous_iff]
        intro t ε hε
        refine ⟨ε / (M_B + 1), by positivity, fun s hs ↦ ?_⟩
        rw [dist_eq_norm]
        have hlip := picard_integral_lipschitz (hB_cont y hy) (hB_bd y hy) y₀ s.2 t.2
        have hst : |s.1 - t.1| < ε / (M_B + 1) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hs
        calc ‖(y₀ + ∫ r in (0 : ℝ)..s.1, B ((flowOf y hy).u r) (extY y r)) -
              (y₀ + ∫ r in (0 : ℝ)..t.1, B ((flowOf y hy).u r) (extY y r))‖
            ≤ M_B * |s.1 - t.1| := hlip
          _ ≤ (M_B + 1) * |s.1 - t.1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (M_B + 1) * (ε / (M_B + 1)) := mul_lt_mul_of_pos_left hst (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  let Φ : ((Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m)) →
      ((Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m)) :=
    fun y ↦ if hy : y ∈ S then picardMap y hy else y_const
  have hΦ_apply : ∀ y (hy : y ∈ S) (t : Icc (0 : ℝ) τ),
      Φ y t = y₀ + ∫ s in (0 : ℝ)..t.1, B ((flowOf y hy).u s) (extY y s) := fun y hy t ↦ by
    simp [Φ, hy, picardMap]
  have hMaps : MapsTo Φ S S := fun y hy ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [hΦ_apply y hy t0]; simp [t0]
    · intro t
      rw [Metric.mem_closedBall, dist_eq_norm, hΦ_apply y hy t]
      have hlip := picard_integral_lipschitz (hB_cont y hy) (hB_bd y hy) y₀ t.2 t0.2
      simp only [t0, intervalIntegral.integral_same, add_zero, sub_zero,
        abs_of_nonneg t.2.1] at hlip
      exact hlip.trans ((mul_le_mul_of_nonneg_left t.2.2 hMB0).trans
        (by rw [mul_comm]; exact hτ_MB))
    · intro t s
      rw [hΦ_apply y hy t, hΦ_apply y hy s]
      exact picard_integral_lipschitz (hB_cont y hy) (hB_bd y hy) y₀ t.2 s.2
  -- Contraction estimate with factor `1 / 2`.
  have hContract : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    change dist (Φ y₁) (Φ y₂) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y₁ y₂
    set δ : ℝ := dist y₁ y₂
    have hδ0 : 0 ≤ δ := dist_nonneg
    have hy_diff : ∀ s ∈ Icc 0 τ, ‖extY y₁ s - extY y₂ s‖ ≤ δ := fun s hs ↦ by
      rw [hextY_eq y₁ s hs, hextY_eq y₂ s hs, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (x := (⟨s, hs⟩ : Icc (0 : ℝ) τ))
    rw [BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) hδ0)]
    intro t
    rw [dist_eq_norm, hΦ_apply y₁ hy₁ t, hΦ_apply y₂ hy₂ t, add_sub_add_left_eq_sub]
    have hint₁ : IntervalIntegrable (fun s ↦ B ((flowOf y₁ hy₁).u s) (extY y₁ s)) volume 0 t.1 :=
      ((hB_cont y₁ hy₁).mono (uIcc_subset_Icc t0.2 t.2)).intervalIntegrable
    have hint₂ : IntervalIntegrable (fun s ↦ B ((flowOf y₂ hy₂).u s) (extY y₂ s)) volume 0 t.1 :=
      ((hB_cont y₂ hy₂).mono (uIcc_subset_Icc t0.2 t.2)).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    have hpt : ∀ s ∈ uIoc 0 t.1,
        ‖B ((flowOf y₁ hy₁).u s) (extY y₁ s) - B ((flowOf y₂ hy₂).u s) (extY y₂ s)‖ ≤
          C_stab * δ := fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 τ := (Ioc_subset_Icc_self.trans (uIcc_subset_Icc t0.2 t.2)) hs
      have hu_stab : weightedSpaceLNorm 1 ((flowOf y₁ hy₁).u s - (flowOf y₂ hy₂).u s) ≤
          weightedFlowStabConst d lam Lam C_A 1 * M₀ * δ := by
        have h1 := linearParabolicFlow_weightedSpaceLNorm_sub_le hB₀ hU_open hτ_pos hMB0 hMB0
          (hextY_ball hy₁) (hextY_ball hy₂) (hextY_lip hy₁) (hextY_lip hy₂)
          hu₀_mem hu₀_nn (flowOf y₁ hy₁) (flowOf y₂ hy₂) hδ0 hy_diff hsIcc
        rw [sub_zero] at h1
        have h2 : weightedFlowStabConst d lam Lam C_A τ ≤
            weightedFlowStabConst d lam Lam C_A 1 :=
          weightedFlowStabConst_mono d hlam hLam0 hCA0 hτ_pos.le hτ_le_one
        have h3 := mul_le_mul (mul_le_mul_of_nonneg_right h2 hδ0) hu₀M₀
          (weightedSpaceLNorm_nonneg _ _) (mul_nonneg hWstab1_nn hδ0)
        linarith
      have hlip := hB_Lip_K' ((flowOf y₁ hy₁).u s) ((flowOf y₂ hy₂).u s)
        ((flowOf y₁ hy₁).mem_X s hsIcc).1 ((flowOf y₂ hy₂).mem_X s hsIcc).1
        (hflow_bd y₁ hy₁ s hsIcc) (hflow_bd y₂ hy₂ s hsIcc)
        (extY y₁ s) (hball_sub (hextY_ball hy₁ s hsIcc))
        (extY y₂ s) (hball_sub (hextY_ball hy₂ s hsIcc))
      calc ‖B ((flowOf y₁ hy₁).u s) (extY y₁ s) - B ((flowOf y₂ hy₂).u s) (extY y₂ s)‖
          ≤ L_B * (weightedFlowStabConst d lam Lam C_A 1 * M₀ * δ + δ) :=
            hlip.trans (mul_le_mul_of_nonneg_left (add_le_add hu_stab (hy_diff s hsIcc)) hLB0)
        _ = C_stab * δ := by simp only [C_stab]; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_nonneg t.2.1] at hint_le
    calc ‖∫ s in (0 : ℝ)..t.1,
            (B ((flowOf y₁ hy₁).u s) (extY y₁ s) - B ((flowOf y₂ hy₂).u s) (extY y₂ s))‖
        ≤ (C_stab * δ) * t.1 := hint_le
      _ ≤ (C_stab * δ) * τ := mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hCstab0 hδ0)
      _ = (τ * C_stab) * δ := by ring
      _ ≤ (1 / 2 : ℝ) * δ := mul_le_mul_of_nonneg_right hτ_stab hδ0
      _ = ((1 / 2 : ℝ≥0) : ℝ) * δ := by norm_num
  -- Apply Banach fixed-point theorem on `S`.
  obtain ⟨yStar, hyStar, hfix, _, _⟩ :=
    hContract.exists_fixedPoint' hS_comp hMaps hy_const_mem (edist_ne_top _ _)
  let flow := flowOf yStar hyStar
  let y : ℝ → EuclideanSpace ℝ (Fin m) := extY yStar
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := flow.u
  have hy_eq_int : ∀ t ∈ Icc 0 τ, y t = y₀ + ∫ s in (0 : ℝ)..t, B (u s) (y s) := fun t ht ↦ by
    have h1 := congrArg (fun f : (Icc (0 : ℝ) τ) →ᵇ EuclideanSpace ℝ (Fin m) ↦ f ⟨t, ht⟩) hfix
    rw [hΦ_apply yStar hyStar ⟨t, ht⟩] at h1
    dsimp only [y]
    rw [hextY_eq yStar t ht]
    exact h1.symm
  have hB_cont_star : ContinuousOn (fun t ↦ B (u t) (y t)) (Icc 0 τ) := hB_cont yStar hyStar
  have hy_hasDeriv : ∀ t ∈ Ioo 0 τ, HasDerivAt y (B (u t) (y t)) t := fun t ht ↦ by
    have hint : IntervalIntegrable (fun s ↦ B (u s) (y s)) volume 0 t :=
      (hB_cont_star.mono (uIcc_subset_Icc t0.2 (Ioo_subset_Icc_self ht))).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun s ↦ B (u s) (y s)) (𝓝 t) volume :=
      (hB_cont_star.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hca : ContinuousAt (fun s ↦ B (u s) (y s)) t :=
      hB_cont_star.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hd : HasDerivAt (fun s ↦ y₀ + ∫ r in (0 : ℝ)..s, B (u r) (y r)) (B (u t) (y t)) t :=
      (intervalIntegral.integral_hasDerivAt_right hint hsm hca).const_add y₀
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hy_eq_int s hs
  refine ⟨u, y, ?_⟩
  rw [isRegularParabolicODESolutionOn_iff]
  refine ⟨hτ_pos, ?_, flow.u_init, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [y]; rw [hextY_eq yStar 0 t0.2]; exact hyStar.1
  · intro t ht
    exact hK'U (hball_sub (hextY_ball hyStar t (Ico_subset_Icc_self ht)))
  · rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hy_hasDeriv t ht).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact (hB_cont_star.mono Ioo_subset_Icc_self).congr fun t ht ↦ (hy_hasDeriv t ht).deriv
  · have hcont0 : ContinuousWithinAt y (Icc 0 τ) 0 := hextY_cont yStar 0 t0.2
    have hy0 : y 0 = y₀ := by dsimp only [y]; rw [hextY_eq yStar 0 t0.2]; exact hyStar.1
    rw [ContinuousWithinAt, hy0] at hcont0
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 := by
      rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT hτ_pos)]
      exact nhdsWithin_mono 0 fun r hr ↦ Ioo_subset_Icc_self hr.1
    exact hcont0.mono_left hmono
  · exact fun t ht ↦ (hy_hasDeriv t ht).deriv
  · exact fun t ht ↦ ⟨flow.mem_X t (Ioo_subset_Icc_self ht), flow.nonneg t (Ioo_subset_Icc_self ht)⟩
  · intro t₀' ht₀'
    have hmem_ev : ∀ᶠ t in 𝓝 t₀', MemParabolicInitialSpace (u t - u t₀') := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀'] with t ht
      exact (flow.mem_X t (Ioo_subset_Icc_self ht)).sub
        (flow.mem_X t₀' (Ioo_subset_Icc_self ht₀'))
    have hnorm : Tendsto (fun t ↦ parabolicInitialSpaceNorm (u t - u t₀')) (𝓝 t₀') (𝓝 0) := by
      have h := flow.cont_X t₀' (Ioo_subset_Icc_self ht₀')
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₀'.1 ht₀'.2)] at h
    exact (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff hmem_ev).mp hnorm
  · have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 := by
      rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT hτ_pos)]
      exact nhdsWithin_mono 0 fun r hr ↦ Ioo_subset_Icc_self hr.1
    have hX := (flow.cont_X 0 t0.2).mono_left hmono
    rw [flow.u_init] at hX
    have hL1 : Tendsto (fun t ↦ weightedSpaceLNorm 1 (u t - u₀)) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ weightedSpaceLNorm_nonneg _ _)
        (Eventually.of_forall fun t ↦
          weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm (u t - u₀))
        hX
    have hmem_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemWeightedSpaceL 1 (u t - u₀) := by
      filter_upwards [Ioo_mem_nhdsGT hτ_pos] with t ht
      exact (flow.mem_X t (Ioo_subset_Icc_self ht)).1.sub hu₀_mem.1
    exact (tendsto_weightedSpaceLNorm_nhds_zero_iff hmem_ev).mp hL1
  · exact isWeakParabolicDivSolutionOn_iff_Ioo.mpr flow.weak_sol

/-- Local regular existence (Part 1 of `coupled_parabolicODE_cauchy_wellPosedness`): every
admissible initial datum `(u₀, y₀)` admits a regular coupled parabolic–ODE solution on `[0, T_loc)`
for some `T_loc > 0`. -/
theorem exists_local_regular_parabolicODE_solution_proof {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) :
    ∃ T_loc > 0, ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T_loc u y := by
  obtain ⟨τ, hτ, hex⟩ := exists_uniform_local_regular_parabolicODE_solution hsys
    (K := {y₀}) (singleton_subset_iff.mpr hinit.2.2) isCompact_singleton
    (M₀ := weightedSpaceLNorm 1 u₀) (weightedSpaceLNorm_nonneg _ _)
  exact ⟨τ, hτ, hex u₀ y₀ hinit (mem_singleton y₀) le_rfl⟩

end TauCeti.PDE
