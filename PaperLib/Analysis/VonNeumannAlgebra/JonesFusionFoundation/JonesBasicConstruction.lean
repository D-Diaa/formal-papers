/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.DimensionFunction
public import PaperLib.Analysis.VonNeumannAlgebra.TracialCondExp

import PaperLib.Analysis.OperatorAlgebraClassification.DixmierAverage
import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Density

/-!
# Concrete Jones Basic Construction on $L^2(M, \tau)$

This module develops the concrete Jones basic construction on the Hilbert space $L^2(M, \tau)$ of a
tracial von Neumann algebra under standard Lean axioms:

1. **WOT-ball bicommutant closure and algebraic transfer**
   (`PaperLib.VonNeumannAlgebra.centralizer_centralizer_eq_of_isometric_wot_ball`,
   `PaperLib.VonNeumannAlgebra.isProjectionFinite_of_starAlgEquiv`,
   `PaperLib.VonNeumannAlgebra.isTypeII1Factor_of_starAlgEquiv`,
   `PaperLib.VonNeumannAlgebra.isFactor_of_isTypeII1Factor`,
   `PaperLib.VonNeumannAlgebra.not_finiteDimensional_of_isTypeII1Factor`,
   `PaperLib.VonNeumannAlgebra.isFiniteProjection_of_corner_isProjectionFinite`).
2. **Concrete Jones basic construction**
   (`PaperLib.VonNeumannAlgebra.basicConstructionProj`,
   `PaperLib.VonNeumannAlgebra.basicConstructionVNA`,
   `PaperLib.VonNeumannAlgebra.tomitaConj`,
   `PaperLib.VonNeumannAlgebra.mem_commutant_basicConstructionVNA_iff`,
   `PaperLib.VonNeumannAlgebra.mem_commutant_iff_exists_tracialRightMul`,
   `PaperLib.VonNeumannAlgebra.isBasicConstruction_basicConstructionVNA`,
   `PaperLib.VonNeumannAlgebra.basicConstructionCornerEquiv`,
   `PaperLib.VonNeumannAlgebra.isFactor_basicConstructionVNA`,
   `PaperLib.VonNeumannAlgebra.centralizer_basicConstructionSpan`,
   `PaperLib.VonNeumannAlgebra.adjoin_basicConstructionSpan`,
   `PaperLib.VonNeumannAlgebra.adjoin_union_basicConstructionProj`,
   `PaperLib.VonNeumannAlgebra.exists_isTypeII1Factor_basicConstructionVNA`,
   `PaperLib.VonNeumannAlgebra.isFiniteProjection_basicConstructionProj_basicConstructionVNA`,
   `PaperLib.VonNeumannAlgebra.gnsSubfactorVNA`,
   `PaperLib.VonNeumannAlgebra.gnsSubfactorStarAlgEquiv`).
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace InnerProduct ContinuousLinearMap Topology
  Pointwise
open TauCeti VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

/-! ### Section 1: WOT-Ball Bicommutant Closure and Algebraic Transfer -/

section WOTRangeAndTransfer

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_inner_wot_ball_of_dense_approx
    {M : VonNeumannAlgebra H} (π : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ_norm : ∀ a : M, ‖π a‖ ≤ ‖a‖)
    {D : Set K} (hdense : Dense D)
    (happrox : ∀ u ∈ D, ∀ v ∈ D, ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (ξ ζ : Fin n → H),
        ∀ x : M, ‖⟪u, π x v⟫_ℂ - ∑ j : Fin n, ⟪ξ j, (x : H →L[ℂ] H) (ζ j)⟫_ℂ‖ ≤
          ε * ‖x‖) :
    Continuous (fun T : {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
        ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} ↦
      ContinuousLinearMapWOT.ofCLM (π ⟨ContinuousLinearMapWOT.toCLM T.1, T.2.1⟩)) := by
  let B := {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1}
  let πB : B → (K →L[ℂ] K) := fun T ↦ π ⟨ContinuousLinearMapWOT.toCLM T.1, T.2.1⟩
  have hπB_norm : ∀ T : B, ‖πB T‖ ≤ 1 := fun T ↦
    (hπ_norm ⟨ContinuousLinearMapWOT.toCLM T.1, T.2.1⟩).trans T.2.2
  have hcont_dense : ∀ u ∈ D, ∀ v ∈ D, Continuous (fun T : B ↦ ⟪u, πB T v⟫_ℂ) := by
    intro u hu v hv
    rw [continuous_iff_continuousAt]
    intro T₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, ξ, ζ, hξ⟩ := happrox u hu v hv (ε / 3) (by positivity)
    let g : B → ℂ := fun T ↦ ∑ j : Fin n, ⟪ξ j, ContinuousLinearMapWOT.toCLM T.1 (ζ j)⟫_ℂ
    have hg_cont : Continuous g :=
      continuous_finset_sum_complex Finset.univ _ fun j _ ↦
        (ContinuousLinearMapWOT.continuous_dual_apply (ζ j)
          (InnerProductSpace.toDual ℂ H (ξ j))).comp continuous_subtype_val
    have hnbhd : ∀ᶠ T in 𝓝 T₀, dist (g T) (g T₀) < ε / 3 :=
      Metric.tendsto_nhds.mp (hg_cont.continuousAt (x := T₀)) (ε / 3) (by positivity)
    have hT_err : ∀ T : B, ‖⟪u, πB T v⟫_ℂ - g T‖ ≤ ε / 3 := fun T ↦
      (hξ ⟨ContinuousLinearMapWOT.toCLM T.1, T.2.1⟩).trans (by
        have h1 : ‖(⟨ContinuousLinearMapWOT.toCLM T.1, T.2.1⟩ : M)‖ ≤ 1 := T.2.2
        nlinarith)
    exact hnbhd.mono fun T hT ↦ by
      rw [dist_eq_norm] at hT ⊢
      calc ‖⟪u, πB T v⟫_ℂ - ⟪u, πB T₀ v⟫_ℂ‖
          = ‖(⟪u, πB T v⟫_ℂ - g T) + (g T - g T₀) - (⟪u, πB T₀ v⟫_ℂ - g T₀)‖ := by ring_nf
        _ ≤ ‖(⟪u, πB T v⟫_ℂ - g T) + (g T - g T₀)‖ + ‖⟪u, πB T₀ v⟫_ℂ - g T₀‖ :=
            norm_sub_le _ _
        _ ≤ (‖⟪u, πB T v⟫_ℂ - g T‖ + ‖g T - g T₀‖) + ‖⟪u, πB T₀ v⟫_ℂ - g T₀‖ := by
            gcongr; exact norm_add_le _ _
        _ < (ε / 3 + ε / 3) + ε / 3 := by linarith [hT_err T, hT_err T₀]
        _ = ε := by ring
  refine ContinuousLinearMapWOT.continuous_of_dual_apply_continuous fun v y ↦ ?_
  set u : K := (InnerProductSpace.toDual ℂ K).symm y
  have hy : ∀ w : K, y w = ⟪u, w⟫_ℂ := fun w ↦ by
    have h := (InnerProductSpace.toDual ℂ K).apply_symm_apply y
    exact (congrArg (fun f : StrongDual ℂ K ↦ f w) h).symm
  have hrewrite : (fun T : B ↦ y ((ContinuousLinearMapWOT.ofCLM (πB T)) v)) =
      (fun T : B ↦ ⟪u, πB T v⟫_ℂ) := funext fun T ↦ hy (πB T v)
  rw [hrewrite, continuous_iff_continuousAt]
  intro T₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u', hu', hu'd⟩ :=
    Metric.mem_closure_iff.mp (hdense u) (ε / (6 * (‖v‖ + 1))) (by positivity)
  obtain ⟨v', hv', hv'd⟩ :=
    Metric.mem_closure_iff.mp (hdense v) (ε / (6 * (‖u'‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hu'd hv'd
  have hdiff : ∀ T : B, ‖⟪u, πB T v⟫_ℂ - ⟪u', πB T v'⟫_ℂ‖ < ε / 3 := fun T ↦ by
    have hsplit : ⟪u, πB T v⟫_ℂ - ⟪u', πB T v'⟫_ℂ =
        ⟪u - u', πB T v⟫_ℂ + ⟪u', πB T (v - v')⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [hsplit]
    have h1 : ‖⟪u - u', πB T v⟫_ℂ‖ < ε / 6 := by
      calc ‖⟪u - u', πB T v⟫_ℂ‖ ≤ ‖u - u'‖ * ‖πB T v‖ := norm_inner_le_norm _ _
        _ ≤ ‖u - u'‖ * (‖πB T‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((πB T).le_opNorm v) (norm_nonneg _)
        _ ≤ ‖u - u'‖ * (1 * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hπB_norm T) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖u - u'‖ * (‖v‖ + 1) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_right hu'd (by positivity)
        _ = ε / 6 := by field_simp
    have h2 : ‖⟪u', πB T (v - v')⟫_ℂ‖ < ε / 6 := by
      calc ‖⟪u', πB T (v - v')⟫_ℂ‖ ≤ ‖u'‖ * ‖πB T (v - v')‖ := norm_inner_le_norm _ _
        _ ≤ ‖u'‖ * (‖πB T‖ * ‖v - v'‖) :=
            mul_le_mul_of_nonneg_left ((πB T).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖u'‖ * (1 * ‖v - v'‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hπB_norm T) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (‖u'‖ + 1) * ‖v - v'‖ := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖u'‖ + 1) * (ε / (6 * (‖u'‖ + 1))) :=
            mul_lt_mul_of_pos_left hv'd (by positivity)
        _ = ε / 6 := by field_simp
    calc ‖⟪u - u', πB T v⟫_ℂ + ⟪u', πB T (v - v')⟫_ℂ‖
        ≤ ‖⟪u - u', πB T v⟫_ℂ‖ + ‖⟪u', πB T (v - v')⟫_ℂ‖ := norm_add_le _ _
      _ < ε / 6 + ε / 6 := add_lt_add h1 h2
      _ = ε / 3 := by ring
  have hnbhd : ∀ᶠ T in 𝓝 T₀, dist ⟪u', πB T v'⟫_ℂ ⟪u', πB T₀ v'⟫_ℂ < ε / 3 :=
    Metric.tendsto_nhds.mp ((hcont_dense u' hu' v' hv').continuousAt (x := T₀))
      (ε / 3) (by positivity)
  exact hnbhd.mono fun T hT ↦ by
    rw [dist_eq_norm] at hT ⊢
    calc ‖⟪u, πB T v⟫_ℂ - ⟪u, πB T₀ v⟫_ℂ‖
        = ‖(⟪u, πB T v⟫_ℂ - ⟪u', πB T v'⟫_ℂ) + (⟪u', πB T v'⟫_ℂ - ⟪u', πB T₀ v'⟫_ℂ) -
            (⟪u, πB T₀ v⟫_ℂ - ⟪u', πB T₀ v'⟫_ℂ)‖ := by ring_nf
      _ ≤ ‖(⟪u, πB T v⟫_ℂ - ⟪u', πB T v'⟫_ℂ) + (⟪u', πB T v'⟫_ℂ - ⟪u', πB T₀ v'⟫_ℂ)‖ +
          ‖⟪u, πB T₀ v⟫_ℂ - ⟪u', πB T₀ v'⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ (‖⟪u, πB T v⟫_ℂ - ⟪u', πB T v'⟫_ℂ‖ + ‖⟪u', πB T v'⟫_ℂ - ⟪u', πB T₀ v'⟫_ℂ‖) +
          ‖⟪u, πB T₀ v⟫_ℂ - ⟪u', πB T₀ v'⟫_ℂ‖ := by
          gcongr; exact norm_add_le _ _
      _ < (ε / 3 + ε / 3) + ε / 3 := by linarith [hdiff T, hdiff T₀]
      _ = ε := by ring

/-- **WOT-ball bicommutant closure**: the range of an isometric $*$-homomorphism
$\pi : M \to_{\star\mathrm{a}} \mathcal{B}(K)$ whose matrix coefficients on a dense set
$D \subseteq K$ are uniformly approximable by finite sums $\sum_j \langle \xi_j, x \zeta_j \rangle$
equals its own bicommutant. -/
theorem centralizer_centralizer_eq_of_isometric_wot_ball
    {M : VonNeumannAlgebra H} (π : M →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ_norm : ∀ a : M, ‖π a‖ = ‖a‖)
    {D : Set K} (hdense : Dense D)
    (happrox : ∀ u ∈ D, ∀ v ∈ D, ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (ξ ζ : Fin n → H),
        ∀ x : M, ‖⟪u, π x v⟫_ℂ - ∑ j : Fin n, ⟪ξ j, (x : H →L[ℂ] H) (ζ j)⟫_ℂ‖ ≤
          ε * ‖x‖) :
    ((π.range : StarSubalgebra ℂ (K →L[ℂ] K)) :
        Set (K →L[ℂ] K)).centralizer.centralizer =
      (π.range : Set (K →L[ℂ] K)) := by
  set S : StarSubalgebra ℂ (K →L[ℂ] K) := π.range
  let Bset : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hBset_eq : Bset = {T : H →WOT[ℂ] H | ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} := by
    ext T
    constructor
    · rintro ⟨A, ⟨hAM, hA1⟩, rfl⟩
      exact ⟨hAM, by simpa [Metric.mem_closedBall, dist_zero_right] using hA1⟩
    · rintro ⟨hTM, hT1⟩
      exact ⟨ContinuousLinearMapWOT.toCLM T,
        ⟨hTM, by simpa [Metric.mem_closedBall, dist_zero_right] using hT1⟩, rfl⟩
  have hB_compact : IsCompact {T : H →WOT[ℂ] H | ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} := by
    rw [← hBset_eq]; exact M.isCompact_image_ofCLM_inter_closedBall 0 1
  have : CompactSpace {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} := isCompact_iff_compactSpace.mp hB_compact
  let F : {T : H →WOT[ℂ] H // ContinuousLinearMapWOT.toCLM T ∈ M ∧
      ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} → (K →WOT[ℂ] K) := fun T ↦
    ContinuousLinearMapWOT.ofCLM (π ⟨ContinuousLinearMapWOT.toCLM T.1, T.2.1⟩)
  have hF_range : Set.range F =
      ContinuousLinearMapWOT.ofCLM '' ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    ext X
    constructor
    · rintro ⟨⟨T, hTM, hT1⟩, rfl⟩
      refine ⟨π ⟨ContinuousLinearMapWOT.toCLM T, hTM⟩,
        ⟨⟨⟨ContinuousLinearMapWOT.toCLM T, hTM⟩, rfl⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hπ_norm]
      exact hT1
    · rintro ⟨Y, ⟨⟨a, rfl⟩, hY1⟩, rfl⟩
      have ha1 : ‖(a : H →L[ℂ] H)‖ ≤ 1 := by
        have h : ‖π a‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hY1
        rwa [hπ_norm] at h
      exact ⟨⟨ContinuousLinearMapWOT.ofCLM (a : H →L[ℂ] H), a.2, ha1⟩, rfl⟩
  have hS_ball_closed : IsClosed
      (ContinuousLinearMapWOT.ofCLM '' ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1)) := by
    rw [← hF_range]
    exact (isCompact_range
      (continuous_inner_wot_ball_of_dense_approx π
        (fun a ↦ (hπ_norm a).le) hdense happrox)).isClosed
  have hball_eq :
      (S : Set (K →L[ℂ] K)).centralizer.centralizer ∩ Metric.closedBall 0 1 =
        (S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1 := by
    have hkap := S.closure_image_ofCLM_inter_closedBall
    rw [hS_ball_closed.closure_eq] at hkap
    exact ContinuousLinearMapWOT.ofCLM_injective.image_injective hkap.symm
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro T hT
  set r : ℝ := ‖T‖ + 1
  have hr_pos : 0 < r := by positivity
  have hscaled_mem : ((r⁻¹ : ℝ) : ℂ) • T ∈
      (S : Set (K →L[ℂ] K)).centralizer.centralizer ∩ Metric.closedBall 0 1 := by
    refine ⟨fun X hX ↦ by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hT X hX], ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc r⁻¹ * ‖T‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  rw [hball_eq] at hscaled_mem
  have hT_eq : T = (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • T) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
  rw [hT_eq]
  exact S.smul_mem hscaled_mem.1 (r : ℂ)

/-- Transport of `StarProjection.IsProjectionFinite` along a $*$-algebra equivalence. -/
theorem isProjectionFinite_of_starAlgEquiv {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : StarProjection.IsProjectionFinite A) :
    StarProjection.IsProjectionFinite B := by
  rw [StarProjection.isProjectionFinite_iff] at hA ⊢
  refine ⟨⟨by change (1 : B) * 1 = 1; exact one_mul 1,
      by change star (1 : B) = 1; exact star_one B⟩, fun q hq _ heqv ↦ ?_⟩
  have hq' : IsStarProjection (e.symm q) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, hq.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hq.isSelfAdjoint.star_eq]⟩
  have hq1' : StarProjection.ProjLe (e.symm q) 1 :=
    StarProjection.projLe_iff.mpr (mul_one _)
  have heqv' : StarProjection.MurrayVonNeumannEquiv 1 (e.symm q) := by
    rcases heqv with ⟨v, hv1, hv2⟩
    exact ⟨e.symm v, by rw [← map_star, ← map_mul, hv1, map_one],
      by rw [← map_star, ← map_mul, hv2]⟩
  have h_eq := hA.2 (e.symm q) hq' hq1' heqv'
  simpa using congrArg e h_eq

/-- Transport of `StarProjection.IsTypeII1Factor` along a $*$-algebra equivalence. -/
theorem isTypeII1Factor_of_starAlgEquiv {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {D : A → ℝ≥0∞} (hA : StarProjection.IsTypeII1Factor A D) :
    StarProjection.IsTypeII1Factor B (fun b ↦ D (e.symm b)) := by
  have hproj_symm : ∀ {b : B}, IsStarProjection b → IsStarProjection (e.symm b) := fun hb ↦
    ⟨by rw [IsIdempotentElem, ← map_mul, hb.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hb.isSelfAdjoint.star_eq]⟩
  have hproj_fwd : ∀ {a : A}, IsStarProjection a → IsStarProjection (e a) := fun ha ↦
    ⟨by rw [IsIdempotentElem, ← map_mul, ha.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, ha.isSelfAdjoint.star_eq]⟩
  rcases hA with ⟨hPC, hDiff, hDim, hRange⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun h10 ↦ hPC.1 (by simpa using congrArg e.symm h10), fun z hz ↦ ?_⟩
    have hz' : StarProjection.IsCentralStarProjection (e.symm z) :=
      ⟨hproj_symm hz.1, fun a ↦ by
        have := congrArg e.symm (hz.2 (e a))
        simpa [map_mul] using this⟩
    rcases hPC.2 (e.symm z) hz' with h0 | h1
    · left; simpa using congrArg e h0
    · right; simpa using congrArg e h1
  · intro p hp
    rcases hp with ⟨hp0, hp_proj, hpmin⟩
    have hp'_min : StarProjection.IsMinimalProjection (e.symm p) := by
      refine ⟨fun h0 ↦ hp0 (by simpa using congrArg e h0), hproj_symm hp_proj, fun q hq hqp ↦ ?_⟩
      have hqe : StarProjection.ProjLe (e q) p := by
        rw [StarProjection.projLe_iff]
        have := congrArg e hqp.mul_eq
        simpa [map_mul] using this
      rcases hpmin (e q) (hproj_fwd hq) hqe with h0 | h1
      · left; simpa using congrArg e.symm h0
      · right; simpa using congrArg e.symm h1
    exact hDiff (e.symm p) hp'_min
  · refine ⟨by simp [hDim.apply_zero],
      fun p hp hp0 ↦ hDim.pos_of_ne_zero (hproj_symm hp)
        (fun h0 ↦ hp0 (by simpa using congrArg e h0)),
      fun p q hp hq hpq ↦ by
        change D (e.symm (p + q)) = D (e.symm p) + D (e.symm q)
        rw [map_add]
        exact hDim.map_add_of_mul_eq_zero (hproj_symm hp) (hproj_symm hq)
          (by rw [← map_mul, hpq, map_zero]),
      fun p q hp hq heqv ↦ by
        rcases heqv with ⟨v, hv1, hv2⟩
        exact hDim.congr_of_murrayVonNeumannEquiv (hproj_symm hp) (hproj_symm hq)
          ⟨e.symm v, by rw [← map_star, ← map_mul, hv1], by rw [← map_star, ← map_mul, hv2]⟩⟩
  · rw [← hRange]
    ext x
    simp only [StarProjection.mem_dimensionRange_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨e.symm p, hproj_symm hp, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨e a, hproj_fwd ha, by simp⟩

/-- Every concrete Type $\mathrm{II}_1$ factor is a factor (`M.center = ⊥`). -/
theorem isFactor_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) : M.IsFactor := by
  obtain ⟨τ, hτ_tr, _, _, _⟩ := exists_normal_faithful_tracialState_of_isTypeII1Factor hT
  have hpos_scalar : ∀ (z : M), 0 ≤ z → (∀ y : M, z * y = y * z) →
      ∃ r : ℝ, z = (r : ℂ) • (1 : M) := by
    intro z hz hzc
    refine ⟨(τ z).re, ?_⟩
    set C : ℝ := ‖z‖ + 1
    have hC : 0 < C := by positivity
    have hleC : z ≤ (C : ℂ) • (1 : M) := by
      have h1 : z ≤ (‖z‖ : ℂ) • (1 : M) := le_norm_smul_one_of_nonneg hz
      have h2 : (‖z‖ : ℂ) • (1 : M) ≤ (C : ℂ) • (1 : M) := by
        rw [← sub_nonneg, ← sub_smul]
        exact smul_nonneg (by rw [Complex.le_def]; exact ⟨by simp [C], by simp [C]⟩) zero_le_one
      exact h1.trans h2
    have hproj_bin : ∀ t : ℝ, spectralProjGt z hz t = 0 ∨ spectralProjGt z hz t = 1 := fun t ↦ by
      refine hT.1.eq_zero_or_eq_one ⟨isStarProjection_spectralProjGt z hz t, fun y ↦ ?_⟩
      rw [spectralProjGt_def, sub_mul, mul_sub, one_mul, mul_one]
      have hcomm := commute_spectralProjLe_of_commute hz (hzc y).symm t
      rw [hcomm.eq]
    have hnorm_le : ∀ N : ℕ, 0 < N → ‖z - ((τ z).re : ℂ) • (1 : M)‖ ≤ C / N := fun N hN ↦ by
      classical
      obtain ⟨hlo, hhi⟩ := spectral_sandwich hz hC hleC hN
      let S : Finset ℕ :=
        (Finset.Ico 1 N).filter (fun k : ℕ ↦ spectralProjGt z hz ((k : ℝ) * C / N) = 1)
      have hsum_Ico : ∑ k ∈ Finset.Ico 1 N, spectralProjGt z hz ((k : ℝ) * C / N) =
          (S.card : ℂ) • (1 : M) := by
        have h1 : ∑ k ∈ Finset.Ico 1 N, spectralProjGt z hz ((k : ℝ) * C / N) =
            ∑ k ∈ Finset.Ico 1 N,
              if spectralProjGt z hz ((k : ℝ) * C / N) = 1 then (1 : M) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rcases hproj_bin ((k : ℝ) * C / N) with h0 | h1
          · rw [h0, ite_eq_right_iff.mpr fun h ↦ (hT.1.one_ne_zero h.symm).elim]
          · rw [h1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        change ((S.card : ℕ) : M) = (S.card : ℂ) • (1 : M)
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      have hsum_range : ∑ k ∈ Finset.range N, spectralProjGt z hz ((k : ℝ) * C / N) ≤
          ((S.card + 1 : ℕ) : ℂ) • (1 : M) := by
        have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp), hsum_Ico, Nat.cast_add, Nat.cast_one, add_smul,
          one_smul, add_comm]
        gcongr
        rcases hproj_bin ((0 : ℕ) * C / N) with h0 | h1
        · rw [h0]; exact zero_le_one
        · rw [h1]
      set cN : ℝ := (S.card : ℝ) * (C / N)
      have hlo' : (cN : ℂ) • (1 : M) ≤ z := by
        rw [hsum_Ico, smul_smul] at hlo
        simpa [cN, mul_comm] using hlo
      have hhi' : z ≤ ((cN + C / N : ℝ) : ℂ) • (1 : M) := by
        refine hhi.trans ?_
        have hmul := smul_le_smul_of_nonneg_left hsum_range
          (show (0 : ℂ) ≤ ((C / N : ℝ) : ℂ) by
            rw [Complex.le_def]; exact ⟨div_nonneg hC.le (Nat.cast_nonneg N), rfl⟩)
        rw [smul_smul] at hmul
        simpa [cN, mul_add, add_mul, mul_comm, mul_left_comm] using hmul
      have hτ_mono : ∀ {a b : M}, a ≤ b → (τ a).re ≤ (τ b).re := fun {a b} hab ↦ by
        have hnn : 0 ≤ τ (b - a) := τ.map_nonneg (sub_nonneg.mpr hab)
        rw [map_sub, Complex.le_def, Complex.zero_re, Complex.sub_re] at hnn
        linarith [hnn.1]
      have hτ_lo : cN ≤ (τ z).re := by
        have := hτ_mono hlo'
        simpa [map_smul, hτ_tr.map_one] using this
      have hτ_hi : (τ z).re ≤ cN + C / N := by
        have := hτ_mono hhi'
        simpa [map_smul, hτ_tr.map_one] using this
      have hdiff_sa : IsSelfAdjoint (z - ((τ z).re : ℂ) • (1 : M)) :=
        hz.isSelfAdjoint.sub (by
          rw [IsSelfAdjoint, star_smul, star_one, RCLike.star_def, Complex.conj_ofReal])
      have hupper : z - ((τ z).re : ℂ) • (1 : M) ≤ ((C / N : ℝ) : ℂ) • (1 : M) := by
        rw [sub_le_iff_le_add]
        refine hhi'.trans ?_
        rw [← add_smul, ← sub_nonneg, ← sub_smul]
        exact smul_nonneg (by rw [Complex.le_def]; exact ⟨by simp; linarith, by simp⟩) zero_le_one
      have hlower : -(((C / N : ℝ) : ℂ) • (1 : M)) ≤ z - ((τ z).re : ℂ) • (1 : M) := by
        rw [neg_le_sub_iff_le_add]
        refine (show ((τ z).re : ℂ) • (1 : M) ≤
            (cN : ℂ) • (1 : M) + ((C / N : ℝ) : ℂ) • (1 : M) by
          rw [← add_smul, ← sub_nonneg, ← sub_smul]
          exact smul_nonneg (by rw [Complex.le_def]; exact ⟨by simp; linarith, by simp⟩)
            zero_le_one).trans ?_
        gcongr
      exact norm_le_of_neg_smul_le_of_le_smul hdiff_sa (div_nonneg hC.le (Nat.cast_nonneg N))
        hlower hupper
    have hnorm0 : ‖z - ((τ z).re : ℂ) • (1 : M)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hgt
      push Not at hgt
      obtain ⟨N, hN⟩ := exists_nat_gt (C / ‖z - ((τ z).re : ℂ) • (1 : M)‖)
      have hNpos : 0 < N := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
        have : 0 < C / ‖z - ((τ z).re : ℂ) • (1 : M)‖ := div_pos hC hgt
        linarith
      have hbd := hnorm_le N hNpos
      have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have h1 : C < (N : ℝ) * ‖z - ((τ z).re : ℂ) • (1 : M)‖ := (div_lt_iff₀ hgt).mp hN
      have h2 : (N : ℝ) * ‖z - ((τ z).re : ℂ) • (1 : M)‖ ≤ C := by
        have := mul_le_mul_of_nonneg_left hbd hNposR.le
        rwa [mul_div_cancel₀ _ hNposR.ne'] at this
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hsa_scalar : ∀ (a : M), IsSelfAdjoint a → (∀ y : M, a * y = y * a) →
      ∃ r : ℝ, a = (r : ℂ) • (1 : M) := fun a ha hac ↦ by
    let p : M := (‖a‖ : ℂ) • (1 : M) + a
    have hp0 : 0 ≤ p := by
      have h1 : -((‖a‖ : ℂ) • (1 : M)) ≤ a := neg_norm_smul_one_le_of_isSelfAdjoint ha
      simpa [p, neg_le_iff_add_nonneg'] using h1
    have hpc : ∀ y : M, p * y = y * p := fun y ↦ by
      simp only [p, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
        mul_one, hac y]
    obtain ⟨r, hr⟩ := hpos_scalar p hp0 hpc
    refine ⟨r - ‖a‖, ?_⟩
    calc a = p - (‖a‖ : ℂ) • (1 : M) := by simp [p]
      _ = (r : ℂ) • (1 : M) - (‖a‖ : ℂ) • (1 : M) := by rw [hr]
      _ = ((r - ‖a‖ : ℝ) : ℂ) • (1 : M) := by rw [← sub_smul, Complex.ofReal_sub]
  rw [isFactor_iff]
  apply le_antisymm _ bot_le
  intro z hz
  rw [mem_center_iff] at hz
  let zM : M := ⟨z, hz.1⟩
  have hzc : ∀ y : M, zM * y = y * zM := fun y ↦
    Subtype.ext (mem_commutant_iff.mp hz.2 y.1 y.2).symm
  have hzc_star : ∀ y : M, star zM * y = y * star zM := fun y ↦ by
    have h := congrArg star (hzc (star y))
    simpa [star_mul] using h.symm
  let a : M := (1 / 2 : ℂ) • (zM + star zM)
  let b : M := (-(Complex.I / 2)) • (zM - star zM)
  have ha_sa : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hb_sa : IsSelfAdjoint b := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have h1 : star (-(Complex.I / 2 : ℂ)) = Complex.I / 2 := by
      simp only [RCLike.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [h1, ← neg_sub, smul_neg, ← neg_smul]
  have ha_c : ∀ y : M, a * y = y * a := fun y ↦ by
    simp only [a, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, hzc y,
      hzc_star y]
  have hb_c : ∀ y : M, b * y = y * b := fun y ↦ by
    simp only [b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub, hzc y,
      hzc_star y]
  obtain ⟨ra, hra⟩ := hsa_scalar a ha_sa ha_c
  obtain ⟨rb, hrb⟩ := hsa_scalar b hb_sa hb_c
  have hz_eq : zM = ((ra : ℂ) + Complex.I * (rb : ℂ)) • (1 : M) := by
    have hdecomp : zM = a + Complex.I • b := by
      simp only [a, b, smul_add, smul_sub, smul_smul]
      have hI : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
        calc Complex.I * -(Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
          _ = 1 / 2 := by rw [Complex.I_sq]; ring
      rw [hI]
      module
    rw [hdecomp, hra, hrb, smul_smul, add_smul]
  rw [mem_bot]
  exact ⟨(ra : ℂ) + Complex.I * (rb : ℂ),
    by simpa [Algebra.algebraMap_eq_smul_one] using (congrArg Subtype.val hz_eq).symm⟩

/-- Every Type $\mathrm{II}_1$ factor is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) : ¬ FiniteDimensional ℂ M := by
  intro hfin
  have hex : ∀ n : ℕ, ∃ p : Fin n → M,
      (∀ i, IsStarProjection (p i)) ∧ (∀ i, p i ≠ 0) ∧
      (∀ i j, i ≠ j → p i * p j = 0) := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k _ =>
      have hk1 : (0 : ℕ) < k + 1 := Nat.succ_pos k
      have hle : (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ D (1 : M) := by
        rw [hT.apply_one_eq_one]
        exact ENNReal.inv_le_one.mpr (by exact_mod_cast hk1)
      have h1p : IsStarProjection (1 : M) :=
        ⟨by change (1 : M) * 1 = 1; exact one_mul 1, by change star (1 : M) = 1; exact star_one M⟩
      obtain ⟨e, he, _, hDe⟩ := exists_projLe_dim_eq hT h1p hle
      obtain ⟨v, _, _, hv_mul, _, hv_proj, hv_dim⟩ :=
        exists_matrixUnits_of_dimension_inv hT hk1 he hDe
      refine ⟨fun i ↦ v i i, hv_proj, fun i h0 ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only at h0
        have hpos := hv_dim i
        rw [h0, hT.2.2.1.apply_zero] at hpos
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (k + 1)) hpos.symm
      · rw [hv_mul i i j j, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  let d := Module.finrank ℂ M
  obtain ⟨p, hp_proj, hp_ne, hp_orth⟩ := hex (d + 1)
  have hli : LinearIndependent ℂ p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hmul := congrArg (· * p i) hg
    simp only [Finset.sum_mul, Algebra.smul_mul_assoc, zero_mul] at hmul
    rw [Finset.sum_eq_single i] at hmul
    · rw [(hp_proj i).isIdempotentElem.eq] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (hp_ne i)
    · intro j _ hji; rw [hp_orth j i hji, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, d] at hle
  omega

/-- If the corner von Neumann algebra $p M p$ is projection-finite, then $p$ is a finite projection
in $M$. -/
theorem isFiniteProjection_of_corner_isProjectionFinite {M : VonNeumannAlgebra H}
    {p : M} (hp : IsStarProjection p)
    (hfin : StarProjection.IsProjectionFinite
      (cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp))) :
    StarProjection.IsFiniteProjection p := by
  have hp_coe : IsStarProjection (p : H →L[ℂ] H) := isStarProjection_coe hp
  refine ⟨hp, fun q hq hqp heqv ↦ ?_⟩
  rcases heqv with ⟨v, hv1, hv2⟩
  have hq_coe : IsStarProjection (q : H →L[ℂ] H) := isStarProjection_coe hq
  have hpq : p * q = q := hqp.mul_eq_right hq hp
  have hvp : v * p = v := by
    have h0 : star (v * (1 - p)) * (v * (1 - p)) = 0 := by
      calc star (v * (1 - p)) * (v * (1 - p))
          = (1 - p) * (star v * v) * (1 - p) := by
              rw [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq]; noncomm_ring
        _ = (1 - p) * p * (1 - p) := by rw [hv1]
        _ = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, zero_mul]
    have hsub : v * (1 - p) = 0 := by
      have hsq : ‖v * (1 - p)‖ * ‖v * (1 - p)‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
    rw [mul_sub, mul_one, sub_eq_zero] at hsub
    exact hsub.symm
  have hpv : p * v = v := by
    have hqv : q * v = v := by
      have h0 : star (star ((1 - q) * v)) * star ((1 - q) * v) = 0 := by
        rw [star_star]
        calc (1 - q) * v * star ((1 - q) * v)
            = (1 - q) * (v * star v) * (1 - q) := by
                rw [star_mul, star_sub, star_one, hq.isSelfAdjoint.star_eq]; noncomm_ring
          _ = (1 - q) * q * (1 - q) := by rw [hv2]
          _ = 0 := by rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self, zero_mul]
      have hsub : (1 - q) * v = 0 := by
        have hsq : ‖star ((1 - q) * v)‖ * ‖star ((1 - q) * v)‖ = 0 := by
          rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
        have hn : ‖(1 - q) * v‖ = 0 := by
          rw [← norm_star]; exact mul_self_eq_zero.mp hsq
        exact norm_eq_zero.mp hn
      rw [sub_mul, one_mul, sub_eq_zero] at hsub
      exact hsub.symm
    calc p * v = p * (q * v) := by rw [hqv]
      _ = (p * q) * v := by rw [mul_assoc]
      _ = q * v := by rw [hpq]
      _ = v := hqv
  let C := cornerVonNeumannAlgebra M p.2 hp_coe
  let qC : C := ⟨compressOp p.1 q.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp_coe q.2⟩
  let vC : C := ⟨compressOp p.1 v.1, compressOp_mem_cornerVonNeumannAlgebra p.2 hp_coe v.2⟩
  have hlift_q : liftCornerOp p.1 qC.1 = q.1 := by
    change liftCornerOp p.1 (compressOp p.1 q.1) = q.1
    rw [liftCornerOp_compressOp hp_coe]
    exact congrArg Subtype.val (by rw [hpq, hqp.mul_eq] : p * q * p = q)
  have hlift_v : liftCornerOp p.1 vC.1 = v.1 := by
    change liftCornerOp p.1 (compressOp p.1 v.1) = v.1
    rw [liftCornerOp_compressOp hp_coe]
    exact congrArg Subtype.val (by rw [hpv, hvp] : p * v * p = v)
  have hlift_inj : ∀ {S₁ S₂ : cornerSubspace p.1 →L[ℂ] cornerSubspace p.1},
      liftCornerOp p.1 S₁ = liftCornerOp p.1 S₂ → S₁ = S₂ := fun h ↦ by
    simpa [compressOp_liftCornerOp] using congrArg (compressOp p.1) h
  have hqC_proj : IsStarProjection qC := by
    refine ⟨Subtype.ext (hlift_inj ?_), Subtype.ext (hlift_inj ?_)⟩
    · change liftCornerOp p.1 (qC.1 * qC.1) = liftCornerOp p.1 qC.1
      rw [liftCornerOp_mul, hlift_q, hq_coe.isIdempotentElem.eq]
    · change liftCornerOp p.1 (star qC.1) = liftCornerOp p.1 qC.1
      rw [liftCornerOp_star, hlift_q, hq_coe.isSelfAdjoint.star_eq]
  have heqvC : StarProjection.MurrayVonNeumannEquiv (1 : C) qC := by
    refine ⟨vC, Subtype.ext (hlift_inj ?_), Subtype.ext (hlift_inj ?_)⟩
    · change liftCornerOp p.1 (star vC.1 * vC.1) = liftCornerOp p.1 1
      rw [liftCornerOp_mul, liftCornerOp_star, hlift_v, liftCornerOp_one hp_coe]
      exact congrArg Subtype.val hv1
    · change liftCornerOp p.1 (vC.1 * star vC.1) = liftCornerOp p.1 qC.1
      rw [liftCornerOp_mul, liftCornerOp_star, hlift_v, hlift_q]
      exact congrArg Subtype.val hv2
  rw [StarProjection.isProjectionFinite_iff] at hfin
  have hqC_eq : qC = 1 :=
    hfin.2 qC hqC_proj (StarProjection.projLe_iff.mpr (mul_one qC)) heqvC
  apply Subtype.ext
  rw [← hlift_q, hqC_eq]
  exact liftCornerOp_one hp_coe

end WOTRangeAndTransfer

/-! ### Section 2: Concrete Jones Basic Construction on $L^2(M, \tau)$ -/

section BasicConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M N : VonNeumannAlgebra H} {Ω : H}

/-- The Jones projection $e_1 = P_{\overline{N\Omega}} \in \mathcal{B}(H)$ for a von Neumann
subalgebra $N \le M$ with tracial cyclic vector $\Omega$. -/
noncomputable def basicConstructionProj (_hΩ : IsTracialCyclicVector M Ω) (_hNM : N ≤
    M) : H →L[ℂ] H :=
  (N.cyclicSubspace Ω).starProjection

/-- Definitional unfolding of `VonNeumannAlgebra.basicConstructionProj`. -/
theorem basicConstructionProj_def (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    basicConstructionProj hΩ hNM = (N.cyclicSubspace Ω).starProjection := by rfl

/-- The concrete Jones basic construction $M_2 = \langle M, e_1 \rangle = (J N J)'$ acting on
$L^2(M, \Omega)$. -/
noncomputable def basicConstructionVNA (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    VonNeumannAlgebra H :=
  (adjoin (tracialRightMul hΩ '' ((inclusion hNM) '' Set.univ))).commutant

/-- Definitional unfolding of `VonNeumannAlgebra.basicConstructionVNA`. -/
theorem basicConstructionVNA_def (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    basicConstructionVNA hΩ hNM =
      (adjoin (tracialRightMul hΩ '' ((inclusion hNM) '' Set.univ))).commutant := by rfl

/-- Conjugation of bounded operators by the antiunitary Tomita involution $J_\Omega$:
$T \mapsto J_\Omega T J_\Omega$. -/
noncomputable def tomitaConj (hΩ : IsTracialCyclicVector M Ω) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ((tracialTomitaJ hΩ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (tracialTomitaJ hΩ).toContinuousLinearEquiv.toContinuousLinearMap))

@[simp]
theorem tomitaConj_apply (hΩ : IsTracialCyclicVector M Ω) (T : H →L[ℂ] H) (ξ : H) :
    tomitaConj hΩ T ξ = tracialTomitaJ hΩ (T (tracialTomitaJ hΩ ξ)) := by rfl

theorem tomitaConj_invol (hΩ : IsTracialCyclicVector M Ω) (T : H →L[ℂ] H) :
    tomitaConj hΩ (tomitaConj hΩ T) = T := by
  ext ξ; simp [tracialTomitaJ_invol]

theorem tomitaConj_mul (hΩ : IsTracialCyclicVector M Ω) (S T : H →L[ℂ] H) :
    tomitaConj hΩ (S * T) = tomitaConj hΩ S * tomitaConj hΩ T := by
  ext ξ; simp [mul_apply_eq_comp, tracialTomitaJ_invol]

theorem tomitaConj_one (hΩ : IsTracialCyclicVector M Ω) :
    tomitaConj hΩ 1 = 1 := by
  ext ξ; simp [tracialTomitaJ_invol]

theorem tomitaConj_smul (hΩ : IsTracialCyclicVector M Ω) (c : ℂ) (T : H →L[ℂ] H) :
    tomitaConj hΩ (c • T) = star c • tomitaConj hΩ T := by
  ext ξ
  simp only [tomitaConj_apply, smul_apply, map_smulₛₗ]
  rfl

theorem tomitaConj_star (hΩ : IsTracialCyclicVector M Ω) (T : H →L[ℂ] H) :
    tomitaConj hΩ (star T) = star (tomitaConj hΩ T) := by
  ext ξ
  apply ext_inner_left ℂ
  intro η
  calc ⟪η, tomitaConj hΩ (star T) ξ⟫_ℂ
      = ⟪tracialTomitaJ hΩ (tracialTomitaJ hΩ η),
          tracialTomitaJ hΩ ((star T) (tracialTomitaJ hΩ ξ))⟫_ℂ := by
          rw [tracialTomitaJ_invol, tomitaConj_apply]
    _ = ⟪(star T) (tracialTomitaJ hΩ ξ), tracialTomitaJ hΩ η⟫_ℂ :=
          inner_tracialTomitaJ hΩ _ _
    _ = ⟪tracialTomitaJ hΩ ξ, T (tracialTomitaJ hΩ η)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪tracialTomitaJ hΩ (T (tracialTomitaJ hΩ η)),
          tracialTomitaJ hΩ (tracialTomitaJ hΩ ξ)⟫_ℂ :=
          (inner_tracialTomitaJ hΩ _ _).symm
    _ = ⟪tomitaConj hΩ T η, ξ⟫_ℂ := by rw [tracialTomitaJ_invol, tomitaConj_apply]
    _ = ⟪η, (star (tomitaConj hΩ T)) ξ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem tracialRightMul_eq_tomitaConj (hΩ : IsTracialCyclicVector M Ω) (x : M) :
    tracialRightMul hΩ x = tomitaConj hΩ (star x.1) := by
  ext ξ; exact tracialRightMul_apply hΩ x ξ

private lemma tomitaConj_centralizer (hΩ : IsTracialCyclicVector M Ω) (s : Set (H →L[ℂ] H)) :
    (tomitaConj hΩ '' s).centralizer = tomitaConj hΩ '' s.centralizer := by
  ext T
  constructor
  · intro hT
    refine ⟨tomitaConj hΩ T, ?_, tomitaConj_invol hΩ T⟩
    intro S hS
    have h := hT (tomitaConj hΩ S) ⟨S, hS, rfl⟩
    have h' := congrArg (tomitaConj hΩ) h
    simpa only [tomitaConj_mul, tomitaConj_invol] using h'
  · rintro ⟨S, hS, rfl⟩ X ⟨Y, hY, rfl⟩
    rw [← tomitaConj_mul, ← tomitaConj_mul, hS Y hY]

/-- The image of $N$ under right multiplication $x \mapsto R_x = J x^* J$ is already a von Neumann
algebra, equal to the commutant of `basicConstructionVNA hΩ hNM`. -/
theorem mem_commutant_basicConstructionVNA_iff (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {T : H →L[ℂ] H} :
    T ∈ (basicConstructionVNA hΩ hNM).commutant ↔
      ∃ a : N, T = tracialRightMul hΩ (inclusion hNM a) := by
  have himg : tracialRightMul hΩ '' ((inclusion hNM) '' Set.univ) =
      tomitaConj hΩ '' (N : Set (H →L[ℂ] H)) := by
    ext S
    constructor
    · rintro ⟨x, ⟨a, -, rfl⟩, rfl⟩
      exact ⟨star a.1, star_mem a.2, (tracialRightMul_eq_tomitaConj hΩ (inclusion hNM a)).symm⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨inclusion hNM ⟨star b, star_mem hb⟩, ⟨⟨star b, star_mem hb⟩, trivial, rfl⟩, ?_⟩
      rw [tracialRightMul_eq_tomitaConj]; simp
  have hstar_s : (tomitaConj hΩ '' (N : Set (H →L[ℂ] H))) ∪
      star (tomitaConj hΩ '' (N : Set (H →L[ℂ] H))) =
      tomitaConj hΩ '' (N : Set (H →L[ℂ] H)) := by
    apply Set.union_eq_left.mpr
    intro X hX
    rcases hX with ⟨b, hb, hXb⟩
    refine ⟨star b, star_mem hb, ?_⟩
    rw [tomitaConj_star, hXb, star_star]
  rw [basicConstructionVNA_def, commutant_commutant]
  have hbicomm : ((tomitaConj hΩ '' (N : Set (H →L[ℂ] H)))).centralizer.centralizer =
      tomitaConj hΩ '' (N : Set (H →L[ℂ] H)) := by
    rw [tomitaConj_centralizer, tomitaConj_centralizer, N.centralizer_centralizer]
  have hmem : T ∈ adjoin (tracialRightMul hΩ '' ((inclusion hNM) '' Set.univ)) ↔
      T ∈ tomitaConj hΩ '' (N : Set (H →L[ℂ] H)) := by
    rw [← SetLike.mem_coe, coe_adjoin, himg, hstar_s, hbicomm]
  rw [hmem, ← himg]
  constructor
  · rintro ⟨x, ⟨a, -, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨inclusion hNM a, ⟨a, trivial, rfl⟩, rfl⟩

/-- Tomita's commutant theorem for a tracial cyclic vector: $M' = J M J = \{R_x : x \in M\}$. -/
theorem mem_commutant_iff_exists_tracialRightMul (hΩ : IsTracialCyclicVector M Ω)
    {T : H →L[ℂ] H} :
    T ∈ M.commutant ↔ ∃ x : M, T = tracialRightMul hΩ x := by
  constructor
  · intro hT
    have hS_comm : ∀ x : M, tomitaConj hΩ T * tracialRightMul hΩ x =
        tracialRightMul hΩ x * tomitaConj hΩ T := fun x ↦ by
      rw [tracialRightMul_eq_tomitaConj, ← tomitaConj_mul, ← tomitaConj_mul,
        mem_commutant_iff.mp hT (star x.1) (star_mem x.2)]
    let S : M.cyclicSubspace Ω →L[ℂ] M.cyclicSubspace Ω :=
      cyclicCompression M Ω (tomitaConj hΩ T)
    have hMtop : M.cyclicSubspace Ω = ⊤ := isCyclicVector_iff.mp hΩ.isCyclic
    have hproj_id : (M.cyclicSubspace Ω).starProjection = 1 :=
      ContinuousLinearMap.ext fun ξ ↦
        Submodule.starProjection_eq_self_iff.mpr (by rw [hMtop]; trivial)
    have hS_comm_R : ∀ a : M, S * cyclicRightMul hΩ le_rfl a =
        cyclicRightMul hΩ le_rfl a * S := fun a ↦ by
      ext ξ
      simp only [mul_apply_eq_comp, S, cyclicCompression_apply_coe, cyclicRightMul_apply_coe,
        hproj_id]
      exact DFunLike.congr_fun (hS_comm a) ξ.1
    obtain ⟨b, _, hb_apply, _⟩ := exists_lift_of_comm_cyclicRightMul hΩ le_rfl S hS_comm_R
    refine ⟨star b, ?_⟩
    rw [tracialRightMul_eq_tomitaConj]
    have hST : tomitaConj hΩ T = b.1 := by
      ext ξ
      have hξ : ξ ∈ M.cyclicSubspace Ω := by rw [hMtop]; trivial
      have h := hb_apply ⟨ξ, hξ⟩
      simp only [S, cyclicCompression_apply_coe, hproj_id] at h
      exact h.symm
    have hstar : star (star b : M).1 = b.1 := by simp
    rw [hstar, ← hST, tomitaConj_invol]
  · rintro ⟨x, rfl⟩
    exact tracialRightMul_mem_commutant hΩ x

/-- The Jones projection $e_1$ is a self-adjoint projection. -/
theorem isStarProjection_basicConstructionProj (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    IsStarProjection (basicConstructionProj hΩ hNM) := by
  rw [basicConstructionProj_def]; exact isStarProjection_starProjection

/-- The Jones projection fixes the cyclic vector $\Omega$. -/
@[simp]
theorem basicConstructionProj_apply_vec (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    basicConstructionProj hΩ hNM Ω = Ω :=
  Submodule.starProjection_eq_self_iff.mpr (self_mem_cyclicSubspace N Ω)

/-- The Jones projection is nonzero. -/
theorem basicConstructionProj_ne_zero (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    basicConstructionProj hΩ hNM ≠ 0 := by
  intro h0
  have hΩ0 : Ω = 0 := by simpa [h0] using (basicConstructionProj_apply_vec hΩ hNM).symm
  have h1 := hΩ.norm_eq_one
  rw [hΩ0, norm_zero] at h1
  norm_num at h1

/-- $M$ is contained in its basic construction $M_2 = (J N J)'$. -/
theorem le_basicConstructionVNA (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    M ≤ basicConstructionVNA hΩ hNM := by
  intro x hx
  rw [basicConstructionVNA_def, mem_commutant_iff]
  intro T hT
  have hT' : T ∈ (basicConstructionVNA hΩ hNM).commutant := by
    rw [basicConstructionVNA_def, commutant_commutant]; exact hT
  obtain ⟨a, rfl⟩ := (mem_commutant_basicConstructionVNA_iff hΩ hNM).mp hT'
  exact (mem_commutant_iff.mp (tracialRightMul_mem_commutant hΩ (inclusion hNM a)) x hx).symm

/-- The Jones projection $e_1$ belongs to $M_2 = (J N J)'$. -/
theorem basicConstructionProj_mem_basicConstructionVNA (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤
    M) :
    basicConstructionProj hΩ hNM ∈ basicConstructionVNA hΩ hNM := by
  rw [basicConstructionVNA_def, mem_commutant_iff]
  intro T hT
  have hT' : T ∈ (basicConstructionVNA hΩ hNM).commutant := by
    rw [basicConstructionVNA_def, commutant_commutant]; exact hT
  obtain ⟨a, rfl⟩ := (mem_commutant_basicConstructionVNA_iff hΩ hNM).mp hT'
  let Ra := tracialRightMul hΩ (inclusion hNM a)
  have hinv : N.cyclicSubspace Ω ∈ Module.End.invtSubmodule (Ra : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule]
    intro ξ hξ
    rw [Submodule.mem_comap]
    have hinc : inclusion hNM a = ⟨a.1, hNM a.2⟩ := rfl
    change tracialRightMul hΩ (inclusion hNM a) ξ ∈ N.cyclicSubspace Ω
    rw [hinc, ← cyclicRightMul_apply_coe hΩ hNM a ⟨ξ, hξ⟩]
    exact (cyclicRightMul hΩ hNM a ⟨ξ, hξ⟩).2
  have hadj : N.cyclicSubspace Ω ∈ Module.End.invtSubmodule (Ra.adjoint : Module.End ℂ H) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, Module.End.mem_invtSubmodule]
    intro ξ hξ
    rw [Submodule.mem_comap]
    change (star (tracialRightMul hΩ (inclusion hNM a))) ξ ∈ N.cyclicSubspace Ω
    rw [tracialRightMul_star]
    have hinc : star (inclusion hNM a) = ⟨(star a : N).1, hNM (star a).2⟩ := rfl
    rw [hinc, ← cyclicRightMul_apply_coe hΩ hNM (star a) ⟨ξ, hξ⟩]
    exact (cyclicRightMul hΩ hNM (star a) ⟨ξ, hξ⟩).2
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hadj⟩)).eq.symm

/-- The Jones projection $e_1$ commutes with $N$. -/
theorem basicConstructionProj_mem_commutant (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    basicConstructionProj hΩ hNM ∈ N.commutant :=
  starProjection_cyclicSubspace_mem_commutant N Ω

/-- Covariance relation $e_1 x e_1 = \mathbb{E}_N(x) e_1$ for all $x \in M$. -/
theorem basicConstructionProj_mul_mul_basicConstructionProj (hΩ : IsTracialCyclicVector M Ω)
    (hNM : N ≤ M) (x : M) :
    basicConstructionProj hΩ hNM * x.1 * basicConstructionProj hΩ hNM =
      (tracialCondExp hΩ hNM x).1 * basicConstructionProj hΩ hNM := by
  ext ξ
  simp only [mul_apply_eq_comp, basicConstructionProj_def]
  exact (tracialCondExp_apply_cyclicSubspace hΩ hNM x
    (Submodule.starProjection_apply_mem (N.cyclicSubspace Ω) ξ)).symm

/-- The algebraic basic construction predicate holds for $N \le M \le \mathcal{B}(H)$ with
conditional expectation $\mathbb{E}_N$ and Jones projection $e_1$. -/
theorem isBasicConstruction_basicConstructionVNA (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    let E : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra :=
      { toFun := fun x ↦ ⟨(tracialCondExp hΩ hNM ⟨x.1, x.2⟩).1,
          hNM (tracialCondExp hΩ hNM ⟨x.1, x.2⟩).2⟩
        map_add' := fun x y ↦ Subtype.ext (by
          change (tracialCondExp hΩ hNM (⟨x.1, x.2⟩ + ⟨y.1, y.2⟩)).1 = _
          rw [map_add]; rfl)
        map_smul' := fun c x ↦ Subtype.ext (by
          change (tracialCondExp hΩ hNM (c • (⟨x.1, x.2⟩ : M))).1 = _
          rw [map_smul]; rfl) }
    N.toStarSubalgebra.IsBasicConstruction M.toStarSubalgebra E (basicConstructionProj hΩ hNM) := by
  intro E
  rw [StarSubalgebra.isBasicConstruction_iff]
  refine ⟨hNM, ?_, isStarProjection_basicConstructionProj hΩ hNM, ?_, ?_, ?_⟩
  · rw [StarSubalgebra.isConditionalExpectation_iff]
    refine ⟨Subtype.ext (by
        change (tracialCondExp hΩ hNM (1 : M)).1 = 1
        rw [tracialCondExp_one]; rfl),
      fun x ↦ (tracialCondExp hΩ hNM ⟨x.1, x.2⟩).2,
      fun x ↦ Subtype.ext (by
        change (tracialCondExp hΩ hNM (star (⟨x.1, x.2⟩ : M))).1 =
          star (tracialCondExp hΩ hNM ⟨x.1, x.2⟩).1
        rw [tracialCondExp_star]; rfl),
      fun a ha x b hb ↦ Subtype.ext (by
        let aN : N := ⟨a.1, ha⟩
        let bN : N := ⟨b.1, hb⟩
        let xM : M := ⟨x.1, x.2⟩
        have h1 : (⟨(a * x * b).1, (a * x * b).2⟩ : M) =
            inclusion hNM aN * xM * inclusion hNM bN := rfl
        change (tracialCondExp hΩ hNM ⟨(a * x * b).1, (a * x * b).2⟩).1 = _
        rw [h1, tracialCondExp_mul_right, tracialCondExp_mul_left]; rfl)⟩
  · intro a ha
    exact (mem_commutant_iff.mp (basicConstructionProj_mem_commutant hΩ hNM) a ha).symm
  · intro x
    exact basicConstructionProj_mul_mul_basicConstructionProj hΩ hNM ⟨x.1, x.2⟩
  · intro x hx
    apply Subtype.ext
    have h0 : x.1 Ω = 0 := by
      have h := DFunLike.congr_fun hx Ω
      simpa [mul_apply_eq_comp, basicConstructionProj_apply_vec] using h
    exact hΩ.isSeparatingVector x.2 h0

/-- **Corner isomorphism $e_1 M_2 e_1 \simeq_{\star\mathrm{a}} N$**: compression by the Jones
projection identifies the corner von Neumann algebra of $M_2$ at $e_1$ with $N$. -/
noncomputable def basicConstructionCornerEquiv (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    cornerVonNeumannAlgebra (basicConstructionVNA hΩ hNM)
      (basicConstructionProj_mem_basicConstructionVNA hΩ hNM)
      (isStarProjection_basicConstructionProj hΩ hNM) ≃⋆ₐ[ℂ] N := by
  let e₁ := basicConstructionProj hΩ hNM
  let he₁M₂ := basicConstructionProj_mem_basicConstructionVNA hΩ hNM
  let he₁ := isStarProjection_basicConstructionProj hΩ hNM
  let C := cornerVonNeumannAlgebra (basicConstructionVNA hΩ hNM) he₁M₂ he₁
  have hlift_inj : ∀ {S₁ S₂ : cornerSubspace e₁ →L[ℂ] cornerSubspace e₁},
      liftCornerOp e₁ S₁ = liftCornerOp e₁ S₂ → S₁ = S₂ := fun h ↦ by
    simpa [compressOp_liftCornerOp] using congrArg (compressOp e₁) h
  let φ : N →⋆ₐ[ℂ] C :=
    { toFun := fun a ↦ ⟨compressOp e₁ a.1,
        compressOp_mem_cornerVonNeumannAlgebra he₁M₂ he₁
          (le_basicConstructionVNA hΩ hNM (hNM a.2))⟩
      map_one' := Subtype.ext (hlift_inj <| by
        change liftCornerOp e₁ (compressOp e₁ 1) = liftCornerOp e₁ 1
        rw [liftCornerOp_compressOp he₁, liftCornerOp_one he₁, mul_one, he₁.isIdempotentElem.eq])
      map_mul' := fun a b ↦ Subtype.ext (hlift_inj <| by
        change liftCornerOp e₁ (compressOp e₁ (a.1 * b.1)) =
          liftCornerOp e₁ (compressOp e₁ a.1 * compressOp e₁ b.1)
        rw [liftCornerOp_mul, liftCornerOp_compressOp he₁, liftCornerOp_compressOp he₁,
          liftCornerOp_compressOp he₁]
        have ha : e₁ * a.1 = a.1 * e₁ :=
          (mem_commutant_iff.mp (basicConstructionProj_mem_commutant hΩ hNM) a.1 a.2).symm
        have hesq : e₁ * e₁ = e₁ := he₁.isIdempotentElem.eq
        calc e₁ * (a.1 * b.1) * e₁ = (e₁ * a.1) * b.1 * e₁ := by simp only [mul_assoc]
          _ = (a.1 * e₁) * b.1 * e₁ := by rw [ha]
          _ = a.1 * (e₁ * e₁) * b.1 * e₁ := by rw [hesq]
          _ = (a.1 * e₁) * (e₁ * b.1 * e₁) := by simp only [mul_assoc]
          _ = (e₁ * a.1) * (e₁ * b.1 * e₁) := by rw [← ha]
          _ = (e₁ * a.1) * (e₁ * e₁ * b.1 * e₁) := by rw [hesq]
          _ = e₁ * a.1 * e₁ * (e₁ * b.1 * e₁) := by simp only [mul_assoc])
      map_zero' := Subtype.ext <| by ext ξ; simp [compressOp_apply]
      map_add' := fun a b ↦ Subtype.ext <| by ext ξ; simp [compressOp_apply]
      commutes' := fun c ↦ Subtype.ext (hlift_inj <| by
        change liftCornerOp e₁ (compressOp e₁ (algebraMap ℂ (H →L[ℂ] H) c)) =
          liftCornerOp e₁ (algebraMap ℂ (cornerSubspace e₁ →L[ℂ] cornerSubspace e₁) c)
        rw [liftCornerOp_compressOp he₁, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, liftCornerOp_smul, liftCornerOp_one he₁,
          mul_smul_comm, smul_mul_assoc, mul_one, he₁.isIdempotentElem.eq])
      map_star' := fun a ↦ Subtype.ext (hlift_inj <| by
        change liftCornerOp e₁ (compressOp e₁ (star a.1)) =
          liftCornerOp e₁ (star (compressOp e₁ a.1))
        rw [liftCornerOp_star, liftCornerOp_compressOp he₁, liftCornerOp_compressOp he₁,
          star_mul, star_mul, he₁.isSelfAdjoint.star_eq, mul_assoc]) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hlift : liftCornerOp e₁ (φ a).1 = liftCornerOp e₁ (φ b).1 :=
        congrArg (fun x : C ↦ liftCornerOp e₁ x.1) hab
      change liftCornerOp e₁ (compressOp e₁ a.1) = liftCornerOp e₁ (compressOp e₁ b.1) at hlift
      rw [liftCornerOp_compressOp he₁, liftCornerOp_compressOp he₁] at hlift
      have hΩ_eq := DFunLike.congr_fun hlift Ω
      simp only [mul_apply_eq_comp, basicConstructionProj_apply_vec] at hΩ_eq
      have ha_mem : a.1 Ω ∈ N.cyclicSubspace Ω := apply_mem_cyclicSubspace a.2 Ω
      have hb_mem : b.1 Ω ∈ N.cyclicSubspace Ω := apply_mem_cyclicSubspace b.2 Ω
      rw [basicConstructionProj_def, Submodule.starProjection_eq_self_iff.mpr ha_mem,
        Submodule.starProjection_eq_self_iff.mpr hb_mem] at hΩ_eq
      apply Subtype.ext
      have hdiff : (a.1 - b.1) Ω = 0 := by simp [hΩ_eq]
      exact sub_eq_zero.mp (hΩ.isSeparatingVector (hNM (N.sub_mem a.2 b.2)) hdiff)
    · intro S
      let T : H →L[ℂ] H := liftCornerOp e₁ S.1
      have hTM₂ : T ∈ basicConstructionVNA hΩ hNM := S.2
      let Scyc : N.cyclicSubspace Ω →L[ℂ] N.cyclicSubspace Ω := cyclicCompression N Ω T
      have hScyc_comm : ∀ a : N, Scyc * cyclicRightMul hΩ hNM a =
          cyclicRightMul hΩ hNM a * Scyc := fun a ↦ by
        ext ξ
        simp only [mul_apply_eq_comp, Scyc, cyclicCompression_apply_coe, cyclicRightMul_apply_coe]
        have hRa_mem : tracialRightMul hΩ (inclusion hNM a) ∈
            (basicConstructionVNA hΩ hNM).commutant :=
          (mem_commutant_basicConstructionVNA_iff hΩ hNM).mpr ⟨a, rfl⟩
        have hTa : T * tracialRightMul hΩ (inclusion hNM a) =
            tracialRightMul hΩ (inclusion hNM a) * T :=
          mem_commutant_iff.mp hRa_mem T hTM₂
        have he₁a : e₁ * tracialRightMul hΩ (inclusion hNM a) =
            tracialRightMul hΩ (inclusion hNM a) * e₁ :=
          mem_commutant_iff.mp hRa_mem e₁ he₁M₂
        have h1 := DFunLike.congr_fun hTa ξ.1
        have h2 := DFunLike.congr_fun he₁a (T ξ.1)
        have hinc : inclusion hNM a = ⟨a.1, hNM a.2⟩ := rfl
        rw [hinc] at h1 h2
        simp only [mul_apply_eq_comp, e₁, basicConstructionProj_def] at h1 h2 ⊢
        rw [h1, h2]
      obtain ⟨b, _, hb_apply, _⟩ := exists_lift_of_comm_cyclicRightMul hΩ hNM Scyc hScyc_comm
      refine ⟨b, Subtype.ext (hlift_inj ?_)⟩
      change liftCornerOp e₁ (compressOp e₁ b.1) = T
      rw [liftCornerOp_compressOp he₁]
      ext ξ
      have hT_eq : T = e₁ * T * e₁ := by
        have hm := mul_liftCornerOp_eq he₁ S.1
        change T = e₁ * T * e₁
        rw [hm.1, hm.2]
      rw [hT_eq]
      simp only [mul_apply_eq_comp]
      have hmem : e₁ ξ ∈ N.cyclicSubspace Ω := Submodule.starProjection_apply_mem _ ξ
      have hb_mem : b.1 (e₁ ξ) ∈ N.cyclicSubspace Ω := by
        rw [hb_apply ⟨e₁ ξ, hmem⟩]
        exact (Scyc ⟨e₁ ξ, hmem⟩).2
      change e₁ (b.1 (e₁ ξ)) = e₁ (T (e₁ ξ))
      rw [show e₁ (b.1 (e₁ ξ)) = b.1 (e₁ ξ) from
        Submodule.starProjection_eq_self_iff.mpr hb_mem, hb_apply ⟨e₁ ξ, hmem⟩]
      exact cyclicCompression_apply_coe N Ω T ⟨e₁ ξ, hmem⟩
  exact (StarAlgEquiv.ofBijective φ hbij).symm

/-- **Factor permanence**: if $N$ is a factor, then the basic construction $M_2 = (J N J)'$ is a
factor. -/
theorem isFactor_basicConstructionVNA (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    (hN : N.IsFactor) : (basicConstructionVNA hΩ hNM).IsFactor := by
  rw [basicConstructionVNA_def, isFactor_commutant_iff, isFactor_iff]
  apply le_antisymm _ bot_le
  intro z hz
  rw [mem_center_iff] at hz
  have hz1 : z ∈ (basicConstructionVNA hΩ hNM).commutant := by
    rw [basicConstructionVNA_def, commutant_commutant]; exact hz.1
  obtain ⟨a, rfl⟩ := (mem_commutant_basicConstructionVNA_iff hΩ hNM).mp hz1
  have ha_cent : star a.1 ∈ N.center := by
    rw [mem_center_iff]
    refine ⟨star_mem a.2, mem_commutant_iff.mpr fun b hb ↦ ?_⟩
    have hRb_mem : tracialRightMul hΩ (inclusion hNM ⟨star b, star_mem hb⟩) ∈
        adjoin (tracialRightMul hΩ '' ((inclusion hNM) '' Set.univ)) := by
      have h' : tracialRightMul hΩ (inclusion hNM ⟨star b, star_mem hb⟩) ∈
          (basicConstructionVNA hΩ hNM).commutant :=
        (mem_commutant_basicConstructionVNA_iff hΩ hNM).mpr ⟨⟨star b, star_mem hb⟩, rfl⟩
      rwa [basicConstructionVNA_def, commutant_commutant] at h'
    have hcomm := mem_commutant_iff.mp hz.2 _ hRb_mem
    rw [tracialRightMul_eq_tomitaConj, tracialRightMul_eq_tomitaConj,
      ← tomitaConj_mul, ← tomitaConj_mul] at hcomm
    have hinv := congrArg (tomitaConj hΩ) hcomm
    simp only [tomitaConj_invol] at hinv
    change star (star b) * star a.1 = star a.1 * star (star b) at hinv
    simpa [star_star] using hinv
  rw [isFactor_iff.mp hN, mem_bot] at ha_cent
  obtain ⟨c, hc⟩ := ha_cent
  rw [tracialRightMul_eq_tomitaConj, mem_bot]
  refine ⟨star c, ?_⟩
  change algebraMap ℂ (H →L[ℂ] H) (star c) = tomitaConj hΩ (star a.1)
  rw [← hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tomitaConj_smul,
    tomitaConj_one]

/-- The centralizer of the two-sided span $M e_1 M$ equals the commutant $M_2' = J N J$. -/
theorem centralizer_basicConstructionSpan (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    (M.toStarSubalgebra.basicConstructionSpan (basicConstructionProj hΩ hNM)
      : Set (H →L[ℂ] H)).centralizer =
      ((basicConstructionVNA hΩ hNM).commutant : Set (H →L[ℂ] H)) := by
  let e₁ := basicConstructionProj hΩ hNM
  have hsub : (M.toStarSubalgebra.basicConstructionSpan e₁ : Set (H →L[ℂ] H)) ⊆
      (basicConstructionVNA hΩ hNM : Set (H →L[ℂ] H)) := by
    intro T hT
    rw [SetLike.mem_coe, StarSubalgebra.basicConstructionSpan_def] at hT
    refine Submodule.span_induction ?_ (basicConstructionVNA hΩ hNM).zero_mem
      (fun _ _ _ _ hx hy ↦ (basicConstructionVNA hΩ hNM).add_mem hx hy)
      (fun c _ _ hx ↦ (basicConstructionVNA hΩ hNM).smul_mem hx c) hT
    rintro _ ⟨x, y, rfl⟩
    exact (basicConstructionVNA hΩ hNM).mul_mem
      ((basicConstructionVNA hΩ hNM).mul_mem (le_basicConstructionVNA hΩ hNM x.2)
        (basicConstructionProj_mem_basicConstructionVNA hΩ hNM))
      (le_basicConstructionVNA hΩ hNM y.2)
  apply Set.Subset.antisymm
  · intro T hT
    have hTM : T ∈ M.commutant := by
      rw [mem_commutant_iff]
      intro z hz
      have hdense := hΩ.isCyclic.denseRange_orbit
      have hOn : ∀ x : M, (T * z) (x.1 Ω) = (z * T) (x.1 Ω) := fun x ↦ by
        have h1 : T * ((z * x.1) * e₁ * 1) = ((z * x.1) * e₁ * 1) * T :=
          (hT _ (StarSubalgebra.mul_proj_mul_mem_basicConstructionSpan
            (M := M.toStarSubalgebra) (e₁ := e₁) ⟨z * x.1, M.mul_mem hz x.2⟩ 1)).symm
        have h2 : T * (x.1 * e₁ * 1) = (x.1 * e₁ * 1) * T :=
          (hT _ (StarSubalgebra.mul_proj_mul_mem_basicConstructionSpan
            (M := M.toStarSubalgebra) (e₁ := e₁) x 1)).symm
        simp only [mul_one] at h1 h2
        have h3 : (T * z) * (x.1 * e₁) = (z * T) * (x.1 * e₁) := by
          calc (T * z) * (x.1 * e₁) = T * ((z * x.1) * e₁) := by simp only [mul_assoc]
            _ = ((z * x.1) * e₁) * T := h1
            _ = z * ((x.1 * e₁) * T) := by simp only [mul_assoc]
            _ = z * (T * (x.1 * e₁)) := by rw [← h2]
            _ = (z * T) * (x.1 * e₁) := by simp only [mul_assoc]
        have h4 := DFunLike.congr_fun h3 Ω
        simpa [mul_apply_eq_comp, e₁, basicConstructionProj_apply_vec] using h4
      exact (ContinuousLinearMap.ext fun v ↦
        congrFun (hdense.equalizer (T * z).continuous (z * T).continuous (funext hOn)) v).symm
    obtain ⟨x, rfl⟩ := (mem_commutant_iff_exists_tracialRightMul hΩ).mp hTM
    have hcomm_e₁ : tracialRightMul hΩ x * e₁ = e₁ * tracialRightMul hΩ x := by
      have he₁_mem : e₁ ∈ (M.toStarSubalgebra.basicConstructionSpan e₁ : Set (H →L[ℂ] H)) := by
        simpa using StarSubalgebra.mul_proj_mul_mem_basicConstructionSpan
          (M := M.toStarSubalgebra) (e₁ := e₁) 1 1
      exact (hT e₁ he₁_mem).symm
    have hΩ_eq := DFunLike.congr_fun hcomm_e₁ Ω
    have hRΩ : tracialRightMul hΩ x Ω = x.1 Ω := by
      simpa using tracialRightMul_apply_orbit hΩ x 1
    have he₁Ω : e₁ Ω = Ω := basicConstructionProj_apply_vec hΩ hNM
    have hΩ_eq' : x.1 Ω = e₁ (x.1 Ω) := by
      simpa [mul_apply_eq_comp, he₁Ω, hRΩ] using hΩ_eq
    have hx_eq : x.1 = (tracialCondExp hΩ hNM x).1 := by
      have hdiff : (x.1 - (tracialCondExp hΩ hNM x).1) Ω = 0 := by
        rw [sub_apply, tracialCondExp_apply_vec, ← basicConstructionProj_def hΩ hNM]
        change x.1 Ω - e₁ (x.1 Ω) = 0
        rw [← hΩ_eq', sub_self]
      exact sub_eq_zero.mp
        (hΩ.isSeparatingVector (M.sub_mem x.2 (hNM (tracialCondExp hΩ hNM x).2)) hdiff)
    change tracialRightMul hΩ x ∈ (basicConstructionVNA hΩ hNM).commutant
    rw [mem_commutant_basicConstructionVNA_iff hΩ hNM]
    exact ⟨tracialCondExp hΩ hNM x, by congr 1; exact Subtype.ext hx_eq⟩
  · intro T hT X hX
    exact mem_commutant_iff.mp hT X (hsub hX)

/-- The basic construction $M_2$ is generated as a von Neumann algebra by $M e_1 M$. -/
theorem adjoin_basicConstructionSpan (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    adjoin (M.toStarSubalgebra.basicConstructionSpan (basicConstructionProj hΩ hNM)
      : Set (H →L[ℂ] H)) =
      basicConstructionVNA hΩ hNM := by
  have hbc := isBasicConstruction_basicConstructionVNA hΩ hNM
  let s : Set (H →L[ℂ] H) :=
    (M.toStarSubalgebra.basicConstructionSpan (basicConstructionProj hΩ hNM) : Set (H →L[ℂ] H))
  have hstar_s : s ∪ star s = s := by
    apply Set.union_eq_left.mpr
    intro X hX
    simpa [s] using hbc.star_mem_basicConstructionSpan hX
  apply SetLike.coe_injective
  rw [coe_adjoin, hstar_s, centralizer_basicConstructionSpan hΩ hNM, ← coe_commutant]
  exact congrArg SetLike.coe (commutant_commutant (basicConstructionVNA hΩ hNM))

/-- The basic construction $M_2$ is generated as a von Neumann algebra by $M \cup \{e_1\}$. -/
theorem adjoin_union_basicConstructionProj (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) :
    adjoin ((M : Set (H →L[ℂ] H)) ∪ {basicConstructionProj hΩ hNM}) =
      basicConstructionVNA hΩ hNM := by
  apply le_antisymm
  · rw [GaloisConnection.le_iff_le VonNeumannAlgebra.gc]
    rintro x (hx | rfl)
    · exact le_basicConstructionVNA hΩ hNM hx
    · exact basicConstructionProj_mem_basicConstructionVNA hΩ hNM
  · rw [← adjoin_basicConstructionSpan hΩ hNM,
      GaloisConnection.le_iff_le VonNeumannAlgebra.gc]
    intro T hT
    rw [SetLike.mem_coe, StarSubalgebra.basicConstructionSpan_def] at hT
    refine Submodule.span_induction ?_ (adjoin _).zero_mem
      (fun _ _ _ _ hx hy ↦ (adjoin _).add_mem hx hy)
      (fun c _ _ hx ↦ (adjoin _).smul_mem hx c) hT
    rintro _ ⟨x, y, rfl⟩
    exact (adjoin _).mul_mem
      ((adjoin _).mul_mem (subset_adjoin _ (Or.inl x.2)) (subset_adjoin _ (Or.inr rfl)))
      (subset_adjoin _ (Or.inl y.2))

/-- **Type $\mathrm{II}_1$ dichotomy for the basic construction**: if $N \le M$ are Type
$\mathrm{II}_1$ factors and $M_2 = (J N J)'$ is projection-finite, then $M_2$ is a Type
$\mathrm{II}_1$ factor. -/
theorem exists_isTypeII1Factor_basicConstructionVNA (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M)
    {D₀ : N → ℝ≥0∞} {D₁ : M → ℝ≥0∞}
    (hT₀ : StarProjection.IsTypeII1Factor N D₀) (hT₁ : StarProjection.IsTypeII1Factor M D₁)
    (hfin : StarProjection.IsProjectionFinite (basicConstructionVNA hΩ hNM)) :
    ∃ D₂ : basicConstructionVNA hΩ hNM → ℝ≥0∞,
      StarProjection.IsTypeII1Factor (basicConstructionVNA hΩ hNM) D₂ := by
  have : Nontrivial H := ⟨⟨Ω, 0, fun h0 ↦ by
    have := hΩ.norm_eq_one; rw [h0, norm_zero] at this; norm_num at this⟩⟩
  have hPC : StarProjection.IsProjectionCentral (basicConstructionVNA hΩ hNM) :=
    (isFactor_basicConstructionVNA hΩ hNM (isFactor_of_isTypeII1Factor hT₀)).isProjectionCentral
  have hinf : ¬ FiniteDimensional ℂ (basicConstructionVNA hΩ hNM) := fun hfd ↦ by
    have hinj : Function.Injective (inclusion (le_basicConstructionVNA hΩ hNM)).toLinearMap := by
      intro x y h
      exact Subtype.ext (congrArg (Subtype.val : basicConstructionVNA hΩ hNM → H →L[ℂ] H) h)
    have hMfd : FiniteDimensional ℂ M :=
      Module.Finite.of_injective (inclusion (le_basicConstructionVNA hΩ hNM)).toLinearMap hinj
    exact not_finiteDimensional_of_isTypeII1Factor hT₁ hMfd
  have hdiff : StarProjection.IsDiffuse (basicConstructionVNA hΩ hNM) :=
    isDiffuse_of_not_finiteDimensional hPC hfin hinf
  exact exists_isTypeII1Factor_of_isProjectionFinite hPC hdiff hfin

/-- If $N$ is projection-finite, then the Jones projection $e_1$ is a finite projection in
$M_2 = (J N J)'$. -/
theorem isFiniteProjection_basicConstructionProj_basicConstructionVNA
    (hΩ : IsTracialCyclicVector M Ω) (hNM : N ≤ M) (hN : StarProjection.IsProjectionFinite N) :
    StarProjection.IsFiniteProjection
      (⟨basicConstructionProj hΩ hNM, basicConstructionProj_mem_basicConstructionVNA hΩ hNM⟩ :
        basicConstructionVNA hΩ hNM) := by
  have hp : IsStarProjection
      (⟨basicConstructionProj hΩ hNM, basicConstructionProj_mem_basicConstructionVNA hΩ hNM⟩ :
        basicConstructionVNA hΩ hNM) :=
    ⟨Subtype.ext (isStarProjection_basicConstructionProj hΩ hNM).isIdempotentElem.eq,
      Subtype.ext (isStarProjection_basicConstructionProj hΩ hNM).isSelfAdjoint.star_eq⟩
  exact isFiniteProjection_of_corner_isProjectionFinite hp
    (isProjectionFinite_of_starAlgEquiv (basicConstructionCornerEquiv hΩ hNM).symm hN)

end BasicConstruction

/-! ### Section 3: GNS Subfactor Realization -/

section GNSSubfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def gnsSubfactorHom {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    (τ : A₁ →ₚ[ℂ] ℂ) : A₀ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS) :=
  τ.gnsStarAlgHom.comp (inclusion hLe)

private lemma centralizer_centralizer_gnsSubfactor {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    (((gnsSubfactorHom hLe τ).range : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS)) :
        Set (τ.GNS →L[ℂ] τ.GNS)).centralizer.centralizer =
      ((gnsSubfactorHom hLe τ).range : Set (τ.GNS →L[ℂ] τ.GNS)) := by
  refine centralizer_centralizer_eq_of_isometric_wot_ball (gnsSubfactorHom hLe τ)
    (fun a ↦ (norm_gnsStarAlgHom hfaith (inclusion hLe a)).trans
      ((AddSubgroupClass.coe_norm A₁ (inclusion hLe a)).trans
        (AddSubgroupClass.coe_norm A₀ a).symm))
    τ.denseRange_toGNS ?_
  rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ ε hε
  let c : A₁ := b₂ * star b₁
  obtain ⟨n, η, hη⟩ := happrox (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨n, η, fun j ↦ c.1 (η j), fun x ↦ ?_⟩
  let x₁ : A₁ := inclusion hLe x
  have hnorm_x : ‖x₁‖ = ‖x‖ :=
    (AddSubgroupClass.coe_norm A₁ x₁).trans (AddSubgroupClass.coe_norm A₀ x).symm
  have hinner : ⟪τ.toGNS b₁, gnsSubfactorHom hLe τ x (τ.toGNS b₂)⟫_ℂ = τ (x₁ * c) := by
    calc ⟪τ.toGNS b₁, τ.gnsStarAlgHom x₁ (τ.toGNS b₂)⟫_ℂ
        = ⟪τ.toGNS b₁, τ.toGNS (x₁ * b₂)⟫_ℂ := by rw [gnsStarAlgHom_apply_toGNS]
      _ = τ (star b₁ * (x₁ * b₂)) := inner_toGNS τ b₁ (x₁ * b₂)
      _ = τ ((x₁ * b₂) * star b₁) := hτ.map_mul_comm (star b₁) (x₁ * b₂)
      _ = τ (x₁ * c) := by rw [mul_assoc]
  rw [hinner]
  calc ‖τ (x₁ * c) - ∑ j : Fin n, ⟪η j, ((x₁ * c : A₁) : H →L[ℂ] H) (η j)⟫_ℂ‖
      ≤ (ε / (‖c‖ + 1)) * ‖x₁ * c‖ := hη (x₁ * c)
    _ ≤ (ε / (‖c‖ + 1)) * (‖x₁‖ * ‖c‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
    _ ≤ (ε / (‖c‖ + 1)) * (‖x‖ * (‖c‖ + 1)) := by rw [hnorm_x]; gcongr; linarith
    _ = ε * ‖x‖ := by field_simp

/-- The image of a von Neumann subalgebra $A_0 \le A_1$ inside the GNS representation of $A_1$
with respect to a faithful vector-approximable tracial state $\tau$. -/
noncomputable def gnsSubfactorVNA {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    VonNeumannAlgebra τ.GNS where
  toStarSubalgebra := (gnsSubfactorHom hLe τ).range
  centralizer_centralizer' := centralizer_centralizer_gnsSubfactor hLe hτ hfaith happrox

/-- Membership characterization for `VonNeumannAlgebra.gnsSubfactorVNA`. -/
theorem mem_gnsSubfactorVNA_iff {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    {T : τ.GNS →L[ℂ] τ.GNS} :
    T ∈ gnsSubfactorVNA hLe hτ hfaith happrox ↔
      ∃ a : A₀, τ.gnsStarAlgHom (inclusion hLe a) = T := by
  rfl

/-- `gnsSubfactorVNA` is a von Neumann subalgebra of `gnsVonNeumannAlgebra`. -/
theorem gnsSubfactorVNA_le {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    gnsSubfactorVNA hLe hτ hfaith happrox ≤ gnsVonNeumannAlgebra hfaith happrox := by
  intro T hT
  rcases (mem_gnsSubfactorVNA_iff hLe hτ hfaith happrox).mp hT with ⟨a, rfl⟩
  rw [← gnsStarAlgEquiv_apply hfaith happrox (inclusion hLe a)]
  exact (gnsStarAlgEquiv hfaith happrox (inclusion hLe a)).2

/-- Canonical $*$-isomorphism between $A_0$ and its GNS image `gnsSubfactorVNA`. -/
noncomputable def gnsSubfactorStarAlgEquiv {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) :
    A₀ ≃⋆ₐ[ℂ] gnsSubfactorVNA hLe hτ hfaith happrox :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨gnsSubfactorHom hLe τ a, ⟨a, rfl⟩⟩
       map_one' := Subtype.ext (map_one (gnsSubfactorHom hLe τ))
       map_mul' := fun a b ↦ Subtype.ext (map_mul (gnsSubfactorHom hLe τ) a b)
       map_zero' := Subtype.ext (map_zero (gnsSubfactorHom hLe τ))
       map_add' := fun a b ↦ Subtype.ext (map_add (gnsSubfactorHom hLe τ) a b)
       commutes' := fun c ↦ Subtype.ext ((gnsSubfactorHom hLe τ).commutes c)
       map_star' := fun a ↦ Subtype.ext (map_star (gnsSubfactorHom hLe τ) a) } :
      A₀ →⋆ₐ[ℂ] gnsSubfactorVNA hLe hτ hfaith happrox)
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A₁ → H →L[ℂ] H)
        (gnsStarAlgHom_injective hfaith (congrArg Subtype.val h))),
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

@[simp]
theorem gnsSubfactorStarAlgEquiv_apply {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (a : A₀) :
    ((gnsSubfactorStarAlgEquiv hLe hτ hfaith happrox a :
      gnsSubfactorVNA hLe hτ hfaith happrox) : τ.GNS →L[ℂ] τ.GNS) =
      τ.gnsStarAlgHom (inclusion hLe a) := by
  simp only [gnsSubfactorStarAlgEquiv, StarAlgEquiv.coe_ofBijective, StarAlgHom.coe_mk,
    gnsSubfactorHom, StarAlgHom.comp_apply]

/-- An element of `gnsVonNeumannAlgebra` lies in `gnsSubfactorVNA` iff its preimage lies in
$A_0$. -/
theorem mem_gnsSubfactorVNA_gnsStarAlgEquiv_iff {A₀ A₁ : VonNeumannAlgebra H} (hLe : A₀ ≤ A₁)
    {τ : A₁ →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : A₁, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (a : A₁) :
    (gnsStarAlgEquiv hfaith happrox a).1 ∈ gnsSubfactorVNA hLe hτ hfaith happrox ↔ a.1 ∈ A₀ := by
  rw [mem_gnsSubfactorVNA_iff]; constructor
  · rintro ⟨a₀, ha₀⟩
    rw [gnsStarAlgEquiv_apply] at ha₀
    have h1 := gnsStarAlgHom_injective hfaith ha₀
    rw [← congrArg (Subtype.val : A₁ → H →L[ℂ] H) h1]; exact a₀.2
  · intro ha₀; exact ⟨⟨a.1, ha₀⟩, (gnsStarAlgEquiv_apply hfaith happrox a).symm⟩

end GNSSubfactor

end PaperLib.VonNeumannAlgebra
