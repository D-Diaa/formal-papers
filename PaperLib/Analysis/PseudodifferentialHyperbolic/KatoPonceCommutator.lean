/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceParaproduct

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Proof of the Kato–Ponce pseudodifferential commutator estimate

This module combines the paraproduct bounds from `KatoPonceParaproduct` and the diagonal bound
from `KatoPonceDiagonal` with a weak `H^s` inner-product convergence argument to prove
`TauCeti.katoPonce_commutator` under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap FourierTransform TemperedDistribution
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace ContDiff RealInnerProductSpace
  Pointwise Topology

namespace TauCeti

open PaperLib.Analysis.PseudodifferentialHyperbolic

/-! ### Weak `H^s` inner-product convergence and Schwartz duality norm transfer -/

/-- If `U N` is uniformly bounded in `H^s` (`s ≥ 0`) and its `L²` inclusions converge strongly to
the `L²` inclusion of `W`, then `Λ (U N) → Λ W` for every continuous linear functional
`Λ : H^s →L[ℂ] ℂ`. -/
private theorem tendsto_clm_of_bounded_of_tendsto_inclusion {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (U : ℕ → H^{s}(CoordinateSpace n, ℂ)) (W : H^{s}(CoordinateSpace n, ℂ))
    {K : ℝ} (hbd : ∀ N, ‖U N‖ ≤ K)
    (htend : Tendsto (fun N ↦ (BesselPotentialSpace.inclusion hs (U N)).toLp) atTop
      (𝓝 (BesselPotentialSpace.inclusion hs W).toLp))
    (Λ : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] ℂ) :
    Tendsto (fun N ↦ Λ (U N)) atTop (𝓝 (Λ W)) := by
  set Ψ : H^{s}(CoordinateSpace n, ℂ) :=
    (InnerProductSpace.toDual ℂ H^{s}(CoordinateSpace n, ℂ)).symm Λ
  have hΛ : ∀ V, Λ V = inner ℂ Ψ V := fun _ ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)).symm
  simp_rw [hΛ]
  -- For any Schwartz `φ`, `inner ℂ (toBesselPotentialSpaceCLM s 2 φ) V` is an `L²` inner product.
  have hsch : ∀ (φ : 𝓢(CoordinateSpace n, ℂ)) (V : H^{s}(CoordinateSpace n, ℂ)),
      inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) V =
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM (2 * s) 2 φ).toLp
          (BesselPotentialSpace.inclusion hs V).toLp := fun φ V ↦ by
    have hiso := (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s 2).inner_map_map
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) V
    simp only [BesselPotentialSpace.toLpₗᵢ_apply] at hiso
    rw [← hiso]
    rw [← Lp.inner_fourier_eq ((SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp),
      ← Lp.inner_fourier_eq ((SchwartzMap.toBesselPotentialSpaceCLM (2 * s) 2 φ).toLp),
      L2.inner_def, L2.inner_def]
    have ha1 := ae_fourier_inclusion_toLp hs le_rfl (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)
    rw [BesselPotentialSpace.inclusion_self,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero] at ha1
    have ha2 := ae_fourier_inclusion_toLp hs le_rfl V
    rw [BesselPotentialSpace.inclusion_self] at ha2
    have ha3 := ae_fourier_inclusion_toLp (by linarith : 0 ≤ 2 * s) le_rfl
      (SchwartzMap.toBesselPotentialSpaceCLM (2 * s) 2 φ)
    rw [BesselPotentialSpace.inclusion_self,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero] at ha3
    refine integral_congr_ae ?_
    filter_upwards [ha1, ha2, ha3] with ζ h1 h2 h3
    rw [h1, h2, h3]
    have hrpow : (1 + ‖ζ‖ ^ 2) ^ (s / 2) * (1 + ‖ζ‖ ^ 2) ^ (s / 2) =
        (1 + ‖ζ‖ ^ 2) ^ (2 * s / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    rw [← hrpow, Complex.ofReal_mul]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := max K ‖W‖ + 1
  have hM_pos : 0 < M := by have := norm_nonneg W; positivity
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.1
    ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ)
      (p := 2) s ENNReal.ofNat_ne_top).closure_eq ▸
      Set.mem_univ Ψ) (ε / (4 * M)) (by positivity)
  have hφ_dist : ‖Ψ - SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ < ε / (4 * M) := by
    simpa [dist_eq_norm] using hφ
  have hlim_φ : Tendsto (fun N ↦ inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) (U N))
      atTop (𝓝 (inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) W)) := by
    simp_rw [hsch φ]
    exact (innerSL ℂ (SchwartzMap.toBesselPotentialSpaceCLM (2 * s) 2 φ).toLp).continuous.tendsto _
      |>.comp htend
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hlim_φ) (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  set Φ := SchwartzMap.toBesselPotentialSpaceCLM s 2 φ
  have hdecomp : inner ℂ Ψ (U N) - inner ℂ Ψ W =
      inner ℂ (Ψ - Φ) (U N - W) + (inner ℂ Φ (U N) - inner ℂ Φ W) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [hdecomp]
  have h1 : ‖inner ℂ (Ψ - Φ) (U N - W)‖ < ε / 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (Ψ - Φ) (U N - W)
    have hdiff : ‖U N - W‖ ≤ 2 * M := by
      calc ‖U N - W‖ ≤ ‖U N‖ + ‖W‖ := norm_sub_le _ _
        _ ≤ K + ‖W‖ := by linarith [hbd N]
        _ ≤ 2 * M := by dsimp only [M]; linarith [le_max_left K ‖W‖, le_max_right K ‖W‖]
    calc ‖inner ℂ (Ψ - Φ) (U N - W)‖
        ≤ ‖Ψ - Φ‖ * ‖U N - W‖ := hcs
      _ ≤ ‖Ψ - Φ‖ * (2 * M) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ < (ε / (4 * M)) * (2 * M) :=
          mul_lt_mul_of_pos_right hφ_dist (by positivity)
      _ = ε / 2 := by field_simp; ring
  have h2 : ‖inner ℂ Φ (U N) - inner ℂ Φ W‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₀ N hN
  calc ‖inner ℂ (Ψ - Φ) (U N - W) + (inner ℂ Φ (U N) - inner ℂ Φ W)‖
      ≤ ‖inner ℂ (Ψ - Φ) (U N - W)‖ + ‖inner ℂ Φ (U N) - inner ℂ Φ W‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- If `‖inner ℂ (h.toLp 2 volume) R‖ ≤ B * ‖h.toLp 2 volume‖` for all Schwartz `h`, then
`‖R‖ ≤ B`. -/
private theorem norm_le_of_forall_schwartz_inner_le {n : ℕ}
    (R : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {B : ℝ} (hB : 0 ≤ B)
    (hsch : ∀ h : 𝓢(CoordinateSpace n, ℂ),
      ‖inner ℂ (h.toLp 2 volume) R‖ ≤ B * ‖h.toLp 2 volume‖) : ‖R‖ ≤ B := by
  have hall : ∀ v : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
      ‖inner ℂ v R‖ ≤ B * ‖v‖ := by
    intro v
    have hcl : IsClosed {w : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) |
        ‖inner ℂ w R‖ ≤ B * ‖w‖} :=
      isClosed_le ((continuous_id.inner continuous_const).norm)
        (continuous_const.mul continuous_norm)
    have hmem := (SchwartzMap.denseRange_toLpCLM (E := CoordinateSpace n) (F := ℂ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top).closure_eq ▸ Set.mem_univ v
    exact (hcl.closure_subset_iff.2 fun w hw ↦ by
      rcases hw with ⟨h, rfl⟩
      exact hsch h) hmem
  have hself := hall R
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) R, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg R)] at hself
  by_cases h0 : ‖R‖ = 0
  · rw [h0]; exact hB
  · have hpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm h0)
    nlinarith

/-! ### Finite-scale paraproduct identities and convergence helpers -/

/-- Exact `L²` paraproduct decomposition of `S_{N+1} uF · S_{N+1} uG` into low–high, high–low,
and diagonal pieces. -/
private theorem kpFiniteProd_eq_paraproduct {n : ℕ}
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M_f M_g : ℝ}
    (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (hg_le : ∀ᵐ x, ‖uG x‖ ≤ M_g) (N : ℕ) :
    (∑ j ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
        (dyadicBlock (unitDyadicBump n) j uG)) +
    (∑ k ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) uG) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hMg hg_le)
        (dyadicBlock (unitDyadicBump n) k uF)) +
    (∑ k ∈ Finset.range (N + 1),
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
        lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
          (dyadicBlock (unitDyadicBump n) k uF)) =
    lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le)
      (dyadicLowPass (unitDyadicBump n) (N + 1) uG) := by
  refine Lp.ext ?_
  have h1_ae : ((∑ j ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
        (dyadicBlock (unitDyadicBump n) j uG) :
      Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j ∈ Finset.Ico 4 (N + 1),
        (∑ k ∈ Finset.range (j - 3), dyadicBlock (unitDyadicBump n) k uF x) *
          dyadicBlock (unitDyadicBump n) j uG x := by
    have hlow1 : ∀ j : ℕ,
        ((dyadicLowPass (unitDyadicBump n) (j - 3) uF : Lp ℂ 2 volume) :
          CoordinateSpace n → ℂ) =ᵐ[volume]
        fun x ↦ ∑ k ∈ Finset.range (j - 3), dyadicBlock (unitDyadicBump n) k uF x := fun j ↦ by
      rw [kpLow_eq_sum_kpDelta]
      exact Lp.coeFn_fun_finsetSum (Finset.range (j - 3))
        (fun k ↦ dyadicBlock (unitDyadicBump n) k uF)
    filter_upwards [Lp.coeFn_fun_finsetSum (E := ℂ) (Finset.Ico 4 (N + 1)) _,
      ae_all_iff.2 fun j : ℕ ↦
        coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
          (dyadicBlock (unitDyadicBump n) j uG),
      ae_all_iff.2 hlow1] with x hsum hm hl
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hm j, hl j]
  have h2_ae : ((∑ k ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) uG) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hMg hg_le)
        (dyadicBlock (unitDyadicBump n) k uF) :
      Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Ico 4 (N + 1),
        dyadicBlock (unitDyadicBump n) k uF x *
          (∑ j ∈ Finset.range (k - 3), dyadicBlock (unitDyadicBump n) j uG x) := by
    have hlow2 : ∀ k : ℕ,
        ((dyadicLowPass (unitDyadicBump n) (k - 3) uG : Lp ℂ 2 volume) :
          CoordinateSpace n → ℂ) =ᵐ[volume]
        fun x ↦ ∑ j ∈ Finset.range (k - 3), dyadicBlock (unitDyadicBump n) j uG x := fun k ↦ by
      rw [kpLow_eq_sum_kpDelta]
      exact Lp.coeFn_fun_finsetSum (Finset.range (k - 3))
        (fun j ↦ dyadicBlock (unitDyadicBump n) j uG)
    filter_upwards [Lp.coeFn_fun_finsetSum (E := ℂ) (Finset.Ico 4 (N + 1)) _,
      ae_all_iff.2 fun k : ℕ ↦
        coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hMg hg_le)
          (dyadicBlock (unitDyadicBump n) k uF),
      ae_all_iff.2 hlow2] with x hsum hm hl
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hm k, hl k, mul_comm]
  have h3_ae : ((∑ k ∈ Finset.range (N + 1),
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
        lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
          (dyadicBlock (unitDyadicBump n) k uF) :
      Lp ℂ 2 (volume : Measure (CoordinateSpace n))) : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.range (N + 1),
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
          dyadicBlock (unitDyadicBump n) k uF x * dyadicBlock (unitDyadicBump n) j uG x := by
    filter_upwards [Lp.coeFn_fun_finsetSum (E := ℂ) (Finset.range (N + 1)) _,
      ae_all_iff.2 fun k : ℕ ↦ Lp.coeFn_fun_finsetSum
        ((Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3))
        (fun j ↦ lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
          (dyadicBlock (unitDyadicBump n) k uF)),
      ae_all_iff.2 fun k : ℕ ↦ ae_all_iff.2 fun j : ℕ ↦
        coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
          (dyadicBlock (unitDyadicBump n) k uF)] with x hs1 hs2 hm
    rw [hs1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hs2 k]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hm k j, mul_comm]
  have hfN_ae :
      ((dyadicLowPass (unitDyadicBump n) (N + 1) uF : Lp ℂ 2 volume) :
        CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.range (N + 1), dyadicBlock (unitDyadicBump n) k uF x := by
    rw [kpLow_eq_sum_kpDelta n (N + 1) uF]
    exact Lp.coeFn_fun_finsetSum (Finset.range (N + 1))
      (fun k ↦ dyadicBlock (unitDyadicBump n) k uF)
  have hgN_ae :
      ((dyadicLowPass (unitDyadicBump n) (N + 1) uG : Lp ℂ 2 volume) :
        CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j ∈ Finset.range (N + 1), dyadicBlock (unitDyadicBump n) j uG x := by
    rw [kpLow_eq_sum_kpDelta n (N + 1) uG]
    exact Lp.coeFn_fun_finsetSum (Finset.range (N + 1))
      (fun j ↦ dyadicBlock (unitDyadicBump n) j uG)
  let s1 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    ∑ j ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
        (dyadicBlock (unitDyadicBump n) j uG)
  let s2 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    ∑ k ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) uG) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hMg hg_le)
        (dyadicBlock (unitDyadicBump n) k uF)
  let s3 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    ∑ k ∈ Finset.range (N + 1),
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
        lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
          (dyadicBlock (unitDyadicBump n) k uF)
  filter_upwards [Lp.coeFn_add (s1 + s2) s3, Lp.coeFn_add s1 s2, h1_ae, h2_ae, h3_ae,
    coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le)
      (dyadicLowPass (unitDyadicBump n) (N + 1) uG),
    hfN_ae, hgN_ae] with x ha1 ha2 e1 e2 e3 hfg hfN hgN
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, e1, e2, e3, hfg, hfN, hgN, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hpart1 : ∑ j ∈ Finset.Ico 4 (N + 1),
      (∑ k ∈ Finset.range (j - 3), dyadicBlock (unitDyadicBump n) k uF x) *
        dyadicBlock (unitDyadicBump n) j uG x =
      ∑ k ∈ Finset.range (N + 1),
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j ↦ k + 4 ≤ j),
          dyadicBlock (unitDyadicBump n) k uF x * dyadicBlock (unitDyadicBump n) j uG x := by
    simp_rw [Finset.sum_mul]
    have hswap : ∑ j ∈ Finset.Ico 4 (N + 1),
        ∑ k ∈ Finset.range (j - 3),
          dyadicBlock (unitDyadicBump n) k uF x * dyadicBlock (unitDyadicBump n) j uG x =
        ∑ j ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (N + 1),
            if k + 4 ≤ j then
              dyadicBlock (unitDyadicBump n) k uF x * dyadicBlock (unitDyadicBump n) j uG x
            else 0 := by
      have hsub : Finset.Ico 4 (N + 1) = (Finset.range (N + 1)).filter (fun j ↦ 4 ≤ j) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := by have := Finset.mem_range.1 hj; omega
      split_ifs with hj4
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
      · symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [show ¬ (k + 4 ≤ j) by omega, ↓reduceIte]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_filter _ _).symm
  have hpart2 : ∑ k ∈ Finset.Ico 4 (N + 1),
      ∑ j ∈ Finset.range (k - 3),
        dyadicBlock (unitDyadicBump n) k uF x * dyadicBlock (unitDyadicBump n) j uG x =
      ∑ k ∈ Finset.range (N + 1),
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j ↦ j + 4 ≤ k),
          dyadicBlock (unitDyadicBump n) k uF x * dyadicBlock (unitDyadicBump n) j uG x := by
    have hsub : Finset.Ico 4 (N + 1) = (Finset.range (N + 1)).filter (fun k ↦ 4 ≤ k) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := by have := Finset.mem_range.1 hk; omega
    split_ifs with hk4
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    · symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj; omega
  rw [hpart1, hpart2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : k + 4 ≤ j
  · have h2 : ¬ j + 4 ≤ k := by omega
    have h3 : ¬ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : j + 4 ≤ k
    · have h3 : ¬ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := by omega
      simp [h1, h2, h3]
    · have h3 : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := by omega
      simp [h1, h2, h3]

/-- Reindexing identity swapping the outer `j ∈ [4, N]` and inner `k ∈ [j + 4, N]` sums. -/
private lemma finset_sum_Ico_filter_swap {E : Type*} [AddCommMonoid E] (N : ℕ)
    (a : ℕ → ℕ → E) :
    ∑ j ∈ Finset.Ico 4 (N + 1),
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ j + 4 ≤ k), a k j =
      ∑ k ∈ Finset.Ico 8 (N + 1), ∑ j ∈ Finset.Ico 4 (k - 3), a k j := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hsub : Finset.Ico 8 (N + 1) = (Finset.range (N + 1)).filter (fun k ↦ 8 ≤ k) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := by have := Finset.mem_range.1 hk; omega
  split_ifs with hk8
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj4 : 4 ≤ j := (Finset.mem_Ico.1 hj).1
    simp only [show ¬ (j + 4 ≤ k) by omega, ↓reduceIte]

/-- Per-scale splitting of `S_{N+1} uF · w` into `S_{j-3} uF · w`, high-`k` (`k ≥ j + 4`),
and near-diagonal (`|k - j| ≤ 3`) pieces. -/
private theorem kpFiniteComm_split_per_j {n : ℕ}
    (uF w : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M_f : ℝ} (hMf : 0 ≤ M_f)
    (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) {N j : ℕ} (hj4 : 4 ≤ j) (hjN : j ≤ N) :
    lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le) w =
    lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le) w +
    (∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ j + 4 ≤ k),
      lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le) w) +
    (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
      lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le) w) := by
  have hfN_eq : dyadicLowPass (unitDyadicBump n) (N + 1) uF =
      ∑ k ∈ Finset.range (N + 1), dyadicBlock (unitDyadicBump n) k uF :=
    kpLow_eq_sum_kpDelta n (N + 1) uF
  have hlo_eq : dyadicLowPass (unitDyadicBump n) (j - 3) uF =
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ k + 4 ≤ j),
        dyadicBlock (unitDyadicBump n) k uF := by
    rw [kpLow_eq_sum_kpDelta]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have hfN_ae :
      ((dyadicLowPass (unitDyadicBump n) (N + 1) uF : Lp ℂ 2 volume) :
        CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.range (N + 1), dyadicBlock (unitDyadicBump n) k uF x := by
    rw [hfN_eq]
    exact Lp.coeFn_fun_finsetSum (Finset.range (N + 1))
      (fun k ↦ dyadicBlock (unitDyadicBump n) k uF)
  have hlo_ae :
      ((dyadicLowPass (unitDyadicBump n) (j - 3) uF : Lp ℂ 2 volume) :
        CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ k + 4 ≤ j),
        dyadicBlock (unitDyadicBump n) k uF x := by
    rw [hlo_eq]
    exact Lp.coeFn_fun_finsetSum ((Finset.range (N + 1)).filter (fun k ↦ k + 4 ≤ j))
      (fun k ↦ dyadicBlock (unitDyadicBump n) k uF)
  let term : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun k ↦
    lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le) w
  let t1 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le) w
  let t2 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ j + 4 ≤ k), term k
  let t3 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3), term k
  refine Lp.ext ?_
  filter_upwards [
    coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le) w,
    Lp.coeFn_add (t1 + t2) t3, Lp.coeFn_add t1 t2,
    coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le) w,
    Lp.coeFn_fun_finsetSum ((Finset.range (N + 1)).filter (fun k ↦ j + 4 ≤ k)) term,
    Lp.coeFn_fun_finsetSum ((Finset.range (N + 1)).filter
      (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3)) term,
    hfN_ae, hlo_ae,
    ae_all_iff.2 fun k : ℕ ↦
      coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le) w]
    with x hm1 ha1 ha2 hm2 hs1 hs2 hf1 hf2 hmk
  rw [hm1, ha1, Pi.add_apply, ha2, Pi.add_apply, hm2, hs1, hs2, hf1, hf2]
  simp_rw [term, hmk, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : k + 4 ≤ j
  · have h2 : ¬ j + 4 ≤ k := by omega
    have h3 : ¬ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : j + 4 ≤ k
    · have h3 : ¬ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := by omega
      simp [h1, h2, h3]
    · have h3 : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := by omega
      simp [h1, h2, h3]

/-- Exact `L²` decomposition of `S_{N+1} uF · ∑_{j ≤ N} P_j (Δ_j uG)` into low-frequency,
low–high, high–low remainder `I_{5a}`, and diagonal remainder `kpDiagTerm`. -/
private theorem kpFiniteComm_split_fPG {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M_f : ℝ} (hMf : 0 ≤ M_f)
    (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (N : ℕ) :
    let Pj := fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
    lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le)
      (∑ j ∈ Finset.range (N + 1), Pj j (dyadicBlock (unitDyadicBump n) j uG)) =
      (∑ j ∈ Finset.range (min 4 (N + 1)),
        lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG))) +
      (∑ j ∈ Finset.Ico 4 (N + 1),
        lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG))) +
      (∑ k ∈ Finset.Ico 8 (N + 1),
        ∑ j ∈ Finset.Ico 4 (k - 3),
          lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))) +
      kpDiagTerm hp uF uG hMf hf_le N := by
  intro Pj
  rw [lpMulLp_sum_right]
  have hrange_split : Finset.range (N + 1) =
      Finset.range (min 4 (N + 1)) ∪ Finset.Ico 4 (N + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hrange_disj : Disjoint (Finset.range (min 4 (N + 1))) (Finset.Ico 4 (N + 1)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hrange_split, Finset.sum_union hrange_disj]
  have hhi_split : ∑ j ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le)
        (Pj j (dyadicBlock (unitDyadicBump n) j uG)) =
      (∑ j ∈ Finset.Ico 4 (N + 1),
        lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG))) +
      (∑ k ∈ Finset.Ico 8 (N + 1),
        ∑ j ∈ Finset.Ico 4 (k - 3),
          lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))) +
      kpDiagTerm hp uF uG hMf hf_le N := by
    have hper_j : ∀ j ∈ Finset.Ico 4 (N + 1),
        lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG)) =
        lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG)) +
        (∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ j + 4 ≤ k),
          lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))) +
        (∑ k ∈ (Finset.range (N + 1)).filter
            (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
          lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))) := by
      intro j hj
      exact kpFiniteComm_split_per_j uF (Pj j (dyadicBlock (unitDyadicBump n) j uG)) hMf hf_le
        (Finset.mem_Ico.1 hj).1 (by have := (Finset.mem_Ico.1 hj).2; omega)
    rw [Finset.sum_congr rfl hper_j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [finset_sum_Ico_filter_swap N (fun k j ↦
      lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
        (Pj j (dyadicBlock (unitDyadicBump n) j uG)))]
    rfl
  rw [hhi_split, ← add_assoc, ← add_assoc]

/-- Convergence of the inner product `⟪h, S_{N+1} uF · (P (S_{N+1} G)).toLp⟫` to
`⟪h, f · (P G).toLp⟫` for every Schwartz test function `h`. -/
private theorem kpFiniteComm_tendsto_fPG {n : ℕ} {s : ℝ} (hs : 0 < s)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (F G : H^{s}(CoordinateSpace n, ℂ)) (f : CoordinateSpace n → ℂ)
    {M_f : ℝ} (hMf_nn : 0 ≤ M_f) (hf_meas : AEStronglyMeasurable f volume)
    (hf_pt : ∀ x, ‖f x‖ ≤ M_f)
    (hf_ae : ((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (h : 𝓢(CoordinateSpace n, ℂ)) :
    let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
    let hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f := hf_ae.mono fun x hx ↦ by rw [hx]; exact hf_pt x
    Tendsto (fun N ↦ inner ℂ (h.toLp 2 volume)
      (lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (P (dyadicLowPassSobolev (unitDyadicBump n) hs.le N G)).toLp))
      atTop (𝓝 (inner ℂ (h.toLp 2 volume)
        (lpMulLp f hf_meas (.of_forall hf_pt) (P G).toLp))) := by
  intro uF hf_le
  set fPG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    lpMulLp f hf_meas (.of_forall hf_pt) (P G).toLp
  set f_N : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun N ↦ dyadicLowPass (unitDyadicBump n) (N + 1) uF
  set G_N : ℕ → H^{s}(CoordinateSpace n, ℂ) :=
    fun N ↦ dyadicLowPassSobolev (unitDyadicBump n) hs.le N G
  have htoLp_cont : Continuous (fun V : H^{s}(CoordinateSpace n, ℂ) ↦
      (BesselPotentialSpace.inclusion hs.le V).toLp) := by
    simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).continuous.comp
        (BesselPotentialSpace.inclusion hs.le).continuous
  have hfN_tend : Tendsto f_N atTop (𝓝 uF) :=
    (htoLp_cont.tendsto F |>.comp
      (tendsto_dyadicLowPassSobolev (unitDyadicBump n) hs.le F)).congr fun N ↦
      toLp_inclusion_dyadicLowPassSobolev (unitDyadicBump n) hs.le N F
  have hPG_tend : Tendsto (fun N ↦ (P (G_N N)).toLp) atTop (𝓝 (P G).toLp) := by
    have hcont : Continuous (fun V : H^{s}(CoordinateSpace n, ℂ) ↦ (P V).toLp) := by
      simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
        (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).continuous.comp P.continuous
    exact hcont.tendsto G |>.comp (tendsto_dyadicLowPassSobolev (unitDyadicBump n) hs.le G)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M_h : ℝ := SchwartzMap.seminorm ℝ 0 0 h
  have hMh_nn : 0 ≤ M_h := apply_nonneg _ _
  have hbound : ∀ N,
      ‖inner ℂ (h.toLp 2 volume)
        (lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          (P (G_N N)).toLp) -
        inner ℂ (h.toLp 2 volume) fPG‖ ≤
      ‖h.toLp 2 volume‖ * (dyadicKernelL1 (unitDyadicBump n) * M_f) *
          ‖(P (G_N N)).toLp - (P G).toLp‖ +
        M_h * ‖(P G).toLp‖ * ‖f_N N - uF‖ := fun N ↦ by
    rw [← inner_sub_right]
    have hdiff_le : ∀ᵐ x, ‖(f_N N - uF) x‖ ≤ dyadicKernelL1 (unitDyadicBump n) * M_f + M_f := by
      filter_upwards [Lp.coeFn_sub (f_N N) uF,
        ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le, hf_le] with x hs1 h1 h2
      rw [hs1, Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hdiff_ae : (lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          (P (G_N N)).toLp - fPG) =
        lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          ((P (G_N N)).toLp - (P G).toLp) +
        lpMulLp (f_N N - uF) (Lp.aestronglyMeasurable _) hdiff_le (P G).toLp := by
      let lhs1 := lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (P (G_N N)).toLp
      let rhs1 := lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        ((P (G_N N)).toLp - (P G).toLp)
      let rhs2 := lpMulLp (f_N N - uF) (Lp.aestronglyMeasurable _) hdiff_le (P G).toLp
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub lhs1 fPG, Lp.coeFn_add rhs1 rhs2,
        coeFn_lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (P (G_N N)).toLp,
        coeFn_lpMulLp f hf_meas (.of_forall hf_pt) (P G).toLp,
        coeFn_lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          ((P (G_N N)).toLp - (P G).toLp),
        coeFn_lpMulLp (f_N N - uF) (Lp.aestronglyMeasurable _) hdiff_le (P G).toLp,
        Lp.coeFn_sub (P (G_N N)).toLp (P G).toLp,
        Lp.coeFn_sub (f_N N) uF, hf_ae] with x hs1 ha1 hm1 hm2 hm3 hm4 hd1 hd2 hf'
      rw [hs1, Pi.sub_apply, ha1, Pi.add_apply, hm1, hm2, hm3, hm4, hd1, Pi.sub_apply,
        hd2, Pi.sub_apply, ← hf']
      ring
    rw [hdiff_ae, inner_add_right]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖inner ℂ (h.toLp 2 volume) _‖
          ≤ ‖h.toLp 2 volume‖ *
              ‖lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
                (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
                ((P (G_N N)).toLp - (P G).toLp)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖h.toLp 2 volume‖ *
              (dyadicKernelL1 (unitDyadicBump n) * M_f * ‖(P (G_N N)).toLp - (P G).toLp‖) :=
            mul_le_mul_of_nonneg_left
              (norm_lpMulLp_le _ (Lp.aestronglyMeasurable _)
                (mul_nonneg (dyadicKernelL1_nonneg (unitDyadicBump n)) hMf_nn)
                (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) _)
              (norm_nonneg _)
        _ = ‖h.toLp 2 volume‖ * (dyadicKernelL1 (unitDyadicBump n) * M_f) *
              ‖(P (G_N N)).toLp - (P G).toLp‖ := by
            ring
    · set aN : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
        (Lp.memLp (P G).toLp).norm.toLp _
      set bN : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) :=
        (Lp.memLp (f_N N - uF)).norm.toLp _
      have haN_norm : ‖aN‖ = ‖(P G).toLp‖ := by
        simp only [aN, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (P G).toLp).norm.coeFn_toLp]
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
      have hbN_norm : ‖bN‖ = ‖f_N N - uF‖ := by
        simp only [bN, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp (f_N N - uF)).norm.coeFn_toLp]
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
      rw [L2.inner_def]
      calc ‖∫ x, inner ℂ ((h.toLp 2 volume : CoordinateSpace n → ℂ) x)
              ((lpMulLp (f_N N - uF) (Lp.aestronglyMeasurable _) hdiff_le (P G).toLp :
                CoordinateSpace n → ℂ) x)‖
          ≤ ∫ x, ‖inner ℂ ((h.toLp 2 volume : CoordinateSpace n → ℂ) x)
              ((lpMulLp (f_N N - uF) (Lp.aestronglyMeasurable _) hdiff_le (P G).toLp :
                CoordinateSpace n → ℂ) x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, M_h * (aN x * bN x) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((L2.integrable_inner (𝕜 := ℝ) aN bN).const_mul M_h |>.congr
                (.of_forall fun x ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring)) ?_
            filter_upwards [h.coeFn_toLp 2 volume,
              coeFn_lpMulLp (f_N N - uF) (Lp.aestronglyMeasurable _) hdiff_le (P G).toLp,
              (Lp.memLp (P G).toLp).norm.coeFn_toLp,
              (Lp.memLp (f_N N - uF)).norm.coeFn_toLp] with x hh hm ha hb
            rw [hh, hm, ha, hb, RCLike.inner_apply, norm_mul, Complex.norm_conj, norm_mul]
            have hh_le : ‖h x‖ ≤ M_h := SchwartzMap.norm_le_seminorm ℝ h x
            have hnonneg : 0 ≤ ‖(P G).toLp x‖ * ‖(f_N N - uF) x‖ := by positivity
            calc ‖(f_N N - uF) x‖ * ‖(P G).toLp x‖ * ‖h x‖
                = ‖h x‖ * (‖(P G).toLp x‖ * ‖(f_N N - uF) x‖) := by ring
              _ ≤ M_h * (‖(P G).toLp x‖ * ‖(f_N N - uF) x‖) :=
                  mul_le_mul_of_nonneg_right hh_le hnonneg
        _ = M_h * inner ℝ aN bN := by
            rw [integral_const_mul, L2.inner_def]
            congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
            simp only [RCLike.inner_apply, conj_trivial]; ring
        _ ≤ M_h * (‖aN‖ * ‖bN‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm aN bN) hMh_nn
        _ = M_h * ‖(P G).toLp‖ * ‖f_N N - uF‖ := by rw [haN_norm, hbN_norm]; ring
  have hzero : Tendsto (fun N ↦
      ‖h.toLp 2 volume‖ * (dyadicKernelL1 (unitDyadicBump n) * M_f) *
          ‖(P (G_N N)).toLp - (P G).toLp‖ +
        M_h * ‖(P G).toLp‖ * ‖f_N N - uF‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.1 hPG_tend).const_mul _).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 hfN_tend).const_mul _)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

/-! ### Band-limit support, low-frequency, and limit-passage helpers -/

private theorem ae_fourier_lowHigh_hi {n : ℕ} {u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ᵐ x, ‖v x‖ ≤ M) {j : ℕ} (hj : 4 ≤ j) :
    ∀ᵐ ζ, (2 : ℝ) ^ (j + 1) < ‖ζ‖ →
      (𝓕 (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) v) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hM hv)
        (dyadicBlock (unitDyadicBump n) j u)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  filter_upwards [ae_fourier_lowHigh_ann n hj u v hM hv] with ζ hζ hlt
  exact hζ fun hmem ↦ not_le_of_gt hlt (kpAnn_inner_subset_outer n hj hmem).2

private theorem ae_fourier_lowHigh_lo {n : ℕ} {u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))}
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ᵐ x, ‖v x‖ ≤ M) {j : ℕ} (hj : 4 ≤ j) :
    ∀ᵐ ζ, ‖ζ‖ < (2 : ℝ) ^ (j - 3) →
      (𝓕 (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) v) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hM hv)
        (dyadicBlock (unitDyadicBump n) j u)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  filter_upwards [ae_fourier_lowHigh_ann n hj u v hM hv] with ζ hζ hlt
  exact hζ fun hmem ↦ not_le_of_gt hlt (kpAnn_inner_subset_outer n hj hmem).1

private theorem ae_fourier_lowHigh_sum_hi {n : ℕ}
    (u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ᵐ x, ‖v x‖ ≤ M) (N : ℕ) :
    ∀ᵐ ζ, (2 : ℝ) ^ (N + 1) < ‖ζ‖ →
      (𝓕 (∑ k ∈ Finset.Ico 4 (N + 1),
        lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) v) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hM hv)
          (dyadicBlock (unitDyadicBump n) k u)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  have h := ae_fourier_sum_eq_zero (Finset.Ico 4 (N + 1)) _
    (closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (N + 1))) fun k hk ↦ by
      have hk4 : 4 ≤ k := (Finset.mem_Ico.1 hk).1
      have hkN : k ≤ N := by have := (Finset.mem_Ico.1 hk).2; omega
      filter_upwards [ae_fourier_lowHigh_ann n hk4 u v hM hv] with ζ hζ hnot
      refine hζ fun hmem ↦ hnot ?_
      rw [mem_closedBall_zero_iff]
      exact (kpAnn_inner_subset_outer n hk4 hmem).2.trans
        (pow_le_pow_right₀ one_le_two (by omega))
  filter_upwards [h] with ζ hζ hlt
  exact hζ (by rw [mem_closedBall_zero_iff]; exact not_le_of_gt hlt)

private theorem ae_fourier_diag_sum_hi {n : ℕ}
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_g : ℝ} (hMg : 0 ≤ M_g) (huG_le : ∀ᵐ x, ‖uG x‖ ≤ M_g) (N : ℕ) :
    ∀ᵐ ζ, (2 : ℝ) ^ (N + 4) < ‖ζ‖ →
      (𝓕 (∑ k ∈ Finset.range (N + 1),
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
          lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
            (dyadicBlock (unitDyadicBump n) k uF)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  let innerSum : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun k ↦
    ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
      lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
        (dyadicBlock (unitDyadicBump n) k uF)
  have h := ae_fourier_sum_eq_zero (Finset.range (N + 1)) innerSum
    (closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (N + 4))) fun k hk ↦ by
      have hkN : k ≤ N := by have := Finset.mem_range.1 hk; omega
      refine ae_fourier_sum_eq_zero
        ((Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3))
        (fun j ↦ lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
          (dyadicBlock (unitDyadicBump n) k uF))
        (closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (N + 4))) fun j hj ↦ ?_
      have hkj : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 := (Finset.mem_filter.1 hj).2
      have hmul := ae_fourier_mul_eq_zero_of_compact_support
        (coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
          (dyadicBlock (unitDyadicBump n) k uF))
        (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ j))
        (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ k))
        (ae_fourier_kpDelta_ball n j uG) (ae_fourier_kpDelta_ball n k uF)
      filter_upwards [hmul] with ζ hζ hnot
      refine hζ fun hmem ↦ hnot ?_
      rcases Set.mem_add.1 hmem with ⟨a, ha, b, hb, rfl⟩
      rw [mem_closedBall_zero_iff] at ha hb ⊢
      have hp1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (N + 3) := pow_le_pow_right₀ one_le_two (by omega)
      have hp2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (N + 3) := pow_le_pow_right₀ one_le_two (by omega)
      have hp3 : (2 : ℝ) ^ (N + 4) = 2 * (2 : ℝ) ^ (N + 3) := pow_succ' (2 : ℝ) (N + 3)
      exact (norm_add_le a b).trans (by linarith)
  filter_upwards [h] with ζ hζ hlt
  exact hζ (by rw [mem_closedBall_zero_iff]; exact not_le_of_gt hlt)

private theorem kpFiniteComm_P_lowSobolev {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    {P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hP : IsSobolevExtension s 0 p P) (G : H^{s}(CoordinateSpace n, ℂ)) (N : ℕ) :
    (P (dyadicLowPassSobolev (unitDyadicBump n) hs.le N G)).toLp =
      ∑ j ∈ Finset.range (N + 1),
        (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
          (dyadicBlock (unitDyadicBump n) j (BesselPotentialSpace.inclusion hs.le G).toLp) := by
  let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
  have hdj_hi : ∀ j, ∀ᵐ ζ, (2 : ℝ) ^ (j + 1) < ‖ζ‖ →
      (𝓕 (dyadicBlock (unitDyadicBump n) j uG) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := fun j ↦ by
    filter_upwards [ae_fourier_kpDelta_ball n j uG] with ζ hζ hlt
    refine hζ ?_
    rw [mem_closedBall_zero_iff]
    have hp1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  have hGN_eq : dyadicLowPassSobolev (unitDyadicBump n) hs.le N G =
      ∑ j ∈ Finset.range (N + 1),
        ofBandLimited (dyadicBlock (unitDyadicBump n) j uG) (hdj_hi j) s := by
    refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le ?_
    rw [toLp_inclusion_dyadicLowPassSobolev (unitDyadicBump n), kpLow_eq_sum_kpDelta, map_sum,
      bessel_toLp_sum]
    simp_rw [toLp_inclusion_ofBandLimited _ _ hs.le]
    rfl
  rw [hGN_eq, map_sum, bessel_toLp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine quantizeLp_kpPiece_eq_toLp_P hs.le hp hP j _ _ fun hj3 ↦ ?_
  filter_upwards [ae_fourier_kpDelta_ann n j (by omega) uG] with ζ hζ hlt
  refine hζ fun hmem ↦ ?_
  have hp1 : (2 : ℝ) ^ (j - 3) ≤ (2 : ℝ) ^ (j - 2) := pow_le_pow_right₀ one_le_two (by omega)
  linarith [hmem.1]

private theorem kpFiniteComm_Ilow_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) {C_op : ℝ} (hC_op_pos : 0 < C_op)
    (hP_inf : ∀ (j : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
      (∀ᵐ x, ‖u x‖ ≤ M) →
      ∀ᵐ x, ‖(kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j) u x‖ ≤
        C_op * ((2 : ℝ) ^ j) ^ s * M)
    (F : H^{s}(CoordinateSpace n, ℂ)) (uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f M_g : ℝ} (hMf_nn : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f)
    (huG_le : ∀ᵐ x, ‖uG x‖ ≤ M_g) (N : ℕ) :
    ‖∑ j ∈ Finset.range (min 4 (N + 1)),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1)
          (BesselPotentialSpace.inclusion hs.le F).toLp)
        (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
          (dyadicBlock (unitDyadicBump n) j uG))‖ ≤
      (4 * (C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
        (2 * dyadicKernelL1 (unitDyadicBump n)))) * ‖F‖ * M_g := by
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  let fN := dyadicLowPass (unitDyadicBump n) (N + 1) uF
  let Pj : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
  have hfN_l2 : ‖fN‖ ≤ ‖F‖ := by
    calc ‖dyadicLowPass (unitDyadicBump n) (N + 1) uF‖
        ≤ ‖dyadicLowPass (unitDyadicBump n) (N + 1)‖ * ‖uF‖ := le_opNorm _ _
      _ ≤ 1 * ‖uF‖ :=
          mul_le_mul_of_nonneg_right (norm_dyadicLowPass_le (unitDyadicBump n) (N + 1))
            (norm_nonneg _)
      _ = ‖BesselPotentialSpace.inclusion hs.le F‖ := by
          rw [one_mul, BesselPotentialSpace.norm_toLp_eq]
      _ ≤ ‖F‖ := BesselPotentialSpace.norm_inclusion_apply_le hs.le F
  have hterm : ∀ j ∈ Finset.range (min 4 (N + 1)),
      ‖lpMulLp fN (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (Pj j (dyadicBlock (unitDyadicBump n) j uG))‖ ≤
      (C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
        (2 * dyadicKernelL1 (unitDyadicBump n))) * ‖F‖ * M_g := by
    intro j hj
    have hj3 : j ≤ 3 := by have := Finset.mem_range.1 hj; omega
    have hlinf := hP_inf j (dyadicBlock (unitDyadicBump n) j uG)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
    have hpow_le : ((2 : ℝ) ^ j) ^ s ≤ max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) := by
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ one_le_two hj3
      exact (Real.rpow_le_rpow (by positivity) h1 hs.le).trans (le_max_right _ _)
    have hlinf_bd : ∀ᵐ x, ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ ≤
        C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
          (2 * dyadicKernelL1 (unitDyadicBump n) * M_g) := by
      filter_upwards [hlinf] with x hx
      have := dyadicKernelL1_nonneg (unitDyadicBump n)
      refine hx.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hC_op_pos.le) (by positivity)
    have hcomm : lpMulLp fN (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG)) =
        lpMulLp (Pj j (dyadicBlock (unitDyadicBump n) j uG))
          (Lp.aestronglyMeasurable _) hlinf_bd fN := by
      refine Lp.ext ?_
      filter_upwards [coeFn_lpMulLp fN (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG)),
        coeFn_lpMulLp (Pj j (dyadicBlock (unitDyadicBump n) j uG))
          (Lp.aestronglyMeasurable _) hlinf_bd fN] with x h1 h2
      rw [h1, h2, mul_comm]
    rw [hcomm]
    have := dyadicKernelL1_nonneg (unitDyadicBump n)
    have hbd := norm_lpMulLp_le _ (Lp.aestronglyMeasurable _) (by positivity) hlinf_bd fN
    calc ‖lpMulLp (Pj j (dyadicBlock (unitDyadicBump n) j uG))
            (Lp.aestronglyMeasurable _) hlinf_bd fN‖
        ≤ C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
            (2 * dyadicKernelL1 (unitDyadicBump n) * M_g) * ‖fN‖ := hbd
      _ ≤ C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
            (2 * dyadicKernelL1 (unitDyadicBump n) * M_g) * ‖F‖ :=
          mul_le_mul_of_nonneg_left hfN_l2 (by positivity)
      _ = (C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
            (2 * dyadicKernelL1 (unitDyadicBump n))) * ‖F‖ * M_g := by ring
  calc ‖∑ j ∈ Finset.range (min 4 (N + 1)),
          lpMulLp fN (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))‖
      ≤ ∑ j ∈ Finset.range (min 4 (N + 1)),
          ‖lpMulLp fN (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (min 4 (N + 1)),
          (C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
            (2 * dyadicKernelL1 (unitDyadicBump n))) * ‖F‖ * M_g :=
        Finset.sum_le_sum hterm
    _ = ((min 4 (N + 1) : ℕ) : ℝ) *
          ((C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
            (2 * dyadicKernelL1 (unitDyadicBump n))) * ‖F‖ * M_g) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (4 : ℝ) *
          ((C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
            (2 * dyadicKernelL1 (unitDyadicBump n))) * ‖F‖ * M_g) := by
        have := dyadicKernelL1_nonneg (unitDyadicBump n)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left 4 (N + 1))
          (by positivity)
    _ = (4 * (C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) *
          (2 * dyadicKernelL1 (unitDyadicBump n)))) * ‖F‖ * M_g := by ring

private theorem kpFiniteComm_limit_norm_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (F G W : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
    {M_f M_g K_U B : ℝ} (hMf_nn : 0 ≤ M_f) (hMg : 0 ≤ M_g) (hB : 0 ≤ B)
    (hf_meas : AEStronglyMeasurable f volume) (hf_pt : ∀ x, ‖f x‖ ≤ M_f)
    (hf_ae : ((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (hg_ae : ((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g)
    (hW_ae : ((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ f x * g x)
    (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f)
    (huG_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le G).toLp x‖ ≤ M_g)
    (U : ℕ → H^{s}(CoordinateSpace n, ℂ))
    (hU_toLp : ∀ N, (BesselPotentialSpace.inclusion hs.le (U N)).toLp =
      lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1)
          (BesselPotentialSpace.inclusion hs.le F).toLp)
        (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (dyadicLowPass (unitDyadicBump n) (N + 1) (BesselPotentialSpace.inclusion hs.le G).toLp))
    (hU_bd : ∀ N, ‖U N‖ ≤ K_U)
    (hR_N_le : ∀ N, ‖(P (U N)).toLp -
      lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1)
          (BesselPotentialSpace.inclusion hs.le F).toLp)
        (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (P (dyadicLowPassSobolev (unitDyadicBump n) hs.le N G)).toLp‖ ≤ B) :
    ‖(P W).toLp - lpMulLp f hf_meas (.of_forall hf_pt) (P G).toLp‖ ≤ B := by
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
  let f_N : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun N ↦ dyadicLowPass (unitDyadicBump n) (N + 1) uF
  let g_N : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun N ↦ dyadicLowPass (unitDyadicBump n) (N + 1) uG
  let fPG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    lpMulLp f hf_meas (.of_forall hf_pt) (P G).toLp
  let R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := (P W).toLp - fPG
  let R_N : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun N ↦
    (P (U N)).toLp -
      lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (P (dyadicLowPassSobolev (unitDyadicBump n) hs.le N G)).toLp
  have htoLp_cont : Continuous (fun V : H^{s}(CoordinateSpace n, ℂ) ↦
      (BesselPotentialSpace.inclusion hs.le V).toLp) := by
    simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).continuous.comp
        (BesselPotentialSpace.inclusion hs.le).continuous
  have hfN_tend : Tendsto f_N atTop (𝓝 uF) :=
    (htoLp_cont.tendsto F |>.comp
      (tendsto_dyadicLowPassSobolev (unitDyadicBump n) hs.le F)).congr fun N ↦
      toLp_inclusion_dyadicLowPassSobolev (unitDyadicBump n) hs.le N F
  have hgN_tend : Tendsto g_N atTop (𝓝 uG) :=
    (htoLp_cont.tendsto G |>.comp
      (tendsto_dyadicLowPassSobolev (unitDyadicBump n) hs.le G)).congr fun N ↦
      toLp_inclusion_dyadicLowPassSobolev (unitDyadicBump n) hs.le N G
  have hU_tend : Tendsto (fun N ↦ (BesselPotentialSpace.inclusion hs.le (U N)).toLp)
      atTop (𝓝 (BesselPotentialSpace.inclusion hs.le W).toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd_N : ∀ N, ‖(BesselPotentialSpace.inclusion hs.le (U N)).toLp -
        (BesselPotentialSpace.inclusion hs.le W).toLp‖ ≤
        (dyadicKernelL1 (unitDyadicBump n) * M_f) * ‖g_N N - uG‖ + M_g * ‖f_N N - uF‖ :=
      fun N ↦ by
      have hdiff : (BesselPotentialSpace.inclusion hs.le (U N)).toLp -
          (BesselPotentialSpace.inclusion hs.le W).toLp =
          lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (g_N N - uG) +
          lpMulLp uG (Lp.aestronglyMeasurable _) huG_le (f_N N - uF) := by
        rw [hU_toLp N]
        let lhs1 := lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (g_N N)
        let rhs1 := lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (g_N N - uG)
        let rhs2 := lpMulLp uG (Lp.aestronglyMeasurable _) huG_le (f_N N - uF)
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub lhs1 (BesselPotentialSpace.inclusion hs.le W).toLp,
          Lp.coeFn_add rhs1 rhs2,
          coeFn_lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (g_N N),
          coeFn_lpMulLp (f_N N) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (g_N N - uG),
          coeFn_lpMulLp uG (Lp.aestronglyMeasurable _) huG_le (f_N N - uF),
          Lp.coeFn_sub (g_N N) uG, Lp.coeFn_sub (f_N N) uF,
          hW_ae, hf_ae, hg_ae] with x hs1 ha1 hm1 hm2 hm3 hdg hdf hW' hf' hg'
        rw [hs1, Pi.sub_apply, ha1, Pi.add_apply, hm1, hm2, hm3, hdg, Pi.sub_apply,
          hdf, Pi.sub_apply, hW', ← hf', ← hg']
        ring
      rw [hdiff]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_lpMulLp_le _ (Lp.aestronglyMeasurable _)
          (mul_nonneg (dyadicKernelL1_nonneg (unitDyadicBump n)) hMf_nn)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le) (g_N N - uG))
        (norm_lpMulLp_le _ (Lp.aestronglyMeasurable _) hMg huG_le (f_N N - uF)))
    have hzero : Tendsto (fun N ↦
        (dyadicKernelL1 (unitDyadicBump n) * M_f) * ‖g_N N - uG‖ + M_g * ‖f_N N - uF‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.1 hgN_tend).const_mul
            (dyadicKernelL1 (unitDyadicBump n) * M_f)).add
          ((tendsto_iff_norm_sub_tendsto_zero.1 hfN_tend).const_mul M_g)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd_N hzero
  refine norm_le_of_forall_schwartz_inner_le R hB fun h ↦ ?_
  have hPU_tend : Tendsto (fun N ↦ inner ℂ (h.toLp 2 volume) (P (U N)).toLp)
      atTop (𝓝 (inner ℂ (h.toLp 2 volume) (P W).toLp)) := by
    let Λ : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] ℂ :=
      (innerSL ℂ (h.toLp 2 volume)).comp
        (((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).toContinuousLinearEquiv :
            H^{0}(CoordinateSpace n, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace n))).comp
          P)
    have hΛ_apply : ∀ V, Λ V = inner ℂ (h.toLp 2 volume) (P V).toLp := fun V ↦ by
      simp [Λ, BesselPotentialSpace.toLpₗᵢ_apply]
    simpa only [hΛ_apply] using
      tendsto_clm_of_bounded_of_tendsto_inclusion hs.le U W hU_bd hU_tend Λ
  have hfPG_tend := kpFiniteComm_tendsto_fPG hs P F G f hMf_nn hf_meas hf_pt hf_ae h
  have hRN_tend : Tendsto (fun N ↦ ‖inner ℂ (h.toLp 2 volume) (R_N N)‖)
      atTop (𝓝 ‖inner ℂ (h.toLp 2 volume) R‖) := by
    have hsub := hPU_tend.sub hfPG_tend
    simp_rw [← inner_sub_right] at hsub
    exact hsub.norm
  exact le_of_tendsto hRN_tend (Eventually.of_forall fun N ↦
    (norm_inner_le_norm (h.toLp 2 volume) (R_N N)).trans
      ((mul_le_mul_of_nonneg_left (hR_N_le N) (norm_nonneg _)).trans_eq (mul_comm _ _)))

/-! ### Main proof of `TauCeti.katoPonce_commutator` -/

/-- Three-term triangle inequality in any seminormed additive commutative group. -/
private lemma norm_add_add_le_three {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

/-- Algebraic rearrangement for the six-piece commutator difference. -/
private lemma add_sub_comm_six {E : Type*} [AddCommGroup E] (A B I2 I3 Ilow I5a I5b : E) :
    (A + I2 + I3) - (Ilow + B + I5a + I5b) = (A - B) + I2 + I3 - Ilow - I5a - I5b := by
  abel

/-- Combines the six Kato–Ponce paraproduct norm bounds into the final commutator bound. -/
private lemma kpFiniteComm_combine_bounds {E : Type*} [SeminormedAddCommGroup E]
    {I1 I2 I3 Ilow I5a I5b : E}
    {C_cm C_hl C_ds C_low C_5a C_5b nP MgfG FM : ℝ}
    (hC_cm : 0 ≤ C_cm) (hC_hl : 0 ≤ C_hl) (hC_ds : 0 ≤ C_ds)
    (hC_low : 0 ≤ C_low) (hC_5a : 0 ≤ C_5a)
    (hnP : 0 ≤ nP) (hMgfG : 0 ≤ MgfG) (hFM : 0 ≤ FM)
    (h1 : ‖I1‖ ≤ C_cm * MgfG) (h2 : ‖I2‖ ≤ nP * (C_hl * FM))
    (h3 : ‖I3‖ ≤ nP * (C_ds * FM)) (hlow : ‖Ilow‖ ≤ C_low * FM)
    (h5a : ‖I5a‖ ≤ C_5a * FM) (h5b : ‖I5b‖ ≤ C_5b * (MgfG + FM)) :
    ‖I1 + I2 + I3 - Ilow - I5a - I5b‖ ≤
      (C_cm + nP * C_hl + nP * C_ds + C_low + C_5a + C_5b) * (MgfG + FM) := by
  have htri : ‖I1 + I2 + I3 - Ilow - I5a - I5b‖ ≤
      ‖I1‖ + ‖I2‖ + ‖I3‖ + ‖Ilow‖ + ‖I5a‖ + ‖I5b‖ := by
    linarith [norm_sub_le (I1 + I2 + I3 - Ilow - I5a) I5b,
      norm_sub_le (I1 + I2 + I3 - Ilow) I5a,
      norm_sub_le (I1 + I2 + I3) Ilow,
      norm_add_le (I1 + I2) I3,
      norm_add_le I1 I2]
  have hn1 : 0 ≤ C_cm * FM := mul_nonneg hC_cm hFM
  have hn2 : 0 ≤ nP * C_hl * MgfG := mul_nonneg (mul_nonneg hnP hC_hl) hMgfG
  have hn3 : 0 ≤ nP * C_ds * MgfG := mul_nonneg (mul_nonneg hnP hC_ds) hMgfG
  have hn4 : 0 ≤ C_low * MgfG := mul_nonneg hC_low hMgfG
  have hn5 : 0 ≤ C_5a * MgfG := mul_nonneg hC_5a hMgfG
  linarith

/-- Nontrivial-dimension case (`n ≥ 1`) of the Kato–Ponce commutator estimate. -/
private theorem katoPonce_commutator_nontrivial {n : ℕ} [Nontrivial (CoordinateSpace n)]
    {s : ℝ} (hs : 0 < s) (p : Symbol n ℂ ℂ s) (hp : p.IsUniform)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hP : IsSobolevExtension s 0 p P) :
    ∃ C_comm : ℝ, 0 < C_comm ∧
      ∀ (F G W : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_gradf M_g : ℝ),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        (((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
          fun x ↦ f x * g x) →
        ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦ (P W).toLp x - f x * (P G).toLp x) ∧
          ‖R‖ ≤ C_comm *
            (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
              ‖F‖ * M_g) := by
  obtain ⟨C_hl, hC_hl_pos, hHL⟩ := exists_norm_highLow_le n hs
  obtain ⟨C_ds, hC_ds_pos, hDS⟩ := exists_norm_diag_sobolev_le n hs
  obtain ⟨C_cm, hC_cm_pos, hCM⟩ := exists_norm_lowHigh_comm_le (n := n) hs hp
  obtain ⟨C_op, hC_op_pos, _, _, _, hP_inf, _, _⟩ := exists_kpOp_bounds (n := n) hp
  obtain ⟨C_5a, hC_5a_pos, h5a⟩ := exists_norm_highLow_rem_le (n := n) hs hp
  obtain ⟨C_5b, hC_5b_pos, h5b⟩ := exists_norm_diagonal_le (n := n) hs hp
  let C_low : ℝ :=
    4 * (C_op * max 1 (((2 : ℝ) ^ (3 : ℕ)) ^ s) * (2 * dyadicKernelL1 (unitDyadicBump n)))
  have hC_low_nn : 0 ≤ C_low := by
    have := dyadicKernelL1_nonneg (unitDyadicBump n)
    positivity
  let C_comm : ℝ := C_cm + ‖P‖ * C_hl + ‖P‖ * C_ds + C_low + C_5a + C_5b
  have hC_comm_pos : 0 < C_comm := by positivity
  refine ⟨C_comm, hC_comm_pos,
    fun F G W f g M_gradf M_g hMgf hMg hf_c1 hf_grad hg_le hf_ae hg_ae hW_ae ↦ ?_⟩
  let uF : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion hs.le F).toLp
  let uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    (BesselPotentialSpace.inclusion hs.le G).toLp
  obtain ⟨M_f, hMf_nn, hf_pt⟩ :=
    BesselPotentialSpace.exists_norm_le_of_fderiv_le_of_ae_eq_lp hf_c1 hf_grad hf_ae.symm
  have hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f := hf_ae.mono fun x hx ↦ by rw [hx]; exact hf_pt x
  have huG_le : ∀ᵐ x, ‖uG x‖ ≤ M_g := by
    filter_upwards [hg_ae, hg_le] with x hx hle
    rwa [hx]
  let fPG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    lpMulLp f hf_c1.continuous.aestronglyMeasurable (.of_forall hf_pt) (P G).toLp
  let R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := (P W).toLp - fPG
  have hR_ae : (R : CoordinateSpace n → ℂ) =ᵐ[volume]
      fun x ↦ (P W).toLp x - f x * (P G).toLp x := by
    filter_upwards [Lp.coeFn_sub (P W).toLp fPG,
      coeFn_lpMulLp f hf_c1.continuous.aestronglyMeasurable (.of_forall hf_pt) (P G).toLp]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  refine ⟨R, hR_ae, ?_⟩
  have hG1_nn : 0 ≤ M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ :=
    mul_nonneg hMgf (norm_nonneg _)
  have hFM_nn : 0 ≤ ‖F‖ * M_g := mul_nonneg (norm_nonneg F) hMg
  let RHS : ℝ := M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
    ‖F‖ * M_g
  have hRHS_nn : 0 ≤ RHS := add_nonneg hG1_nn hFM_nn
  let Pj : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
  let U_LH : ℕ → H^{s}(CoordinateSpace n, ℂ) := fun N ↦
    ∑ j ∈ (Finset.Ico 4 (N + 1)).attach,
      ofBandLimited
        (lpMulLp (dyadicLowPass (unitDyadicBump n) (j.1 - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j.1 - 3) hMf_nn hf_le)
          (dyadicBlock (unitDyadicBump n) j.1 uG))
        (ae_fourier_lowHigh_hi hMf_nn hf_le (Finset.mem_Ico.1 j.2).1) s
  let U_HL : ℕ → H^{s}(CoordinateSpace n, ℂ) := fun N ↦
    ofBandLimited (∑ k ∈ Finset.Ico 4 (N + 1),
      lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) uG) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hMg huG_le)
        (dyadicBlock (unitDyadicBump n) k uF))
      (ae_fourier_lowHigh_sum_hi uF uG hMg huG_le N) s
  let U_Diag : ℕ → H^{s}(CoordinateSpace n, ℂ) := fun N ↦
    ofBandLimited (∑ k ∈ Finset.range (N + 1),
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
        lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
          (dyadicBlock (unitDyadicBump n) k uF))
      (ae_fourier_diag_sum_hi uF uG hMg huG_le N) s
  let U : ℕ → H^{s}(CoordinateSpace n, ℂ) := fun N ↦ U_LH N + U_HL N + U_Diag N
  have hU_toLp : ∀ N, (BesselPotentialSpace.inclusion hs.le (U N)).toLp =
      lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (dyadicLowPass (unitDyadicBump n) (N + 1) uG) := fun N ↦ by
    have hLHS : (BesselPotentialSpace.inclusion hs.le (U N)).toLp =
        (∑ j ∈ Finset.Ico 4 (N + 1),
          lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
            (dyadicBlock (unitDyadicBump n) j uG)) +
        (∑ k ∈ Finset.Ico 4 (N + 1),
          lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) uG) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hMg huG_le)
            (dyadicBlock (unitDyadicBump n) k uF)) +
        (∑ k ∈ Finset.range (N + 1),
          ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
            lpMulLp (dyadicBlock (unitDyadicBump n) j uG) (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le)
              (dyadicBlock (unitDyadicBump n) k uF)) := by
      simp only [U, map_add, BesselPotentialSpace.toLp_add, U_LH, U_HL, U_Diag, map_sum,
        bessel_toLp_sum, toLp_inclusion_ofBandLimited _ _ hs.le]
      congr 2
      exact Finset.sum_attach (Finset.Ico 4 (N + 1)) (fun j ↦
        lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
          (dyadicBlock (unitDyadicBump n) j uG))
    rw [hLHS]
    exact kpFiniteProd_eq_paraproduct uF uG hMf_nn hMg hf_le huG_le N
  have hU_bd : ∀ N, ‖U N‖ ≤ C_hl * M_f * ‖G‖ + C_hl * M_g * ‖F‖ + C_ds * M_g * ‖F‖ := fun N ↦ by
    have h1 : ‖U_LH N‖ ≤ C_hl * M_f * ‖G‖ := by
      have heq : U_LH N = ofBandLimited (∑ j ∈ Finset.Ico 4 (N + 1),
          lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
            (dyadicBlock (unitDyadicBump n) j uG))
          (ae_fourier_lowHigh_sum_hi uG uF hMf_nn hf_le N) s := by
        refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le ?_
        rw [toLp_inclusion_ofBandLimited _ _ hs.le]
        simp only [U_LH, map_sum, bessel_toLp_sum, toLp_inclusion_ofBandLimited _ _ hs.le]
        rw [Finset.sum_attach (Finset.Ico 4 (N + 1)) (fun j ↦
          lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
            (dyadicBlock (unitDyadicBump n) j uG))]
      rw [heq]
      exact hHL G uF hMf_nn hf_le N (ae_fourier_lowHigh_sum_hi uG uF hMf_nn hf_le N)
    have h2 : ‖U_HL N‖ ≤ C_hl * M_g * ‖F‖ :=
      hHL F uG hMg huG_le N (ae_fourier_lowHigh_sum_hi uF uG hMg huG_le N)
    have h3 : ‖U_Diag N‖ ≤ C_ds * M_g * ‖F‖ :=
      hDS F uG hMg huG_le N (ae_fourier_diag_sum_hi uF uG hMg huG_le N)
    exact (norm_add_add_le_three (U_LH N) (U_HL N) (U_Diag N)).trans
      (add_le_add (add_le_add h1 h2) h3)
  have hR_N_le : ∀ N, ‖(P (U N)).toLp -
      lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
        (P (dyadicLowPassSobolev (unitDyadicBump n) hs.le N G)).toLp‖ ≤
      C_comm * RHS := fun N ↦ by
    have hP_ULH : (P (U_LH N)).toLp = ∑ j ∈ Finset.Ico 4 (N + 1),
        Pj j (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
          (dyadicBlock (unitDyadicBump n) j uG)) := by
      simp only [U_LH, map_sum, bessel_toLp_sum]
      rw [← Finset.sum_attach (Finset.Ico 4 (N + 1)) (fun j ↦
        Pj j (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
          (dyadicBlock (unitDyadicBump n) j uG)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact quantizeLp_kpPiece_eq_toLp_P hs.le hp hP j.1 _ _
        (fun _ ↦ ae_fourier_lowHigh_lo hMf_nn hf_le (Finset.mem_Ico.1 j.2).1)
    have hP_GN := kpFiniteComm_P_lowSobolev hs hp hP G N
    let I1 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
      ∑ j ∈ Finset.Ico 4 (N + 1),
        (Pj j (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
            (dyadicBlock (unitDyadicBump n) j uG)) -
          lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf_nn hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG)))
    let I2 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := (P (U_HL N)).toLp
    let I3 : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := (P (U_Diag N)).toLp
    let Ilow : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
      ∑ j ∈ Finset.range (min 4 (N + 1)),
        lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          (Pj j (dyadicBlock (unitDyadicBump n) j uG))
    let I5a : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
      ∑ k ∈ Finset.Ico 8 (N + 1),
        ∑ j ∈ Finset.Ico 4 (k - 3),
          lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf_nn hf_le)
            (Pj j (dyadicBlock (unitDyadicBump n) j uG))
    let I5b : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
      kpDiagTerm hp uF uG hMf_nn hf_le N
    have hdecomp : (P (U N)).toLp -
        lpMulLp (dyadicLowPass (unitDyadicBump n) (N + 1) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (N + 1) hMf_nn hf_le)
          (P (dyadicLowPassSobolev (unitDyadicBump n) hs.le N G)).toLp =
        I1 + I2 + I3 - Ilow - I5a - I5b := by
      have hP_UN : (P (U N)).toLp = (P (U_LH N)).toLp + I2 + I3 := by
        simp only [U, map_add, BesselPotentialSpace.toLp_add, I2, I3]
      rw [hP_UN, hP_GN, kpFiniteComm_split_fPG hp uF uG hMf_nn hf_le N, hP_ULH,
        add_sub_comm_six, ← Finset.sum_sub_distrib]
    have hI1 : ‖I1‖ ≤ C_cm * (M_gradf *
        ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) := by
      rw [← mul_assoc]
      exact hCM F G hMf_nn hMgf hf_c1 hf_grad hf_pt hf_ae hf_le N
    have hI2 : ‖I2‖ ≤ ‖P‖ * (C_hl * (‖F‖ * M_g)) := by
      rw [mul_comm ‖F‖ M_g, ← mul_assoc C_hl M_g ‖F‖]
      calc ‖(P (U_HL N)).toLp‖ = ‖P (U_HL N)‖ := BesselPotentialSpace.norm_toLp_eq _
        _ ≤ ‖P‖ * ‖U_HL N‖ := le_opNorm P _
        _ ≤ ‖P‖ * (C_hl * M_g * ‖F‖) :=
            mul_le_mul_of_nonneg_left
              (hHL F uG hMg huG_le N (ae_fourier_lowHigh_sum_hi uF uG hMg huG_le N))
              (norm_nonneg P)
    have hI3 : ‖I3‖ ≤ ‖P‖ * (C_ds * (‖F‖ * M_g)) := by
      rw [mul_comm ‖F‖ M_g, ← mul_assoc C_ds M_g ‖F‖]
      calc ‖(P (U_Diag N)).toLp‖ = ‖P (U_Diag N)‖ := BesselPotentialSpace.norm_toLp_eq _
        _ ≤ ‖P‖ * ‖U_Diag N‖ := le_opNorm P _
        _ ≤ ‖P‖ * (C_ds * M_g * ‖F‖) :=
            mul_le_mul_of_nonneg_left
              (hDS F uG hMg huG_le N (ae_fourier_diag_sum_hi uF uG hMg huG_le N))
              (norm_nonneg P)
    have hIlow : ‖Ilow‖ ≤ C_low * (‖F‖ * M_g) := by
      rw [← mul_assoc]
      exact kpFiniteComm_Ilow_le hs hp hC_op_pos hP_inf F uG hMf_nn hMg hf_le huG_le N
    have hI5a : ‖I5a‖ ≤ C_5a * (‖F‖ * M_g) := by
      rw [← mul_assoc]
      exact h5a F uG hMf_nn hMg hf_le huG_le N
    have hI5b : ‖I5b‖ ≤ C_5b *
        (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ + ‖F‖ * M_g) :=
      h5b F G f g M_f M_gradf M_g hMf_nn hMgf hMg hf_c1 hf_grad hf_le hg_le hf_ae hg_ae N
    rw [hdecomp]
    exact kpFiniteComm_combine_bounds hC_cm_pos.le hC_hl_pos.le hC_ds_pos.le hC_low_nn
      hC_5a_pos.le (norm_nonneg P) hG1_nn hFM_nn hI1 hI2 hI3 hIlow hI5a hI5b
  exact kpFiniteComm_limit_norm_le hs P F G W f g hMf_nn hMg (mul_nonneg hC_comm_pos.le hRHS_nn)
    hf_c1.continuous.aestronglyMeasurable hf_pt hf_ae hg_ae hW_ae hf_le huG_le U hU_toLp hU_bd
    hR_N_le

/-- Pure-proof under standard Lean axioms of the Kato–Ponce pseudodifferential commutator estimate
(`TauCeti.katoPonce_commutator`). -/
theorem katoPonce_commutator_proof {n : ℕ} {s : ℝ} (hs : 0 < s)
    (p : Symbol n ℂ ℂ s) (hp : p.IsUniform)
    (P : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hP : IsSobolevExtension s 0 p P) :
    ∃ C_comm : ℝ, 0 < C_comm ∧
      ∀ (F G W : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_gradf M_g : ℝ),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        (((BesselPotentialSpace.inclusion hs.le W).toLp : CoordinateSpace n → ℂ) =ᵐ[volume]
          fun x ↦ f x * g x) →
        ∃ R : Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
          ((R : CoordinateSpace n → ℂ) =ᵐ[volume]
            fun x ↦ (P W).toLp x - f x * (P G).toLp x) ∧
          ‖R‖ ≤ C_comm *
            (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
              ‖F‖ * M_g) := by
  cases n with
  | zero =>
    refine ⟨1, zero_lt_one,
      fun F G W f g M_gradf M_g hMgf hMg _ _ _ _ hg_ae hW_ae ↦ ?_⟩
    have hW_eq : W = f 0 • G := by
      refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le ?_
      rw [map_smul, BesselPotentialSpace.toLp_smul]
      filter_upwards [hW_ae, hg_ae,
        Lp.coeFn_smul (f 0) (BesselPotentialSpace.inclusion hs.le G).toLp] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, Subsingleton.elim x 0]
    refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    rw [hW_eq, map_smul, BesselPotentialSpace.toLp_smul]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (CoordinateSpace 0)),
      Lp.coeFn_smul (f 0) (P G).toLp] with x h0 hsm
    rw [h0, Pi.zero_apply, hsm, Pi.smul_apply, smul_eq_mul, Subsingleton.elim x 0, sub_self]
  | succ m =>
    exact katoPonce_commutator_nontrivial hs p hp P hP

end TauCeti
