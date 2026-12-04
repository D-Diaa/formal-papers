/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ADMM.SgsDecomposition

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Multi-Block Symmetric Gauss–Seidel ADMM Convergence and Sharpness Witnesses

This module establishes the global convergence theory and domain-authentic witnesses for the
symmetric Gauss–Seidel based alternating direction method of multipliers (`sGS-ADMM`), building on
the block Schur-complement decomposition and KKT theory in
`PaperLib.Analysis.Optimization.SgsDecomposition`:

1. **Multi-Block `sGS-ADMM` Algorithm and Convergence (`τ ∈ (0, (1 + √5) / 2)`)**: fixed-point
   KKT characterization, unified Lyapunov energy contraction for `0 < τ ≤ 1` and
   `1 ≤ τ < (1 + √5) / 2`, boundedness, vanishing residuals, and full-sequence convergence.
2. **Non-Vacuity and Sharpness Witnesses**: nontrivial `Fin 2` witnesses (`τ = 3 / 2`, negative
   KKT, singular `Q` with SPD `Q + S`, singular rank-one matrix, and `τ = 2` divergence).

## Main declarations

* **`sGS-ADMM` algorithm & convergence**: `Optimization.sgsAdmmStepY`,
  `Optimization.sgsAdmmStepX`, `Optimization.sgsAdmmStepZ`, `Optimization.sgsAdmmStep`,
  `Optimization.sgsAdmmIter`, `Optimization.sgsAdmmStepY_mem_subdifferential`,
  `Optimization.sgsAdmmStep_eq_self_iff_kkt`, `Optimization.sgsAdmmLyapunovCoeff`,
  `Optimization.sgsAdmmLyapunov`, `Optimization.sgsAdmmLyapunov_step_ineq`,
  `Optimization.antitone_sgsAdmmLyapunov_iter`, `Optimization.tendsto_sgsAdmmIter`.
* **Witnesses**: `Optimization.exists_sgsAdmm_goldenRatio_witness_fin2`,
  `Optimization.exists_not_isSgsAdmmKKT_fin2`,
  `Optimization.exists_singular_blockQuadOp_with_spd_sgs`,
  `Optimization.exists_not_isUnit_rankOne_singular_fin2`,
  `Optimization.exists_sgsAdmm_divergent_tau_two_fin2`.
-/

@[expose] public section
noncomputable section

open Filter Matrix Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. `sGS-ADMM` algorithm, fixed-point characterization, and Lyapunov descent -/

section SgsAdmmAlgorithm

variable {X₁ X₂ Y : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Step 1 (`y`-update) of `sGS-ADMM`:
`y⁺ = prox_{(1/σ) g}(A₁ x₁ + A₂ x₂ - σ⁻¹ z)`. -/
def sgsAdmmStepY (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ : ℝ)
    (x₁ : X₁) (x₂ : X₂) (z : Y) : Y :=
  TauCeti.proximalMap g (Real.toNNReal σ⁻¹) (A₁ x₁ + A₂ x₂ - σ⁻¹ • z)

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
theorem sgsAdmmStepY_def (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ : ℝ)
    (x₁ : X₁) (x₂ : X₂) (z : Y) :
    sgsAdmmStepY A₁ A₂ g σ x₁ x₂ z =
      TauCeti.proximalMap g (Real.toNNReal σ⁻¹) (A₁ x₁ + A₂ x₂ - σ⁻¹ • z) :=
  rfl

/-- Step 2 (`(x₁, x₂)` backward–forward sGS sweep) of `sGS-ADMM` minimizing `ℒ̂_σ` sequentially. -/
def sgsAdmmStepX (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (σ : ℝ) (x₂k : X₂) (yNext z : Y) : WithLp 2 (X₁ × X₂) :=
  sgsSweep (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
    (M₂ + σ • (A₂.adjoint.comp A₂))
    (b₁ + A₁.adjoint (z + σ • yNext)) (b₂ + A₂.adjoint (z + σ • yNext)) x₂k

theorem sgsAdmmStepX_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (σ : ℝ) (x₂k : X₂) (yNext z : Y) :
    sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂k yNext z =
      sgsSweep (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
        (M₂ + σ • (A₂.adjoint.comp A₂))
        (b₁ + A₁.adjoint (z + σ • yNext)) (b₂ + A₂.adjoint (z + σ • yNext)) x₂k :=
  rfl

/-- Step 3 (dual multiplier update) of `sGS-ADMM`:
`z⁺ = z - (τ * σ) • (A₁ x₁⁺ + A₂ x₂⁺ - y⁺)`. -/
def sgsAdmmStepZ (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (σ τ : ℝ)
    (x₁Next : X₁) (x₂Next : X₂) (yNext z : Y) : Y :=
  z - (τ * σ) • (A₁ x₁Next + A₂ x₂Next - yNext)

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
theorem sgsAdmmStepZ_def (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (σ τ : ℝ)
    (x₁Next : X₁) (x₂Next : X₂) (yNext z : Y) :
    sgsAdmmStepZ A₁ A₂ σ τ x₁Next x₂Next yNext z =
      z - (τ * σ) • (A₁ x₁Next + A₂ x₂Next - yNext) :=
  rfl

/-- One complete iteration of multi-block `sGS-ADMM` on state `(x₁, x₂, y, z) : X₁ × X₂ × Y × Y`. -/
def sgsAdmmStep (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ τ : ℝ)
    (s : X₁ × X₂ × Y × Y) : X₁ × X₂ × Y × Y :=
  let yNext := sgsAdmmStepY A₁ A₂ g σ s.1 s.2.1 s.2.2.2
  let xNext := sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ s.2.1 yNext s.2.2.2
  let zNext := sgsAdmmStepZ A₁ A₂ σ τ (WithLp.ofLp xNext).1 (WithLp.ofLp xNext).2 yNext s.2.2.2
  ((WithLp.ofLp xNext).1, (WithLp.ofLp xNext).2, yNext, zNext)

theorem sgsAdmmStep_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ τ : ℝ)
    (s : X₁ × X₂ × Y × Y) :
    sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s =
      let yNext := sgsAdmmStepY A₁ A₂ g σ s.1 s.2.1 s.2.2.2
      let xNext := sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ s.2.1 yNext s.2.2.2
      let zNext := sgsAdmmStepZ A₁ A₂ σ τ (WithLp.ofLp xNext).1 (WithLp.ofLp xNext).2 yNext s.2.2.2
      ((WithLp.ofLp xNext).1, (WithLp.ofLp xNext).2, yNext, zNext) :=
  rfl

/-- Sequence of `sGS-ADMM` iterates starting from `s₀ : X₁ × X₂ × Y × Y`. -/
def sgsAdmmIter (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ τ : ℝ)
    (s₀ : X₁ × X₂ × Y × Y) (k : ℕ) : X₁ × X₂ × Y × Y :=
  (sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ)^[k] s₀

theorem sgsAdmmIter_def (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ τ : ℝ)
    (s₀ : X₁ × X₂ × Y × Y) (k : ℕ) :
    sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k = (sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ)^[k] s₀ :=
  rfl

@[simp, grind =]
theorem sgsAdmmIter_zero (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ τ : ℝ) (s₀ : X₁ × X₂ × Y × Y) :
    sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ 0 = s₀ :=
  rfl

@[simp, grind =]
theorem sgsAdmmIter_succ (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂) (b₁ : X₁) (b₂ : X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (g : Y → EReal) (σ τ : ℝ) (s₀ : X₁ × X₂ × Y × Y) (k : ℕ) :
    sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1) =
      sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k) :=
  Function.iterate_succ_apply' _ k s₀

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] in
/-- Subdifferential optimality of Step 1 (`sgsAdmmStepY`):
`-z + σ • (A₁ x₁ + A₂ x₂ - y⁺) ∈ ∂g(y⁺)`. -/
theorem sgsAdmmStepY_mem_subdifferential (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) {g : Y → EReal}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) {σ : ℝ} (hσ : 0 < σ) (x₁ : X₁) (x₂ : X₂) (z : Y) :
    -(z - σ • (A₁ x₁ + A₂ x₂ - sgsAdmmStepY A₁ A₂ g σ x₁ x₂ z)) ∈
      TauCeti.subdifferential (innerₗ Y) g (sgsAdmmStepY A₁ A₂ g σ x₁ x₂ z) := by
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hg hconv hlsc
    (Real.toNNReal_pos.mpr (inv_pos.mpr hσ)) (A₁ x₁ + A₂ x₂ - σ⁻¹ • z)
  have hcoe : ((Real.toNNReal σ⁻¹ : ℝ≥0) : ℝ)⁻¹ = σ := by
    rw [Real.coe_toNNReal σ⁻¹ (inv_nonneg.mpr hσ.le), inv_inv]
  rw [hcoe] at hmem
  rw [sgsAdmmStepY_def]
  have heq : -(z - σ • (A₁ x₁ + A₂ x₂ -
      TauCeti.proximalMap g (Real.toNNReal σ⁻¹) (A₁ x₁ + A₂ x₂ - σ⁻¹ • z))) =
      σ • (A₁ x₁ + A₂ x₂ - σ⁻¹ • z -
      TauCeti.proximalMap g (Real.toNNReal σ⁻¹) (A₁ x₁ + A₂ x₂ - σ⁻¹ • z)) := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; abel
  rwa [heq]

/-- Fixed points of `sgsAdmmStep` coincide exactly with solutions of the KKT system
`IsSgsAdmmKKT`. -/
theorem sgsAdmmStep_eq_self_iff_kkt {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ τ : ℝ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hσ : 0 < σ) (hτ : τ ≠ 0)
    (hQ₁₁ : IsSPD (M₁ + σ • (A₁.adjoint.comp A₁)))
    (hQ₂₂ : IsSPD (M₂ + σ • (A₂.adjoint.comp A₂))) (s : X₁ × X₂ × Y × Y) :
    sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s = s ↔
      IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  rcases s with ⟨x₁, x₂, y, z⟩
  set Q₁₁ := M₁ + σ • (A₁.adjoint.comp A₁)
  set Q₂₂ := M₂ + σ • (A₂.adjoint.comp A₂)
  set Q₁₂ := σ • (A₁.adjoint.comp A₂)
  constructor
  · intro hfix
    have hy : sgsAdmmStepY A₁ A₂ g σ x₁ x₂ z = y := congr_arg (fun t ↦ t.2.2.1) hfix
    have hx₁ : (WithLp.ofLp (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z)).1 = x₁ := by
      have h1 := congr_arg Prod.fst hfix; simpa only [sgsAdmmStep_def, hy] using h1
    have hx₂ : (WithLp.ofLp (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z)).2 = x₂ := by
      have h2 := congr_arg (fun t ↦ t.2.1) hfix; simpa only [sgsAdmmStep_def, hy] using h2
    have hz : sgsAdmmStepZ A₁ A₂ σ τ x₁ x₂ y z = z := by
      have h3 := congr_arg (fun t ↦ t.2.2.2) hfix
      simpa only [sgsAdmmStep_def, hy, hx₁, hx₂] using h3
    have hfeas : A₁ x₁ + A₂ x₂ - y = 0 := by
      rw [sgsAdmmStepZ_def, sub_eq_self] at hz
      exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero hτ hσ.ne')
    have hsub : -z ∈ TauCeti.subdifferential (innerₗ Y) g y := by
      have h := sgsAdmmStepY_mem_subdifferential A₁ A₂ hg hconv hlsc hσ x₁ x₂ z
      rwa [hy, hfeas, smul_zero, sub_zero] at h
    have hx_eq : sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z = WithLp.toLp 2 (x₁, x₂) :=
      WithLp.ofLp_injective 2 (Prod.ext hx₁ hx₂)
    have hdec := sgsSweep_decomposition hQ₁₁ Q₁₂ hQ₂₂ (b₁ + A₁.adjoint (z + σ • y))
      (b₂ + A₂.adjoint (z + σ • y)) x₁ x₂
    change blockQuadOp Q₁₁ Q₁₂ Q₂₂ (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z) +
      sgsProxOp Q₁₁ Q₁₂ (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z - WithLp.toLp 2 (x₁, x₂)) =
      WithLp.toLp 2 (b₁ + A₁.adjoint (z + σ • y), b₂ + A₂.adjoint (z + σ • y)) at hdec
    rw [hx_eq, sub_self, map_zero, add_zero] at hdec
    have hf1 := congr_arg (fun u ↦ u.fst) hdec
    have hf2 := congr_arg (fun u ↦ u.snd) hdec
    simp only [blockQuadOp_apply_fst, blockQuadOp_apply_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, Q₁₁, Q₁₂, Q₂₂]
      at hf1 hf2
    have hA : A₁ x₁ + A₂ x₂ = y := sub_eq_zero.mp hfeas
    have hk1 : M₁ x₁ - b₁ - A₁.adjoint z = 0 := by
      have hA1 : σ • A₁.adjoint (A₁ x₁) + σ • A₁.adjoint (A₂ x₂) = σ • A₁.adjoint y := by
        rw [← smul_add, ← map_add, hA]
      have hsum : M₁ x₁ + σ • A₁.adjoint y = (b₁ + A₁.adjoint z) + σ • A₁.adjoint y :=
        calc M₁ x₁ + σ • A₁.adjoint y
            = M₁ x₁ + σ • A₁.adjoint (A₁ x₁) + σ • A₁.adjoint (A₂ x₂) := by rw [← hA1, add_assoc]
          _ = b₁ + (A₁.adjoint z + σ • A₁.adjoint y) := hf1
          _ = (b₁ + A₁.adjoint z) + σ • A₁.adjoint y := by abel
      rw [add_right_cancel hsum]; abel
    have hk2 : M₂ x₂ - b₂ - A₂.adjoint z = 0 := by
      have hA2 : σ • A₂.adjoint (A₁ x₁) + σ • A₂.adjoint (A₂ x₂) = σ • A₂.adjoint y := by
        rw [← smul_add, ← map_add, hA]
      have hsum : M₂ x₂ + σ • A₂.adjoint y = (b₂ + A₂.adjoint z) + σ • A₂.adjoint y :=
        calc M₂ x₂ + σ • A₂.adjoint y
            = σ • A₂.adjoint (A₁ x₁) + (M₂ x₂ + σ • A₂.adjoint (A₂ x₂)) := by rw [← hA2]; abel
          _ = b₂ + (A₂.adjoint z + σ • A₂.adjoint y) := hf2
          _ = (b₂ + A₂.adjoint z) + σ • A₂.adjoint y := by abel
      rw [add_right_cancel hsum]; abel
    exact ⟨hfeas, hk1, hk2, hsub⟩
  · rintro ⟨hfeas, hk1, hk2, hsub⟩
    have hy : sgsAdmmStepY A₁ A₂ g σ x₁ x₂ z = y := by
      symm
      rw [sgsAdmmStepY_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg hconv hlsc
        (Real.toNNReal_pos.mpr (inv_pos.mpr hσ)),
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg hconv
          (Real.toNNReal_pos.mpr (inv_pos.mpr hσ))]
      have hcoe : ((Real.toNNReal σ⁻¹ : ℝ≥0) : ℝ)⁻¹ = σ := by
        rw [Real.coe_toNNReal σ⁻¹ (inv_nonneg.mpr hσ.le), inv_inv]
      rw [hcoe, show A₁ x₁ + A₂ x₂ - σ⁻¹ • z - y = -(σ⁻¹ • z) by
        rw [show A₁ x₁ + A₂ x₂ - σ⁻¹ • z - y = (A₁ x₁ + A₂ x₂ - y) - σ⁻¹ • z by abel,
          hfeas, zero_sub],
        smul_neg, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      exact hsub
    have hx : sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z = WithLp.toLp 2 (x₁, x₂) := by
      have hQS := isSPD_blockQuadOp_add_sgsProxOp hQ₁₁ Q₁₂ hQ₂₂
      apply hQS.injective
      have hdec := sgsSweep_decomposition hQ₁₁ Q₁₂ hQ₂₂ (b₁ + A₁.adjoint (z + σ • y))
        (b₂ + A₂.adjoint (z + σ • y)) x₁ x₂
      change blockQuadOp Q₁₁ Q₁₂ Q₂₂ (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z) +
        sgsProxOp Q₁₁ Q₁₂ (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z - WithLp.toLp 2 (x₁, x₂)) =
        WithLp.toLp 2 (b₁ + A₁.adjoint (z + σ • y), b₂ + A₂.adjoint (z + σ • y)) at hdec
      rw [map_sub] at hdec
      have hlhs : (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsProxOp Q₁₁ Q₁₂)
          (sgsAdmmStepX M₁ M₂ b₁ b₂ A₁ A₂ σ x₂ y z) =
          WithLp.toLp 2 (b₁ + A₁.adjoint (z + σ • y), b₂ + A₂.adjoint (z + σ • y)) +
            sgsProxOp Q₁₁ Q₁₂ (WithLp.toLp 2 (x₁, x₂)) :=
        eq_add_of_sub_eq (by rw [add_apply, ← hdec]; abel)
      rw [hlhs, add_apply]
      congr 1
      have hA : A₁ x₁ + A₂ x₂ = y := sub_eq_zero.mp hfeas
      apply WithLp.ofLp_injective 2
      ext
      · simp only [WithLp.ofLp_fst, blockQuadOp_apply_fst, WithLp.toLp_fst, WithLp.toLp_snd,
          add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, Q₁₁, Q₁₂]
        have h1 : M₁ x₁ = b₁ + A₁.adjoint z := by
          rw [sub_sub] at hk1; exact sub_eq_zero.mp hk1
        rw [h1, ← hA, map_add, smul_add]; abel
      · simp only [WithLp.ofLp_snd, blockQuadOp_apply_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, Q₁₂, Q₂₂]
        have h2 : M₂ x₂ = b₂ + A₂.adjoint z := by
          rw [sub_sub] at hk2; exact sub_eq_zero.mp hk2
        rw [h2, ← hA, map_add, smul_add]; abel
    have hz : sgsAdmmStepZ A₁ A₂ σ τ x₁ x₂ y z = z := by
      rw [sgsAdmmStepZ_def, hfeas, smul_zero, sub_zero]
    rw [sgsAdmmStep_def]; dsimp only
    rw [hy, hx]; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hz))

private def jointOp (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) : WithLp 2 (X₁ × X₂) →L[ℝ] Y :=
  (A₁.comp (ContinuousLinearMap.fst ℝ X₁ X₂) + A₂.comp (ContinuousLinearMap.snd ℝ X₁ X₂)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂).toContinuousLinearMap

omit [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] [FiniteDimensional ℝ Y] in
private lemma jointOp_apply (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (u : WithLp 2 (X₁ × X₂)) :
    jointOp A₁ A₂ u = A₁ (WithLp.ofLp u).1 + A₂ (WithLp.ofLp u).2 := rfl

private lemma adjoint_jointOp_apply (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (z : Y) :
    (jointOp A₁ A₂).adjoint z = WithLp.toLp 2 (A₁.adjoint z, A₂.adjoint z) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, jointOp_apply, WithLp.prod_inner_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

private lemma blockQuadOp_eq_diag_add_gram (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (σ : ℝ) :
    blockQuadOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
        (M₂ + σ • (A₂.adjoint.comp A₂)) =
      blockOp M₁ 0 0 M₂ + σ • ((jointOp A₁ A₂).adjoint.comp (jointOp A₁ A₂)) := by
  ext u; apply WithLp.ofLp_injective 2; ext
  · simp only [WithLp.ofLp_fst, blockQuadOp_apply_fst, add_apply, smul_apply, blockOp_apply_fst,
      zero_apply, ContinuousLinearMap.comp_apply, adjoint_jointOp_apply, jointOp_apply, map_add,
      smul_add, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, add_zero]
    change M₁ u.fst + σ • A₁.adjoint (A₁ u.fst) + σ • A₁.adjoint (A₂ u.snd) =
      M₁ u.fst + (σ • A₁.adjoint (A₁ u.fst) + σ • A₁.adjoint (A₂ u.snd))
    abel
  · simp only [WithLp.ofLp_snd, blockQuadOp_apply_snd, add_apply, smul_apply, blockOp_apply_snd,
      zero_apply, ContinuousLinearMap.comp_apply, adjoint_jointOp_apply, jointOp_apply, map_add,
      map_smul, smul_add, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, zero_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    change σ • A₂.adjoint (A₁ u.fst) + (M₂ u.snd + σ • A₂.adjoint (A₂ u.snd)) =
      M₂ u.snd + (σ • A₂.adjoint (A₁ u.fst) + σ • A₂.adjoint (A₂ u.snd))
    abel

private lemma inner_blockQuadOp_add_sgsProxOp_split (M₁ : X₁ →L[ℝ] X₁) (M₂ : X₂ →L[ℝ] X₂)
    (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y) (σ : ℝ) (u : WithLp 2 (X₁ × X₂)) :
    ⟪u, (blockQuadOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
          (M₂ + σ • (A₂.adjoint.comp A₂)) +
        sgsProxOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))) u⟫ =
      (⟪(WithLp.ofLp u).1, M₁ (WithLp.ofLp u).1⟫ + ⟪(WithLp.ofLp u).2, M₂ (WithLp.ofLp u).2⟫) +
        σ * ‖jointOp A₁ A₂ u‖ ^ 2 +
        ⟪u, sgsProxOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂)) u⟫ := by
  rw [blockQuadOp_eq_diag_add_gram, add_apply, add_apply, smul_apply, inner_add_right,
    inner_add_right, inner_smul_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, zero_apply,
    add_zero, zero_add]

omit [FiniteDimensional ℝ Y] in
private lemma subdifferential_monotone {g : Y → EReal} {y₁ y₂ v₁ v₂ : Y}
    (h1 : v₁ ∈ TauCeti.subdifferential (innerₗ Y) g y₁)
    (h2 : v₂ ∈ TauCeti.subdifferential (innerₗ Y) g y₂) :
    0 ≤ ⟪v₁ - v₂, y₁ - y₂⟫ := by
  have hg₁ : g y₁ = ((g y₁).toReal : EReal) :=
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) h1)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) h1)).symm
  have hg₂ : g y₂ = ((g y₂).toReal : EReal) :=
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) h2)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) h2)).symm
  have ha := TauCeti.add_le_of_mem_subdifferential (innerₗ Y) h1 y₂
  have hb := TauCeti.add_le_of_mem_subdifferential (innerₗ Y) h2 y₁
  rw [hg₁, hg₂, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at ha hb
  rw [show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_left] at ha
  rw [inner_sub_left, real_inner_comm (y₁ - y₂) v₁, real_inner_comm (y₁ - y₂) v₂]
  linarith

private lemma stepX_optimality {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ τ : ℝ}
    (hQ₁₁ : IsSPD (M₁ + σ • (A₁.adjoint.comp A₁)))
    (hQ₂₂ : IsSPD (M₂ + σ • (A₂.adjoint.comp A₂))) (s : X₁ × X₂ × Y × Y) :
    let s' := sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s
    let x := WithLp.toLp 2 (s.1, s.2.1)
    let x' := WithLp.toLp 2 (s'.1, s'.2.1)
    let r' := jointOp A₁ A₂ x' - s'.2.2.1
    blockOp M₁ 0 0 M₂ x' - WithLp.toLp 2 (b₁, b₂) +
      sgsProxOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂)) (x' - x) =
      (jointOp A₁ A₂).adjoint (s.2.2.2 - σ • r') := by
  dsimp only
  set Q₁₁ := M₁ + σ • (A₁.adjoint.comp A₁)
  set Q₁₂ := σ • (A₁.adjoint.comp A₂)
  set Q₂₂ := M₂ + σ • (A₂.adjoint.comp A₂)
  set s' := sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s
  set x := WithLp.toLp 2 (s.1, s.2.1)
  set x' := WithLp.toLp 2 (s'.1, s'.2.1)
  have hdec := sgsSweep_decomposition hQ₁₁ Q₁₂ hQ₂₂ (b₁ + A₁.adjoint (s.2.2.2 + σ • s'.2.2.1))
    (b₂ + A₂.adjoint (s.2.2.2 + σ • s'.2.2.1)) s.1 s.2.1
  change blockQuadOp Q₁₁ Q₁₂ Q₂₂ x' + sgsProxOp Q₁₁ Q₁₂ (x' - x) =
    WithLp.toLp 2 (b₁ + A₁.adjoint (s.2.2.2 + σ • s'.2.2.1),
      b₂ + A₂.adjoint (s.2.2.2 + σ • s'.2.2.1)) at hdec
  rw [blockQuadOp_eq_diag_add_gram, add_apply, smul_apply, ContinuousLinearMap.comp_apply] at hdec
  have hrhs : WithLp.toLp 2 (b₁ + A₁.adjoint (s.2.2.2 + σ • s'.2.2.1),
      b₂ + A₂.adjoint (s.2.2.2 + σ • s'.2.2.1)) =
      WithLp.toLp 2 (b₁, b₂) + (jointOp A₁ A₂).adjoint (s.2.2.2 + σ • s'.2.2.1) := by
    apply WithLp.ofLp_injective 2; rw [adjoint_jointOp_apply]; rfl
  rw [hrhs] at hdec
  have hsub : (jointOp A₁ A₂).adjoint (s.2.2.2 - σ • (jointOp A₁ A₂ x' - s'.2.2.1)) =
      (jointOp A₁ A₂).adjoint (s.2.2.2 + σ • s'.2.2.1) -
        σ • (jointOp A₁ A₂).adjoint (jointOp A₁ A₂ x') := by
    rw [smul_sub, map_sub, map_add, map_sub, map_smul, map_smul]; abel
  rw [hsub]
  calc blockOp M₁ 0 0 M₂ x' - WithLp.toLp 2 (b₁, b₂) + sgsProxOp Q₁₁ Q₁₂ (x' - x)
      = (blockOp M₁ 0 0 M₂ x' + σ • (jointOp A₁ A₂).adjoint (jointOp A₁ A₂ x') +
          sgsProxOp Q₁₁ Q₁₂ (x' - x)) - WithLp.toLp 2 (b₁, b₂) -
          σ • (jointOp A₁ A₂).adjoint (jointOp A₁ A₂ x') := by abel
    _ = WithLp.toLp 2 (b₁, b₂) + (jointOp A₁ A₂).adjoint (s.2.2.2 + σ • s'.2.2.1) -
          WithLp.toLp 2 (b₁, b₂) - σ • (jointOp A₁ A₂).adjoint (jointOp A₁ A₂ x') := by rw [hdec]
    _ = (jointOp A₁ A₂).adjoint (s.2.2.2 + σ • s'.2.2.1) -
          σ • (jointOp A₁ A₂).adjoint (jointOp A₁ A₂ x') := by abel

private lemma inner_selfAdjoint_polar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (u v : H) :
    2 * ⟪u, S (u - v)⟫ = ⟪u, S u⟫ - ⟪v, S v⟫ + ⟪u - v, S (u - v)⟫ := by
  have hcomm : ⟪v, S u⟫ = ⟪u, S v⟫ := by
    rw [real_inner_comm (S u) v, ← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
  rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right, hcomm]; ring

private lemma inner_selfAdjoint_cauchy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (hS_psd : ∀ u, 0 ≤ ⟪u, S u⟫)
    (u v : H) : 2 * ⟪u, S v⟫ ≤ ⟪u, S u⟫ + ⟪v, S v⟫ := by
  have h0 := hS_psd (u - v)
  have hcomm : ⟪v, S u⟫ = ⟪u, S v⟫ := by
    rw [real_inner_comm (S u) v, ← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcomm] at h0
  linarith

private lemma golden_quad_pos {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2) :
    0 < 1 + τ - τ ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (τ - 1 / 2) ^ 2 < (Real.sqrt 5 / 2) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 5 / 2)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  nlinarith

/-- Coefficient `max (1 - τ) (1 - τ⁻¹)` multiplying the primal-residual energy `σ ‖r‖²` in the
`sGS-ADMM` Lyapunov functional (`1 - τ` on `(0, 1]`, `(τ - 1) / τ` on `[1, (1 + √5) / 2)`). -/
def sgsAdmmLyapunovCoeff (τ : ℝ) : ℝ :=
  max (1 - τ) (1 - τ⁻¹)

omit [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem sgsAdmmLyapunovCoeff_def (τ : ℝ) : sgsAdmmLyapunovCoeff τ = max (1 - τ) (1 - τ⁻¹) := rfl

omit [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem sgsAdmmLyapunovCoeff_nonneg (τ : ℝ) : 0 ≤ sgsAdmmLyapunovCoeff τ := by
  rw [sgsAdmmLyapunovCoeff_def]
  rcases le_or_gt τ 1 with h | h
  · exact le_trans (sub_nonneg.mpr h) (le_max_left _ _)
  · exact le_trans (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le)) (le_max_right _ _)

/-- Lyapunov energy functional `Φ(sPrev, s; x₁*, x₂*, z*)` for multi-block `sGS-ADMM`:
`(1 / (τ * σ)) ‖z - z*‖² + σ ‖A (x - x*)‖² + ⟪x - x*, S (x - x*)⟫`
`+ sgsAdmmLyapunovCoeff τ * σ * ‖A x - y‖² + ⟪x - xPrev, S (x - xPrev)⟫`. -/
def sgsAdmmLyapunov (M₁ : X₁ →L[ℝ] X₁) (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y)
    (σ τ : ℝ) (x₁Star : X₁) (x₂Star : X₂) (zStar : Y)
    (sPrev s : X₁ × X₂ × Y × Y) : ℝ :=
  let S := sgsProxOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
  let xErr : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s.1 - x₁Star, s.2.1 - x₂Star)
  let dx : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s.1 - sPrev.1, s.2.1 - sPrev.2.1)
  (1 / (τ * σ)) * ‖s.2.2.2 - zStar‖ ^ 2 +
    σ * ‖A₁ (s.1 - x₁Star) + A₂ (s.2.1 - x₂Star)‖ ^ 2 +
    ⟪xErr, S xErr⟫ +
    sgsAdmmLyapunovCoeff τ * σ * ‖A₁ s.1 + A₂ s.2.1 - s.2.2.1‖ ^ 2 +
    ⟪dx, S dx⟫

theorem sgsAdmmLyapunov_def (M₁ : X₁ →L[ℝ] X₁) (A₁ : X₁ →L[ℝ] Y) (A₂ : X₂ →L[ℝ] Y)
    (σ τ : ℝ) (x₁Star : X₁) (x₂Star : X₂) (zStar : Y) (sPrev s : X₁ × X₂ × Y × Y) :
    sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar sPrev s =
      let S := sgsProxOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
      let xErr : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s.1 - x₁Star, s.2.1 - x₂Star)
      let dx : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s.1 - sPrev.1, s.2.1 - sPrev.2.1)
      (1 / (τ * σ)) * ‖s.2.2.2 - zStar‖ ^ 2 +
        σ * ‖A₁ (s.1 - x₁Star) + A₂ (s.2.1 - x₂Star)‖ ^ 2 +
        ⟪xErr, S xErr⟫ +
        sgsAdmmLyapunovCoeff τ * σ * ‖A₁ s.1 + A₂ s.2.1 - s.2.2.1‖ ^ 2 +
        ⟪dx, S dx⟫ := rfl

/-- Nonnegativity of `sgsAdmmLyapunov` whenever `σ > 0`, `τ > 0`, and `Q₁₁` is SPD. -/
theorem sgsAdmmLyapunov_nonneg {M₁ : X₁ →L[ℝ] X₁} {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y}
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hQ₁₁ : IsSPD (M₁ + σ • (A₁.adjoint.comp A₁)))
    (x₁Star : X₁) (x₂Star : X₂) (zStar : Y) (sPrev s : X₁ × X₂ × Y × Y) :
    0 ≤ sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar sPrev s := by
  rw [sgsAdmmLyapunov_def]; dsimp only
  have h1 : 0 ≤ (1 / (τ * σ)) * ‖s.2.2.2 - zStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ σ * ‖A₁ (s.1 - x₁Star) + A₂ (s.2.1 - x₂Star)‖ ^ 2 := by positivity
  have h3 := inner_sgsProxOp_nonneg hQ₁₁ (σ • (A₁.adjoint.comp A₂))
    (WithLp.toLp 2 (s.1 - x₁Star, s.2.1 - x₂Star))
  have h4 : 0 ≤ sgsAdmmLyapunovCoeff τ * σ * ‖A₁ s.1 + A₂ s.2.1 - s.2.2.1‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sgsAdmmLyapunovCoeff_nonneg τ) hσ.le) (sq_nonneg _)
  have h5 := inner_sgsProxOp_nonneg hQ₁₁ (σ • (A₁.adjoint.comp A₂))
    (WithLp.toLp 2 (s.1 - sPrev.1, s.2.1 - sPrev.2.1))
  linarith

/-- **One-step Lyapunov energy contraction** (Fazel–Pong–Sun–Tseng Thm. B.1 / Chen–Sun–Toh
Thm. 5.1) for consecutive `sGS-ADMM` steps `s₀ → s₁ → s₂` and any `τ > 0`. -/
theorem sgsAdmmLyapunov_step_ineq {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ τ : ℝ}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hσ : 0 < σ) (hτ : 0 < τ)
    (hQ₁₁ : IsSPD (M₁ + σ • (A₁.adjoint.comp A₁)))
    (hQ₂₂ : IsSPD (M₂ + σ • (A₂.adjoint.comp A₂)))
    {x₁Star : X₁} {x₂Star : X₂} {yStar zStar : Y}
    (hkkt : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar)
    (s₀ : X₁ × X₂ × Y × Y) :
    let s₁ := sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀
    let s₂ := sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₁
    let S := sgsProxOp (M₁ + σ • (A₁.adjoint.comp A₁)) (σ • (A₁.adjoint.comp A₂))
    let d₂ : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s₂.1 - s₁.1, s₂.2.1 - s₁.2.1)
    2 * (⟪s₂.1 - x₁Star, M₁ (s₂.1 - x₁Star)⟫ + ⟪s₂.2.1 - x₂Star, M₂ (s₂.2.1 - x₂Star)⟫) +
      2 * (⟪s₂.1 - s₁.1, M₁ (s₂.1 - s₁.1)⟫ + ⟪s₂.2.1 - s₁.2.1, M₂ (s₂.2.1 - s₁.2.1)⟫) +
      ⟪d₂, S d₂⟫ +
      min τ (1 + τ - τ ^ 2) * σ * ‖A₁ (s₂.1 - s₁.1) + A₂ (s₂.2.1 - s₁.2.1)‖ ^ 2 +
      min 1 ((1 + τ - τ ^ 2) / τ) * σ * ‖A₁ s₂.1 + A₂ s₂.2.1 - s₂.2.2.1‖ ^ 2 ≤
      sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar s₀ s₁ -
        sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar s₁ s₂ := by
  dsimp only
  set Q₁₁ := M₁ + σ • (A₁.adjoint.comp A₁)
  set Q₁₂ := σ • (A₁.adjoint.comp A₂)
  set S := sgsProxOp Q₁₁ Q₁₂
  set A := jointOp A₁ A₂
  set M := blockOp M₁ 0 0 M₂
  set s₁ := sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀
  set s₂ := sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₁
  set x₀ : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s₀.1, s₀.2.1)
  set x₁ : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s₁.1, s₁.2.1)
  set x₂ : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (s₂.1, s₂.2.1)
  set xStar : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (x₁Star, x₂Star)
  set x_e₁ := x₁ - xStar
  set x_e₂ := x₂ - xStar
  set d₁ := x₁ - x₀
  set d₂ := x₂ - x₁
  set z_e₁ := s₁.2.2.2 - zStar
  set z_e₂ := s₂.2.2.2 - zStar
  set r₁ := A x₁ - s₁.2.2.1
  set r₂ := A x₂ - s₂.2.2.1
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_sgsProxOp hQ₁₁ Q₁₂
  have hS_psd : ∀ u, 0 ≤ ⟪u, S u⟫ := inner_sgsProxOp_nonneg hQ₁₁ Q₁₂
  have hkktM : M xStar - WithLp.toLp 2 (b₁, b₂) = A.adjoint zStar := by
    apply WithLp.ofLp_injective 2; rw [adjoint_jointOp_apply]; ext
    · simp only [M, xStar, WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_fst, blockOp_apply_fst,
        WithLp.toLp_fst, zero_apply, add_zero]; exact sub_eq_zero.mp hkkt.2.1
    · simp only [M, xStar, WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_snd, blockOp_apply_snd,
        WithLp.toLp_snd, zero_apply, zero_add]; exact sub_eq_zero.mp hkkt.2.2.1
  have hopt1 : M x₁ - WithLp.toLp 2 (b₁, b₂) + S d₁ = A.adjoint (s₀.2.2.2 - σ • r₁) :=
    stepX_optimality hQ₁₁ hQ₂₂ s₀
  have hopt2 : M x₂ - WithLp.toLp 2 (b₁, b₂) + S d₂ = A.adjoint (s₁.2.2.2 - σ • r₂) :=
    stepX_optimality hQ₁₁ hQ₂₂ s₁
  have herr2 : M x_e₂ + S d₂ = A.adjoint (z_e₁ - σ • r₂) := by
    have h1 : M x_e₂ = M x₂ - M xStar := map_sub M x₂ xStar
    have h2 : A.adjoint (z_e₁ - σ • r₂) = A.adjoint (s₁.2.2.2 - σ • r₂) - A.adjoint zStar := by
      rw [← map_sub]; congr 1; dsimp only [z_e₁]; abel
    rw [h1, h2, ← hopt2, ← hkktM]; abel
  have hsub2 : -(s₁.2.2.2 - σ • (A x₁ - s₂.2.2.1)) ∈
      TauCeti.subdifferential (innerₗ Y) g s₂.2.2.1 :=
    sgsAdmmStepY_mem_subdifferential A₁ A₂ hg hconv hlsc hσ s₁.1 s₁.2.1 s₁.2.2.2
  have hmono : 0 ≤ -(⟪z_e₁, A x_e₂⟫ - ⟪z_e₁, r₂⟫) + σ * (⟪r₂, A x_e₂⟫ - ⟪r₂, r₂⟫) -
      σ * (⟪A d₂, A x_e₂⟫ - ⟪A d₂, r₂⟫) := by
    have hm := subdifferential_monotone hsub2 hkkt.2.2.2
    have hvec : -(s₁.2.2.2 - σ • (A x₁ - s₂.2.2.1)) - -zStar =
        -z_e₁ + σ • r₂ - σ • A d₂ := by
      have hA : A x₁ = A x₂ - A d₂ := by rw [← map_sub]; congr 1; dsimp only [d₂]; abel
      rw [hA]; dsimp only [z_e₁, r₂]; module
    have hy_e : s₂.2.2.1 - yStar = A x_e₂ - r₂ := by
      have hAx : A xStar = yStar := sub_eq_zero.mp hkkt.1
      rw [map_sub, hAx]; dsimp only [r₂]; abel
    rw [hvec, hy_e, inner_sub_left (-z_e₁ + σ • r₂), inner_add_left (-z_e₁), inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, inner_sub_right z_e₁, inner_sub_right r₂,
      inner_sub_right (A d₂)] at hm
    exact hm
  have hx_ip : ⟪x_e₂, M x_e₂⟫ + ⟪x_e₂, S d₂⟫ = ⟪z_e₁, A x_e₂⟫ - σ * ⟪r₂, A x_e₂⟫ := by
    rw [← inner_add_right, herr2, ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      inner_sub_left, real_inner_smul_left]
  have hz_step : z_e₂ = z_e₁ - (τ * σ) • r₂ := by
    have hs2z : s₂.2.2.2 = s₁.2.2.2 - (τ * σ) • r₂ := rfl
    change s₂.2.2.2 - zStar = (s₁.2.2.2 - zStar) - (τ * σ) • r₂
    rw [hs2z]; abel
  have hnorm_z : (1 / (τ * σ)) * ‖z_e₁‖ ^ 2 - (1 / (τ * σ)) * ‖z_e₂‖ ^ 2 =
      2 * ⟪z_e₁, r₂⟫ - τ * σ * ‖r₂‖ ^ 2 := by
    rw [hz_step, norm_sub_sq_real z_e₁ ((τ * σ) • r₂), norm_smul,
      Real.norm_of_nonneg (mul_pos hτ hσ).le, real_inner_smul_right]
    have hτσ : τ * σ ≠ 0 := (mul_pos hτ hσ).ne'
    field_simp [hτσ]; ring
  have hAx_eq : A x_e₁ = A x_e₂ - A d₂ := by
    rw [← map_sub]; congr 1; dsimp only [x_e₁, x_e₂, d₂]; abel
  have hnorm_Ax : σ * ‖A x_e₁‖ ^ 2 - σ * ‖A x_e₂‖ ^ 2 =
      -2 * σ * ⟪A d₂, A x_e₂⟫ + σ * ‖A d₂‖ ^ 2 := by
    rw [hAx_eq, norm_sub_sq_real, real_inner_comm (A x_e₂) (A d₂)]; ring
  have hS_pol : 2 * ⟪x_e₂, S d₂⟫ = ⟪x_e₂, S x_e₂⟫ - ⟪x_e₁, S x_e₁⟫ + ⟪d₂, S d₂⟫ := by
    have hd : d₂ = x_e₂ - x_e₁ := by dsimp only [d₂, x_e₁, x_e₂]; abel
    rw [hd]; exact inner_selfAdjoint_polar hS_sa x_e₂ x_e₁
  have hmono_exp : 0 ≤ -⟪z_e₁, A x_e₂⟫ + ⟪z_e₁, r₂⟫ + σ * ⟪r₂, A x_e₂⟫ - σ * ‖r₂‖ ^ 2 -
      σ * ⟪A d₂, A x_e₂⟫ + σ * ⟪A d₂, r₂⟫ := by
    rw [real_inner_self_eq_norm_sq] at hmono; linarith only [hmono]
  have hr2_alg : (2 - τ) * σ * ‖r₂‖ ^ 2 = 2 * (σ * ‖r₂‖ ^ 2) - τ * σ * ‖r₂‖ ^ 2 := by ring
  have hmaster : 2 * ⟪x_e₂, M x_e₂⟫ + ⟪d₂, S d₂⟫ + σ * ‖A d₂‖ ^ 2 +
      (2 - τ) * σ * ‖r₂‖ ^ 2 - 2 * σ * ⟪A d₂, r₂⟫ ≤
      ((1 / (τ * σ)) * ‖z_e₁‖ ^ 2 + σ * ‖A x_e₁‖ ^ 2 + ⟪x_e₁, S x_e₁⟫) -
        ((1 / (τ * σ)) * ‖z_e₂‖ ^ 2 + σ * ‖A x_e₂‖ ^ 2 + ⟪x_e₂, S x_e₂⟫) := by
    linarith only [hmono_exp, hx_ip, hnorm_z, hnorm_Ax, hS_pol, hr2_alg]
  have hdiff : M d₂ + S d₂ - S d₁ = A.adjoint (-(σ • r₂) + ((1 - τ) * σ) • r₁) := by
    have hz1 : s₀.2.2.2 - σ • r₁ = s₁.2.2.2 + ((τ - 1) * σ) • r₁ := by
      have hs1z : s₁.2.2.2 = s₀.2.2.2 - (τ * σ) • r₁ := rfl
      rw [hs1z]; module
    have h1 : M d₂ = M x₂ - M x₁ := map_sub M x₂ x₁
    have h2 : A.adjoint (-(σ • r₂) + ((1 - τ) * σ) • r₁) =
        A.adjoint (s₁.2.2.2 - σ • r₂) - A.adjoint (s₀.2.2.2 - σ • r₁) := by
      rw [← map_sub, hz1]; congr 1; module
    rw [h1, h2, ← hopt2, ← hopt1]; abel
  have hconsec : ⟪d₂, M d₂⟫ + ⟪d₂, S d₂⟫ - ⟪d₂, S d₁⟫ =
      -σ * ⟪A d₂, r₂⟫ + (1 - τ) * σ * ⟪A d₂, r₁⟫ := by
    have hip := congr_arg (fun v ↦ ⟪d₂, v⟫) hdiff
    rw [inner_sub_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right] at hip
    linarith only [hip]
  have hScauchy : 2 * ⟪d₂, S d₁⟫ ≤ ⟪d₂, S d₂⟫ + ⟪d₁, S d₁⟫ :=
    inner_selfAdjoint_cauchy hS_sa hS_psd d₂ d₁
  have hM_xe₂ : ⟪x_e₂, M x_e₂⟫ =
      ⟪s₂.1 - x₁Star, M₁ (s₂.1 - x₁Star)⟫ + ⟪s₂.2.1 - x₂Star, M₂ (s₂.2.1 - x₂Star)⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [M, WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd,
      zero_apply, add_zero, zero_add]; rfl
  have hM_d₂ : ⟪d₂, M d₂⟫ =
      ⟪s₂.1 - s₁.1, M₁ (s₂.1 - s₁.1)⟫ + ⟪s₂.2.1 - s₁.2.1, M₂ (s₂.2.1 - s₁.2.1)⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [M, WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd,
      zero_apply, add_zero, zero_add]; rfl
  have hΦ₁ : sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar s₀ s₁ =
      (1 / (τ * σ)) * ‖z_e₁‖ ^ 2 + σ * ‖A x_e₁‖ ^ 2 + ⟪x_e₁, S x_e₁⟫ +
        sgsAdmmLyapunovCoeff τ * σ * ‖r₁‖ ^ 2 + ⟪d₁, S d₁⟫ := rfl
  have hΦ₂ : sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar s₁ s₂ =
      (1 / (τ * σ)) * ‖z_e₂‖ ^ 2 + σ * ‖A x_e₂‖ ^ 2 + ⟪x_e₂, S x_e₂⟫ +
        sgsAdmmLyapunovCoeff τ * σ * ‖r₂‖ ^ 2 + ⟪d₂, S d₂⟫ := rfl
  rw [hΦ₁, hΦ₂, ← hM_xe₂, ← hM_d₂]
  change 2 * ⟪x_e₂, M x_e₂⟫ + 2 * ⟪d₂, M d₂⟫ + ⟪d₂, S d₂⟫ +
      min τ (1 + τ - τ ^ 2) * σ * ‖A d₂‖ ^ 2 +
      min 1 ((1 + τ - τ ^ 2) / τ) * σ * ‖r₂‖ ^ 2 ≤ _
  rcases le_or_gt τ 1 with hle | hgt
  · have hcoeff : sgsAdmmLyapunovCoeff τ = 1 - τ := by
      rw [sgsAdmmLyapunovCoeff_def, max_eq_left]
      linarith only [hle, (one_le_inv₀ hτ).mpr hle]
    have hmin1 : min τ (1 + τ - τ ^ 2) = τ := min_eq_left (by nlinarith only [hτ, hle])
    have hmin2 : min 1 ((1 + τ - τ ^ 2) / τ) = 1 :=
      min_eq_left ((le_div_iff₀ hτ).mpr (by nlinarith only [hτ, hle]))
    have hyoung : 2 * ⟪A d₂, r₁⟫ ≤ ‖A d₂‖ ^ 2 + ‖r₁‖ ^ 2 := by
      have h0 : 0 ≤ ‖A d₂ - r₁‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at h0; linarith only [h0]
    have hmul : (1 - τ) * σ * (2 * ⟪A d₂, r₁⟫) ≤ (1 - τ) * σ * (‖A d₂‖ ^ 2 + ‖r₁‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hyoung (mul_nonneg (sub_nonneg.mpr hle) hσ.le)
    have ha1 : (1 - τ) * σ * (2 * ⟪A d₂, r₁⟫) = 2 * ((1 - τ) * σ * ⟪A d₂, r₁⟫) := by ring
    have ha2 : (1 - τ) * σ * (‖A d₂‖ ^ 2 + ‖r₁‖ ^ 2) =
        (1 - τ) * σ * ‖A d₂‖ ^ 2 + (1 - τ) * σ * ‖r₁‖ ^ 2 := by ring
    have ha3 : (1 - τ) * σ * ‖A d₂‖ ^ 2 + τ * σ * ‖A d₂‖ ^ 2 = σ * ‖A d₂‖ ^ 2 := by ring
    have ha4 : (2 - τ) * σ * ‖r₂‖ ^ 2 = (1 - τ) * σ * ‖r₂‖ ^ 2 + 1 * σ * ‖r₂‖ ^ 2 := by ring
    rw [hcoeff, hmin1, hmin2]
    linarith only [hmaster, hconsec, hScauchy, hmul, ha1, ha2, ha3, ha4]
  · have hcoeff : sgsAdmmLyapunovCoeff τ = 1 - τ⁻¹ := by
      rw [sgsAdmmLyapunovCoeff_def, max_eq_right]
      linarith only [hgt, inv_le_one_of_one_le₀ hgt.le]
    have hmin1 : min τ (1 + τ - τ ^ 2) = 1 + τ - τ ^ 2 := min_eq_right (by nlinarith only [hgt])
    have hmin2 : min 1 ((1 + τ - τ ^ 2) / τ) = (1 + τ - τ ^ 2) / τ :=
      min_eq_right ((div_le_iff₀ hτ).mpr (by nlinarith only [hgt]))
    have hyoung : 0 ≤ τ * ‖A d₂‖ ^ 2 + 2 * ⟪A d₂, r₁⟫ + τ⁻¹ * ‖r₁‖ ^ 2 := by
      have h0 : 0 ≤ ‖τ • A d₂ + r₁‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ.le, real_inner_smul_left] at h0
      have hdiv : 0 ≤ τ⁻¹ * (τ ^ 2 * ‖A d₂‖ ^ 2 + 2 * (τ * ⟪A d₂, r₁⟫) + ‖r₁‖ ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hτ.le) (by linarith only [h0])
      have heq : τ⁻¹ * (τ ^ 2 * ‖A d₂‖ ^ 2 + 2 * (τ * ⟪A d₂, r₁⟫) + ‖r₁‖ ^ 2) =
          τ * ‖A d₂‖ ^ 2 + 2 * ⟪A d₂, r₁⟫ + τ⁻¹ * ‖r₁‖ ^ 2 := by field_simp [hτ.ne']
      linarith only [hdiv, heq]
    have hmul : 0 ≤ (τ - 1) * σ * (τ * ‖A d₂‖ ^ 2 + 2 * ⟪A d₂, r₁⟫ + τ⁻¹ * ‖r₁‖ ^ 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hgt.le) hσ.le) hyoung
    have halg1 : (τ - 1) * σ * (τ⁻¹ * ‖r₁‖ ^ 2) = (1 - τ⁻¹) * σ * ‖r₁‖ ^ 2 := by
      field_simp [hτ.ne']
    have halg2 : ((1 + τ - τ ^ 2) / τ + (1 - τ⁻¹)) * σ * ‖r₂‖ ^ 2 = (2 - τ) * σ * ‖r₂‖ ^ 2 := by
      field_simp [hτ.ne']; ring
    have halg3 : (τ - 1) * σ * (τ * ‖A d₂‖ ^ 2) + (1 + τ - τ ^ 2) * σ * ‖A d₂‖ ^ 2 =
        σ * ‖A d₂‖ ^ 2 := by ring
    have halg4 : (τ - 1) * σ * (2 * ⟪A d₂, r₁⟫) = -(2 * ((1 - τ) * σ * ⟪A d₂, r₁⟫)) := by ring
    rw [hcoeff, hmin1, hmin2]
    linarith only [hmaster, hconsec, hScauchy, hmul, halg1, halg2, halg3, halg4]

/-- Along `sGS-ADMM` iterates with `τ ∈ (0, (1 + √5) / 2)`, the Lyapunov sequence
`k ↦ sgsAdmmLyapunov ... (iter k) (iter (k + 1))` is antitone. -/
theorem antitone_sgsAdmmLyapunov_iter {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ τ : ℝ}
    (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫)
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hσ : 0 < σ) (hτ₀ : 0 < τ)
    (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    (hQ₁₁ : IsSPD (M₁ + σ • (A₁.adjoint.comp A₁)))
    (hQ₂₂ : IsSPD (M₂ + σ • (A₂.adjoint.comp A₂)))
    {x₁Star : X₁} {x₂Star : X₂} {yStar zStar : Y}
    (hkkt : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar)
    (s₀ : X₁ × X₂ × Y × Y) :
    Antitone fun k ↦
      sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁Star x₂Star zStar
        (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k)
        (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := sgsAdmmLyapunov_step_ineq hg hconv hlsc hσ hτ₀ hQ₁₁ hQ₂₂ hkkt
    (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k)
  simp only [← sgsAdmmIter_succ] at hstep
  have hgold := golden_quad_pos hτ₀ hτ₁
  have h1 : 0 ≤ min τ (1 + τ - τ ^ 2) := le_min hτ₀.le hgold.le
  have h2 : 0 ≤ min 1 ((1 + τ - τ ^ 2) / τ) := le_min zero_le_one (div_nonneg hgold.le hτ₀.le)
  have hS := inner_sgsProxOp_nonneg hQ₁₁ (σ • (A₁.adjoint.comp A₂))
    (WithLp.toLp 2 ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).1 -
        (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)).1,
      (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).2.1 -
        (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)).2.1))
  have h3 : 0 ≤ min τ (1 + τ - τ ^ 2) * σ *
      ‖A₁ ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).1 -
          (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)).1) +
        A₂ ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).2.1 -
          (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)).2.1)‖ ^ 2 := by positivity
  have h4 : 0 ≤ min 1 ((1 + τ - τ ^ 2) / τ) * σ *
      ‖A₁ (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).1 +
        A₂ (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).2.1 -
        (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).2.2.1‖ ^ 2 := by positivity
  linarith [hM₁_psd ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).1 - x₁Star),
    hM₂_psd ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).2.1 - x₂Star),
    hM₁_psd ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).1 -
      (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)).1),
    hM₂_psd ((sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 2)).2.1 -
      (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ (k + 1)).2.1)]

private lemma tendsto_zero_of_sq_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    {u : ℕ → H} (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k ↦ √(‖u k‖ ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

/-- Full convergence of multi-block symmetric Gauss–Seidel ADMM for golden-ratio dual step sizes
`τ ∈ (0, (1 + √5) / 2)`: whenever the KKT solution set is nonempty, the entire primal–dual
iterate sequence converges to a KKT point `(x₁*, x₂*, y*, z*)` such that `(x₁*, x₂*, y*)` is a
global optimal solution of the primal problem and `z*` is a global optimal solution of the
Lagrangian dual problem. -/
theorem tendsto_sgsAdmmIter {M₁ : X₁ →L[ℝ] X₁} {M₂ : X₂ →L[ℝ] X₂} {b₁ : X₁} {b₂ : X₂}
    (c₁ c₂ : ℝ) {A₁ : X₁ →L[ℝ] Y} {A₂ : X₂ →L[ℝ] Y} {g : Y → EReal} {σ τ : ℝ}
    (hM₁ : IsSelfAdjoint M₁) (hM₁_psd : ∀ u, 0 ≤ ⟪u, M₁ u⟫)
    (hM₂ : IsSelfAdjoint M₂) (hM₂_psd : ∀ u, 0 ≤ ⟪u, M₂ u⟫)
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hσ : 0 < σ) (hτ₀ : 0 < τ)
    (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    (hQ₁₁ : IsSPD (M₁ + σ • (A₁.adjoint.comp A₁)))
    (hQ₂₂ : IsSPD (M₂ + σ • (A₂.adjoint.comp A₂)))
    (hkkt_ne : ∃ x₁Star x₂Star yStar zStar,
      IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar)
    (s₀ : X₁ × X₂ × Y × Y) :
    ∃ x₁Star x₂Star yStar zStar,
      IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar ∧
      (∀ x₁' x₂' y', A₁ x₁' + A₂ x₂' - y' = 0 →
        sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁Star x₂Star yStar ≤
          sgsAdmmPrimalObj M₁ M₂ b₁ b₂ c₁ c₂ g x₁' x₂' y') ∧
      (∀ z', sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g z' ≤
        sgsAdmmDualObj M₁ M₂ b₁ b₂ c₁ c₂ A₁ A₂ g zStar) ∧
      Tendsto (fun k ↦
        let s := sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k
        (s.1, s.2.1, s.2.2.1)) atTop (𝓝 (x₁Star, x₂Star, yStar)) ∧
      Tendsto (fun k ↦ (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k).2.2.2) atTop (𝓝 zStar) := by
  obtain ⟨x₁₀, x₂₀, y₀, z₀, hkkt₀⟩ := hkkt_ne
  let iter := sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀
  have hiter : ∀ k, iter (k + 1) = sgsAdmmStep M₁ M₂ b₁ b₂ A₁ A₂ g σ τ (iter k) := fun k ↦
    sgsAdmmIter_succ M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k
  let Q₁₁ := M₁ + σ • (A₁.adjoint.comp A₁)
  let Q₁₂ := σ • (A₁.adjoint.comp A₂)
  let Q₂₂ := M₂ + σ • (A₂.adjoint.comp A₂)
  let S := sgsProxOp Q₁₁ Q₁₂
  let A := jointOp A₁ A₂
  let M := blockOp M₁ 0 0 M₂
  let xOf : ℕ → WithLp 2 (X₁ × X₂) := fun k ↦ WithLp.toLp 2 ((iter k).1, (iter k).2.1)
  let dOf : ℕ → WithLp 2 (X₁ × X₂) := fun k ↦ xOf (k + 1) - xOf k
  let rOf : ℕ → Y := fun k ↦ A (xOf k) - (iter k).2.2.1
  have hgold := golden_quad_pos hτ₀ hτ₁
  let cA : ℝ := min τ (1 + τ - τ ^ 2) * σ
  let cR : ℝ := min 1 ((1 + τ - τ ^ 2) / τ) * σ
  have hcA : 0 < cA := mul_pos (lt_min hτ₀ hgold) hσ
  have hcR : 0 < cR := mul_pos (lt_min zero_lt_one (div_pos hgold hτ₀)) hσ
  obtain ⟨cQS, hcQS, hcoerc⟩ := exists_coercive_blockQuadOp_add_sgsProxOp hQ₁₁ Q₁₂ hQ₂₂
  let φAt : X₁ → X₂ → Y → ℕ → ℝ := fun x₁' x₂' z' k ↦
    sgsAdmmLyapunov M₁ A₁ A₂ σ τ x₁' x₂' z' (iter k) (iter (k + 1))
  have hφ_nonneg : ∀ x₁' x₂' z' k, 0 ≤ φAt x₁' x₂' z' k := fun x₁' x₂' z' k ↦
    sgsAdmmLyapunov_nonneg hσ hτ₀ hQ₁₁ x₁' x₂' z' (iter k) (iter (k + 1))
  have hφ_anti₀ : Antitone (φAt x₁₀ x₂₀ z₀) :=
    antitone_sgsAdmmLyapunov_iter hM₁_psd hM₂_psd hg hconv hlsc hσ hτ₀ hτ₁ hQ₁₁ hQ₂₂ hkkt₀ s₀
  have hφ_diff₀ : Tendsto (fun k ↦ φAt x₁₀ x₂₀ z₀ k - φAt x₁₀ x₂₀ z₀ (k + 1)) atTop (𝓝 0) := by
    have hconvL := tendsto_atTop_ciInf hφ_anti₀ ⟨0, by rintro _ ⟨k, rfl⟩; exact hφ_nonneg _ _ _ k⟩
    simpa only [sub_self] using hconvL.sub ((tendsto_add_atTop_iff_nat 1).mpr hconvL)
  have hstep₀ : ∀ k,
      2 * (⟪(iter (k + 2)).1 - x₁₀, M₁ ((iter (k + 2)).1 - x₁₀)⟫ +
          ⟪(iter (k + 2)).2.1 - x₂₀, M₂ ((iter (k + 2)).2.1 - x₂₀)⟫) +
        2 * (⟪(iter (k + 2)).1 - (iter (k + 1)).1, M₁ ((iter (k + 2)).1 - (iter (k + 1)).1)⟫ +
          ⟪(iter (k + 2)).2.1 - (iter (k + 1)).2.1, M₂ ((iter (k + 2)).2.1 - (iter (k + 1)).2.1)⟫) +
        ⟪dOf (k + 1), S (dOf (k + 1))⟫ +
        cA * ‖A (dOf (k + 1))‖ ^ 2 + cR * ‖rOf (k + 2)‖ ^ 2 ≤
        φAt x₁₀ x₂₀ z₀ k - φAt x₁₀ x₂₀ z₀ (k + 1) := fun k ↦ by
    have h := sgsAdmmLyapunov_step_ineq hg hconv hlsc hσ hτ₀ hQ₁₁ hQ₂₂ hkkt₀ (iter k)
    dsimp only at h; rw [← hiter k, ← hiter (k + 1)] at h; exact h
  have hS_nn : ∀ k, 0 ≤ ⟪dOf (k + 1), S (dOf (k + 1))⟫ := fun k ↦
    inner_sgsProxOp_nonneg hQ₁₁ Q₁₂ (dOf (k + 1))
  have hr_sq_zero : Tendsto (fun k ↦ ‖rOf (k + 2)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hφ_diff₀.const_mul cR⁻¹)
    rw [← div_eq_inv_mul, le_div_iff₀ hcR]
    linarith only [hstep₀ k, hM₁_psd ((iter (k + 2)).1 - x₁₀), hM₂_psd ((iter (k + 2)).2.1 - x₂₀),
      hM₁_psd ((iter (k + 2)).1 - (iter (k + 1)).1),
      hM₂_psd ((iter (k + 2)).2.1 - (iter (k + 1)).2.1),
      hS_nn k, mul_nonneg hcA.le (sq_nonneg ‖A (dOf (k + 1))‖)]
  have hr_zero := tendsto_zero_of_sq_tendsto_zero hr_sq_zero
  have hd_sq_zero : Tendsto (fun k ↦ ‖dOf (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    let C : ℝ := max 1 (σ / cA); have hC1 : 1 ≤ C := le_max_left _ _
    have hC2 : σ ≤ C * cA := (div_le_iff₀ hcA).mp (le_max_right _ _)
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hφ_diff₀.const_mul (C / cQS))
    have h1 := hM₁_psd ((iter (k + 2)).1 - x₁₀); have h2 := hM₂_psd ((iter (k + 2)).2.1 - x₂₀)
    have h3 := hM₁_psd ((iter (k + 2)).1 - (iter (k + 1)).1)
    have h4 := hM₂_psd ((iter (k + 2)).2.1 - (iter (k + 1)).2.1)
    have h6 : 0 ≤ cA * ‖A (dOf (k + 1))‖ ^ 2 := by positivity
    have h7 : 0 ≤ cR * ‖rOf (k + 2)‖ ^ 2 := by positivity
    have hQSd : ⟪dOf (k + 1), (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + S) (dOf (k + 1))⟫ =
        (⟪(iter (k + 2)).1 - (iter (k + 1)).1, M₁ ((iter (k + 2)).1 - (iter (k + 1)).1)⟫ +
          ⟪(iter (k + 2)).2.1 - (iter (k + 1)).2.1, M₂ ((iter (k + 2)).2.1 - (iter (k + 1)).2.1)⟫) +
          σ * ‖A (dOf (k + 1))‖ ^ 2 + ⟪dOf (k + 1), S (dOf (k + 1))⟫ :=
      inner_blockQuadOp_add_sgsProxOp_split M₁ M₂ A₁ A₂ σ (dOf (k + 1))
    have hA_le : σ * ‖A (dOf (k + 1))‖ ^ 2 ≤ C * (cA * ‖A (dOf (k + 1))‖ ^ 2) := by
      nlinarith only [hC2, sq_nonneg ‖A (dOf (k + 1))‖]
    have hdiff_nn : 0 ≤ φAt x₁₀ x₂₀ z₀ k - φAt x₁₀ x₂₀ z₀ (k + 1) := by
      linarith only [hstep₀ k, h1, h2, h3, h4, hS_nn k, h6, h7]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcQS]
    nlinarith only [hstep₀ k, h1, h2, h3, h4, hS_nn k, h6, h7, hC1, hA_le, hdiff_nn,
      hcoerc (dOf (k + 1)), hQSd]
  have hd_zero : Tendsto (fun k ↦ dOf (k + 1)) atTop (𝓝 0) :=
    tendsto_zero_of_sq_tendsto_zero hd_sq_zero
  let x₀Lp : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (x₁₀, x₂₀)
  have hbdd_iter : ∃ R : ℝ, ∀ k, iter (k + 2) ∈ Metric.closedBall (0 : X₁ × X₂ × Y × Y) R := by
    let B : ℝ := φAt x₁₀ x₂₀ z₀ 0; let Rx : ℝ := √((3 / 2) * B / cQS) + ‖x₀Lp‖
    let Rz : ℝ := √(τ * σ * B) + ‖z₀‖; let Rr : ℝ := √(B / cR); let Ry : ℝ := ‖A‖ * Rx + Rr
    refine ⟨max Rx (max Rx (max Ry Rz)), fun k ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hφk : φAt x₁₀ x₂₀ z₀ (k + 1) ≤ B := hφ_anti₀ (Nat.zero_le _)
    have hφk0 : φAt x₁₀ x₂₀ z₀ k ≤ B := hφ_anti₀ (Nat.zero_le _)
    have h3 := hM₁_psd ((iter (k + 2)).1 - (iter (k + 1)).1)
    have h4 := hM₂_psd ((iter (k + 2)).2.1 - (iter (k + 1)).2.1)
    have h6 : 0 ≤ cA * ‖A (dOf (k + 1))‖ ^ 2 := by positivity
    have h7 : 0 ≤ cR * ‖rOf (k + 2)‖ ^ 2 := by positivity
    have hM_le : ⟪(iter (k + 2)).1 - x₁₀, M₁ ((iter (k + 2)).1 - x₁₀)⟫ +
        ⟪(iter (k + 2)).2.1 - x₂₀, M₂ ((iter (k + 2)).2.1 - x₂₀)⟫ ≤ B / 2 := by
      linarith only [hstep₀ k, hφk0, h3, h4, hS_nn k, h6, h7, hφ_nonneg x₁₀ x₂₀ z₀ (k + 1)]
    have hφ_split : (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - z₀‖ ^ 2 +
        σ * ‖A (xOf (k + 2) - x₀Lp)‖ ^ 2 + ⟪xOf (k + 2) - x₀Lp, S (xOf (k + 2) - x₀Lp)⟫ ≤ B := by
      have hdef : φAt x₁₀ x₂₀ z₀ (k + 1) =
          (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - z₀‖ ^ 2 +
          σ * ‖A (xOf (k + 2) - x₀Lp)‖ ^ 2 + ⟪xOf (k + 2) - x₀Lp, S (xOf (k + 2) - x₀Lp)⟫ +
          sgsAdmmLyapunovCoeff τ * σ * ‖rOf (k + 2)‖ ^ 2 + ⟪dOf (k + 1), S (dOf (k + 1))⟫ := rfl
      have hrc : 0 ≤ sgsAdmmLyapunovCoeff τ * σ * ‖rOf (k + 2)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (sgsAdmmLyapunovCoeff_nonneg τ) hσ.le) (sq_nonneg _)
      linarith only [hφk, hdef, hrc, hS_nn k]
    have hx_norm : ‖xOf (k + 2)‖ ≤ Rx := by
      have hQS : ⟪xOf (k + 2) - x₀Lp, (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + S) (xOf (k + 2) - x₀Lp)⟫ =
          (⟪(iter (k + 2)).1 - x₁₀, M₁ ((iter (k + 2)).1 - x₁₀)⟫ +
            ⟪(iter (k + 2)).2.1 - x₂₀, M₂ ((iter (k + 2)).2.1 - x₂₀)⟫) +
          σ * ‖A (xOf (k + 2) - x₀Lp)‖ ^ 2 + ⟪xOf (k + 2) - x₀Lp, S (xOf (k + 2) - x₀Lp)⟫ :=
        inner_blockQuadOp_add_sgsProxOp_split M₁ M₂ A₁ A₂ σ (xOf (k + 2) - x₀Lp)
      have hz_nn : 0 ≤ (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - z₀‖ ^ 2 := by positivity
      have hsq : ‖xOf (k + 2) - x₀Lp‖ ^ 2 ≤ (3 / 2) * B / cQS := by
        rw [le_div_iff₀ hcQS]
        linarith only [hcoerc (xOf (k + 2) - x₀Lp), hQS, hM_le, hφ_split, hz_nn]
      linarith only [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add (xOf (k + 2)) x₀Lp]
    have hz_norm : ‖(iter (k + 2)).2.2.2‖ ≤ Rz := by
      have hA_nn : 0 ≤ σ * ‖A (xOf (k + 2) - x₀Lp)‖ ^ 2 := by positivity
      have hS_nn₀ := inner_sgsProxOp_nonneg hQ₁₁ Q₁₂ (xOf (k + 2) - x₀Lp)
      have hsq : ‖(iter (k + 2)).2.2.2 - z₀‖ ^ 2 ≤ τ * σ * B := by
        have hle : (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - z₀‖ ^ 2 ≤ B := by
          linarith only [hφ_split, hA_nn, hS_nn₀]
        rw [one_div, inv_mul_le_iff₀ (mul_pos hτ₀ hσ)] at hle; linarith only [hle]
      linarith only [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add (iter (k + 2)).2.2.2 z₀]
    have hr_norm : ‖rOf (k + 2)‖ ≤ Rr := by
      have hsq : ‖rOf (k + 2)‖ ^ 2 ≤ B / cR := by
        rw [le_div_iff₀ hcR]
        linarith only [hstep₀ k, hφk0, hM₁_psd ((iter (k + 2)).1 - x₁₀),
          hM₂_psd ((iter (k + 2)).2.1 - x₂₀), h3, h4, hS_nn k, h6, hφ_nonneg x₁₀ x₂₀ z₀ (k + 1)]
      exact Real.le_sqrt_of_sq_le hsq
    have hy_norm : ‖(iter (k + 2)).2.2.1‖ ≤ Ry := by
      have hy_eq : (iter (k + 2)).2.2.1 = A (xOf (k + 2)) - rOf (k + 2) := by dsimp only [rOf]; abel
      rw [hy_eq]
      calc ‖A (xOf (k + 2)) - rOf (k + 2)‖
          ≤ ‖A (xOf (k + 2))‖ + ‖rOf (k + 2)‖ := norm_sub_le _ _
        _ ≤ ‖A‖ * ‖xOf (k + 2)‖ + Rr := add_le_add (A.le_opNorm _) hr_norm
        _ ≤ ‖A‖ * Rx + Rr := by gcongr
    have hsq_x : ‖xOf (k + 2)‖ ^ 2 = ‖(iter (k + 2)).1‖ ^ 2 + ‖(iter (k + 2)).2.1‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (xOf (k + 2))
    have hx₁_norm : ‖(iter (k + 2)).1‖ ≤ Rx := by
      nlinarith only [hsq_x, hx_norm, sq_nonneg ‖(iter (k + 2)).2.1‖,
        norm_nonneg (iter (k + 2)).1, norm_nonneg (xOf (k + 2))]
    have hx₂_norm : ‖(iter (k + 2)).2.1‖ ≤ Rx := by
      nlinarith only [hsq_x, hx_norm, sq_nonneg ‖(iter (k + 2)).1‖,
        norm_nonneg (iter (k + 2)).2.1, norm_nonneg (xOf (k + 2))]
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨hx₁_norm.trans (le_max_left _ _),
      hx₂_norm.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hy_norm.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      hz_norm.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  obtain ⟨R, hR⟩ := hbdd_iter
  obtain ⟨⟨x₁Star, x₂Star, yStar, zStar⟩, _, κ, hκ_mono, hsub⟩ :=
    (isCompact_closedBall (0 : X₁ × X₂ × Y × Y) R).tendsto_subseq hR
  let xStar : WithLp 2 (X₁ × X₂) := WithLp.toLp 2 (x₁Star, x₂Star)
  have hsub_x₁ : Tendsto (fun j ↦ (iter (κ j + 2)).1) atTop (𝓝 x₁Star) :=
    continuous_fst.continuousAt.tendsto.comp hsub
  have hsub_x₂ : Tendsto (fun j ↦ (iter (κ j + 2)).2.1) atTop (𝓝 x₂Star) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hsub_y : Tendsto (fun j ↦ (iter (κ j + 2)).2.2.1) atTop (𝓝 yStar) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hsub
  have hsub_z : Tendsto (fun j ↦ (iter (κ j + 2)).2.2.2) atTop (𝓝 zStar) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hsub
  have hsub_x : Tendsto (fun j ↦ xOf (κ j + 2)) atTop (𝓝 xStar) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂).symm.continuous.continuousAt.tendsto.comp
      (hsub_x₁.prodMk_nhds hsub_x₂)
  have hsub_r : Tendsto (fun j ↦ rOf (κ j + 2)) atTop (𝓝 0) :=
    hr_zero.comp hκ_mono.tendsto_atTop
  have hsub_d : Tendsto (fun j ↦ dOf (κ j + 1)) atTop (𝓝 0) :=
    hd_zero.comp hκ_mono.tendsto_atTop
  have hkktStar : IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar := by
    have hfeas : A₁ x₁Star + A₂ x₂Star - yStar = 0 := by
      have h1 : Tendsto (fun j ↦ rOf (κ j + 2)) atTop (𝓝 (A xStar - yStar)) :=
        ((A.continuous.tendsto xStar).comp hsub_x).sub hsub_y
      exact tendsto_nhds_unique h1 hsub_r
    have hsub_z1 : Tendsto (fun j ↦ (iter (κ j + 1)).2.2.2) atTop (𝓝 zStar) := by
      have heq : ∀ j, (iter (κ j + 1)).2.2.2 = (iter (κ j + 2)).2.2.2 + (τ * σ) • rOf (κ j + 2) :=
        fun j ↦ by
          have hz2 : (iter (κ j + 2)).2.2.2 =
              (iter (κ j + 1)).2.2.2 - (τ * σ) • rOf (κ j + 2) := by
            have hst := hiter (κ j + 1)
            change (iter (κ j + 2)).2.2.2 =
              (iter (κ j + 1)).2.2.2 - (τ * σ) • (A (xOf (κ j + 2)) - (iter (κ j + 2)).2.2.1)
            dsimp only [xOf]
            rw [show κ j + 2 = (κ j + 1) + 1 from rfl, hst]; rfl
          rw [hz2]; abel
      simp_rw [heq]
      simpa only [smul_zero, add_zero] using hsub_z.add (hsub_r.const_smul (τ * σ))
    have hsub_x1 : Tendsto (fun j ↦ xOf (κ j + 1)) atTop (𝓝 xStar) := by
      have heq : ∀ j, xOf (κ j + 1) = xOf (κ j + 2) - dOf (κ j + 1) := fun j ↦ by
        dsimp only [dOf]; abel
      simp_rw [heq]; simpa only [sub_zero] using hsub_x.sub hsub_d
    have hMx : M xStar - WithLp.toLp 2 (b₁, b₂) = A.adjoint zStar := by
      have hL : Tendsto (fun j ↦ M (xOf (κ j + 2)) - WithLp.toLp 2 (b₁, b₂) + S (dOf (κ j + 1)))
          atTop (𝓝 (M xStar - WithLp.toLp 2 (b₁, b₂))) := by
        have h1 : Tendsto (fun j ↦ M (xOf (κ j + 2))) atTop (𝓝 (M xStar)) :=
          (M.continuous.tendsto xStar).comp hsub_x
        have h2 : Tendsto (fun j ↦ S (dOf (κ j + 1))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, map_zero] using (S.continuous.tendsto 0).comp hsub_d
        simpa only [add_zero] using (h1.sub tendsto_const_nhds).add h2
      have hR' : Tendsto (fun j ↦ A.adjoint ((iter (κ j + 1)).2.2.2 - σ • rOf (κ j + 2)))
          atTop (𝓝 (A.adjoint zStar)) := by
        have harg : Tendsto (fun j ↦ (iter (κ j + 1)).2.2.2 - σ • rOf (κ j + 2)) atTop (𝓝 zStar) :=
          by simpa only [smul_zero, sub_zero] using hsub_z1.sub (hsub_r.const_smul σ)
        exact (A.adjoint.continuous.tendsto zStar).comp harg
      have heq : ∀ j, M (xOf (κ j + 2)) - WithLp.toLp 2 (b₁, b₂) + S (dOf (κ j + 1)) =
          A.adjoint ((iter (κ j + 1)).2.2.2 - σ • rOf (κ j + 2)) := fun j ↦ by
        have h := stepX_optimality (g := g) (τ := τ) (b₁ := b₁) (b₂ := b₂)
          hQ₁₁ hQ₂₂ (iter (κ j + 1))
        dsimp only at h
        rw [← hiter (κ j + 1)] at h
        exact h
      exact tendsto_nhds_unique hL (by simpa only [heq] using hR')
    have hk1 : M₁ x₁Star - b₁ - A₁.adjoint zStar = 0 := by
      have h := congr_arg (fun u ↦ u.fst) hMx
      rw [adjoint_jointOp_apply] at h
      simp only [M, xStar, WithLp.sub_fst, blockOp_apply_fst, WithLp.toLp_fst, zero_apply,
        add_zero] at h
      exact sub_eq_zero.mpr h
    have hk2 : M₂ x₂Star - b₂ - A₂.adjoint zStar = 0 := by
      have h := congr_arg (fun u ↦ u.snd) hMx
      rw [adjoint_jointOp_apply] at h
      simp only [M, xStar, WithLp.sub_snd, blockOp_apply_snd, WithLp.toLp_snd, zero_apply,
        zero_add] at h
      exact sub_eq_zero.mpr h
    have hsubg : -zStar ∈ TauCeti.subdifferential (innerₗ Y) g yStar := by
      have hprox_cont : Continuous (TauCeti.proximalMap g (Real.toNNReal σ⁻¹)) :=
        (TauCeti.lipschitzWith_proximalMap hg hconv hlsc
          (Real.toNNReal_pos.mpr (inv_pos.mpr hσ))).continuous
      have harg : Tendsto (fun j ↦ A (xOf (κ j + 1)) - σ⁻¹ • (iter (κ j + 1)).2.2.2) atTop
          (𝓝 (A xStar - σ⁻¹ • zStar)) :=
        ((A.continuous.tendsto xStar).comp hsub_x1).sub (hsub_z1.const_smul σ⁻¹)
      have hy_lim : Tendsto (fun j ↦ (iter (κ j + 2)).2.2.1) atTop
          (𝓝 (sgsAdmmStepY A₁ A₂ g σ x₁Star x₂Star zStar)) := by
        have hcomp := (hprox_cont.tendsto _).comp harg
        have heq : (fun j ↦ (iter (κ j + 2)).2.2.1) =
            (TauCeti.proximalMap g (Real.toNNReal σ⁻¹) ∘
              fun j ↦ A (xOf (κ j + 1)) - σ⁻¹ • (iter (κ j + 1)).2.2.2) := by
          funext j; rw [hiter (κ j + 1)]; rfl
        rwa [heq]
      have hy_eq : sgsAdmmStepY A₁ A₂ g σ x₁Star x₂Star zStar = yStar :=
        tendsto_nhds_unique hy_lim hsub_y
      have hm := sgsAdmmStepY_mem_subdifferential A₁ A₂ hg hconv hlsc hσ x₁Star x₂Star zStar
      rwa [hy_eq, hfeas, smul_zero, sub_zero] at hm
    exact ⟨hfeas, hk1, hk2, hsubg⟩
  have hφ_antiS : Antitone (φAt x₁Star x₂Star zStar) :=
    antitone_sgsAdmmLyapunov_iter hM₁_psd hM₂_psd hg hconv hlsc hσ hτ₀ hτ₁ hQ₁₁ hQ₂₂ hkktStar s₀
  have hφ_limS : Tendsto (φAt x₁Star x₂Star zStar) atTop (𝓝 (⨅ k, φAt x₁Star x₂Star zStar k)) :=
    tendsto_atTop_ciInf hφ_antiS ⟨0, by rintro _ ⟨k, rfl⟩; exact hφ_nonneg _ _ _ k⟩
  have hφ_sub0 : Tendsto (fun j ↦ φAt x₁Star x₂Star zStar (κ j + 1)) atTop (𝓝 0) := by
    have hsub_xe : Tendsto (fun j ↦ xOf (κ j + 2) - xStar) atTop (𝓝 0) := by
      simpa only [sub_self] using hsub_x.sub (tendsto_const_nhds (x := xStar))
    have hsub_ze : Tendsto (fun j ↦ (iter (κ j + 2)).2.2.2 - zStar) atTop (𝓝 0) := by
      simpa only [sub_self] using hsub_z.sub (tendsto_const_nhds (x := zStar))
    have h1 : Tendsto (fun j ↦ (1 / (τ * σ)) * ‖(iter (κ j + 2)).2.2.2 - zStar‖ ^ 2)
        atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
        (hsub_ze.norm.pow 2).const_mul (1 / (τ * σ))
    have h2 : Tendsto (fun j ↦ σ * ‖A (xOf (κ j + 2) - xStar)‖ ^ 2) atTop (𝓝 0) := by
      have hAe : Tendsto (fun j ↦ A (xOf (κ j + 2) - xStar)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (A.continuous.tendsto 0).comp hsub_xe
      simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using (hAe.norm.pow 2).const_mul σ
    have h3 : Tendsto (fun j ↦ ⟪xOf (κ j + 2) - xStar, S (xOf (κ j + 2) - xStar)⟫)
        atTop (𝓝 0) := by
      have hSe : Tendsto (fun j ↦ S (xOf (κ j + 2) - xStar)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (S.continuous.tendsto 0).comp hsub_xe
      simpa only [inner_zero_right] using hsub_xe.inner hSe
    have h4 : Tendsto (fun j ↦ sgsAdmmLyapunovCoeff τ * σ * ‖rOf (κ j + 2)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
        (hsub_r.norm.pow 2).const_mul (sgsAdmmLyapunovCoeff τ * σ)
    have h5 : Tendsto (fun j ↦ ⟪dOf (κ j + 1), S (dOf (κ j + 1))⟫) atTop (𝓝 0) := by
      have hSd : Tendsto (fun j ↦ S (dOf (κ j + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (S.continuous.tendsto 0).comp hsub_d
      simpa only [inner_zero_right] using hsub_d.inner hSd
    change Tendsto (fun j ↦
      (1 / (τ * σ)) * ‖(iter (κ j + 2)).2.2.2 - zStar‖ ^ 2 +
        σ * ‖A (xOf (κ j + 2) - xStar)‖ ^ 2 +
        ⟪xOf (κ j + 2) - xStar, S (xOf (κ j + 2) - xStar)⟫ +
        sgsAdmmLyapunovCoeff τ * σ * ‖rOf (κ j + 2)‖ ^ 2 +
        ⟪dOf (κ j + 1), S (dOf (κ j + 1))⟫) atTop (𝓝 0)
    simpa only [add_zero] using (((h1.add h2).add h3).add h4).add h5
  have hφ_zeroS : Tendsto (φAt x₁Star x₂Star zStar) atTop (𝓝 0) := by
    have hκ1 : Tendsto (fun j ↦ κ j + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hκ_mono.tendsto_atTop
    have hinf0 : (⨅ k, φAt x₁Star x₂Star zStar k) = 0 :=
      tendsto_nhds_unique (hφ_limS.comp hκ1) hφ_sub0
    rwa [hinf0] at hφ_limS
  have hφ_shift : Tendsto (fun k ↦ φAt x₁Star x₂Star zStar (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hφ_zeroS
  have hφ_diffS : Tendsto (fun k ↦ φAt x₁Star x₂Star zStar k - φAt x₁Star x₂Star zStar (k + 1))
      atTop (𝓝 0) := by simpa only [sub_self] using hφ_zeroS.sub hφ_shift
  have hz_full2 : Tendsto (fun k ↦ (iter (k + 2)).2.2.2) atTop (𝓝 zStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖(iter (k + 2)).2.2.2 - zStar‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hφ_shift.const_mul (τ * σ))
      have hdef : φAt x₁Star x₂Star zStar (k + 1) =
          (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - zStar‖ ^ 2 +
          σ * ‖A (xOf (k + 2) - xStar)‖ ^ 2 + ⟪xOf (k + 2) - xStar, S (xOf (k + 2) - xStar)⟫ +
          sgsAdmmLyapunovCoeff τ * σ * ‖rOf (k + 2)‖ ^ 2 + ⟪dOf (k + 1), S (dOf (k + 1))⟫ := rfl
      have h2 : 0 ≤ σ * ‖A (xOf (k + 2) - xStar)‖ ^ 2 := by positivity
      have h3 : 0 ≤ ⟪xOf (k + 2) - xStar, S (xOf (k + 2) - xStar)⟫ :=
        inner_sgsProxOp_nonneg hQ₁₁ Q₁₂ (xOf (k + 2) - xStar)
      have h4 : 0 ≤ sgsAdmmLyapunovCoeff τ * σ * ‖rOf (k + 2)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (sgsAdmmLyapunovCoeff_nonneg τ) hσ.le) (sq_nonneg _)
      have h5 : 0 ≤ ⟪dOf (k + 1), S (dOf (k + 1))⟫ := inner_sgsProxOp_nonneg hQ₁₁ Q₁₂ (dOf (k + 1))
      have h1 : (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - zStar‖ ^ 2 ≤
          φAt x₁Star x₂Star zStar (k + 1) := by linarith only [hdef, h2, h3, h4, h5]
      rw [one_div, inv_mul_le_iff₀ (mul_pos hτ₀ hσ)] at h1; linarith only [h1]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_sq_tendsto_zero hsq)
  have hx_full2 : Tendsto (fun k ↦ xOf (k + 2)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖xOf (k + 2) - xStar‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [add_zero, mul_zero] using
          ((hφ_diffS.const_mul (1 / 2 : ℝ)).add hφ_shift).const_mul cQS⁻¹)
      have hs : 2 * (⟪(iter (k + 2)).1 - x₁Star, M₁ ((iter (k + 2)).1 - x₁Star)⟫ +
          ⟪(iter (k + 2)).2.1 - x₂Star, M₂ ((iter (k + 2)).2.1 - x₂Star)⟫) ≤
          φAt x₁Star x₂Star zStar k - φAt x₁Star x₂Star zStar (k + 1) := by
        have hst : 2 * (⟪(iter (k + 2)).1 - x₁Star, M₁ ((iter (k + 2)).1 - x₁Star)⟫ +
            ⟪(iter (k + 2)).2.1 - x₂Star, M₂ ((iter (k + 2)).2.1 - x₂Star)⟫) +
          2 * (⟪(iter (k + 2)).1 - (iter (k + 1)).1, M₁ ((iter (k + 2)).1 - (iter (k + 1)).1)⟫ +
            ⟪(iter (k + 2)).2.1 - (iter (k + 1)).2.1,
              M₂ ((iter (k + 2)).2.1 - (iter (k + 1)).2.1)⟫) +
          ⟪dOf (k + 1), S (dOf (k + 1))⟫ + cA * ‖A (dOf (k + 1))‖ ^ 2 + cR * ‖rOf (k + 2)‖ ^ 2 ≤
          φAt x₁Star x₂Star zStar k - φAt x₁Star x₂Star zStar (k + 1) := by
          have h := sgsAdmmLyapunov_step_ineq hg hconv hlsc hσ hτ₀ hQ₁₁ hQ₂₂ hkktStar (iter k)
          dsimp only at h; rw [← hiter k, ← hiter (k + 1)] at h; exact h
        have h3 := hM₁_psd ((iter (k + 2)).1 - (iter (k + 1)).1)
        have h4 := hM₂_psd ((iter (k + 2)).2.1 - (iter (k + 1)).2.1)
        have h5 := inner_sgsProxOp_nonneg hQ₁₁ Q₁₂ (dOf (k + 1))
        have h6 : 0 ≤ cA * ‖A (dOf (k + 1))‖ ^ 2 := by positivity
        have h7 : 0 ≤ cR * ‖rOf (k + 2)‖ ^ 2 := by positivity
        linarith only [hst, h3, h4, h5, h6, h7]
      have hφ_le : σ * ‖A (xOf (k + 2) - xStar)‖ ^ 2 +
          ⟪xOf (k + 2) - xStar, S (xOf (k + 2) - xStar)⟫ ≤ φAt x₁Star x₂Star zStar (k + 1) := by
        have hdef : φAt x₁Star x₂Star zStar (k + 1) =
            (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - zStar‖ ^ 2 +
            σ * ‖A (xOf (k + 2) - xStar)‖ ^ 2 + ⟪xOf (k + 2) - xStar, S (xOf (k + 2) - xStar)⟫ +
            sgsAdmmLyapunovCoeff τ * σ * ‖rOf (k + 2)‖ ^ 2 + ⟪dOf (k + 1), S (dOf (k + 1))⟫ := rfl
        have h1 : 0 ≤ (1 / (τ * σ)) * ‖(iter (k + 2)).2.2.2 - zStar‖ ^ 2 := by positivity
        have h4 : 0 ≤ sgsAdmmLyapunovCoeff τ * σ * ‖rOf (k + 2)‖ ^ 2 :=
          mul_nonneg (mul_nonneg (sgsAdmmLyapunovCoeff_nonneg τ) hσ.le) (sq_nonneg _)
        have h5 := inner_sgsProxOp_nonneg hQ₁₁ Q₁₂ (dOf (k + 1))
        linarith only [hdef, h1, h4, h5]
      have hc := hcoerc (xOf (k + 2) - xStar)
      have hQS : ⟪xOf (k + 2) - xStar, (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + S) (xOf (k + 2) - xStar)⟫ =
          (⟪(iter (k + 2)).1 - x₁Star, M₁ ((iter (k + 2)).1 - x₁Star)⟫ +
            ⟪(iter (k + 2)).2.1 - x₂Star, M₂ ((iter (k + 2)).2.1 - x₂Star)⟫) +
          σ * ‖A (xOf (k + 2) - xStar)‖ ^ 2 + ⟪xOf (k + 2) - xStar, S (xOf (k + 2) - xStar)⟫ :=
        inner_blockQuadOp_add_sgsProxOp_split M₁ M₂ A₁ A₂ σ (xOf (k + 2) - xStar)
      rw [← div_eq_inv_mul, le_div_iff₀ hcQS]
      linarith only [hs, hφ_le, hc, hQS]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_sq_tendsto_zero hsq)
  have hy_full2 : Tendsto (fun k ↦ (iter (k + 2)).2.2.1) atTop (𝓝 yStar) := by
    have heq : ∀ k, (iter (k + 2)).2.2.1 = A (xOf (k + 2)) - rOf (k + 2) := fun k ↦ by
      dsimp only [rOf]; abel
    simp_rw [heq]
    have hAxStar : A xStar = yStar := sub_eq_zero.mp hkktStar.1
    have hAx : Tendsto (fun k ↦ A (xOf (k + 2))) atTop (𝓝 yStar) := by
      simpa only [Function.comp_def, hAxStar] using (A.continuous.tendsto xStar).comp hx_full2
    simpa only [sub_zero] using hAx.sub hr_zero
  have hx₁_full2 : Tendsto (fun k ↦ (iter (k + 2)).1) atTop (𝓝 x₁Star) := by
    simpa only [Function.comp_def, xOf, xStar, WithLp.ofLp_toLp] using
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X₁ X₂)).tendsto xStar |>.comp hx_full2
  have hx₂_full2 : Tendsto (fun k ↦ (iter (k + 2)).2.1) atTop (𝓝 x₂Star) := by
    simpa only [Function.comp_def, xOf, xStar, WithLp.ofLp_toLp] using
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X₁ X₂)).tendsto xStar |>.comp hx_full2
  exact ⟨x₁Star, x₂Star, yStar, zStar, hkktStar,
    fun x₁' x₂' y' hfeas' ↦ hkktStar.primal_optimal c₁ c₂ hM₁ hM₁_psd hM₂ hM₂_psd hfeas',
    fun z' ↦ hkktStar.dual_optimal c₁ c₂ hM₁ hM₁_psd hM₂ hM₂_psd z',
    ((tendsto_add_atTop_iff_nat 2).mp hx₁_full2).prodMk_nhds
      (((tendsto_add_atTop_iff_nat 2).mp hx₂_full2).prodMk_nhds
        ((tendsto_add_atTop_iff_nat 2).mp hy_full2)),
    (tendsto_add_atTop_iff_nat 2).mp hz_full2⟩

end SgsAdmmAlgorithm

/-! ### 2. Domain-authentic `[Nontrivial]` witnesses and sharpness counterexamples -/

section SgsAdmmWitnesses

private lemma isSPD_id_eucl2 :
    IsSPD (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id],
   fun u hu ↦ by simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hu)⟩

private lemma isSPD_two_smul_id_eucl2 :
    IsSPD ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_smul,
        ContinuousLinearMap.adjoint_id],
   fun u hu ↦ by
    rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))⟩

/-- **Positive witness on `EuclideanSpace ℝ (Fin 2)` with golden-ratio step size
`τ = 3 / 2 ∈ (1, (1 + √5) / 2)`**: there exists a nontrivial two-block split problem with
`τ = 3 / 2` whose unique KKT point `(x₁*, x₂*, y*, z*)` has all four components nonzero, and from
`s₀ = 0` the `sGS-ADMM` iterates converge to `(x₁*, x₂*, y*, z*)`. -/
theorem exists_sgsAdmm_goldenRatio_witness_fin2 :
    ∃ (M₁ M₂ A₁ A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (σ τ : ℝ) (x₁Star x₂Star yStar zStar : EuclideanSpace ℝ (Fin 2)),
      1 < τ ∧ τ < (1 + Real.sqrt 5) / 2 ∧ 0 < σ ∧
      x₁Star ≠ 0 ∧ x₂Star ≠ 0 ∧ yStar ≠ 0 ∧ zStar ≠ 0 ∧
      IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar ∧
      Tendsto (fun k ↦
        let s := sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ (0, 0, 0, 0) k
        (s.1, s.2.1, s.2.2.1)) atTop (𝓝 (x₁Star, x₂Star, yStar)) ∧
      Tendsto (fun k ↦ (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ (0, 0, 0, 0) k).2.2.2)
        atTop (𝓝 zStar) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let e : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have he_ne : e ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : E ↦ w 0) h; norm_num [e] at h0
  let g : E → EReal := fun y ↦ (-⟪e, y⟫ : ℝ)
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_add_right, real_inner_smul_right] at hp hq ⊢
    nlinarith
  have hg_lsc : LowerSemicontinuous g :=
    (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  have hsub_e : ∀ y : E, -e ∈ TauCeti.subdifferential (innerₗ E) g y := fun y ↦ by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
    intro w _
    simp only [EReal.toReal_coe, innerₗ_apply_apply, inner_neg_right, inner_sub_left,
      real_inner_comm w e, real_inner_comm y e]; linarith
  have hsub_eq : ∀ y v : E, v ∈ TauCeti.subdifferential (innerₗ E) g y → v = -e := fun y v hv ↦ by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)] at hv
    have h1 := hv (y + (v + e)) (EReal.coe_ne_top _)
    simp only [EReal.toReal_coe, innerₗ_apply_apply, add_sub_cancel_left, inner_add_right] at h1
    have hsq : ‖v + e‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm e v] at *; linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (v + e)]) (norm_nonneg _)))
  have hτ_hi : (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 := by
    have : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hQ : IsSPD (idE + (1 : ℝ) • (idE.adjoint.comp idE)) := by
    have heq : idE + (1 : ℝ) • (idE.adjoint.comp idE) = (2 : ℝ) • idE := by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, one_smul, two_smul]
    rw [heq]; exact isSPD_two_smul_id_eucl2
  have hkkt_e : IsSgsAdmmKKT idE idE 0 0 idE idE g e e ((2 : ℝ) • e) e :=
    ⟨by simp only [idE, ContinuousLinearMap.id_apply, two_smul]; abel,
     by simp [idE, ContinuousLinearMap.adjoint_id],
     by simp [idE, ContinuousLinearMap.adjoint_id], hsub_e _⟩
  obtain ⟨x₁S, x₂S, yS, zS, hkktS, _, _, hlimP, hlimD⟩ :=
    tendsto_sgsAdmmIter (c₁ := 0) (c₂ := 0) isSPD_id_eucl2.1 isSPD_id_eucl2.inner_nonneg
      isSPD_id_eucl2.1 isSPD_id_eucl2.inner_nonneg
      hg_prop hg_conv hg_lsc one_pos (by norm_num) hτ_hi hQ hQ ⟨e, e, (2 : ℝ) • e, e, hkkt_e⟩
      (0, 0, 0, 0)
  have hz_eq : zS = e := neg_inj.mp (hsub_eq yS (-zS) hkktS.2.2.2)
  have hx₁_eq : x₁S = e := ext_inner_left ℝ fun v ↦ by
    have h := congr_arg (fun w : E ↦ ⟪v, w⟫) hkktS.2.1
    simp only [idE, ContinuousLinearMap.id_apply, sub_zero, inner_sub_right, inner_zero_right,
      ContinuousLinearMap.adjoint_inner_right, hz_eq] at h
    exact sub_eq_zero.mp h
  have hx₂_eq : x₂S = e := ext_inner_left ℝ fun v ↦ by
    have h := congr_arg (fun w : E ↦ ⟪v, w⟫) hkktS.2.2.1
    simp only [idE, ContinuousLinearMap.id_apply, sub_zero, inner_sub_right, inner_zero_right,
      ContinuousLinearMap.adjoint_inner_right, hz_eq] at h
    exact sub_eq_zero.mp h
  have hy_eq : yS = (2 : ℝ) • e := by
    have h := hkktS.1; rw [hx₁_eq, hx₂_eq] at h
    have h2 : idE e + idE e = (2 : ℝ) • e := by rw [two_smul]; rfl
    rw [h2] at h; exact (sub_eq_zero.mp h).symm
  refine ⟨idE, idE, idE, idE, 0, 0, g, 1, 3 / 2, x₁S, x₂S, yS, zS, by norm_num, hτ_hi, one_pos,
    by rwa [hx₁_eq], by rwa [hx₂_eq], by rw [hy_eq]; exact smul_ne_zero two_ne_zero he_ne,
    by rwa [hz_eq], hkktS, hlimP, hlimD⟩

/-- **Negative KKT witness on `EuclideanSpace ℝ (Fin 2)`**: the origin `(0, 0, 0, 0)` fails
`IsSgsAdmmKKT` for a linear nonsmooth objective `g(y) = -⟪e, y⟫` with `e ≠ 0`. -/
theorem exists_not_isSgsAdmmKKT_fin2 :
    ∃ (M₁ M₂ A₁ A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (x₁ x₂ y z : EuclideanSpace ℝ (Fin 2)),
      ¬ IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁ x₂ y z := by
  let E := EuclideanSpace ℝ (Fin 2)
  let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let e : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  refine ⟨idE, idE, idE, idE, 0, 0, fun y ↦ (-⟪e, y⟫ : ℝ), 0, 0, 0, 0, fun h ↦ ?_⟩
  have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ E) h.2.2.2 e
  simp only [innerₗ_apply_apply, neg_zero, inner_zero_right, sub_zero,
    EReal.coe_zero, zero_add, real_inner_self_eq_norm_sq] at hle
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  have h0 : (e : E) 0 = 1 := by simp [e]
  have hne : e ≠ 0 := fun he ↦ by rw [he] at h0; norm_num at h0
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- **Singular `Q` with strictly positive definite `Q + S` witness on `EuclideanSpace ℝ (Fin 2)`**:
`blockQuadOp I I I` fails injectivity (`(v, -v) ∈ ker Q`), yet `blockQuadOp I I I + sgsProxOp I I`
is strictly positive definite (`IsSPD`). -/
theorem exists_singular_blockQuadOp_with_spd_sgs :
    ∃ (Q₁₁ Q₁₂ Q₂₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsSPD Q₁₁ ∧ IsSPD Q₂₂ ∧
      ¬ Function.Injective (blockQuadOp Q₁₁ Q₁₂ Q₂₂) ∧
      IsSPD (blockQuadOp Q₁₁ Q₁₂ Q₂₂ + sgsProxOp Q₁₁ Q₁₂) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  refine ⟨idE, idE, idE, isSPD_id_eucl2, isSPD_id_eucl2, ?_,
    isSPD_blockQuadOp_add_sgsProxOp isSPD_id_eucl2 idE isSPD_id_eucl2⟩
  intro hinj
  let v : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : E ↦ w 0) h; norm_num [v] at h0
  have hzero : blockQuadOp idE idE idE (WithLp.toLp 2 (v, -v)) = blockQuadOp idE idE idE 0 := by
    rw [map_zero]; apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp only [WithLp.ofLp_zero, Prod.fst_zero, WithLp.ofLp_fst, blockQuadOp_apply_fst,
        WithLp.toLp_fst, WithLp.toLp_snd, idE, ContinuousLinearMap.id_apply, add_neg_cancel]
    · simp only [WithLp.ofLp_zero, Prod.snd_zero, WithLp.ofLp_snd, blockQuadOp_apply_snd,
        WithLp.toLp_fst, WithLp.toLp_snd, idE, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply, add_neg_cancel]
  exact hv_ne (congr_arg (fun u ↦ (WithLp.ofLp u).1) (hinj hzero))

/-- **Rank-one sharpness witness on `Fin 2`**: when `a + b * (v ⬝ᵥ v) = 0` (`a = 2, b = -1, v = 1`),
the matrix `a • 1 + b • vecMulVec v v` is singular (`¬ IsUnit`). -/
theorem exists_not_isUnit_rankOne_singular_fin2 :
    ∃ (a b : ℝ) (v : Fin 2 → ℝ),
      a ≠ 0 ∧ a + b * (v ⬝ᵥ v) = 0 ∧
      ¬ IsUnit (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • Matrix.vecMulVec v v) := by
  refine ⟨2, -1, (1 : Fin 2 → ℝ), two_ne_zero, by simp [dotProduct], fun hu ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu.exists_left_inv
  have hmul : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-1 : ℝ) • Matrix.vecMulVec (1 : Fin 2 → ℝ) 1) *ᵥ (1 : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h1 : (1 : Fin 2 → ℝ) = 0 := by
    calc (1 : Fin 2 → ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 1 := (Matrix.one_mulVec _).symm
      _ = (N * ((2 : ℝ) • 1 + (-1 : ℝ) • Matrix.vecMulVec 1 1)) *ᵥ 1 := by rw [hN]
      _ = N *ᵥ (((2 : ℝ) • 1 + (-1 : ℝ) • Matrix.vecMulVec 1 1) *ᵥ 1) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = N *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  have := congr_fun h1 0; norm_num at this

/-- **Golden-ratio sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: at `τ = 2 > (1 + √5) / 2`,
every other hypothesis of `tendsto_sgsAdmmIter` holds (including nonempty KKT set), yet the dual
iterate sequence oscillates between `e` and `-e` and fails to converge. -/
theorem exists_sgsAdmm_divergent_tau_two_fin2 :
    ∃ (M₁ M₂ A₁ A₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (σ τ : ℝ) (s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      (1 + Real.sqrt 5) / 2 < τ ∧ 0 < σ ∧
      (∃ x₁Star x₂Star yStar zStar, IsSgsAdmmKKT M₁ M₂ b₁ b₂ A₁ A₂ g x₁Star x₂Star yStar zStar) ∧
      ¬ ∃ zStar, Tendsto (fun k ↦ (sgsAdmmIter M₁ M₂ b₁ b₂ A₁ A₂ g σ τ s₀ k).2.2.2)
        atTop (𝓝 zStar) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let g : E → EReal := fun y ↦ if y = 0 then 0 else ⊤
  let e : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have he_ne : e ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : E ↦ w 0) h; norm_num [e] at h0
  have hτ_gt : (1 + Real.sqrt 5) / 2 < (2 : ℝ) := by
    have : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hg_prop : TauCeti.IsProper g :=
    TauCeti.isProper_iff.mpr ⟨fun y ↦ by dsimp only [g]; split_ifs <;> simp, ⟨0, by simp [g]⟩⟩
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, g] at hp hq ⊢
    by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0
    · simp only [hp0, hq0, ↓reduceIte, EReal.coe_nonneg] at hp hq
      have h0 : (a • p + b • q).1 = 0 := by simp [hp0, hq0]
      simp only [h0, ↓reduceIte, Prod.snd_add, Prod.smul_snd, smul_eq_mul, EReal.coe_nonneg]
      nlinarith
    · simp [hq0] at hq
    · simp [hp0] at hp
    · simp [hp0] at hp
  have hg_lsc : LowerSemicontinuous g := by
    intro y a ha
    by_cases hy : y = 0
    · simp only [hy, g, ↓reduceIte] at ha
      exact Filter.Eventually.of_forall fun w ↦ by
        dsimp only [g]; split_ifs
        · exact ha
        · exact lt_of_lt_of_le ha le_top
    · filter_upwards [isOpen_ne.mem_nhds hy] with w hw
      simp only [g, hw, ↓reduceIte]
      exact lt_top_iff_ne_top.mpr fun htop ↦ not_top_lt (htop ▸ ha)
  have hsub0 : ∀ v : E, v ∈ TauCeti.subdifferential (innerₗ E) g 0 := fun v ↦ by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hg_prop.ne_bot
      (by simp [g])]
    intro w hw; by_cases h0 : w = 0
    · simp [g, h0]
    · simp [g, h0] at hw
  have hkkt0 : IsSgsAdmmKKT (0 : E →L[ℝ] E) 0 0 0 idE idE g 0 0 0 0 :=
    ⟨by simp [idE], by simp [idE], by simp [idE], hsub0 _⟩
  have hprox0 : ∀ v : E, TauCeti.proximalMap g (Real.toNNReal (1 : ℝ)⁻¹) v = 0 := fun v ↦ by
    have h1 : Real.toNNReal (1 : ℝ)⁻¹ = (1 : NNReal) := by simp
    rw [h1]; symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc one_pos,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv one_pos]
    exact hsub0 _
  have hQ_eq : (0 : E →L[ℝ] E) + (1 : ℝ) • (idE.adjoint.comp idE) = idE := by
    rw [zero_add, one_smul, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
  have hspdInv_id : spdInv idE = idE :=
    ContinuousLinearMap.ext fun u ↦
      isSPD_id_eucl2.injective (by simpa [idE] using apply_spdInv isSPD_id_eucl2 u)
  have hstep : ∀ x₁ z : E,
      sgsAdmmStep (0 : E →L[ℝ] E) 0 0 0 idE idE g 1 2 (x₁, 0, 0, z) = (z, 0, 0, -z) := fun x₁ z ↦ by
    rw [sgsAdmmStep_def]; dsimp only
    have hy : sgsAdmmStepY idE idE g 1 x₁ 0 z = 0 := hprox0 _
    rw [hy]
    have hx : sgsAdmmStepX (0 : E →L[ℝ] E) 0 0 0 idE idE 1 0 0 z = WithLp.toLp 2 (z, 0) := by
      rw [sgsAdmmStepX_def, hQ_eq, sgsSweep_def]
      simp only [sgsSweepHat_def, sgsSweepX₂_def, sgsSweepX₁_def, hspdInv_id, idE,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, one_smul,
        ContinuousLinearMap.id_apply, smul_zero, add_zero, zero_add, sub_zero, sub_self]
    rw [hx]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    rw [sgsAdmmStepZ_def]; simp only [idE, ContinuousLinearMap.id_apply, add_zero, sub_zero,
      mul_one, two_smul]; abel
  let it := sgsAdmmIter (0 : E →L[ℝ] E) 0 0 0 idE idE g 1 2 (0, 0, 0, e)
  have hstep_it : ∀ m, it (m + 1) = sgsAdmmStep (0 : E →L[ℝ] E) 0 0 0 idE idE g 1 2 (it m) :=
    fun m ↦ sgsAdmmIter_succ _ _ _ _ _ _ _ _ _ _ m
  have hiter_pair :
      ∀ k, (it (2 * k)).2.1 = 0 ∧ (it (2 * k)).2.2.1 = 0 ∧ (it (2 * k)).2.2.2 = e := by
    intro k; induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hx2, hy0, hz0⟩ := ih
      have hs : it (2 * k) = ((it (2 * k)).1, 0, 0, e) :=
        Prod.ext rfl (Prod.ext hx2 (Prod.ext hy0 hz0))
      have h1 : it (2 * k + 1) = (e, 0, 0, -e) := by rw [hstep_it, hs, hstep]
      have h2 : it (2 * (k + 1)) = (-e, 0, 0, e) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hstep_it, h1, hstep, neg_neg]
      rw [h2]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨0, 0, idE, idE, 0, 0, g, 1, 2, (0, 0, 0, e), hτ_gt, one_pos, ⟨0, 0, 0, 0, hkkt0⟩, ?_⟩
  rintro ⟨zStar, hz⟩
  have heven : Tendsto (fun k ↦ (it (2 * k)).2.2.2) atTop (𝓝 zStar) :=
    hz.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hodd : Tendsto (fun k ↦ (it (2 * k + 1)).2.2.2) atTop (𝓝 zStar) :=
    hz.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hze : zStar = e := tendsto_nhds_unique heven
    (by simp_rw [(hiter_pair _).2.2]; exact tendsto_const_nhds)
  have hzneg : zStar = -e := tendsto_nhds_unique hodd (by
    have hval : ∀ k, (it (2 * k + 1)).2.2.2 = -e := fun k ↦ by
      obtain ⟨hx2, hy0, hz0⟩ := hiter_pair k
      have hs : it (2 * k) = ((it (2 * k)).1, 0, 0, e) :=
        Prod.ext rfl (Prod.ext hx2 (Prod.ext hy0 hz0))
      rw [hstep_it, hs, hstep]
    simp_rw [hval]; exact tendsto_const_nhds)
  have h0 : (2 : ℝ) • e = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hze.symm.trans hzneg)
  exact he_ne ((smul_eq_zero.mp h0).resolve_left two_ne_zero)

end SgsAdmmWitnesses

end Optimization
