/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinHeatProps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chirality Commutation and Symmetry of the Spin Heat Kernel

Building on the uniqueness, `C^∞` regularity, and semigroup properties in `SpinHeatProps.lean`,
this module proves the two symmetry identities of `spinHeatOp C` and `spinHeatKernel C`:

1. **Chirality commutation**: `spinGrading P x (spinHeatOp C t σ x) =`
   `spinHeatOp C t (fun y ↦ spinGrading P y (σ y)) x` and
   `(spinGrading P x).comp (spinHeatKernel C t x y) =`
   `(spinHeatKernel C t x y).comp (spinGrading P y)`.
2. **Symmetry / self-adjointness**: `∫ ⟪spinHeatOp C t σ₁, σ₂⟫_ℝ = ∫ ⟪σ₁, spinHeatOp C t σ₂⟫_ℝ`
   and `spinKernelAdjoint P (spinHeatKernel C t x y) = spinHeatKernel C t y x`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinToFrame_eq_toLp SpinSpace spinGrading
  spinGrading_comp_self spinGrading_adjoint spinLaplacianFun)

section SpinHeatSymmetry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-! ### 1. Chirality grading commutation -/

private theorem spinNorm_spinGrading (P : SpinHermitianPair hD) (x : M) (v : SpinSpace P x) :
    spinNorm P x (spinGrading P x v) = spinNorm P x v := by
  have hsq : spinNorm P x (spinGrading P x v) ^ 2 = spinNorm P x v ^ 2 := by
    rw [spinNorm_sq, spinNorm_sq, spinGrading_adjoint, ← ContinuousLinearMap.comp_apply,
      spinGrading_comp_self, ContinuousLinearMap.id_apply]
  have hnn1 := spinNorm_nonneg P x (spinGrading P x v)
  have hnn2 := spinNorm_nonneg P x v
  nlinarith

/-- **Operator chirality commutation**:
`(fun x ↦ spinGrading P x (spinHeatOp C t σ x)) =`
`spinHeatOp C t (fun y ↦ spinGrading P y (σ y))`. -/
theorem spinGrading_spinHeatOp {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    (fun x ↦ spinGrading P x (spinHeatOp C t σ x)) =
      spinHeatOp C t (fun y ↦ spinGrading P y (σ y)) := by
  let N₀ : ℕ := 2 * (k + 1) + 3
  have hσg : IsSmoothSpinor P 0 (fun y ↦ spinGrading P y (σ y)) :=
    isSmoothSpinor_spinGrading P hσ
  let u : ℝ → Π x : M, SpinSpace P x := fun s x ↦
    spinGrading P x (spinHeatOp C s σ x) - spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x
  have hu_sm : ∀ {s : ℝ}, 0 < s → IsSmoothSpinor P 2 (u s) := fun {s} hs ↦
    isSmoothSpinor_sub
      (isSmoothSpinor_spinGrading P ((isSmoothSpinor_spinHeatOp C hs hσ).of_le (by simp)))
      ((isSmoothSpinor_spinHeatOp C hs hσg).of_le (by simp))
  have hu_pde : ∀ {s : ℝ}, 0 < s → ∀ x : M,
      HasDerivAt (fun τ ↦ u τ x) (-spinLaplacianFun P S (u s) x) s := fun {s} hs x ↦ by
    have h1_base := hasDerivAt_spinHeatOpApprox C (le_refl N₀) hs hσ x
    have h1 := ((spinGrading P x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1_base
    have h1_eq : (fun τ ↦ ((spinGrading P x).restrictScalars ℝ)
          (spinHeatOpApprox C N₀ τ σ x)) =
        fun τ ↦ spinGrading P x (spinHeatOp C τ σ x) :=
      funext fun τ ↦ by rw [← spinHeatOp_def C τ σ x]; rfl
    have h1_d : ((spinGrading P x).restrictScalars ℝ)
          (-spinLaplacianFun P S (spinHeatOpApprox C N₀ s σ) x) =
        -spinLaplacianFun P S (fun y ↦ spinGrading P y (spinHeatOp C s σ y)) x := by
      change spinGrading P x (-spinLaplacianFun P S (spinHeatOpApprox C N₀ s σ) x) = _
      rw [← spinHeatOp_eq C s σ, map_neg,
        spinGrading_spinLaplacianFun P S (isSmoothSpinor_spinHeatOp C hs hσ) x]
    dsimp only [Function.comp_def] at h1
    rw [h1_eq, h1_d] at h1
    have h2 := hasDerivAt_spinHeatOpApprox C (le_refl N₀) hs hσg x
    have hsm1 : IsSmoothSpinor P 2 (fun y ↦ spinGrading P y (spinHeatOp C s σ y)) :=
      isSmoothSpinor_spinGrading P ((isSmoothSpinor_spinHeatOp C hs hσ).of_le (by simp))
    have hsm2 : IsSmoothSpinor P 2 (spinHeatOp C s (fun y ↦ spinGrading P y (σ y))) :=
      (isSmoothSpinor_spinHeatOp C hs hσg).of_le (by simp)
    have hlap : spinLaplacianFun P S (u s) x =
        spinLaplacianFun P S (fun y ↦ spinGrading P y (spinHeatOp C s σ y)) x -
          spinLaplacianFun P S (spinHeatOp C s (fun y ↦ spinGrading P y (σ y))) x :=
      spinLaplacianFun_sub hdim o P S hsm1 hsm2 x
    have hd := h1.sub h2
    have hEq_d : -spinLaplacianFun P S (fun y ↦ spinGrading P y (spinHeatOp C s σ y)) x -
        -spinLaplacianFun P S (spinHeatOpApprox C N₀ s (fun y ↦ spinGrading P y (σ y))) x =
        -spinLaplacianFun P S (u s) x := by
      rw [← spinHeatOp_eq C s _, hlap]; abel
    rw [hEq_d] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [u, spinHeatOp_def, N₀])
  have hu_bd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ x : M,
        spinNorm P x (u s x) ≤ B ∧
        spinNorm P x (spinLaplacianFun P S (u s) x) ≤ B := by
    intro t₁ t₂ ht₁ ht₁₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) ht₁ ht₁₂ hσ
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) ht₁ ht₁₂ hσg
    refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hsm1 : IsSmoothSpinor P 2 (fun y ↦ spinGrading P y (spinHeatOp C s σ y)) :=
      isSmoothSpinor_spinGrading P ((isSmoothSpinor_spinHeatOp C hs_pos hσ).of_le (by simp))
    have hsm2 : IsSmoothSpinor P 2 (spinHeatOp C s (fun y ↦ spinGrading P y (σ y))) :=
      (isSmoothSpinor_spinHeatOp C hs_pos hσg).of_le (by simp)
    refine ⟨?_, ?_⟩
    · have htr : u s x = spinGrading P x (spinHeatOp C s σ x) +
          (-spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x) := by
        simp [u, sub_eq_add_neg]
      rw [htr]
      refine (spinNorm_add_le P x _ _).trans ?_
      rw [spinNorm_spinGrading, spinNorm_eq_norm P x (-spinHeatOp C s _ x), norm_neg,
        ← spinNorm_eq_norm, spinHeatOp_def, spinHeatOp_def]
      exact add_le_add (hB₁ s hs x).1 (hB₂ s hs x).1
    · have hlap : spinLaplacianFun P S (u s) x =
          spinGrading P x (spinLaplacianFun P S (spinHeatOp C s σ) x) +
            (-spinLaplacianFun P S (spinHeatOp C s (fun y ↦ spinGrading P y (σ y))) x) := by
        rw [← sub_eq_add_neg]
        change spinLaplacianFun P S
            ((fun y ↦ spinGrading P y (spinHeatOp C s σ y)) -
              spinHeatOp C s (fun y ↦ spinGrading P y (σ y))) x = _
        rw [spinLaplacianFun_sub hdim o P S hsm1 hsm2 x,
          spinGrading_spinLaplacianFun P S (isSmoothSpinor_spinHeatOp C hs_pos hσ) x]
      rw [hlap]
      refine (spinNorm_add_le P x _ _).trans ?_
      rw [spinNorm_spinGrading, spinNorm_eq_norm P x (-spinLaplacianFun P S _ x), norm_neg,
        ← spinNorm_eq_norm, spinHeatOp_eq, spinHeatOp_eq]
      exact add_le_add (hB₁ s hs x).2 (hB₂ s hs x).2
  have hu_init : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x (u s x) < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_spinHeatOpApprox C (N := N₀)
      (by omega) (by omega) hσ (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_approx_id_spinHeatOpApprox C (N := N₀)
      (by omega) (by omega) hσg (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs x ↦ ?_⟩
    have hsplit : u s x =
        (spinGrading P x (spinHeatOp C s σ x) - spinGrading P x (σ x)) +
          -(spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x - spinGrading P x (σ x)) := by
      simp [u]
    rw [hsplit]
    have h1 : spinNorm P x
        (spinGrading P x (spinHeatOp C s σ x) - spinGrading P x (σ x)) < ε / 2 := by
      rw [← map_sub, spinNorm_spinGrading, spinHeatOp_def]
      exact hδ₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ x
    have h2 : spinNorm P x
        (spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x - spinGrading P x (σ x)) < ε / 2 := by
      rw [spinHeatOp_def]
      exact hδ₂ s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ x
    calc spinNorm P x
            ((spinGrading P x (spinHeatOp C s σ x) - spinGrading P x (σ x)) +
              -(spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x - spinGrading P x (σ x)))
        ≤ spinNorm P x (spinGrading P x (spinHeatOp C s σ x) - spinGrading P x (σ x)) +
            spinNorm P x
              (-(spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x - spinGrading P x (σ x))) :=
          spinNorm_add_le P x _ _
      _ = spinNorm P x (spinGrading P x (spinHeatOp C s σ x) - spinGrading P x (σ x)) +
            spinNorm P x
              (spinHeatOp C s (fun y ↦ spinGrading P y (σ y)) x - spinGrading P x (σ x)) := by
          rw [spinNorm_eq_norm P x (-(_)), norm_neg, ← spinNorm_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact sub_eq_zero.mp (eq_zero_of_spinHeat_solution hdim o P S hu_sm hu_pde hu_bd hu_init ht)

/-- **Kernel chirality commutation**:
`(spinGrading P x).comp (spinHeatKernel C t x y) =`
`(spinHeatKernel C t x y).comp (spinGrading P y)`. -/
theorem spinGrading_comp_spinHeatKernel {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    (spinGrading P x).comp (spinHeatKernel C t x y) =
      (spinHeatKernel C t x y).comp (spinGrading P y) := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let N₀ : ℕ := 2 * (k + 1) + 3
  refine eq_of_integral_apply_eq_spin C
    (A := fun z ↦ (spinGrading P x).comp (spinHeatKernel C t x z))
    (B := fun z ↦ (spinHeatKernel C t x z).comp (spinGrading P z)) ?_ ?_ ?_ y
  · intro β hβ
    have hfun : (fun z ↦ ((spinGrading P x).comp (spinHeatKernel C t x z)) (β z)) =
        fun z ↦ spinGrading P x (spinHeatKernelApprox C N₀ t x z (β z)) :=
      funext fun z ↦ by rw [ContinuousLinearMap.comp_apply, spinHeatKernel_def]
    rw [hfun]
    exact (spinGrading P x).continuous.comp
      (continuous_spinHeatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht
        (hβ.of_le (by simp)) x)
  · intro β hβ
    have hβs : IsSmoothSpinor P 0 (fun z ↦ spinGrading P z (β z)) :=
      isSmoothSpinor_spinGrading P (hβ.of_le (by simp))
    have hEq : (fun z ↦ ((spinHeatKernel C t x z).comp (spinGrading P z)) (β z)) =
        fun z ↦ spinHeatKernelApprox C N₀ t x z (spinGrading P z (β z)) :=
      funext fun z ↦ by rw [ContinuousLinearMap.comp_apply, spinHeatKernel_def]
    rw [hEq]
    exact continuous_spinHeatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht hβs x
  · intro σ hσ
    have hσ0 : IsSmoothSpinor P 0 σ := hσ.of_le (by simp)
    have hop := congr_fun (spinGrading_spinHeatOp C ht hσ0) x
    have hint := integrable_spinHeatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht hσ0 x
    have hlhs : ∫ z, ((spinGrading P x).comp (spinHeatKernel C t x z)) (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M =
        spinGrading P x (spinHeatOp C t σ x) := by
      have hfun : (fun z ↦ ((spinGrading P x).comp (spinHeatKernel C t x z)) (σ z)) =
          fun z ↦ ((spinGrading P x).restrictScalars ℝ) (spinHeatKernelApprox C N₀ t x z (σ z)) :=
        funext fun z ↦ by rw [ContinuousLinearMap.comp_apply, spinHeatKernel_def]; rfl
      rw [hfun, spinHeatOp_def, spinHeatOpApprox_def]
      exact ((spinGrading P x).restrictScalars ℝ).integral_comp_comm hint
    have hrhs : ∫ z, ((spinHeatKernel C t x z).comp (spinGrading P z)) (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M =
        spinHeatOp C t (fun z ↦ spinGrading P z (σ z)) x := by
      rw [spinHeatOp_def, spinHeatOpApprox_def]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only
        rw [ContinuousLinearMap.comp_apply, spinHeatKernel_def])
    rw [hlhs, hrhs]
    exact hop

/-! ### 2. `L²` and pointwise symmetry -/

/-- **Operator `L²` symmetry**:
`∫ ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ dV = ∫ ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ dV`. -/
theorem integral_spinInner_spinHeatOp_comm {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (hσ₁ : IsSmoothSpinor P 0 σ₁) (hσ₂ : IsSmoothSpinor P 0 σ₂) :
    ∫ x, ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ x, ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  let N₀ : ℕ := 2 * (k + 1) + 3
  let g : ℝ → ℝ := fun s ↦
    ∫ x, ⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ ∂μ
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g 0 s := fun s hs ↦ by
    let δ : ℝ := min s (t - s) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hs.1 (sub_pos.mpr hs.2))
    have hball_sub1 : ∀ τ ∈ Metric.ball s δ, τ ∈ Set.Icc (s - δ) (s + δ) := fun τ hτ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; exact ⟨by linarith, by linarith⟩
    have hball_sub2 : ∀ τ ∈ Metric.ball s δ, t - τ ∈ Set.Icc (t - s - δ) (t - s + δ) :=
      fun τ hτ ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; exact ⟨by linarith, by linarith⟩
    have hs1_pos : 0 < s - δ := by
      have : δ ≤ s / 2 := by dsimp only [δ]; linarith [min_le_left s (t - s)]
      linarith [hs.1]
    have hs2_pos : 0 < t - s - δ := by
      have : δ ≤ (t - s) / 2 := by dsimp only [δ]; linarith [min_le_right s (t - s)]
      linarith [hs.2]
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) hs1_pos (by linarith : s - δ ≤ s + δ) hσ₁
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) hs2_pos (by linarith : t - s - δ ≤ t - s + δ) hσ₂
    let F : ℝ → M → ℝ := fun τ x ↦
      ⟪spinHeatOp C τ σ₁ x, spinHeatOp C (t - τ) σ₂ x⟫_ℝ
    let F' : ℝ → M → ℝ := fun τ x ↦
      ⟪-spinLaplacianFun P S (spinHeatOp C τ σ₁) x, spinHeatOp C (t - τ) σ₂ x⟫_ℝ +
        ⟪spinHeatOp C τ σ₁ x, spinLaplacianFun P S (spinHeatOp C (t - τ) σ₂) x⟫_ℝ
    have hF_meas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (F τ) μ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with τ hτ
      have hτ1 : 0 < τ := hs1_pos.trans_le (hball_sub1 τ hτ).1
      have hτ2 : 0 < t - τ := hs2_pos.trans_le (hball_sub2 τ hτ).1
      exact (continuous_spinInner P
        ((isSmoothSpinor_spinHeatOp C hτ1 hσ₁).of_le (by simp))
        ((isSmoothSpinor_spinHeatOp C hτ2 hσ₂).of_le (by simp))).aestronglyMeasurable
    have hF_int : Integrable (F s) μ :=
      (continuous_spinInner P
        ((isSmoothSpinor_spinHeatOp C hs.1 hσ₁).of_le (by simp))
        ((isSmoothSpinor_spinHeatOp C (sub_pos.mpr hs.2) hσ₂).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsm_a : IsSmoothSpinor P ∞ (spinHeatOp C s σ₁) := isSmoothSpinor_spinHeatOp C hs.1 hσ₁
    have hsm_b : IsSmoothSpinor P ∞ (spinHeatOp C (t - s) σ₂) :=
      isSmoothSpinor_spinHeatOp C (sub_pos.mpr hs.2) hσ₂
    have hlap_a0 : IsSmoothSpinor P 0 (spinLaplacianFun P S (spinHeatOp C s σ₁)) :=
      (isSmoothSpinor_spinLaplacianFun P S hsm_a).of_le (by simp)
    have hlap_b0 : IsSmoothSpinor P 0 (spinLaplacianFun P S (spinHeatOp C (t - s) σ₂)) :=
      (isSmoothSpinor_spinLaplacianFun P S hsm_b).of_le (by simp)
    have hF'_meas : AEStronglyMeasurable (F' s) μ := by
      have hneg_lap : IsSmoothSpinor P 0 (-spinLaplacianFun P S (spinHeatOp C s σ₁)) :=
        fun x ↦ by
          change ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) 0
            (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
              (-spinLaplacianFun P S (spinHeatOp C s σ₁) y)) x
          exact (hlap_a0 x).neg_section
      have hc1 := continuous_spinInner P hneg_lap (hsm_b.of_le (by simp))
      have hc2 := continuous_spinInner P (hsm_a.of_le (by simp)) hlap_b0
      exact (hc1.add hc2).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball s δ, ‖F' τ x‖ ≤ 2 * (B₁ * B₂) :=
      ae_of_all _ fun x τ hτ ↦ by
        obtain ⟨ha1, ha2⟩ := hB₁ τ (hball_sub1 τ hτ) x
        obtain ⟨hb1, hb2⟩ := hB₂ (t - τ) (hball_sub2 τ hτ) x
        have h1 : |⟪-spinLaplacianFun P S (spinHeatOp C τ σ₁) x,
            spinHeatOp C (t - τ) σ₂ x⟫_ℝ| ≤ B₁ * B₂ := by
          rw [spinNorm_eq_norm P x] at ha2 hb1
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [norm_neg, spinHeatOp_eq, spinHeatOp_def]
          rw [← spinNorm_eq_norm P x, ← spinNorm_eq_norm P x]
          exact mul_le_mul ha2 hb1 (spinNorm_nonneg P x _) hB₁_nn
        have h2 : |⟪spinHeatOp C τ σ₁ x,
            spinLaplacianFun P S (spinHeatOp C (t - τ) σ₂) x⟫_ℝ| ≤ B₁ * B₂ := by
          rw [spinNorm_eq_norm P x] at ha1 hb2
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [spinHeatOp_def, spinHeatOp_eq]
          rw [← spinNorm_eq_norm P x, ← spinNorm_eq_norm P x]
          exact mul_le_mul ha1 hb2 (spinNorm_nonneg P x _) hB₁_nn
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by linarith)
    have hpt : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball s δ, HasDerivAt (F · x) (F' τ x) τ :=
      ae_of_all _ fun x τ hτ ↦ by
        have hτ1 : 0 < τ := hs1_pos.trans_le (hball_sub1 τ hτ).1
        have hτ2 : 0 < t - τ := hs2_pos.trans_le (hball_sub2 τ hτ).1
        have hd1_raw := hasDerivAt_spinHeatOpApprox C (le_refl N₀) hτ1 hσ₁ x
        rw [← spinHeatOp_eq C τ σ₁] at hd1_raw
        have hd1 : HasDerivAt (fun r ↦ spinHeatOp C r σ₁ x)
            (-spinLaplacianFun P S (spinHeatOp C τ σ₁) x) τ :=
          hd1_raw.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ spinHeatOp_def C r σ₁ x)
        have hsub_d : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ :=
          (hasDerivAt_const τ t).sub (hasDerivAt_id τ) |>.congr_deriv (by ring)
        have hd2_raw := (hasDerivAt_spinHeatOpApprox C (le_refl N₀) hτ2 hσ₂ x).scomp τ hsub_d
        rw [neg_one_smul, neg_neg, ← spinHeatOp_eq C (t - τ) σ₂] at hd2_raw
        have hd2 : HasDerivAt (fun r ↦ spinHeatOp C (t - r) σ₂ x)
            (spinLaplacianFun P S (spinHeatOp C (t - τ) σ₂) x) τ :=
          hd2_raw.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
            spinHeatOp_def C (t - r) σ₂ x)
        exact hasDerivAt_spinInner P x hd1 hd2
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
      hF_meas hF_int hF'_meas hbound (integrable_const _) hpt).2
    have h1_int : Integrable (fun x ↦ ⟪spinLaplacianFun P S (spinHeatOp C s σ₁) x,
        spinHeatOp C (t - s) σ₂ x⟫_ℝ) μ :=
      (continuous_spinInner P hlap_a0
        (hsm_b.of_le (by simp))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h2_int : Integrable (fun x ↦ ⟪spinHeatOp C s σ₁ x,
        spinLaplacianFun P S (spinHeatOp C (t - s) σ₂) x⟫_ℝ) μ :=
      (continuous_spinInner P (hsm_a.of_le (by simp))
        hlap_b0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hneg_eq : (fun x ↦ F' s x) =
        fun x ↦ (-fun y ↦ ⟪spinLaplacianFun P S (spinHeatOp C s σ₁) y,
          spinHeatOp C (t - s) σ₂ y⟫_ℝ) x +
          ⟪spinHeatOp C s σ₁ x, spinLaplacianFun P S (spinHeatOp C (t - s) σ₂) x⟫_ℝ :=
      funext fun x ↦ by simp only [F', Pi.neg_apply, inner_neg_left]
    have hzero : ∫ x, F' s x ∂μ = 0 := by
      rw [hneg_eq, integral_add h1_int.neg h2_int]
      simp only [Pi.neg_apply, integral_neg]
      dsimp only [μ]
      rw [integral_spinInner_spinLaplacianFun_comm P S hsm_a hsm_b, neg_add_cancel]
    simpa only [hzero] using hmain
  have hg_const : ∀ s₁ ∈ Set.Ioo (0 : ℝ) t, ∀ s₂ ∈ Set.Ioo (0 : ℝ) t, g s₁ = g s₂ :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt)
        (fun _ _ ↦ by simp) (convex_Ioo 0 t) hs₁ hs₂
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
      exact hmvt.symm
  let L_rhs : ℝ := ∫ x, ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ ∂μ
  let L_lhs : ℝ := ∫ x, ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ ∂μ
  have hbound_spinor : ∀ {γ : Π x : M, SpinSpace P x}, IsSmoothSpinor P 0 γ →
      ∃ Mγ : ℝ, 0 ≤ Mγ ∧ ∀ x : M, spinNorm P x (γ x) ≤ Mγ := fun {γ} hγ ↦ by
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_spinNorm P hγ).continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
    have h1 := hM₀ x (Set.mem_univ x)
    rw [Real.norm_of_nonneg (spinNorm_nonneg P x _)] at h1
    exact h1.trans (le_max_left _ _)
  have hclose_left : ∀ ε > 0, ∃ s ∈ Set.Ioo (0 : ℝ) t, |g s - L_rhs| < ε := fun ε hε ↦ by
    let vol : ℝ := μ.real Set.univ
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := hbound_spinor hσ₁
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) (half_pos ht) (by linarith : t / 2 ≤ t) hσ₂
    obtain ⟨L₂, hL₂_nn, hL₂⟩ :=
      exists_lipschitz_spinHeatOp_on_Icc C (half_pos ht) (by linarith : t / 2 ≤ t) hσ₂
    let η : ℝ := ε / (2 * (vol + 1) * (B₂ + 1))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_spinHeatOpApprox C (N := N₀)
      (by omega) (by omega) hσ₁ (by positivity : 0 < η)
    let δ₂ : ℝ := min (t / 2) (ε / (2 * (vol + 1) * (M₁ * L₂ + 1)))
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos ht) (by positivity)
    let s : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    have hs_lt_t2 : s < t / 2 :=
      (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_left _ _))
    have hs_lt_t : s < t := by linarith
    refine ⟨s, ⟨hs_pos, hs_lt_t⟩, ?_⟩
    have hts_Icc : t - s ∈ Set.Icc (t / 2) t := ⟨by linarith, by linarith⟩
    have hint1 : Integrable (fun x ↦ ⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ) μ :=
      (continuous_spinInner P ((isSmoothSpinor_spinHeatOp C hs_pos hσ₁).of_le (by simp))
        ((isSmoothSpinor_spinHeatOp C (sub_pos.mpr hs_lt_t) hσ₂).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ) μ :=
      (continuous_spinInner P hσ₁ ((isSmoothSpinor_spinHeatOp C ht hσ₂).of_le
        (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x : M,
        |⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
          ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ| ≤ η * B₂ + M₁ * (L₂ * s) := fun x ↦ by
      have hdecomp : ⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
            ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ =
          ⟪spinHeatOp C s σ₁ x - σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ +
            ⟪σ₁ x, spinHeatOp C (t - s) σ₂ x - spinHeatOp C t σ₂ x⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hdecomp]
      have ha_lt : spinNorm P x (spinHeatOp C s σ₁ x - σ₁ x) ≤ η := by
        rw [spinHeatOp_def]
        exact (hδ₁ s ⟨hs_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)⟩ x).le
      have hb_lip : spinNorm P x (spinHeatOp C (t - s) σ₂ x - spinHeatOp C t σ₂ x) ≤ L₂ * s := by
        have h := hL₂ t ⟨by linarith, le_rfl⟩ (t - s) hts_Icc x
        have habs : |(t - s) - t| = s := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
        rwa [habs] at h
      have hi1 : |⟪spinHeatOp C s σ₁ x - σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ| ≤
          spinNorm P x (spinHeatOp C s σ₁ x - σ₁ x) *
            spinNorm P x (spinHeatOp C (t - s) σ₂ x) := by
        rw [spinNorm_eq_norm P x, spinNorm_eq_norm P x]; exact abs_real_inner_le_norm _ _
      have hi2 : |⟪σ₁ x, spinHeatOp C (t - s) σ₂ x - spinHeatOp C t σ₂ x⟫_ℝ| ≤
          spinNorm P x (σ₁ x) *
            spinNorm P x (spinHeatOp C (t - s) σ₂ x - spinHeatOp C t σ₂ x) := by
        rw [spinNorm_eq_norm P x, spinNorm_eq_norm P x]; exact abs_real_inner_le_norm _ _
      calc _ ≤ |⟪spinHeatOp C s σ₁ x - σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ| +
              |⟪σ₁ x, spinHeatOp C (t - s) σ₂ x - spinHeatOp C t σ₂ x⟫_ℝ| := abs_add_le _ _
        _ ≤ spinNorm P x (spinHeatOp C s σ₁ x - σ₁ x) *
              spinNorm P x (spinHeatOp C (t - s) σ₂ x) +
            spinNorm P x (σ₁ x) *
              spinNorm P x (spinHeatOp C (t - s) σ₂ x - spinHeatOp C t σ₂ x) :=
            add_le_add hi1 hi2
        _ ≤ η * B₂ + M₁ * (L₂ * s) := add_le_add
            (mul_le_mul ha_lt (by rw [spinHeatOp_def]; exact (hB₂ (t - s) hts_Icc x).1)
              (spinNorm_nonneg P x _) (by positivity))
            (mul_le_mul (hM₁ x) hb_lip (spinNorm_nonneg P x _) hM₁_nn)
    have hdiff : |g s - L_rhs| ≤ vol * (η * B₂ + M₁ * (L₂ * s)) := by
      rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      calc ‖∫ x, (⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
              ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ) ∂μ‖
          ≤ ∫ x, |⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
              ⟪σ₁ x, spinHeatOp C t σ₂ x⟫_ℝ| ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (η * B₂ + M₁ * (L₂ * s)) ∂μ :=
            integral_mono (hint1.sub hint2).norm (integrable_const _) hpt
        _ = vol * (η * B₂ + M₁ * (L₂ * s)) := by rw [integral_const, smul_eq_mul]
    have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
    have h1_lt : vol * (η * B₂) < ε / 2 := by
      have hη_pos : 0 < η := by positivity
      have hprod : vol * B₂ < (vol + 1) * (B₂ + 1) := by nlinarith
      calc vol * (η * B₂) = η * (vol * B₂) := by ring
        _ < η * ((vol + 1) * (B₂ + 1)) := mul_lt_mul_of_pos_left hprod hη_pos
        _ = ε / 2 := by
            dsimp only [η]
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith, show (B₂ + 1 : ℝ) ≠ 0 by linarith]
    have h2_lt : vol * (M₁ * (L₂ * s)) < ε / 2 := by
      have hs_lt_r : s < ε / (2 * (vol + 1) * (M₁ * L₂ + 1)) :=
        (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_right _ _))
      have hML_nn : 0 ≤ M₁ * L₂ := mul_nonneg hM₁_nn hL₂_nn
      have hprod2 : vol * (M₁ * L₂) ≤ (vol + 1) * (M₁ * L₂ + 1) := by nlinarith
      calc vol * (M₁ * (L₂ * s)) = (vol * (M₁ * L₂)) * s := by ring
        _ ≤ ((vol + 1) * (M₁ * L₂ + 1)) * s := mul_le_mul_of_nonneg_right hprod2 hs_pos.le
        _ = (vol + 1) * ((M₁ * L₂ + 1) * s) := by ring
        _ < (vol + 1) * ((M₁ * L₂ + 1) * (ε / (2 * (vol + 1) * (M₁ * L₂ + 1)))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs_lt_r (by linarith)) (by linarith)
        _ = ε / 2 := by
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith,
              show (M₁ * L₂ + 1 : ℝ) ≠ 0 by linarith]
    calc |g s - L_rhs| ≤ vol * (η * B₂ + M₁ * (L₂ * s)) := hdiff
      _ = vol * (η * B₂) + vol * (M₁ * (L₂ * s)) := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  have hclose_right : ∀ ε > 0, ∃ s ∈ Set.Ioo (0 : ℝ) t, |g s - L_lhs| < ε := fun ε hε ↦ by
    let vol : ℝ := μ.real Set.univ
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbound_spinor hσ₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) (half_pos ht) (by linarith : t / 2 ≤ t) hσ₁
    obtain ⟨L₁, hL₁_nn, hL₁⟩ :=
      exists_lipschitz_spinHeatOp_on_Icc C (half_pos ht) (by linarith : t / 2 ≤ t) hσ₁
    let η : ℝ := ε / (2 * (vol + 1) * (B₁ + 1))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_spinHeatOpApprox C (N := N₀)
      (by omega) (by omega) hσ₂ (by positivity : 0 < η)
    let δ₂ : ℝ := min (t / 2) (ε / (2 * (vol + 1) * (M₂ * L₁ + 1)))
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos ht) (by positivity)
    let r : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    have hr_lt_t2 : r < t / 2 :=
      (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_left _ _))
    let s : ℝ := t - r
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt_t : s < t := by dsimp only [s]; linarith
    refine ⟨s, ⟨hs_pos, hs_lt_t⟩, ?_⟩
    have hs_Icc : s ∈ Set.Icc (t / 2) t :=
      ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hts_eq : t - s = r := by dsimp only [s]; ring
    have hint1 : Integrable (fun x ↦ ⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ) μ :=
      (continuous_spinInner P ((isSmoothSpinor_spinHeatOp C hs_pos hσ₁).of_le (by simp))
        ((isSmoothSpinor_spinHeatOp C (sub_pos.mpr hs_lt_t) hσ₂).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ) μ :=
      (continuous_spinInner P ((isSmoothSpinor_spinHeatOp C ht hσ₁).of_le (by simp))
        hσ₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x : M,
        |⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
          ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ| ≤ B₁ * η + (L₁ * r) * M₂ := fun x ↦ by
      have hdecomp : ⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
            ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ =
          ⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x - σ₂ x⟫_ℝ +
            ⟪spinHeatOp C s σ₁ x - spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ := by
        rw [inner_sub_right, inner_sub_left]; ring
      rw [hdecomp]
      have hb_lt : spinNorm P x (spinHeatOp C (t - s) σ₂ x - σ₂ x) ≤ η := by
        rw [hts_eq, spinHeatOp_def]
        exact (hδ₁ r ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)⟩ x).le
      have ha_lip : spinNorm P x (spinHeatOp C s σ₁ x - spinHeatOp C t σ₁ x) ≤ L₁ * r := by
        have h := hL₁ t ⟨by linarith, le_rfl⟩ s hs_Icc x
        have habs : |s - t| = r := by
          dsimp only [s]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
        rwa [habs] at h
      have hi1 : |⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x - σ₂ x⟫_ℝ| ≤
          spinNorm P x (spinHeatOp C s σ₁ x) *
            spinNorm P x (spinHeatOp C (t - s) σ₂ x - σ₂ x) := by
        rw [spinNorm_eq_norm P x, spinNorm_eq_norm P x]; exact abs_real_inner_le_norm _ _
      have hi2 : |⟪spinHeatOp C s σ₁ x - spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ| ≤
          spinNorm P x (spinHeatOp C s σ₁ x - spinHeatOp C t σ₁ x) *
            spinNorm P x (σ₂ x) := by
        rw [spinNorm_eq_norm P x, spinNorm_eq_norm P x]; exact abs_real_inner_le_norm _ _
      calc _ ≤ |⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x - σ₂ x⟫_ℝ| +
              |⟪spinHeatOp C s σ₁ x - spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ| := abs_add_le _ _
        _ ≤ spinNorm P x (spinHeatOp C s σ₁ x) *
              spinNorm P x (spinHeatOp C (t - s) σ₂ x - σ₂ x) +
            spinNorm P x (spinHeatOp C s σ₁ x - spinHeatOp C t σ₁ x) *
              spinNorm P x (σ₂ x) := add_le_add hi1 hi2
        _ ≤ B₁ * η + (L₁ * r) * M₂ := add_le_add
            (mul_le_mul (by rw [spinHeatOp_def]; exact (hB₁ s hs_Icc x).1) hb_lt
              (spinNorm_nonneg P x _) hB₁_nn)
            (mul_le_mul ha_lip (hM₂ x) (spinNorm_nonneg P x _) (mul_nonneg hL₁_nn hr_pos.le))
    have hdiff : |g s - L_lhs| ≤ vol * (B₁ * η + (L₁ * r) * M₂) := by
      rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      calc ‖∫ x, (⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
              ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ) ∂μ‖
          ≤ ∫ x, |⟪spinHeatOp C s σ₁ x, spinHeatOp C (t - s) σ₂ x⟫_ℝ -
              ⟪spinHeatOp C t σ₁ x, σ₂ x⟫_ℝ| ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (B₁ * η + (L₁ * r) * M₂) ∂μ :=
            integral_mono (hint1.sub hint2).norm (integrable_const _) hpt
        _ = vol * (B₁ * η + (L₁ * r) * M₂) := by rw [integral_const, smul_eq_mul]
    have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
    have h1_lt : vol * (B₁ * η) < ε / 2 := by
      have hη_pos : 0 < η := by positivity
      have hprod : vol * B₁ < (vol + 1) * (B₁ + 1) := by nlinarith
      calc vol * (B₁ * η) = η * (vol * B₁) := by ring
        _ < η * ((vol + 1) * (B₁ + 1)) := mul_lt_mul_of_pos_left hprod hη_pos
        _ = ε / 2 := by
            dsimp only [η]
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith, show (B₁ + 1 : ℝ) ≠ 0 by linarith]
    have h2_lt : vol * ((L₁ * r) * M₂) < ε / 2 := by
      have hr_lt_r : r < ε / (2 * (vol + 1) * (M₂ * L₁ + 1)) :=
        (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_right _ _))
      have hML_nn : 0 ≤ M₂ * L₁ := mul_nonneg hM₂_nn hL₁_nn
      have hprod2 : vol * (M₂ * L₁) ≤ (vol + 1) * (M₂ * L₁ + 1) := by nlinarith
      calc vol * ((L₁ * r) * M₂) = (vol * (M₂ * L₁)) * r := by ring
        _ ≤ ((vol + 1) * (M₂ * L₁ + 1)) * r := mul_le_mul_of_nonneg_right hprod2 hr_pos.le
        _ = (vol + 1) * ((M₂ * L₁ + 1) * r) := by ring
        _ < (vol + 1) * ((M₂ * L₁ + 1) * (ε / (2 * (vol + 1) * (M₂ * L₁ + 1)))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr_lt_r (by linarith)) (by linarith)
        _ = ε / 2 := by
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith,
              show (M₂ * L₁ + 1 : ℝ) ≠ 0 by linarith]
    calc |g s - L_lhs| ≤ vol * (B₁ * η + (L₁ * r) * M₂) := hdiff
      _ = vol * (B₁ * η) + vol * ((L₁ * r) * M₂) := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  by_contra hne
  have hpos : 0 < |L_lhs - L_rhs| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨s₁, hs₁, h1⟩ := hclose_left (|L_lhs - L_rhs| / 2) (half_pos hpos)
  obtain ⟨s₂, hs₂, h2⟩ := hclose_right (|L_lhs - L_rhs| / 2) (half_pos hpos)
  have heq_g := hg_const s₁ hs₁ s₂ hs₂
  have htri : |L_lhs - L_rhs| ≤ |L_lhs - g s₂| + |g s₁ - L_rhs| := by
    rw [heq_g]; exact abs_sub_le L_lhs (g s₂) L_rhs
  rw [abs_sub_comm L_lhs (g s₂)] at htri
  linarith

/-- Continuity of `x ↦ spinKernelAdjoint P (spinHeatKernel C t x y) (β x)` for fixed `y` and
`C^0` `β`. -/
private theorem continuous_adjoint_spinHeatKernel_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (y : M) {β : Π x : M, SpinSpace P x}
    (hβ : IsSmoothSpinor P 0 β) :
    Continuous (fun x ↦ spinKernelAdjoint P (spinHeatKernel C t x y) (β x)) := by
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Py := C.patch iy
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hdecomp : (fun x ↦ spinKernelAdjoint P (spinHeatKernel C t x y) (β x)) =
      fun x ↦ ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪spinHeatKernel C t x y (Py.spinFrame a y), β x⟫_ℝ • Py.spinFrame a y := by
    funext x
    conv_lhs => rw [((Py.spinBasisAt hy).sum_repr'
      (spinKernelAdjoint P (spinHeatKernel C t x y) (β x))).symm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Py.spinBasisAt_apply hy a]
    congr 1
    rw [← spinInner_apply_left, real_inner_comm]
  rw [hdecomp]
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ (Fpos × Fneg))))
    fun a _ ↦ ?_
  have hk_sm : IsSmoothSpinor P 0 (fun x ↦ spinHeatKernel C t x y (Py.spinFrame a y)) :=
    (isSmoothSpinor_spinHeatKernel_x C ht y (Py.spinFrame a y)).of_le (by simp)
  exact (continuous_spinInner P hk_sm hβ).smul continuous_const

/-- Joint continuity of `(x, y) ↦ ⟪spinHeatKernel C t x y (σ₁ y), σ₂ x⟫_ℝ` on `M × M`. -/
private theorem continuous_spinInner_spinHeatKernel_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂) :
    Continuous (fun p : M × M ↦ ⟪spinHeatKernel C t p.1 p.2 (σ₁ p.2), σ₂ p.1⟫_ℝ) := by
  let N₀ : ℕ := 2 * (k + 1) + 3
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x₀
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y₀
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy₀ : y₀ ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hjt := continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < t + 1 by linarith) Qx Py
  have hk_eq : spinHeatKernel C t = spinHeatKernelApprox C N₀ t :=
    funext₂ fun a b ↦ spinHeatKernel_def C t a b
  have hK : ContinuousAt
      (fun p : M × M ↦ spinKernelInFrame Qx Py (spinHeatKernel C t) (Qx.norm.chartToV p.1) p.2)
      (x₀, y₀) := by
    rw [hk_eq]
    have hc : ContinuousOn
        (fun p : M × M ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N₀ t)
          (Qx.norm.chartToV p.1) (Py.norm.chartFromV (Py.norm.chartToV p.2)))
        (Qx.norm.frameSet ×ˢ Py.norm.frameSet) := by
      refine hjt.comp (continuousOn_const.prodMk
        ((Qx.norm.contMDiffOn_chartToV.continuousOn.comp continuousOn_fst
          (fun (p : M × M) (h : p ∈ Qx.norm.frameSet ×ˢ Py.norm.frameSet) ↦ h.1)).prodMk
          (Py.norm.contMDiffOn_chartToV.continuousOn.comp continuousOn_snd
            (fun (p : M × M) (h : p ∈ Qx.norm.frameSet ×ˢ Py.norm.frameSet) ↦ h.2)))) ?_
      intro p hp
      exact ⟨⟨ht, by linarith⟩, Qx.norm.chartToV_mem_frameCoord hp.1,
        Py.norm.chartToV_mem_frameCoord hp.2⟩
    exact (hc.congr fun p hp ↦ by rw [Py.norm.chartFromV_chartToV hp.2]).continuousAt
      ((Qx.norm.isOpen_frameSet.prod Py.norm.isOpen_frameSet).mem_nhds ⟨hx₀, hy₀⟩)
  let c₁ : M → SpinCoordSpace Fpos Fneg := fun y ↦ WithLp.toLp 2 (fun b ↦
    ⟪Py.spinFrame b y, σ₁ y⟫_ℝ)
  let c₂ : M → SpinCoordSpace Fpos Fneg := fun x ↦ WithLp.toLp 2 (fun b ↦
    ⟪Qx.spinFrame b x, σ₂ x⟫_ℝ)
  have hc₁ : ContinuousAt c₁ y₀ :=
    ((contDiffOn_spinToFrame_of_isSmoothSpinor Py h₁).contMDiffOn.comp
      (Py.norm.contMDiffOn_chartToV.of_le (by simp))
      (fun _ hy ↦ Py.norm.chartToV_mem_frameCoord hy)).continuousOn.congr
      (fun y hy ↦ by dsimp only [c₁, Function.comp_apply]; rw [Py.norm.chartFromV_chartToV hy])
      |>.continuousAt (Py.norm.isOpen_frameSet.mem_nhds hy₀)
  have hc₂ : ContinuousAt c₂ x₀ :=
    ((contDiffOn_spinToFrame_of_isSmoothSpinor Qx h₂).contMDiffOn.comp
      (Qx.norm.contMDiffOn_chartToV.of_le (by simp))
      (fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx)).continuousOn.congr
      (fun x hx ↦ by dsimp only [c₂, Function.comp_apply]; rw [Qx.norm.chartFromV_chartToV hx])
      |>.continuousAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)
  have hin : ContinuousAt (fun p : M × M ↦
      ⟪spinKernelInFrame Qx Py (spinHeatKernel C t) (Qx.norm.chartToV p.1) p.2 (c₁ p.2),
        c₂ p.1⟫_ℝ) (x₀, y₀) :=
    (isBoundedBilinearMap_apply.continuous.continuousAt.comp
      (hK.prodMk (hc₁.comp continuous_snd.continuousAt))).inner
        (hc₂.comp continuous_fst.continuousAt)
  refine hin.congr ?_
  filter_upwards [(Qx.norm.isOpen_frameSet.prod Py.norm.isOpen_frameSet).mem_nhds ⟨hx₀, hy₀⟩]
    with p hp
  have h1 := spinToFrame_kernel_apply_eq Qx Py (spinHeatKernel C t)
    (Qx.norm.chartToV_mem_frameCoord hp.1) hp.2 (σ₁ p.2)
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = p.1 →
      spinToFrame Qx hx' (spinHeatKernel C t x' p.2 (σ₁ p.2)) =
        spinToFrame Qx hp.1 (spinHeatKernel C t p.1 p.2 (σ₁ p.2)) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hp.1)] at h1
  have hc1_eq : c₁ p.2 = spinToFrame Py hp.2 (σ₁ p.2) :=
    (spinToFrame_eq_toLp Py hp.2 (σ₁ p.2)).symm
  have hc2_eq : c₂ p.1 = spinToFrame Qx hp.1 (σ₂ p.1) :=
    (spinToFrame_eq_toLp Qx hp.1 (σ₂ p.1)).symm
  rw [hc1_eq, hc2_eq, ← h1]
  exact (Qx.spinBasisAt hp.1).repr.inner_map_map _ _

/-- **Pointwise symmetry of the spin heat kernel**:
`spinKernelAdjoint P (spinHeatKernel C t x y) = spinHeatKernel C t y x`. -/
theorem spinKernelAdjoint_spinHeatKernel {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    spinKernelAdjoint P (spinHeatKernel C t x y) = spinHeatKernel C t y x := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  let N₀ : ℕ := 2 * (k + 1) + 3
  have hstep : ∀ (y₀ : M) (β : Π x : M, SpinSpace P x), IsSmoothSpinor P ∞ β →
      ∫ z, spinKernelAdjoint P (spinHeatKernel C t z y₀) (β z) ∂μ =
        ∫ z, spinHeatKernel C t y₀ z (β z) ∂μ := fun y₀ β hβ ↦ by
    let _ : FiniteDimensional ℝ (SpinSpace P y₀) := spinSpace_finiteReal P y₀
    let _ : CompleteSpace (SpinSpace P y₀) := FiniteDimensional.completeSpace ℝ (SpinSpace P y₀)
    have hβ0 : IsSmoothSpinor P 0 β := hβ.of_le (by simp)
    have hcont_adj : ∀ z : M,
        Continuous (fun w ↦ spinKernelAdjoint P (spinHeatKernel C t w z) (β w)) :=
      fun z ↦ continuous_adjoint_spinHeatKernel_apply C ht z hβ0
    have hint_adj : ∀ α : Π x : M, SpinSpace P x, IsSmoothSpinor P ∞ α →
        ∫ z, ⟪α z, ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ -
          spinHeatOp C t β z⟫_ℝ ∂μ = 0 := fun α hα ↦ by
      have hα0 : IsSmoothSpinor P 0 α := hα.of_le (by simp)
      have hcomm := integral_spinInner_spinHeatOp_comm C ht hα0 hβ0
      have hprod : Integrable
          (fun p : M × M ↦ ⟪spinHeatKernel C t p.1 p.2 (α p.2), β p.1⟫_ℝ) (μ.prod μ) :=
        (continuous_spinInner_spinHeatKernel_apply C ht hα0 hβ0).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hlhs_fub : ∀ w : M, ⟪spinHeatOp C t α w, β w⟫_ℝ =
          ∫ z, ⟪spinHeatKernel C t w z (α z), β w⟫_ℝ ∂μ := fun w ↦ by
        let _ : FiniteDimensional ℝ (SpinSpace P w) := spinSpace_finiteReal P w
        let _ : CompleteSpace (SpinSpace P w) := FiniteDimensional.completeSpace ℝ (SpinSpace P w)
        let L : SpinSpace P w →L[ℝ] ℝ := (innerSL ℝ (β w)).comp (ContinuousLinearMap.id ℝ _)
        have hLw : ∀ v, L v = ⟪v, β w⟫_ℝ := fun v ↦ by
          change ⟪β w, v⟫_ℝ = ⟪v, β w⟫_ℝ
          exact real_inner_comm v (β w)
        rw [← hLw, spinHeatOp_def, spinHeatOpApprox_def]
        have hcomp := (L.integral_comp_comm
          (integrable_spinHeatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht hα0 w)).symm
        dsimp only [N₀] at hcomp
        rw [hcomp]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [hLw, ← spinHeatKernel_def])
      have hrhs_fub : ∀ z : M, ⟪α z, ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ =
          ∫ w, ⟪spinHeatKernel C t w z (α z), β w⟫_ℝ ∂μ := fun z ↦ by
        let _ : FiniteDimensional ℝ (SpinSpace P z) := spinSpace_finiteReal P z
        let _ : CompleteSpace (SpinSpace P z) := FiniteDimensional.completeSpace ℝ (SpinSpace P z)
        let L : SpinSpace P z →L[ℝ] ℝ := innerSL ℝ (α z)
        have hLz : ∀ v, L v = ⟪α z, v⟫_ℝ := fun v ↦ rfl
        rw [← hLz]
        have hint_w : Integrable
            (fun w ↦ spinKernelAdjoint P (spinHeatKernel C t w z) (β w)) μ :=
          (hcont_adj z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [(L.integral_comp_comm hint_w).symm]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [hLz, ← spinInner_apply_left])
      have hEq_int : ∫ z, ⟪α z, ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ ∂μ =
          ∫ z, ⟪α z, spinHeatOp C t β z⟫_ℝ ∂μ := by
        calc ∫ z, ⟪α z, ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ ∂μ
            = ∫ z, ∫ w, ⟪spinHeatKernel C t w z (α z), β w⟫_ℝ ∂μ ∂μ :=
              integral_congr_ae (ae_of_all _ hrhs_fub)
          _ = ∫ w, ∫ z, ⟪spinHeatKernel C t w z (α z), β w⟫_ℝ ∂μ ∂μ :=
              (integral_integral_swap hprod).symm
          _ = ∫ w, ⟪spinHeatOp C t α w, β w⟫_ℝ ∂μ :=
              integral_congr_ae (ae_of_all _ fun w ↦ (hlhs_fub w).symm)
          _ = ∫ z, ⟪α z, spinHeatOp C t β z⟫_ℝ ∂μ := hcomm
      have hi1 : Integrable (fun z ↦ ⟪α z,
          ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ) μ := by
        have hEq1 : (fun z ↦ ⟪α z,
              ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ) =
            fun z ↦ ∫ w, ⟪spinHeatKernel C t w z (α z), β w⟫_ℝ ∂μ := funext hrhs_fub
        rw [hEq1]
        exact hprod.integral_prod_right
      have hi2 : Integrable (fun z ↦ ⟪α z, spinHeatOp C t β z⟫_ℝ) μ :=
        (continuous_spinInner P hα0 ((isSmoothSpinor_spinHeatOp C ht hβ0).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub_fun : (fun z ↦ ⟪α z,
            ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ -
              spinHeatOp C t β z⟫_ℝ) =
          fun z ↦ ⟪α z, ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ -
            ⟪α z, spinHeatOp C t β z⟫_ℝ :=
        funext fun z ↦ inner_sub_right _ _ _
      rw [hsub_fun, integral_sub hi1 hi2, hEq_int, sub_self]
    let d_y₀ := ∫ w, spinKernelAdjoint P (spinHeatKernel C t w y₀) (β w) ∂μ -
      spinHeatOp C t β y₀
    obtain ⟨α, hα_sm, hα_val⟩ := exists_isSmoothSpinor_eq_at C y₀ d_y₀
    have hα0 : IsSmoothSpinor P 0 α := hα_sm.of_le (by simp)
    have hcont_F : Continuous (fun z ↦ ⟪α z,
        ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ -
          spinHeatOp C t β z⟫_ℝ) := by
      have h1_c : Continuous (fun z ↦ ⟪α z,
          ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ) := by
        have hprod_c := continuous_spinInner_spinHeatKernel_apply C ht hα0 hβ0
        obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hprod_c.continuousOn
        have hEq1 : (fun z ↦ ⟪α z,
              ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ) =
            fun z ↦ ∫ w, ⟪spinHeatKernel C t w z (α z), β w⟫_ℝ ∂μ := funext fun z ↦ by
          let _ : FiniteDimensional ℝ (SpinSpace P z) := spinSpace_finiteReal P z
          let _ : CompleteSpace (SpinSpace P z) := FiniteDimensional.completeSpace ℝ (SpinSpace P z)
          let L : SpinSpace P z →L[ℝ] ℝ := innerSL ℝ (α z)
          have hLz : ∀ v, L v = ⟪α z, v⟫_ℝ := fun v ↦ rfl
          rw [← hLz, (L.integral_comp_comm ((hcont_adj z).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm]
          exact integral_congr_ae (ae_of_all _ fun w ↦ by
            dsimp only; rw [hLz, ← spinInner_apply_left])
        rw [hEq1]
        refine continuous_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
        · intro z
          exact (hprod_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        · intro z
          exact ae_of_all _ fun w ↦ (hB (w, z) (Set.mem_univ _)).trans (le_max_left _ _)
        · exact ae_of_all _ fun w ↦ hprod_c.comp (continuous_const.prodMk continuous_id)
      have h2_c : Continuous (fun z ↦ ⟪α z, spinHeatOp C t β z⟫_ℝ) :=
        continuous_spinInner P hα0 ((isSmoothSpinor_spinHeatOp C ht hβ0).of_le (by simp))
      have hEq_sub : (fun z ↦ ⟪α z,
            ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ -
              spinHeatOp C t β z⟫_ℝ) =
          fun z ↦ ⟪α z, ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ⟫_ℝ -
            ⟪α z, spinHeatOp C t β z⟫_ℝ :=
        funext fun z ↦ inner_sub_right _ _ _
      rw [hEq_sub]
      exact h1_c.sub h2_c
    have hzero_y₀ := eq_zero_of_integral_smul_eq_zero_spin C hcont_F (fun χ hχ _ ↦ by
      have hEq_s : (fun z ↦ χ z • ⟪α z,
            ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ -
              spinHeatOp C t β z⟫_ℝ) =
          fun z ↦ ⟪χ z • α z,
            ∫ w, spinKernelAdjoint P (spinHeatKernel C t w z) (β w) ∂μ -
              spinHeatOp C t β z⟫_ℝ :=
        funext fun z ↦ by rw [smul_eq_mul, real_inner_smul_left]
      rw [hEq_s]
      exact hint_adj (fun z ↦ χ z • α z) (fun z ↦ (hχ z).smul_section (hα_sm z))) y₀
    rw [hα_val] at hzero_y₀
    have hd_zero : d_y₀ = 0 := inner_self_eq_zero.mp hzero_y₀
    have hEq_sub : ∫ w, spinKernelAdjoint P (spinHeatKernel C t w y₀) (β w) ∂μ =
        spinHeatOp C t β y₀ := sub_eq_zero.mp hd_zero
    simpa only [spinHeatOp_def, spinHeatOpApprox_def, ← spinHeatKernel_def] using hEq_sub
  exact eq_of_integral_apply_eq_spin C
    (A := fun z ↦ spinKernelAdjoint P (spinHeatKernel C t z y))
    (B := fun z ↦ spinHeatKernel C t y z)
    (fun β hβ ↦ continuous_adjoint_spinHeatKernel_apply C ht y (hβ.of_le (by simp)))
    (fun β hβ ↦ by
      simp_rw [spinHeatKernel_def]
      exact continuous_spinHeatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht
        (hβ.of_le (by simp)) y)
    (fun β hβ ↦ hstep y β hβ) x

end SpinHeatSymmetry

end IndexTheory

end
