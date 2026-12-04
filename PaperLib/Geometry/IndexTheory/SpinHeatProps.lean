/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinEnergy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `N`-Independence, `C^∞` Regularity, and Semigroup of the Spin Heat Kernel

Using `SpinEnergy.lean` and `SpinHeatPDE.lean`, this module establishes:

1. **Smooth bump-spinor localization (`eq_of_integral_apply_eq_spin`)**: recovers pointwise kernel
   identities from equality of integral operators on `C^∞` spinor sections.
2. **`N`-independence (`spinHeatKernelApprox_eq_spinHeatKernel`)**: for all `2 * (k + 1) + 3 ≤ N`,
   `spinHeatKernelApprox C N t x y = spinHeatKernel C t x y`.
3. **Free `C^∞` bootstrap**: `spinHeatKernel C t` is `C^∞` in `x`, `spinHeatOp C t σ` is `C^∞`,
   and weighted `L¹` patch-supported kernel integrals against `spinHeatKernel C t` are `C^∞`
   (`contDiffOn_integral_spinKernelInFrame_spinHeatKernel_infty`).
4. **Semigroup**: `spinHeatOp C (t + s) σ = spinHeatOp C t (spinHeatOp C s σ)` and
   `spinSpatialKernelComp (spinHeatKernel C t) (spinHeatKernel C s) x y =`
   `spinHeatKernel C (t + s) x y`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinToFrame_eq_toLp frameToSpin_spinToFrame
  spinToFrame_frameToSpin continuousOn_spinToFrame_of_isSmoothSpinor SpinSpace spinLaplacianFun)

section SpinHeatPropsSection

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

/-! ### 1. Smooth bump-spinor localization -/

/-- For every `y₀ : M` and `v₀ : SpinSpace P y₀`, there exists a smooth spinor section `β` on
`M` with `β y₀ = v₀`. -/
theorem exists_isSmoothSpinor_eq_at {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (y₀ : M) (v₀ : SpinSpace P y₀) :
    ∃ β : Π x : M, SpinSpace P x, IsSmoothSpinor P ∞ β ∧ β y₀ = v₀ := by
  classical
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y₀
  let Q := C.patch j
  have hy₀ : y₀ ∈ Q.norm.frameSet :=
    Q.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  let u₀ := Q.norm.chartToV y₀
  have hu₀ : u₀ ∈ Q.norm.frameCoord := Q.norm.chartToV_mem_frameCoord hy₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Q.norm.isOpen_frameCoord u₀ hu₀
  let b : ContDiffBump u₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcb_sub : Metric.closedBall u₀ (r / 2) ⊆ Q.norm.frameCoord :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  let K₀ : Set M := Q.norm.chartFromV '' Metric.closedBall u₀ (r / 2)
  have hK₀_cl : IsClosed K₀ :=
    ((isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      (Q.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.mono hcb_sub)).isClosed
  let w : SpinCoordSpace Fpos Fneg := spinToFrame Q hy₀ v₀
  let β : Π y : M, SpinSpace P y := fun y ↦
    if hy : y ∈ Q.norm.frameSet then b (Q.norm.chartToV y) • frameToSpin Q hy w else 0
  have hβ_zero : ∀ y ∉ K₀, β y = 0 := fun y hy ↦ by
    dsimp only [β]; split_ifs with hyQ
    · have hnot : Q.norm.chartToV y ∉ Metric.closedBall u₀ (r / 2) := fun hmem ↦
        hy ⟨Q.norm.chartToV y, hmem, Q.norm.chartFromV_chartToV hyQ⟩
      have hb0 : b (Q.norm.chartToV y) = 0 :=
        b.zero_of_le_dist (not_le.mp (show ¬ dist (Q.norm.chartToV y) u₀ ≤ r / 2 from hnot)).le
      rw [hb0, zero_smul]
    · rfl
  refine ⟨β, ?_, ?_⟩
  · intro x₁
    by_cases hx₁ : x₁ ∈ Q.norm.frameSet
    · have hterm : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
            (b (Q.norm.chartToV y) •
              ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)), (w a) • Q.spinFrame a y))
          Q.norm.frameSet := by
        refine (b.contDiff.contMDiff.comp_contMDiffOn
          Q.norm.contMDiffOn_chartToV).smul_section
          (ContMDiffOn.sum_section fun a _ y hy ↦ ?_)
        exact ((contMDiffAt_const (c := w a)).smul_section
          ((Q.isLocalFrame_spin.contMDiffOn a).contMDiffAt
            (Q.norm.isOpen_frameSet.mem_nhds hy))).contMDiffWithinAt
      refine (hterm.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hx₁)).congr_of_eventuallyEq ?_
      filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx₁] with y hy
      congr 1
      dsimp only [β]; simp only [hy, ↓reduceDIte]
      have hfs : frameToSpin Q hy w =
          ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)), (w a) • Q.spinFrame a y := by
        conv_lhs => rw [← (Q.spinBasisAt hy).sum_repr' (frameToSpin Q hy w)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Q.spinBasisAt_apply hy a]
        have heq := congrArg (fun v : SpinCoordSpace Fpos Fneg ↦ v a)
          (spinToFrame_frameToSpin Q hy w)
        rw [spinToFrame_eq_toLp Q hy] at heq
        change ⟪Q.spinFrame a y, frameToSpin Q hy w⟫_ℝ = w a at heq
        rw [heq]
      rw [hfs]
    · have hx₁_not : x₁ ∉ K₀ := fun ⟨u, hu, hux⟩ ↦
        hx₁ (hux ▸ Q.norm.chartFromV_mem_frameSet (hcb_sub hu))
      refine (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq ?_
      filter_upwards [hK₀_cl.isOpen_compl.mem_nhds hx₁_not] with y hy
      rw [hβ_zero y hy]
      rfl
  · dsimp only [β]; simp only [hy₀, ↓reduceDIte]
    have hb1 : b (Q.norm.chartToV y₀) = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    rw [hb1, one_smul]
    exact frameToSpin_spinToFrame Q hy₀ v₀

/-- Smooth bump localization for continuous vector-valued functions on `M`. -/
theorem eq_zero_of_integral_smul_eq_zero_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : M → W} (hF : Continuous F)
    (hint : ∀ χ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ → (∀ y, 0 ≤ χ y) →
      ∫ y, χ y • F y ∂riemannianVolume 𝓘(ℝ, E) M = 0) (y₀ : M) :
    F y₀ = 0 := by
  classical
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  by_contra hne
  have hnorm_pos : 0 < ‖F y₀‖ := norm_pos_iff.mpr hne
  have hU_open : IsOpen {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} :=
    isOpen_lt (hF.sub continuous_const).norm continuous_const
  have hy₀_U : y₀ ∈ {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} := by
    change ‖F y₀ - F y₀‖ < ‖F y₀‖ / 2; rw [sub_self, norm_zero]; linarith
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y₀
  let Q := C.patch j
  have hy₀_fr : y₀ ∈ Q.norm.frameSet :=
    Q.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  let u₀ := Q.norm.chartToV y₀
  have hu₀ : u₀ ∈ Q.norm.frameCoord := Q.norm.chartToV_mem_frameCoord hy₀_fr
  have hpre_open : IsOpen
      (Q.norm.frameCoord ∩ Q.norm.chartFromV ⁻¹' {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2}) :=
    Q.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
      Q.norm.isOpen_frameCoord hU_open
  have hu₀_pre : u₀ ∈
      Q.norm.frameCoord ∩ Q.norm.chartFromV ⁻¹' {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} :=
    ⟨hu₀, show Q.norm.chartFromV u₀ ∈ {y : M | ‖F y - F y₀‖ < ‖F y₀‖ / 2} by
      rwa [Q.norm.chartFromV_chartToV hy₀_fr]⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open u₀ hu₀_pre
  let b : ContDiffBump u₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcb_sub : Metric.closedBall u₀ (r / 2) ⊆ Q.norm.frameCoord := fun u hu ↦
    (hr_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
  let K₀ : Set M := Q.norm.chartFromV '' Metric.closedBall u₀ (r / 2)
  have hK₀_cl : IsClosed K₀ :=
    ((isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      (Q.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.mono hcb_sub)).isClosed
  let χ : M → ℝ := fun y ↦ if y ∈ Q.norm.frameSet then b (Q.norm.chartToV y) else 0
  have hχ_nn : ∀ y : M, 0 ≤ χ y := fun y ↦ by
    dsimp only [χ]; split_ifs
    · exact b.nonneg
    · exact le_rfl
  have hχ_zero : ∀ y ∉ K₀, χ y = 0 := fun y hy ↦ by
    dsimp only [χ]; split_ifs with hyQ
    · have hnot : Q.norm.chartToV y ∉ Metric.closedBall u₀ (r / 2) := fun hmem ↦
        hy ⟨Q.norm.chartToV y, hmem, Q.norm.chartFromV_chartToV hyQ⟩
      exact b.zero_of_le_dist (not_le.mp (show ¬ dist (Q.norm.chartToV y) u₀ ≤ r / 2 from hnot)).le
    · rfl
  have hχ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ := fun y ↦ by
    by_cases hy : y ∈ Q.norm.frameSet
    · have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z ↦ b (Q.norm.chartToV z)) Q.norm.frameSet :=
        b.contDiff.contMDiff.comp_contMDiffOn Q.norm.contMDiffOn_chartToV
      refine (hmd.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hy] with z hz
      dsimp only [χ]; simp [hz]
    · have hy_not : y ∉ K₀ := fun ⟨u, hu, huy⟩ ↦
        hy (huy ▸ Q.norm.chartFromV_mem_frameSet (hcb_sub hu))
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK₀_cl.isOpen_compl.mem_nhds hy_not] with z hz
      exact hχ_zero z hz
  have hχ_y₀ : χ y₀ = 1 := by
    dsimp only [χ]; simp only [hy₀_fr, ↓reduceIte]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hχ_int : Integrable χ μ :=
    hχ_sm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_pos : 0 < ∫ y, χ y ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (x := y₀) hχ_sm.continuous hχ_int hχ_nn
      (by rw [hχ_y₀]; exact one_ne_zero)
  let I : ℝ := ∫ y, χ y ∂μ
  have h1 : Integrable (fun y ↦ χ y • F y₀) μ := hχ_int.smul_const (F y₀)
  have h2 : Integrable (fun y ↦ χ y • F y) μ :=
    (hχ_sm.continuous.smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_eq : I • F y₀ = ∫ y, χ y • (F y₀ - F y) ∂μ := by
    have hsm : I • F y₀ = ∫ y, χ y • F y₀ ∂μ := (integral_smul_const χ (F y₀)).symm
    rw [hsm, ← sub_zero (∫ y, χ y • F y₀ ∂μ), ← hint χ hχ_sm hχ_nn, ← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)
  have hpt_le : ∀ y : M, ‖χ y • (F y₀ - F y)‖ ≤ χ y * (‖F y₀‖ / 2) := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hχ_nn y)]
    by_cases hy : y ∈ K₀
    · obtain ⟨u, hu, rfl⟩ := hy
      have huU : ‖F (Q.norm.chartFromV u) - F y₀‖ < ‖F y₀‖ / 2 :=
        (hr_sub (Metric.closedBall_subset_ball (by linarith) hu)).2
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left huU.le (hχ_nn _)
    · rw [hχ_zero y hy, zero_mul, zero_mul]
  have hle : I * ‖F y₀‖ ≤ I * (‖F y₀‖ / 2) := by
    calc I * ‖F y₀‖ = ‖I • F y₀‖ := by rw [norm_smul, Real.norm_of_nonneg hI_pos.le]
      _ = ‖∫ y, χ y • (F y₀ - F y) ∂μ‖ := by rw [hdiff_eq]
      _ ≤ ∫ y, ‖χ y • (F y₀ - F y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, χ y * (‖F y₀‖ / 2) ∂μ :=
          integral_mono ((h1.sub h2).congr (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)).norm
            (hχ_int.mul_const _) hpt_le
      _ = I * (‖F y₀‖ / 2) := integral_mul_const _ _
  nlinarith

/-- Kernel localization from integral operators on `C^∞` spinor sections: if `A, B` produce
continuous integrands on smooth spinors and define the same integral operator, then `A = B`. -/
theorem eq_of_integral_apply_eq_spin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {x : M}
    {A B : ∀ y : M, SpinKernelFiber P x y}
    (hA_cont : ∀ β : Π y : M, SpinSpace P y, IsSmoothSpinor P ∞ β →
      Continuous (fun y ↦ A y (β y)))
    (hB_cont : ∀ β : Π y : M, SpinSpace P y, IsSmoothSpinor P ∞ β →
      Continuous (fun y ↦ B y (β y)))
    (heq : ∀ σ : Π y : M, SpinSpace P y, IsSmoothSpinor P ∞ σ →
      ∫ y, A y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ y, B y (σ y) ∂riemannianVolume 𝓘(ℝ, E) M)
    (y : M) : A y = B y := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  refine ContinuousLinearMap.ext fun v₀ ↦ ?_
  obtain ⟨β, hβ_sm, hβ_val⟩ := exists_isSmoothSpinor_eq_at C y v₀
  have hzero := eq_zero_of_integral_smul_eq_zero_spin C
    (F := fun z ↦ A z (β z) - B z (β z))
    ((hA_cont β hβ_sm).sub (hB_cont β hβ_sm))
    (fun χ hχ _ ↦ by
      have hσ_sm : IsSmoothSpinor P ∞ (fun z ↦ χ z • β z) := fun z ↦
        (hχ z).smul_section (hβ_sm z)
      have h1 : Integrable (fun z ↦ A z (χ z • β z)) (riemannianVolume 𝓘(ℝ, E) M) := by
        have hc : Continuous (fun z ↦ χ z • A z (β z)) := hχ.continuous.smul (hA_cont β hβ_sm)
        have hEq1 : (fun z ↦ A z (χ z • β z)) = fun z ↦ χ z • A z (β z) := funext fun z ↦
          (A z).map_smul_of_tower (χ z) (β z)
        rw [hEq1]
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun z ↦ B z (χ z • β z)) (riemannianVolume 𝓘(ℝ, E) M) := by
        have hc : Continuous (fun z ↦ χ z • B z (β z)) := hχ.continuous.smul (hB_cont β hβ_sm)
        have hEq2 : (fun z ↦ B z (χ z • β z)) = fun z ↦ χ z • B z (β z) := funext fun z ↦
          (B z).map_smul_of_tower (χ z) (β z)
        rw [hEq2]
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hEq_fun : (fun z ↦ χ z • (A z (β z) - B z (β z))) =
          fun z ↦ A z (χ z • β z) - B z (χ z • β z) := funext fun z ↦ by
        rw [smul_sub, (A z).map_smul_of_tower, (B z).map_smul_of_tower]
      rw [hEq_fun, integral_sub h1 h2, heq _ hσ_sm, sub_self]) y
  rw [hβ_val] at hzero
  exact sub_eq_zero.mp hzero

/-! ### 2. `N`-independence and `C^∞` regularity bootstrap -/

/-- Functional equality `spinHeatOp C t σ = spinHeatOpApprox C (2 * (k + 1) + 3) t σ`. -/
theorem spinHeatOp_eq {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (t : ℝ) (σ : Π x : M, SpinSpace P x) :
    spinHeatOp C t σ = spinHeatOpApprox C (2 * (k + 1) + 3) t σ :=
  funext fun x ↦ spinHeatOp_def C t σ x

/-- `spinHeatOpApprox C N t σ` is independent of the parametrix order `N ≥ 2 * (k + 1) + 3`. -/
theorem spinHeatOpApprox_eq_spinHeatOp {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) + 3 ≤ N) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    spinHeatOpApprox C N t σ = spinHeatOp C t σ := by
  let N₀ : ℕ := 2 * (k + 1) + 3
  have hN0 : 2 * (k + 1) ≤ N := by omega
  have hmN : 2 + 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  have hN₀0 : 2 * (k + 1) ≤ N₀ := by omega
  have hm0 : 2 + 4 ≤ 2 * (N₀ - 2 * (k + 1)) := by omega
  let u : ℝ → Π x : M, SpinSpace P x := fun s ↦ spinHeatOpApprox C N s σ - spinHeatOp C s σ
  have hu_sm : ∀ {s : ℝ}, 0 < s → IsSmoothSpinor P 2 (u s) := fun {s} hs ↦ by
    have h1 : IsSmoothSpinor P 2 (spinHeatOpApprox C N s σ) := by
      exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN0 hmN hs hσ
    have h2 : IsSmoothSpinor P 2 (spinHeatOp C s σ) := by
      rw [spinHeatOp_eq]; exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN₀0 hm0 hs hσ
    exact isSmoothSpinor_sub h1 h2
  have hu_pde : ∀ {s : ℝ}, 0 < s → ∀ x : M,
      HasDerivAt (fun τ ↦ u τ x) (-spinLaplacianFun P S (u s) x) s := fun {s} hs x ↦ by
    have h1 := hasDerivAt_spinHeatOpApprox C hN hs hσ x
    have h2 := hasDerivAt_spinHeatOpApprox C (le_refl N₀) hs hσ x
    have hsm1 : IsSmoothSpinor P 2 (spinHeatOpApprox C N s σ) := by
      exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN0 hmN hs hσ
    have hsm2 : IsSmoothSpinor P 2 (spinHeatOp C s σ) := by
      rw [spinHeatOp_eq]; exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN₀0 hm0 hs hσ
    have hlap : spinLaplacianFun P S (u s) x =
        spinLaplacianFun P S (spinHeatOpApprox C N s σ) x -
          spinLaplacianFun P S (spinHeatOp C s σ) x :=
      spinLaplacianFun_sub hdim o P S hsm1 hsm2 x
    have hd := h1.sub h2
    have hEq_d : -spinLaplacianFun P S (spinHeatOpApprox C N s σ) x -
        -spinLaplacianFun P S (spinHeatOpApprox C N₀ s σ) x = -spinLaplacianFun P S (u s) x := by
      rw [← spinHeatOp_eq C s σ, hlap]; abel
    rw [hEq_d] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [u, spinHeatOp_def, N₀])
  have hu_bd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ x : M,
        spinNorm P x (u s x) ≤ B ∧
        spinNorm P x (spinLaplacianFun P S (u s) x) ≤ B := by
    intro t₁ t₂ ht₁ ht₁₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ :=
      exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C hN ht₁ ht₁₂ hσ
    obtain ⟨B₂, hB₂_nn, hB₂⟩ :=
      exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C (le_refl N₀) ht₁ ht₁₂ hσ
    refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hsm1 : IsSmoothSpinor P 2 (spinHeatOpApprox C N s σ) := by
      exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN0 hmN hs_pos hσ
    have hsm2 : IsSmoothSpinor P 2 (spinHeatOp C s σ) := by
      rw [spinHeatOp_eq]; exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN₀0 hm0 hs_pos hσ
    refine ⟨?_, ?_⟩
    · have htr : u s x = spinHeatOpApprox C N s σ x + (-spinHeatOp C s σ x) := by
        simp [u, sub_eq_add_neg]
      rw [htr]
      refine (spinNorm_add_le P x _ _).trans ?_
      rw [spinNorm_eq_norm P x (-_), norm_neg, ← spinNorm_eq_norm P x, spinHeatOp_def]
      exact add_le_add (hB₁ s hs x).1 (hB₂ s hs x).1
    · have hlap : spinLaplacianFun P S (u s) x =
          spinLaplacianFun P S (spinHeatOpApprox C N s σ) x +
            (-spinLaplacianFun P S (spinHeatOp C s σ) x) := by
        rw [← sub_eq_add_neg]
        exact spinLaplacianFun_sub hdim o P S hsm1 hsm2 x
      rw [hlap]
      refine (spinNorm_add_le P x _ _).trans ?_
      rw [spinNorm_eq_norm P x (-_), norm_neg, ← spinNorm_eq_norm P x, spinHeatOp_eq]
      exact add_le_add (hB₁ s hs x).2 (hB₂ s hs x).2
  have hu_init : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x (u s x) < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      exists_approx_id_spinHeatOpApprox C hN0 (by omega) hσ (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      exists_approx_id_spinHeatOpApprox C hN₀0 (by omega) hσ (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs x ↦ ?_⟩
    have hs1 : s ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hs2 : s ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hsplit : u s x = (spinHeatOpApprox C N s σ x - σ x) + -(spinHeatOp C s σ x - σ x) := by
      simp [u]
    rw [hsplit]
    calc spinNorm P x
            ((spinHeatOpApprox C N s σ x - σ x) + -(spinHeatOp C s σ x - σ x))
        ≤ spinNorm P x (spinHeatOpApprox C N s σ x - σ x) +
            spinNorm P x (-(spinHeatOp C s σ x - σ x)) :=
          spinNorm_add_le P x _ _
      _ = spinNorm P x (spinHeatOpApprox C N s σ x - σ x) +
            spinNorm P x (spinHeatOpApprox C N₀ s σ x - σ x) := by
          rw [spinNorm_eq_norm P x (-_), norm_neg, ← spinNorm_eq_norm P x, spinHeatOp_def]
      _ < ε / 2 + ε / 2 := add_lt_add (hδ₁ s hs1 x) (hδ₂ s hs2 x)
      _ = ε := add_halves ε
  have hzero := eq_zero_of_spinHeat_solution hdim o P S hu_sm hu_pde hu_bd hu_init ht
  exact sub_eq_zero.mp hzero

/-- **`N`-independence of the spin heat kernel**: for all `2 * (k + 1) + 3 ≤ N`, `t > 0`, and
`x, y : M`, `spinHeatKernelApprox C N t x y = spinHeatKernel C t x y`. -/
theorem spinHeatKernelApprox_eq_spinHeatKernel {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) + 3 ≤ N) {t : ℝ} (ht : 0 < t) (x y : M) :
    spinHeatKernelApprox C N t x y = spinHeatKernel C t x y := by
  have hN0 : 2 * (k + 1) ≤ N := by omega
  have hN4 : 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  have h04 : 4 ≤ 2 * (2 * (k + 1) + 3 - 2 * (k + 1)) := by omega
  refine eq_of_integral_apply_eq_spin C
    (A := fun z ↦ spinHeatKernelApprox C N t x z) (B := fun z ↦ spinHeatKernel C t x z)
    (fun β hβ ↦ continuous_spinHeatKernelApprox_apply C hN0 hN4 ht (hβ.of_le (by simp)) x)
    (fun β hβ ↦ by
      simp_rw [spinHeatKernel_def]
      exact continuous_spinHeatKernelApprox_apply C (by omega) h04 ht (hβ.of_le (by simp)) x)
    (fun σ hσ ↦ ?_) y
  have hop := congr_fun (spinHeatOpApprox_eq_spinHeatOp C hN ht (hσ.of_le (by simp))) x
  simpa only [spinHeatOpApprox_def, spinHeatOp_def, spinHeatKernel_def] using hop

/-- `C^∞` spatial regularity of `spinKernelInFrame Qx Py (spinHeatKernel C t)` on
`Qx.norm.frameCoord`. -/
theorem contDiffOn_spinKernelInFrame_spinHeatKernel {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (Qx Py : SpinFramePatch hdim o P S)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ ∞ (fun u ↦ spinKernelInFrame Qx Py (spinHeatKernel C t) u y)
      Qx.norm.frameCoord := by
  rw [contDiffOn_infty]
  intro m
  let N : ℕ := 2 * (k + 1) + m + 3
  have hN : 2 * (k + 1) + 3 ≤ N := by omega
  have hEq : (fun u ↦ spinKernelInFrame Qx Py (spinHeatKernel C t) u y) =
      fun u ↦ spinKernelInFrame Qx Py (spinHeatKernelApprox C N t) u y := by
    funext u
    by_cases hu : u ∈ Qx.norm.frameCoord
    · rw [spinKernelInFrame_of_mem Qx Py _ hu hy, spinKernelInFrame_of_mem Qx Py _ hu hy]
      simp_rw [← spinHeatKernelApprox_eq_spinHeatKernel C hN ht]
    · simp [spinKernelInFrame_of_not_mem, hu]
  rw [hEq]
  exact contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x C (by omega) (by omega) ht Qx Py hy

/-- `C^∞` smoothness in `x` of `x ↦ spinHeatKernel C t x y v_y` for every `t > 0`, `y`, `v_y`. -/
theorem isSmoothSpinor_spinHeatKernel_x {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞ (fun x ↦ spinHeatKernel C t x y v_y) := by
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) le_rfl fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x₀
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  refine ⟨Qx, hx₀, ?_⟩
  let w := spinToFrame Py hy v_y
  have hcd : ContDiffOn ℝ ∞
      (fun u ↦ spinKernelInFrame Qx Py (spinHeatKernel C t) u y w) Qx.norm.frameCoord :=
    (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w).contDiff.comp_contDiffOn
      (contDiffOn_spinKernelInFrame_spinHeatKernel C ht Qx Py hy)
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) ∞
      (fun x ↦ spinKernelInFrame Qx Py (spinHeatKernel C t) (Qx.norm.chartToV x) y w)
      Qx.norm.frameSet :=
    hcd.contMDiffOn.comp Qx.norm.contMDiffOn_chartToV fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hmd.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  have h1 := spinToFrame_kernel_apply_eq Qx Py (spinHeatKernel C t)
    (Qx.norm.chartToV_mem_frameCoord hx) hy v_y
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinToFrame Qx hx' (spinHeatKernel C t x' y v_y) =
        spinToFrame Qx hx (spinHeatKernel C t x y v_y) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hx), spinToFrame_eq_toLp Qx hx] at h1
  dsimp only [w]
  rw [h1]

/-- **`C^∞` regularity for arbitrary `L¹` patch-supported kernel integrals** against
`spinHeatKernel C t` (`t > 0`): directly proves `C^∞` regularity of `L²` eigenspinors of the
spin heat operator. -/
theorem contDiffOn_integral_spinKernelInFrame_spinHeatKernel_infty {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches)
    {t : ℝ} (ht : 0 < t) {g : M → SpinCoordSpace Fpos Fneg}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    ContDiffOn ℝ ∞
      (fun u ↦ ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M)
      Qx.norm.frameCoord := by
  rw [contDiffOn_infty]
  intro m
  let N : ℕ := 2 * (k + 1) + m + 3
  have hN : 2 * (k + 1) + 3 ≤ N := by omega
  have hEq : (fun u ↦ ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M) =
      fun u ↦ ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M := by
    funext u
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases h : u ∈ Qx.norm.frameCoord ∧ y ∈ (C.patch r).norm.frameSet
    · rw [spinKernelInFrame_of_mem Qx _ _ h.1 h.2, spinKernelInFrame_of_mem Qx _ _ h.1 h.2]
      simp_rw [← spinHeatKernelApprox_eq_spinHeatKernel C hN ht]
    · rw [not_and_or] at h
      rcases h with hu | hy
      · simp [spinKernelInFrame_of_not_mem, hu]
      · simp [spinKernelInFrame_of_not_mem, hy]
  rw [hEq]
  exact (contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C (by omega) (by omega) Qx r ht
    hg_int hg_supp).1

/-- `spinHeatOp C t σ` is `C^∞` smooth on `M` for any `C^0` spinor section `σ` and `t > 0`. -/
theorem isSmoothSpinor_spinHeatOp {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    IsSmoothSpinor P ∞ (spinHeatOp C t σ) := by
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) le_rfl fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  rw [contMDiffAt_infty]
  intro m
  let N : ℕ := 2 * (k + 1) + m + 3
  have hN : 2 * (k + 1) + 3 ≤ N := by omega
  have hop : spinHeatOp C t σ = spinHeatOpApprox C N t σ :=
    (spinHeatOpApprox_eq_spinHeatOp C hN ht hσ).symm
  rw [hop]
  have hsm := isSmoothSpinor_spinHeatOpApprox C (by omega : 2 * (k + 1) ≤ N)
    (by omega : m + 4 ≤ 2 * (N - 2 * (k + 1))) ht hσ
  have hcd := contDiffOn_spinToFrame_of_isSmoothSpinor Qx hsm
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) (m : WithTop ℕ∞)
      (fun x ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Qx.spinFrame b (Qx.norm.chartFromV (Qx.norm.chartToV x)),
          spinHeatOpApprox C N t σ (Qx.norm.chartFromV (Qx.norm.chartToV x))⟫_ℝ))
      Qx.norm.frameSet :=
    hcd.contMDiffOn.comp (Qx.norm.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hmd.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [Qx.norm.chartFromV_chartToV hx]

/-! ### 3. Joint continuity helper and semigroup property -/

/-- Uniform Lipschitz-in-time estimate for `spinHeatOp C` on a compact `[t₁, t₂] ⊂ (0, ∞)`. -/
theorem exists_lipschitz_spinHeatOp_on_Icc {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
      spinNorm P x (spinHeatOp C t σ x - spinHeatOp C s σ x) ≤ B * |t - s| := by
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl (2 * (k + 1) + 3)) ht₁ ht₁₂ hσ
  refine ⟨B, hB_nn, fun s hs t ht x ↦ ?_⟩
  rw [spinHeatOp_def, spinHeatOp_def]
  exact spinNorm_sub_le_of_hasDerivAt P x ht₁₂
    (fun τ hτ ↦ hasDerivAt_spinHeatOpApprox C (le_refl (2 * (k + 1) + 3))
      (ht₁.trans_le hτ.1) hσ x)
    (fun τ hτ ↦ by
      rw [spinNorm_eq_norm, norm_neg, ← spinNorm_eq_norm]
      exact (hB τ hτ x).2) hs ht

/-- **Operator semigroup property**:
`spinHeatOp C (t + s) σ = spinHeatOp C t (spinHeatOp C s σ)`. -/
theorem spinHeatOp_add_time {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    spinHeatOp C (t + s) σ = spinHeatOp C t (spinHeatOp C s σ) := by
  let N₀ : ℕ := 2 * (k + 1) + 3
  have hβ : IsSmoothSpinor P 0 (spinHeatOp C s σ) :=
    (isSmoothSpinor_spinHeatOp C hs hσ).of_le (by simp)
  let u : ℝ → Π x : M, SpinSpace P x :=
    fun τ ↦ spinHeatOp C (τ + s) σ - spinHeatOp C τ (spinHeatOp C s σ)
  have hu_sm : ∀ {τ : ℝ}, 0 < τ → IsSmoothSpinor P 2 (u τ) := fun {τ} hτ ↦
    isSmoothSpinor_sub ((isSmoothSpinor_spinHeatOp C (add_pos hτ hs) hσ).of_le (by simp))
      ((isSmoothSpinor_spinHeatOp C hτ hβ).of_le (by simp))
  have hu_pde : ∀ {τ : ℝ}, 0 < τ → ∀ x : M,
      HasDerivAt (fun r ↦ u r x) (-spinLaplacianFun P S (u τ) x) τ := fun {τ} hτ x ↦ by
    have hshift : HasDerivAt (fun r ↦ r + s) 1 τ := (hasDerivAt_id τ).add_const s
    have h1 := (hasDerivAt_spinHeatOpApprox C (le_refl N₀) (add_pos hτ hs) hσ x).scomp τ hshift
    rw [one_smul] at h1
    have h2 := hasDerivAt_spinHeatOpApprox C (le_refl N₀) hτ hβ x
    have hsm1 : IsSmoothSpinor P 2 (spinHeatOp C (τ + s) σ) :=
      (isSmoothSpinor_spinHeatOp C (add_pos hτ hs) hσ).of_le (by simp)
    have hsm2 : IsSmoothSpinor P 2 (spinHeatOp C τ (spinHeatOp C s σ)) :=
      (isSmoothSpinor_spinHeatOp C hτ hβ).of_le (by simp)
    have hlap : spinLaplacianFun P S (u τ) x =
        spinLaplacianFun P S (spinHeatOp C (τ + s) σ) x -
          spinLaplacianFun P S (spinHeatOp C τ (spinHeatOp C s σ)) x :=
      spinLaplacianFun_sub hdim o P S hsm1 hsm2 x
    have hd := h1.sub h2
    have hEq_d : -spinLaplacianFun P S (spinHeatOpApprox C N₀ (τ + s) σ) x -
        -spinLaplacianFun P S (spinHeatOpApprox C N₀ τ (spinHeatOp C s σ)) x =
        -spinLaplacianFun P S (u τ) x := by
      rw [← spinHeatOp_eq C (τ + s) σ, ← spinHeatOp_eq C τ (spinHeatOp C s σ), hlap]; abel
    rw [hEq_d] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      simp [u, spinHeatOp_def, N₀, Function.comp_def])
  have hu_bd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Icc t₁ t₂, ∀ x : M,
        spinNorm P x (u τ x) ≤ B ∧
        spinNorm P x (spinLaplacianFun P S (u τ) x) ≤ B := by
    intro t₁ t₂ ht₁ ht₁₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) (add_pos ht₁ hs) (by linarith : t₁ + s ≤ t₂ + s) hσ
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc C
      (le_refl N₀) ht₁ ht₁₂ hβ
    refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, fun τ hτ x ↦ ?_⟩
    have hτ_pos : 0 < τ := ht₁.trans_le hτ.1
    have hτs : τ + s ∈ Set.Icc (t₁ + s) (t₂ + s) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hsm1 : IsSmoothSpinor P 2 (spinHeatOp C (τ + s) σ) :=
      (isSmoothSpinor_spinHeatOp C (add_pos hτ_pos hs) hσ).of_le (by simp)
    have hsm2 : IsSmoothSpinor P 2 (spinHeatOp C τ (spinHeatOp C s σ)) :=
      (isSmoothSpinor_spinHeatOp C hτ_pos hβ).of_le (by simp)
    refine ⟨?_, ?_⟩
    · have htr : u τ x = spinHeatOp C (τ + s) σ x + (-spinHeatOp C τ (spinHeatOp C s σ) x) := by
        simp [u, sub_eq_add_neg]
      rw [htr]
      refine (spinNorm_add_le P x _ _).trans ?_
      rw [spinNorm_eq_norm P x (-_), norm_neg, ← spinNorm_eq_norm P x,
        spinHeatOp_def, spinHeatOp_def]
      exact add_le_add (hB₁ (τ + s) hτs x).1 (hB₂ τ hτ x).1
    · have hlap : spinLaplacianFun P S (u τ) x =
          spinLaplacianFun P S (spinHeatOp C (τ + s) σ) x +
            (-spinLaplacianFun P S (spinHeatOp C τ (spinHeatOp C s σ)) x) := by
        rw [← sub_eq_add_neg]
        exact spinLaplacianFun_sub hdim o P S hsm1 hsm2 x
      rw [hlap]
      refine (spinNorm_add_le P x _ _).trans ?_
      rw [spinNorm_eq_norm P x (-_), norm_neg, ← spinNorm_eq_norm P x,
        spinHeatOp_eq, spinHeatOp_eq]
      exact add_le_add (hB₁ (τ + s) hτs x).2 (hB₂ τ hτ x).2
  have hu_init : ∀ ε > 0, ∃ δ > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x (u τ x) < ε := fun ε hε ↦ by
    obtain ⟨B, hB_nn, hB⟩ := exists_lipschitz_spinHeatOp_on_Icc C hs (by linarith : s ≤ s + 1) hσ
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_approx_id_spinHeatOpApprox C (N := N₀)
      (by omega) (by omega) hβ (half_pos hε)
    let δ₁ : ℝ := min 1 ((ε / 2) / (B + 1))
    have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos (half_pos hε) (by linarith))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun τ hτ x ↦ ?_⟩
    have hτ_le1 : τ ≤ 1 := hτ.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hτ_lt : τ < (ε / 2) / (B + 1) :=
      hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h1 : spinNorm P x (spinHeatOp C (τ + s) σ x - spinHeatOp C s σ x) < ε / 2 := by
      have hlip := hB s ⟨le_rfl, by linarith⟩ (τ + s) ⟨by linarith [hτ.1], by linarith⟩ x
      have habs : |(τ + s) - s| = τ := by rw [add_sub_cancel_right, abs_of_pos hτ.1]
      rw [habs] at hlip
      calc spinNorm P x (spinHeatOp C (τ + s) σ x - spinHeatOp C s σ x)
          ≤ B * τ := hlip
        _ ≤ (B + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.1.le
        _ < (B + 1) * ((ε / 2) / (B + 1)) := mul_lt_mul_of_pos_left hτ_lt (by linarith)
        _ = ε / 2 := mul_div_cancel₀ _ (by linarith)
    have h2 : spinNorm P x (spinHeatOp C τ (spinHeatOp C s σ) x - spinHeatOp C s σ x) < ε / 2 := by
      rw [spinHeatOp_def]
      exact hδ₂ τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩ x
    have hsplit : u τ x = (spinHeatOp C (τ + s) σ x - spinHeatOp C s σ x) +
        -(spinHeatOp C τ (spinHeatOp C s σ) x - spinHeatOp C s σ x) := by simp [u]
    rw [hsplit]
    calc spinNorm P x ((spinHeatOp C (τ + s) σ x - spinHeatOp C s σ x) +
            -(spinHeatOp C τ (spinHeatOp C s σ) x - spinHeatOp C s σ x))
        ≤ spinNorm P x (spinHeatOp C (τ + s) σ x - spinHeatOp C s σ x) +
            spinNorm P x (-(spinHeatOp C τ (spinHeatOp C s σ) x - spinHeatOp C s σ x)) :=
          spinNorm_add_le P x _ _
      _ = spinNorm P x (spinHeatOp C (τ + s) σ x - spinHeatOp C s σ x) +
            spinNorm P x (spinHeatOp C τ (spinHeatOp C s σ) x - spinHeatOp C s σ x) := by
          rw [spinNorm_eq_norm P x (-_), norm_neg, ← spinNorm_eq_norm P x]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact sub_eq_zero.mp (eq_zero_of_spinHeat_solution hdim o P S hu_sm hu_pde hu_bd hu_init ht)

/-- Joint continuity of `(z, y) ↦ spinHeatKernel C t x z (spinHeatKernel C s z y (σ y))` on
`M × M`. -/
private theorem continuous_spinHeatKernel_comp_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : M)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    Continuous
      (fun p : M × M ↦ spinHeatKernel C t x p.1 (spinHeatKernel C s p.1 p.2 (σ p.2))) := by
  let N₀ : ℕ := 2 * (k + 1) + 3
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, y₀⟩
  obtain ⟨iz, hiz⟩ := C.normCover.exists_mem_support z₀
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y₀
  let Pz := C.patch iz
  let Py := C.patch iy
  have hz₀ : z₀ ∈ Pz.norm.frameSet :=
    Pz.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iz hiz)
  have hy₀ : y₀ ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hjt1 := continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < t + 1 by linarith) Qx Pz
  have hjt2 := continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < s + 1 by linarith) Pz Py
  have hK1 : ContinuousAt
      (fun z ↦ spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) z) z₀ := by
    have hk_eq : spinHeatKernel C t = spinHeatKernelApprox C N₀ t :=
      funext₂ fun a b ↦ spinHeatKernel_def C t a b
    have hc : ContinuousOn
        (fun z ↦ spinKernelInFrame Qx Pz (spinHeatKernelApprox C N₀ t) (Qx.norm.chartToV x)
          (Pz.norm.chartFromV (Pz.norm.chartToV z)))
        Pz.norm.frameSet := by
      refine hjt1.comp (continuousOn_const.prodMk (continuousOn_const.prodMk
        Pz.norm.contMDiffOn_chartToV.continuousOn)) ?_
      intro z hz
      exact ⟨⟨ht, by linarith⟩, Qx.norm.chartToV_mem_frameCoord hx,
        Pz.norm.chartToV_mem_frameCoord hz⟩
    rw [hk_eq]
    exact (hc.congr fun z hz ↦ by rw [Pz.norm.chartFromV_chartToV hz]).continuousAt
      (Pz.norm.isOpen_frameSet.mem_nhds hz₀)
  have hK2 : ContinuousAt
      (fun p : M × M ↦ spinKernelInFrame Pz Py (spinHeatKernel C s) (Pz.norm.chartToV p.1) p.2)
      (z₀, y₀) := by
    have hk_eq : spinHeatKernel C s = spinHeatKernelApprox C N₀ s :=
      funext₂ fun a b ↦ spinHeatKernel_def C s a b
    have hc : ContinuousOn
        (fun p : M × M ↦ spinKernelInFrame Pz Py (spinHeatKernelApprox C N₀ s)
          (Pz.norm.chartToV p.1) (Py.norm.chartFromV (Py.norm.chartToV p.2)))
        (Pz.norm.frameSet ×ˢ Py.norm.frameSet) := by
      refine hjt2.comp (continuousOn_const.prodMk
        ((Pz.norm.contMDiffOn_chartToV.continuousOn.comp continuousOn_fst
            (fun (p : M × M) (h : p ∈ Pz.norm.frameSet ×ˢ Py.norm.frameSet) ↦ h.1)).prodMk
          (Py.norm.contMDiffOn_chartToV.continuousOn.comp continuousOn_snd
            (fun (p : M × M) (h : p ∈ Pz.norm.frameSet ×ˢ Py.norm.frameSet) ↦ h.2)))) ?_
      intro p hp
      exact ⟨⟨hs, by linarith⟩, Pz.norm.chartToV_mem_frameCoord hp.1,
        Py.norm.chartToV_mem_frameCoord hp.2⟩
    rw [hk_eq]
    exact (hc.congr fun p hp ↦ by rw [Py.norm.chartFromV_chartToV hp.2]).continuousAt
      ((Pz.norm.isOpen_frameSet.prod Py.norm.isOpen_frameSet).mem_nhds ⟨hz₀, hy₀⟩)
  have hσ_c : ContinuousAt
      (fun y ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Py.spinFrame b y, σ y⟫_ℝ) : M → SpinCoordSpace Fpos Fneg) y₀ :=
    (continuousOn_spinToFrame_of_isSmoothSpinor Py hσ).continuousAt
      (Py.norm.isOpen_frameSet.mem_nhds hy₀)
  let back := frameToSpin Qx hx
  have hK1' : ContinuousAt
      (fun p : M × M ↦ spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) p.1)
      (z₀, y₀) := by
    change ContinuousAt
      ((fun z ↦ spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) z) ∘ Prod.fst)
      (z₀, y₀)
    exact hK1.comp continuousAt_fst
  have hσ_c' : ContinuousAt
      (fun p : M × M ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Py.spinFrame b p.2, σ p.2⟫_ℝ) : M × M → SpinCoordSpace Fpos Fneg) (z₀, y₀) := by
    change ContinuousAt
      ((fun y ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Py.spinFrame b y, σ y⟫_ℝ) : M → SpinCoordSpace Fpos Fneg) ∘ Prod.snd) (z₀, y₀)
    exact hσ_c.comp continuousAt_snd
  have hmid : ContinuousAt
      (fun p : M × M ↦ back (spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) p.1
        (spinKernelInFrame Pz Py (spinHeatKernel C s) (Pz.norm.chartToV p.1) p.2
          (WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
            ⟪Py.spinFrame b p.2, σ p.2⟫_ℝ))))) (z₀, y₀) :=
    back.continuous.continuousAt.comp (hK1'.clm_apply (hK2.clm_apply hσ_c'))
  refine hmid.congr ?_
  filter_upwards [(Pz.norm.isOpen_frameSet.prod Py.norm.isOpen_frameSet).mem_nhds ⟨hz₀, hy₀⟩]
    with p hp
  rcases hp with ⟨hp1, hp2⟩
  dsimp only [back]
  rw [← spinToFrame_eq_toLp Py hp2 (σ p.2)]
  have h2 := spinToFrame_kernel_apply_eq Pz Py (spinHeatKernel C s)
    (Pz.norm.chartToV_mem_frameCoord hp1) hp2 (σ p.2)
  have hcongr2 : ∀ {z' : M} (hz' : z' ∈ Pz.norm.frameSet), z' = p.1 →
      spinToFrame Pz hz' (spinHeatKernel C s z' p.2 (σ p.2)) =
        spinToFrame Pz hp1 (spinHeatKernel C s p.1 p.2 (σ p.2)) := by
    rintro _ _ rfl; rfl
  rw [hcongr2 _ (Pz.norm.chartFromV_chartToV hp1)] at h2
  rw [← h2]
  have h1 := spinToFrame_kernel_apply_eq Qx Pz (spinHeatKernel C t)
    (Qx.norm.chartToV_mem_frameCoord hx) hp1 (spinHeatKernel C s p.1 p.2 (σ p.2))
  have hcongr1 : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinToFrame Qx hx' (spinHeatKernel C t x' p.1 (spinHeatKernel C s p.1 p.2 (σ p.2))) =
        spinToFrame Qx hx (spinHeatKernel C t x p.1 (spinHeatKernel C s p.1 p.2 (σ p.2))) := by
    rintro _ _ rfl; rfl
  rw [hcongr1 _ (Qx.norm.chartFromV_chartToV hx)] at h1
  rw [← h1]
  exact frameToSpin_spinToFrame Qx hx _

/-- Integrability of `z ↦ (spinHeatKernel C t x z).comp (spinHeatKernel C s z y)`. -/
theorem integrable_spinHeatKernel_comp {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : M) :
    Integrable (fun z ↦ (spinHeatKernel C t x z).comp (spinHeatKernel C s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hcont : Continuous (fun z ↦ (spinHeatKernel C t x z).comp (spinHeatKernel C s z y)) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨iz, hiz⟩ := C.normCover.exists_mem_support z₀
    let Pz := C.patch iz
    have hz₀ : z₀ ∈ Pz.norm.frameSet :=
      Pz.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iz hiz)
    have hjt1 := continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C
      (N := 2 * (k + 1) + 3) (by omega) (by omega) (show 0 < t + 1 by linarith) Qx Pz
    have hjt2 := continuousOn_spinKernelInFrame_spinHeatKernelApprox_joint C
      (N := 2 * (k + 1) + 3) (by omega) (by omega) (show 0 < s + 1 by linarith) Pz Py
    have hK1 : ContinuousAt
        (fun z ↦ spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) z) z₀ := by
      have hk_eq : spinHeatKernel C t = spinHeatKernelApprox C (2 * (k + 1) + 3) t :=
        funext₂ fun a b ↦ spinHeatKernel_def C t a b
      have hc : ContinuousOn
          (fun z ↦ spinKernelInFrame Qx Pz (spinHeatKernelApprox C (2 * (k + 1) + 3) t)
            (Qx.norm.chartToV x) (Pz.norm.chartFromV (Pz.norm.chartToV z)))
          Pz.norm.frameSet := by
        refine hjt1.comp (continuousOn_const.prodMk (continuousOn_const.prodMk
          Pz.norm.contMDiffOn_chartToV.continuousOn)) ?_
        intro z hz
        exact ⟨⟨ht, by linarith⟩, Qx.norm.chartToV_mem_frameCoord hx,
          Pz.norm.chartToV_mem_frameCoord hz⟩
      rw [hk_eq]
      exact (hc.congr fun z hz ↦ by rw [Pz.norm.chartFromV_chartToV hz]).continuousAt
        (Pz.norm.isOpen_frameSet.mem_nhds hz₀)
    have hK2 : ContinuousAt
        (fun z ↦ spinKernelInFrame Pz Py (spinHeatKernel C s) (Pz.norm.chartToV z) y) z₀ := by
      have hk_eq : spinHeatKernel C s = spinHeatKernelApprox C (2 * (k + 1) + 3) s :=
        funext₂ fun a b ↦ spinHeatKernel_def C s a b
      have hc : ContinuousOn
          (fun z ↦ spinKernelInFrame Pz Py (spinHeatKernelApprox C (2 * (k + 1) + 3) s)
            (Pz.norm.chartToV z) (Py.norm.chartFromV (Py.norm.chartToV y)))
          Pz.norm.frameSet := by
        refine hjt2.comp (continuousOn_const.prodMk
          (Pz.norm.contMDiffOn_chartToV.continuousOn.prodMk continuousOn_const)) ?_
        intro z hz
        exact ⟨⟨hs, by linarith⟩, Pz.norm.chartToV_mem_frameCoord hz,
          Py.norm.chartToV_mem_frameCoord hy⟩
      rw [hk_eq]
      exact (hc.congr fun z _ ↦ by rw [Py.norm.chartFromV_chartToV hy]).continuousAt
        (Pz.norm.isOpen_frameSet.mem_nhds hz₀)
    have hcomp_c : ContinuousAt
        (fun z ↦ spinFrameKernelCoordInv Qx Py hx hy
          ((spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) z).comp
            (spinKernelInFrame Pz Py (spinHeatKernel C s) (Pz.norm.chartToV z) y))) z₀ :=
      (spinFrameKernelCoordInv Qx Py hx hy).continuous.continuousAt.comp (hK1.clm_comp hK2)
    refine hcomp_c.congr ?_
    filter_upwards [Pz.norm.isOpen_frameSet.mem_nhds hz₀] with z hz
    have h1 : spinKernelInFrame Qx Pz (spinHeatKernel C t) (Qx.norm.chartToV x) z =
        spinFrameKernelCoord Qx Pz hx hz (spinHeatKernel C t x z) := by
      rw [spinKernelInFrame_of_mem Qx Pz (spinHeatKernel C t)
        (Qx.norm.chartToV_mem_frameCoord hx) hz]
      have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
          spinFrameKernelCoord Qx Pz hx' hz (spinHeatKernel C t x' z) =
            spinFrameKernelCoord Qx Pz hx hz (spinHeatKernel C t x z) := by
        rintro _ _ rfl; rfl
      exact hcongr _ (Qx.norm.chartFromV_chartToV hx)
    have h2 : spinKernelInFrame Pz Py (spinHeatKernel C s) (Pz.norm.chartToV z) y =
        spinFrameKernelCoord Pz Py hz hy (spinHeatKernel C s z y) := by
      rw [spinKernelInFrame_of_mem Pz Py (spinHeatKernel C s)
        (Pz.norm.chartToV_mem_frameCoord hz) hy]
      have hcongr : ∀ {z' : M} (hz' : z' ∈ Pz.norm.frameSet), z' = z →
          spinFrameKernelCoord Pz Py hz' hy (spinHeatKernel C s z' y) =
            spinFrameKernelCoord Pz Py hz hy (spinHeatKernel C s z y) := by
        rintro _ _ rfl; rfl
      exact hcongr _ (Pz.norm.chartFromV_chartToV hz)
    rw [h1, h2, spinFrameKernelCoord_comp]
    change spinFrameToKernel Qx Py hx hy
        (spinFrameKernelCoord Qx Py hx hy
          ((spinHeatKernel C t x z).comp (spinHeatKernel C s z y))) =
      (spinHeatKernel C t x z).comp (spinHeatKernel C s z y)
    exact spinFrameToKernel_spinFrameKernelCoord Qx Py hx hy _
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Kernel semigroup property (Chapman–Kolmogorov)**:
`spinSpatialKernelComp (spinHeatKernel C t) (spinHeatKernel C s) x y =`
`spinHeatKernel C (t + s) x y`. -/
theorem spinSpatialKernelComp_spinHeatKernel {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : M) :
    spinSpatialKernelComp (spinHeatKernel C t) (spinHeatKernel C s) x y =
      spinHeatKernel C (t + s) x y := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  refine eq_of_integral_apply_eq_spin C
    (A := fun z ↦ spinSpatialKernelComp (spinHeatKernel C t) (spinHeatKernel C s) x z)
    (B := fun z ↦ spinHeatKernel C (t + s) x z) ?_ ?_ ?_ y
  · intro β hβ
    have hcont_joint := continuous_spinHeatKernel_comp_apply C ht hs x (hβ.of_le (by simp))
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_joint.continuousOn
    have hEq : (fun z ↦ spinSpatialKernelComp (spinHeatKernel C t) (spinHeatKernel C s) x z (β z)) =
        fun z ↦ ∫ w, spinHeatKernel C t x w (spinHeatKernel C s w z (β z)) ∂μ :=
      funext fun z ↦ spinSpatialKernelComp_apply (integrable_spinHeatKernel_comp C ht hs x z) (β z)
    rw [hEq]
    refine continuous_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
    · intro z
      exact (hcont_joint.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro z
      exact ae_of_all _ fun w ↦ (hB (w, z) (Set.mem_univ _)).trans (le_max_left _ _)
    · exact ae_of_all _ fun w ↦ hcont_joint.comp (continuous_const.prodMk continuous_id)
  · intro β hβ
    simp_rw [spinHeatKernel_def]
    exact continuous_spinHeatKernelApprox_apply C (N := 2 * (k + 1) + 3) (by omega) (by omega)
      (add_pos ht hs) (hβ.of_le (by simp)) x
  · intro σ hσ
    have hσ0 : IsSmoothSpinor P 0 σ := hσ.of_le (by simp)
    have hop := congr_fun (spinHeatOp_add_time C ht hs hσ0) x
    rw [spinHeatOp_def, spinHeatOp_def, spinHeatOpApprox_def, spinHeatOpApprox_def] at hop
    have hcont_joint := continuous_spinHeatKernel_comp_apply C ht hs x hσ0
    have hint_prod : Integrable
        (fun p : M × M ↦ spinHeatKernel C t x p.1 (spinHeatKernel C s p.1 p.2 (σ p.2)))
        (μ.prod μ) :=
      hcont_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hinner : ∀ z : M, spinHeatKernel C t x z (spinHeatOp C s σ z) =
        ∫ w, spinHeatKernel C t x z (spinHeatKernel C s z w (σ w)) ∂μ := fun z ↦ by
      rw [spinHeatOp_def, spinHeatOpApprox_def]
      simp_rw [spinHeatKernel_def]
      let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
      let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
      let _ : FiniteDimensional ℝ (SpinSpace P z) := spinSpace_finiteReal P z
      let _ : CompleteSpace (SpinSpace P z) := FiniteDimensional.completeSpace ℝ (SpinSpace P z)
      exact (((spinHeatKernelApprox C (2 * (k + 1) + 3) t x z).restrictScalars ℝ).integral_comp_comm
        (integrable_spinHeatKernelApprox_apply C (N := 2 * (k + 1) + 3)
          (by omega) (by omega) hs hσ0 z)).symm
    have hlhs : ∫ w, spinSpatialKernelComp (spinHeatKernel C t) (spinHeatKernel C s) x w (σ w) ∂μ =
        ∫ w, ∫ z, spinHeatKernel C t x z (spinHeatKernel C s z w (σ w)) ∂μ ∂μ :=
      integral_congr_ae (ae_of_all _ fun w ↦
        spinSpatialKernelComp_apply (integrable_spinHeatKernel_comp C ht hs x w) (σ w))
    rw [hlhs, ← integral_integral_swap hint_prod]
    calc ∫ z, ∫ w, spinHeatKernel C t x z (spinHeatKernel C s z w (σ w)) ∂μ ∂μ
        = ∫ z, spinHeatKernel C t x z (spinHeatOp C s σ z) ∂μ :=
          integral_congr_ae (ae_of_all _ fun z ↦ (hinner z).symm)
      _ = ∫ z, spinHeatKernelApprox C (2 * (k + 1) + 3) t x z (spinHeatOp C s σ z) ∂μ := by
          simp_rw [spinHeatKernel_def]
      _ = ∫ w, spinHeatKernelApprox C (2 * (k + 1) + 3) (t + s) x w (σ w) ∂μ := hop.symm
      _ = ∫ w, spinHeatKernel C (t + s) x w (σ w) ∂μ := by simp_rw [spinHeatKernel_def]

end SpinHeatPropsSection

end IndexTheory

end
