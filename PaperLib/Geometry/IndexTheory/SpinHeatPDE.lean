/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinHeatKernel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Operator Smoothness, Uniform `2`-Jet Laplacian Bounds, and Heat PDE on Spinors

This module lifts the pointwise kernel properties from `SpinHeatKernel` to the integral spin heat
operator `spinHeatOpApprox C N t σ`:

## Main results

- `TauCeti.contDiffOn_spinToFrame_of_isSmoothSpinor`: `C^n` frame-coordinate regularity for any
  `C^n` spinor section on a `SpinFramePatch`.
- `TauCeti.exists_bound_spinNorm_spinLaplacianFun_of_compact`: uniform `2`-jet operator bound for
  `spinLaplacianFun` on compact subsets of `Q.norm.frameCoord`.
- `TauCeti.isSmoothSpinor_spinHeatOpApprox`: `C^m` smoothness of `spinHeatOpApprox C N t σ` for
  any `C^0` spinor section `σ` when `m + 4 ≤ 2 * (N - 2 * (k + 1))`.
- `TauCeti.exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc`: uniform `spinNorm` bounds
  for both `spinHeatOpApprox C N t σ` and `spinLaplacianFun P S (spinHeatOpApprox C N t σ)` on
  `[t₁, t₂] × M`.
- `TauCeti.spinLaplacianFun_spinHeatOpApprox`: commutation of `spinLaplacianFun` with the spatial
  integral defining `spinHeatOpApprox C N t σ`.
- `TauCeti.hasDerivAt_spinHeatOpApprox`: exact operator heat equation
  `(∂_t + D_x²) (spinHeatOpApprox C N t σ) = 0` for `2 * (k + 1) + 3 ≤ N` and `t > 0`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinToFrame_eq_toLp
  continuousOn_spinToFrame_of_isSmoothSpinor SpinSpace spinSpaceMetric spinLaplacianFun)

section SpinHeatPDE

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

/-! ### 1. Frame-coordinate regularity and uniform `2`-jet Laplacian bounds -/

/-- Frame-coordinate `C^n` regularity for any `C^n` section `σ` of `SpinSpace P` on a
`SpinFramePatch`. -/
theorem contDiffOn_spinToFrame_of_isSmoothSpinor {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {n : WithTop ℕ∞} {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P n σ)
    (hn : n ≤ ∞ := by simp) :
    ContDiffOn ℝ n
      (fun u ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Q.spinFrame b (Q.norm.chartFromV u), σ (Q.norm.chartFromV u)⟫_ℝ) :
        EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg)
      Q.norm.frameCoord := by
  have hcoord : ContDiffOn ℝ n
      (fun u b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV u), σ (Q.norm.chartFromV u)⟫_ℝ)
      Q.norm.frameCoord := by
    refine contDiffOn_pi.mpr fun b ↦ ?_
    have hmet_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n
        (fun z ↦ ⟪Q.spinFrame b z, σ z⟫_ℝ) Q.norm.frameSet := fun z hz ↦ by
      have hc := ((((spinSpaceMetric P).contMDiff z).of_le hn).clm_bundle_apply
        (((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt
          (Q.norm.isOpen_frameSet.mem_nhds hz)).of_le hn)).clm_bundle_apply
        (hσ z)
      have hc2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n
          (fun m ↦ (((spinSpaceMetric P).inner m) (Q.spinFrame b m)) (σ m)) z := by
        simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hc
      exact hc2.contMDiffWithinAt
    exact contMDiffOn_iff_contDiffOn.mp
      (hmet_M.comp (Q.norm.contMDiffOn_chartFromV_frameCoord.of_le hn)
        fun _ hu ↦ Q.norm.chartFromV_mem_frameSet hu)
  exact (EuclideanSpace.equiv
    (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ).symm.contDiff.comp_contDiffOn hcoord

private theorem spinor_eventuallyEq_frameSum {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Q.norm.frameCoord)
    (σ : Π z : M, SpinSpace P z) :
    let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
      fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
        σ (Q.norm.chartFromV w)⟫_ℝ)
    ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g (Q.norm.chartToV z) a) • Q.spinFrame a z := by
  intro g
  have hx := Q.norm.chartFromV_mem_frameSet hu
  filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx] with z hz
  have hsum := ((Q.spinBasisAt hz).sum_repr' (σ z)).symm
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Q.spinBasisAt_apply hz a]
  congr 1
  dsimp only [g]
  rw [Q.norm.chartFromV_chartToV hz]

/-- Uniform `2`-jet operator bound for `spinLaplacianFun P S` on compact subsets of
`Q.norm.frameCoord`. -/
theorem exists_bound_spinNorm_spinLaplacianFun_of_compact {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))}
    (hKx : IsCompact Kx) (hKx_sub : Kx ⊆ Q.norm.frameCoord) :
    ∃ M_lap : ℝ, 0 ≤ M_lap ∧
      ∀ u ∈ Kx, ∀ (σ : Π z : M, SpinSpace P z), IsSmoothSpinor P 2 σ →
        let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
          fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
            σ (Q.norm.chartFromV w)⟫_ℝ)
        spinNorm P (Q.norm.chartFromV u) (spinLaplacianFun P S σ (Q.norm.chartFromV u)) ≤
          M_lap * (‖g u‖ + ‖fderiv ℝ g u‖ + ‖fderiv ℝ (fderiv ℝ g) u‖) := by
  obtain ⟨C0₀, hC0₀⟩ := hKx.exists_bound_of_continuousOn
    ((contDiffOn_spinLapJet0 Q).continuousOn.mono hKx_sub)
  obtain ⟨C1₀, hC1₀⟩ := hKx.exists_bound_of_continuousOn
    ((contDiffOn_spinLapJet1 Q).continuousOn.mono hKx_sub)
  obtain ⟨C2₀, hC2₀⟩ := hKx.exists_bound_of_continuousOn
    ((contDiffOn_spinLapJet2 Q).continuousOn.mono hKx_sub)
  let C0 : ℝ := max C0₀ 0
  let C1 : ℝ := max C1₀ 0
  let C2 : ℝ := max C2₀ 0
  let M_lap : ℝ := max C0 (max C1 C2)
  have hM_nn : 0 ≤ M_lap := le_max_of_le_left (le_max_right _ _)
  refine ⟨M_lap, hM_nn, fun u hu σ hσ ↦ ?_⟩
  intro g
  have hu_fr : u ∈ Q.norm.frameCoord := hKx_sub hu
  have hx_fr : Q.norm.chartFromV u ∈ Q.norm.frameSet := Q.norm.chartFromV_mem_frameSet hu_fr
  have hg_cd : ContDiffAt ℝ 2 g u :=
    (contDiffOn_spinToFrame_of_isSmoothSpinor Q hσ).contDiffAt
      (Q.norm.isOpen_frameCoord.mem_nhds hu_fr)
  have hσ_ev := spinor_eventuallyEq_frameSum Q hu_fr σ
  have hjet := spinLaplacianFun_eq_clm_jet Q hu_fr hg_cd hσ_ev
  have hnorm_eq : spinNorm P (Q.norm.chartFromV u)
      (spinLaplacianFun P S σ (Q.norm.chartFromV u)) =
      ‖spinToFrame Q hx_fr (spinLaplacianFun P S σ (Q.norm.chartFromV u))‖ := by
    rw [spinNorm_eq_norm]
    exact (LinearIsometryEquiv.norm_map (Q.spinBasisAt hx_fr).repr _).symm
  rw [hnorm_eq, hjet]
  have h0 : ‖spinLapJet0 Q u (g u)‖ ≤ C0 * ‖g u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC0₀ u hu).trans (le_max_left _ _)) (norm_nonneg _))
  have h1 : ‖spinLapJet1 Q u (fderiv ℝ g u)‖ ≤ C1 * ‖fderiv ℝ g u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC1₀ u hu).trans (le_max_left _ _)) (norm_nonneg _))
  have h2 : ‖spinLapJet2 Q u (fderiv ℝ (fderiv ℝ g) u)‖ ≤
      C2 * ‖fderiv ℝ (fderiv ℝ g) u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC2₀ u hu).trans (le_max_left _ _)) (norm_nonneg _))
  have hC0 : C0 ≤ M_lap := le_max_left _ _
  have hC1 : C1 ≤ M_lap := le_max_of_le_right (le_max_left _ _)
  have hC2 : C2 ≤ M_lap := le_max_of_le_right (le_max_right _ _)
  calc ‖spinLapJet0 Q u (g u) + spinLapJet1 Q u (fderiv ℝ g u) +
          spinLapJet2 Q u (fderiv ℝ (fderiv ℝ g) u)‖
      ≤ ‖spinLapJet0 Q u (g u)‖ + ‖spinLapJet1 Q u (fderiv ℝ g u)‖ +
          ‖spinLapJet2 Q u (fderiv ℝ (fderiv ℝ g) u)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C0 * ‖g u‖ + C1 * ‖fderiv ℝ g u‖ + C2 * ‖fderiv ℝ (fderiv ℝ g) u‖ :=
        add_le_add (add_le_add h0 h1) h2
    _ ≤ M_lap * ‖g u‖ + M_lap * ‖fderiv ℝ g u‖ + M_lap * ‖fderiv ℝ (fderiv ℝ g) u‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _))
    _ = M_lap * (‖g u‖ + ‖fderiv ℝ g u‖ + ‖fderiv ℝ (fderiv ℝ g) u‖) := by ring

/-! ### 2. Smoothness, uniform bounds, and heat PDE for `spinHeatOpApprox` -/

private theorem integrable_pou_smul_spinToFrame {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    Integrable
      (fun y ↦ C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ) :
        M → SpinCoordSpace Fpos Fneg)
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont : Continuous
      (fun y ↦ C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ) :
        M → SpinCoordSpace Fpos Fneg) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ (C.patch r).norm.frameSet
    · exact ((C.pou r).2.continuous.continuousAt).smul
        ((continuousOn_spinToFrame_of_isSmoothSpinor (C.patch r) hσ).continuousAt
          ((C.patch r).norm.isOpen_frameSet.mem_nhds hy₀))
    · have hy₀_not : y₀ ∉ tsupport (C.pou r) := fun h ↦
        hy₀ ((C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r h))
      refine (continuousAt_const (y := (0 : SpinCoordSpace Fpos Fneg))).congr ?_
      filter_upwards [(_root_.isClosed_tsupport (C.pou r)).isOpen_compl.mem_nhds hy₀_not] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem spinToFrame_spinHeatOpApprox_eq_sum {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ)
    (Qx : SpinFramePatch hdim o P S) {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hu : u ∈ Qx.norm.frameCoord) :
    spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu)
        (spinHeatOpApprox C N t σ (Qx.norm.chartFromV u)) =
      ∑ r : Fin C.numPatches,
        ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y
          (C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
            ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ))
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hx : Qx.norm.chartFromV u ∈ Qx.norm.frameSet := Qx.norm.chartFromV_mem_frameSet hu
  let _ : FiniteDimensional ℂ (SpinSpace P (Qx.norm.chartFromV u)) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) _
  let _ : FiniteDimensional ℝ (SpinSpace P (Qx.norm.chartFromV u)) := Module.Finite.trans ℂ _
  let _ : CompleteSpace (SpinSpace P (Qx.norm.chartFromV u)) := FiniteDimensional.completeSpace ℝ _
  have hint := integrable_spinHeatKernelApprox_apply C hN hN4 ht hσ (Qx.norm.chartFromV u)
  let fS := spinToFrame Qx hx
  rw [spinHeatOpApprox_def, ← fS.integral_comp_comm hint]
  have hterm_eq : ∀ (r : Fin C.numPatches) (y : M),
      spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y
        (C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ)) =
      C.pou r y • fS (spinHeatKernelApprox C N t (Qx.norm.chartFromV u) y (σ y)) := fun r y ↦ by
    by_cases hy : y ∈ tsupport (C.pou r)
    · have hy_fr : y ∈ (C.patch r).norm.frameSet :=
        (C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)
      rw [map_smul]
      congr 1
      rw [← spinToFrame_eq_toLp (C.patch r) hy_fr (σ y)]
      exact (spinToFrame_kernel_apply_eq Qx (C.patch r) (spinHeatKernelApprox C N t)
        hu hy_fr (σ y)).symm
    · have hp0 : C.pou r y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hp0]
  have hint_r : ∀ r : Fin C.numPatches, Integrable
      (fun y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y
        (C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ)))
      (riemannianVolume 𝓘(ℝ, E) M) := fun r ↦ by
    have hEq_r : (fun y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y
          (C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
            ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ))) =
        fun y ↦ C.pou r y • fS (spinHeatKernelApprox C N t (Qx.norm.chartFromV u) y (σ y)) :=
      funext (hterm_eq r)
    rw [hEq_r]
    exact ((C.pou r).2.continuous.smul (fS.continuous.comp
      (continuous_spinHeatKernelApprox_apply C hN hN4 ht hσ
        (Qx.norm.chartFromV u)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun r _ ↦ hint_r r]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [hterm_eq]
  rw [← Finset.sum_smul, show (∑ i, C.pou i y) = 1 from C.normCover.sum_pou_eq_one y, one_smul]

/-- `spinHeatOpApprox C N t σ` is `C^m` on `M` for any `C^0` spinor section `σ` when
`m + 4 ≤ 2 * (N - 2 * (k + 1))`. -/
theorem isSmoothSpinor_spinHeatOpApprox {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N m : ℕ}
    (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    IsSmoothSpinor P (m : WithTop ℕ∞) (spinHeatOpApprox C N t σ) := by
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) (by simp) fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  let g_r : Fin C.numPatches → M → SpinCoordSpace Fpos Fneg := fun r y ↦
    C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
      ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ)
  have hcd_sum : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ ∑ r : Fin C.numPatches,
        ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g_r r y)
          ∂riemannianVolume 𝓘(ℝ, E) M) Qx.norm.frameCoord :=
    ContDiffOn.sum fun r _ ↦
      (contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C hN hm Qx r ht
        (integrable_pou_smul_spinToFrame C r hσ)
        (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])).1
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) (m : WithTop ℕ∞)
      (fun x ↦ ∑ r : Fin C.numPatches,
        ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t)
          (Qx.norm.chartToV x) y (g_r r y) ∂riemannianVolume 𝓘(ℝ, E) M) Qx.norm.frameSet :=
    hcd_sum.contMDiffOn.comp (Qx.norm.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hmd.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [← spinToFrame_eq_toLp Qx hx]
  have heq := spinToFrame_spinHeatOpApprox_eq_sum C hN (by omega) ht hσ Qx
    (Qx.norm.chartToV_mem_frameCoord hx)
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinToFrame Qx hx' (spinHeatOpApprox C N t σ x') =
        spinToFrame Qx hx (spinHeatOpApprox C N t σ x) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hx)] at heq
  exact heq

/-- Uniform `spinNorm` bounds for BOTH `spinHeatOpApprox C N t σ` and
`spinLaplacianFun P S (spinHeatOpApprox C N t σ)` over `(t, x) ∈ [t₁, t₂] × M`. -/
theorem exists_bound_spinNorm_spinHeatOpApprox_and_laplacian_on_Icc {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) + 3 ≤ N) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
      spinNorm P x (spinHeatOpApprox C N t σ x) ≤ B ∧
      spinNorm P x (spinLaplacianFun P S (spinHeatOpApprox C N t σ) x) ≤ B := by
  classical
  have hN0 : 2 * (k + 1) ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  let g_r : Fin C.numPatches → M → SpinCoordSpace Fpos Fneg := fun r y ↦
    C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
      ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ)
  have hg_int : ∀ r : Fin C.numPatches, Integrable (g_r r) (riemannianVolume 𝓘(ℝ, E) M) :=
    fun r ↦ integrable_pou_smul_spinToFrame C r hσ
  have hg_supp : ∀ (r : Fin C.numPatches) (y : M), y ∉ tsupport (C.pou r) → g_r r y = 0 :=
    fun r y hy ↦ by simp [g_r, image_eq_zero_of_notMem_tsupport hy]
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let c1 : ℝ := ‖curry1CLM V W‖
  let c2 : ℝ := ‖curry2CLM V W‖
  have hpatch : ∀ q : Fin C.numPatches, ∃ Bq : ℝ, 0 ≤ Bq ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ tsupport (C.pou q),
        spinNorm P x (spinHeatOpApprox C N t σ x) ≤ Bq ∧
        spinNorm P x (spinLaplacianFun P S (spinHeatOpApprox C N t σ) x) ≤ Bq := fun q ↦ by
    let Qx := C.patch q
    let Kq := Qx.norm.chartToV '' tsupport (C.pou q)
    obtain ⟨M_lap, hMlap_nn, hMlap⟩ :=
      exists_bound_spinNorm_spinLaplacianFun_of_compact Qx
        (isCompact_tsupport_chartToV_spin C q) (tsupport_chartToV_subset_frameCoord_spin C q)
    choose Br hBr_nn hBr using fun r : Fin C.numPatches ↦
      exists_bound_iteratedFDeriv_integral_spinKernelInFrame_spinHeatKernelApprox C hN0 hm2 Qx r
        ht₁ ht₁₂ (isCompact_tsupport_chartToV_spin C q)
        (tsupport_chartToV_subset_frameCoord_spin C q)
    let S_bd : ℝ := ∑ r : Fin C.numPatches,
      Br r * ∫ y, ‖g_r r y‖ ∂riemannianVolume 𝓘(ℝ, E) M
    have hS_nn : 0 ≤ S_bd := Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hBr_nn r) (integral_nonneg fun _ ↦ norm_nonneg _)
    let Bq : ℝ := max S_bd (M_lap * (S_bd + c1 * S_bd + c2 * S_bd))
    refine ⟨Bq, le_max_of_le_left hS_nn, fun t ht x hx ↦ ?_⟩
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hx_fr : x ∈ Qx.norm.frameSet :=
      Qx.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet q hx)
    let u := Qx.norm.chartToV x
    have hu_Kq : u ∈ Kq := ⟨x, hx, rfl⟩
    have hu_fr : u ∈ Qx.norm.frameCoord := tsupport_chartToV_subset_frameCoord_spin C q hu_Kq
    have hsm : IsSmoothSpinor P 2 (spinHeatOpApprox C N t σ) := by
      exact_mod_cast isSmoothSpinor_spinHeatOpApprox C hN0 hm2 ht_pos hσ
    let G : V → W := fun w ↦ WithLp.toLp 2 (fun b ↦
      ⟪Qx.spinFrame b (Qx.norm.chartFromV w),
        spinHeatOpApprox C N t σ (Qx.norm.chartFromV w)⟫_ℝ)
    let F_r : Fin C.numPatches → V → W := fun r u' ↦
      ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u' y (g_r r y)
        ∂riemannianVolume 𝓘(ℝ, E) M
    have hEq_ev : G =ᶠ[𝓝 u] fun u' ↦ ∑ r : Fin C.numPatches, F_r r u' := by
      filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu_fr] with u' hu'
      have h1 := spinToFrame_spinHeatOpApprox_eq_sum C hN0 (by omega) ht_pos hσ Qx hu'
      rw [spinToFrame_eq_toLp Qx (Qx.norm.chartFromV_mem_frameSet hu')] at h1
      exact h1
    have hcd_r : ∀ r : Fin C.numPatches, ∀ j ≤ 2, ContDiffAt ℝ (j : WithTop ℕ∞) (F_r r) u :=
      fun r j hj ↦ ((contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C hN0 hm2 Qx r
        ht_pos (hg_int r) (hg_supp r)).1.contDiffAt
          (Qx.norm.isOpen_frameCoord.mem_nhds hu_fr)).of_le (by exact_mod_cast hj)
    have hiter_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G u‖ ≤ S_bd := fun j hj ↦ by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq_ev j).eq_of_nhds]
      have hsum_iter : iteratedFDeriv ℝ j (fun u' ↦ ∑ r : Fin C.numPatches, F_r r u') u =
          ∑ r : Fin C.numPatches, iteratedFDeriv ℝ j (F_r r) u := by
        have hsum_fn : (fun u' ↦ ∑ r : Fin C.numPatches, F_r r u') =
            ∑ r : Fin C.numPatches, F_r r := funext fun u' ↦ by simp
        rw [hsum_fn]
        exact iteratedFDeriv_sum_apply fun r _ ↦ hcd_r r j (by exact_mod_cast hj)
      rw [hsum_iter]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
        hBr r t ht u hu_Kq j hj (g_r r) (hg_int r) (hg_supp r))
    have h0 : ‖G u‖ ≤ S_bd := by
      have h := hiter_le 0 (by omega)
      rwa [norm_iteratedFDeriv_zero] at h
    have hnorm_u : spinNorm P x (spinHeatOpApprox C N t σ x) ≤ S_bd := by
      rw [spinNorm_eq_norm, ← (Qx.spinBasisAt hx_fr).repr.norm_map]
      have hGu : G u = spinToFrame Qx hx_fr (spinHeatOpApprox C N t σ x) := by
        dsimp only [G, u]
        rw [Qx.norm.chartFromV_chartToV hx_fr, ← spinToFrame_eq_toLp Qx hx_fr]
      change ‖spinToFrame Qx hx_fr (spinHeatOpApprox C N t σ x)‖ ≤ S_bd
      rwa [← hGu]
    have h1 : ‖fderiv ℝ G u‖ ≤ c1 * S_bd := by
      rw [← curry1CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter_le 1 (by omega)) (ContinuousLinearMap.opNorm_nonneg _))
    have h2 : ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ c2 * S_bd := by
      rw [← curry2CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter_le 2 le_rfl) (ContinuousLinearMap.opNorm_nonneg _))
    have hlap := hMlap u hu_Kq (spinHeatOpApprox C N t σ) hsm
    dsimp only at hlap
    rw [Qx.norm.chartFromV_chartToV hx_fr] at hlap
    have hG0 : ‖WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Qx.spinFrame b x, spinHeatOpApprox C N t σ x⟫_ℝ)‖ ≤ S_bd := by
      have hGu : WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪Qx.spinFrame b x, spinHeatOpApprox C N t σ x⟫_ℝ) = G u := by
        dsimp only [G, u]; rw [Qx.norm.chartFromV_chartToV hx_fr]
      rwa [hGu]
    have hjet_sum : ‖WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪Qx.spinFrame b x, spinHeatOpApprox C N t σ x⟫_ℝ)‖ +
        ‖fderiv ℝ G u‖ + ‖fderiv ℝ (fderiv ℝ G) u‖ ≤ S_bd + c1 * S_bd + c2 * S_bd := by
      linarith [hG0, h1, h2]
    have hlap_bd : spinNorm P x (spinLaplacianFun P S (spinHeatOpApprox C N t σ) x) ≤
        M_lap * (S_bd + c1 * S_bd + c2 * S_bd) :=
      hlap.trans (mul_le_mul_of_nonneg_left hjet_sum hMlap_nn)
    exact ⟨hnorm_u.trans (le_max_left _ _), hlap_bd.trans (le_max_right _ _)⟩
  choose Bq hBq_nn hBq using hpatch
  refine ⟨∑ q : Fin C.numPatches, Bq q, Finset.sum_nonneg fun q _ ↦ hBq_nn q, fun t ht x ↦ ?_⟩
  obtain ⟨q, hq⟩ := C.normCover.exists_mem_support x
  have hle : Bq q ≤ ∑ q' : Fin C.numPatches, Bq q' :=
    Finset.single_le_sum (fun q' _ ↦ hBq_nn q') (Finset.mem_univ q)
  have hb := hBq q t ht x (subset_tsupport _ hq)
  exact ⟨hb.1.trans hle, hb.2.trans hle⟩

/-- `spinLaplacianFun` commutes with the spatial integral defining `spinHeatOpApprox C N t σ`. -/
theorem spinLaplacianFun_spinHeatOpApprox {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) + 3 ≤ N) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) (x : M) :
    spinLaplacianFun P S (spinHeatOpApprox C N t σ) x =
      ∫ y, spinLaplacianFun P S (fun z ↦ spinHeatKernelApprox C N t z y (σ y)) x
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  have hN0 : 2 * (k + 1) ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let F : M → Π z : M, SpinSpace P z := fun y z ↦ spinHeatKernelApprox C N t z y (σ y)
  let g_r : Fin C.numPatches → M → SpinCoordSpace Fpos Fneg := fun r y ↦
    C.pou r y • WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
      ⟪(C.patch r).spinFrame b y, σ y⟫_ℝ)
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let H_r : Fin C.numPatches → V → M → W :=
    fun r u y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernelApprox C N t) u y (g_r r y)
  let g_y : M → V → W := fun y u ↦ ∑ r : Fin C.numPatches, H_r r u y
  have hgr_int : ∀ r : Fin C.numPatches, Integrable (g_r r) μ :=
    fun r ↦ integrable_pou_smul_spinToFrame C r hσ
  have hgr_supp : ∀ (r : Fin C.numPatches) (y : M), y ∉ tsupport (C.pou r) → g_r r y = 0 :=
    fun r y hy ↦ by simp [g_r, image_eq_zero_of_notMem_tsupport hy]
  have hF_frame : ∀ (y : M) {u : V} (hu : u ∈ Qx.norm.frameCoord),
      spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu) (F y (Qx.norm.chartFromV u)) =
        g_y y u := fun y {u} hu ↦ by
    dsimp only [g_y]
    have hsum_y : ∑ r : Fin C.numPatches, H_r r u y =
        ∑ r : Fin C.numPatches, C.pou r y •
          spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu) (F y (Qx.norm.chartFromV u)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hy : y ∈ tsupport (C.pou r)
      · have hy_fr : y ∈ (C.patch r).norm.frameSet :=
          (C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)
        dsimp only [H_r, g_r]
        rw [map_smul]
        congr 1
        rw [← spinToFrame_eq_toLp (C.patch r) hy_fr (σ y)]
        exact (spinToFrame_kernel_apply_eq Qx (C.patch r) (spinHeatKernelApprox C N t)
          hu hy_fr (σ y)).symm
      · simp [H_r, g_r, image_eq_zero_of_notMem_tsupport hy]
    rw [hsum_y, ← Finset.sum_smul, show (∑ i, C.pou i y) = 1 from C.normCover.sum_pou_eq_one y,
      one_smul]
  have hHr_int_j : ∀ r : Fin C.numPatches, ∀ j ≤ 2,
      Integrable (fun y ↦ iteratedFDeriv ℝ j (H_r r · y) u₀) μ := fun r j hj ↦
    integrable_iteratedFDeriv_spinKernelInFrame_spinHeatKernelApprox_apply C hN0 hm2 Qx r ht hu₀ hj
      (hgr_int r) (hgr_supp r)
  have hcd_Hr : ∀ r : Fin C.numPatches, ∀ y : M, ∀ j ≤ 2,
      ContDiffAt ℝ (j : WithTop ℕ∞) (H_r r · y) u₀ := fun r y j hj ↦ by
    by_cases hy : y ∈ tsupport (C.pou r)
    · exact (((ContinuousLinearMap.apply ℝ W (g_r r y)).contDiff.comp_contDiffOn
        (contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x C hN0 hm2 ht Qx (C.patch r)
          ((C.patch r).norm.baseSet_subset_frameSet
            (C.normCover.tsupport_subset_baseSet r hy)))).contDiffAt
              (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hj)
    · have h0 : (H_r r · y) = fun _ ↦ 0 := funext fun _ ↦ by simp [H_r, hgr_supp r y hy]
      rw [h0]; exact contDiffAt_const
  have hgy_cd : ∀ y : M, ContDiffAt ℝ 2 (g_y y) u₀ := fun y ↦
    ContDiffAt.sum fun r _ ↦ hcd_Hr r y 2 le_rfl
  have hiter_gy_eq : ∀ y : M, ∀ j ≤ 2,
      iteratedFDeriv ℝ j (g_y y) u₀ =
        ∑ r : Fin C.numPatches, iteratedFDeriv ℝ j (H_r r · y) u₀ := fun y j hj ↦ by
    have hsum_fn : g_y y = ∑ r : Fin C.numPatches, (H_r r · y) := funext fun u ↦ by simp [g_y]
    rw [hsum_fn]
    exact iteratedFDeriv_sum_apply fun r _ ↦ hcd_Hr r y j (by exact_mod_cast hj)
  have hint_iter : ∀ j ≤ 2, Integrable (fun y ↦ iteratedFDeriv ℝ j (g_y y) u₀) μ := fun j hj ↦ by
    simp_rw [hiter_gy_eq _ j hj]
    exact integrable_finsetSum Finset.univ fun r _ ↦ hHr_int_j r j hj
  have hG_cd : ContDiffAt ℝ 2 (fun w ↦ ∫ y, g_y y w ∂μ) u₀ := by
    have hEq : (fun w ↦ ∫ y, g_y y w ∂μ) =ᶠ[𝓝 u₀]
        fun w ↦ ∑ r : Fin C.numPatches, ∫ y, H_r r w y ∂μ := by
      filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu₀] with w hw
      have hint_w : ∀ r : Fin C.numPatches, Integrable (fun y ↦ H_r r w y) μ := fun r ↦ by
        have hEq_r : (fun y ↦ H_r r w y) = fun y ↦ C.pou r y •
            spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hw) (F y (Qx.norm.chartFromV w)) :=
          funext fun y ↦ by
            by_cases hy : y ∈ tsupport (C.pou r)
            · have hy_fr := (C.patch r).norm.baseSet_subset_frameSet
                (C.normCover.tsupport_subset_baseSet r hy)
              dsimp only [H_r, g_r]; rw [map_smul]; congr 1
              rw [← spinToFrame_eq_toLp (C.patch r) hy_fr (σ y)]
              exact (spinToFrame_kernel_apply_eq Qx (C.patch r) (spinHeatKernelApprox C N t)
                hw hy_fr (σ y)).symm
            · simp [H_r, g_r, image_eq_zero_of_notMem_tsupport hy]
        rw [hEq_r]
        let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
        exact ((C.pou r).2.continuous.smul ((spinToFrame Qx _).continuous.comp
          (continuous_spinHeatKernelApprox_apply C hN0 (by omega) ht hσ
            (Qx.norm.chartFromV w)))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum _ fun r _ ↦ hint_w r]
    have hsum_cd : ContDiffAt ℝ 2
        (fun w ↦ ∑ r : Fin C.numPatches, ∫ y, H_r r w y ∂μ) u₀ :=
      ContDiffAt.sum fun r _ ↦
        ((contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C hN0 hm2 Qx r ht
          (hgr_int r) (hgr_supp r)).1.contDiffAt
            (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by norm_num)
    exact hsum_cd.congr_of_eventuallyEq hEq
  have hiter_comm : ∀ j ≤ 2,
      iteratedFDeriv ℝ j (fun w ↦ ∫ y, g_y y w ∂μ) u₀ =
        ∫ y, iteratedFDeriv ℝ j (g_y y) u₀ ∂μ := fun j hj ↦ by
    have hEq_int : (fun w ↦ ∫ y, g_y y w ∂μ) =ᶠ[𝓝 u₀]
        fun w ↦ ∑ r : Fin C.numPatches, ∫ y, H_r r w y ∂μ := by
      filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu₀] with w hw
      have h1 := spinToFrame_spinHeatOpApprox_eq_sum C hN0 (by omega) ht hσ Qx hw
      have h2 : spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hw)
            (spinHeatOpApprox C N t σ (Qx.norm.chartFromV w)) =
          ∫ y, g_y y w ∂μ := by
        let _ : FiniteDimensional ℂ (SpinSpace P (Qx.norm.chartFromV w)) :=
          VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) _
        let _ : FiniteDimensional ℝ (SpinSpace P (Qx.norm.chartFromV w)) :=
          Module.Finite.trans ℂ _
        let _ : CompleteSpace (SpinSpace P (Qx.norm.chartFromV w)) :=
          FiniteDimensional.completeSpace ℝ _
        rw [spinHeatOpApprox_def, ← (spinToFrame Qx _).integral_comp_comm
          (integrable_spinHeatKernelApprox_apply C hN0 (by omega) ht hσ (Qx.norm.chartFromV w))]
        exact integral_congr_ae (ae_of_all _ fun y ↦ hF_frame y hw)
      rw [← h2, h1]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq_int j).eq_of_nhds]
    have hcd_int : ∀ r : Fin C.numPatches, ContDiffAt ℝ (j : WithTop ℕ∞)
        (fun w ↦ ∫ y, H_r r w y ∂μ) u₀ := fun r ↦
      ((contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C hN0 hm2 Qx r ht
        (hgr_int r) (hgr_supp r)).1.contDiffAt
          (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hj)
    have hsum_fn : (fun w ↦ ∑ r : Fin C.numPatches, ∫ y, H_r r w y ∂μ) =
        ∑ r : Fin C.numPatches, (fun w ↦ ∫ y, H_r r w y ∂μ) := funext fun w ↦ by simp
    rw [hsum_fn, iteratedFDeriv_sum_apply fun r _ ↦ hcd_int r]
    simp_rw [hiter_gy_eq _ j hj]
    rw [integral_finsetSum _ fun r _ ↦ hHr_int_j r j hj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (contDiffOn_integral_spinKernelInFrame_spinHeatKernelApprox C hN0 hm2 Qx r ht
      (hgr_int r) (hgr_supp r)).2 u₀ hu₀ j hj
  have hint0 : Integrable (fun y ↦ g_y y u₀) μ := by
    let e0 := (continuousMultilinearCurryFin0 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap
    have hEq0 : (fun y ↦ g_y y u₀) = fun y ↦ e0 (iteratedFDeriv ℝ 0 (g_y y) u₀) :=
      funext fun y ↦ by simp [e0]
    rw [hEq0]; exact e0.integrable_comp (hint_iter 0 (by omega))
  have hint1 : Integrable (fun y ↦ fderiv ℝ (g_y y) u₀) μ := by
    have hEq1 : (fun y ↦ fderiv ℝ (g_y y) u₀) = fun y ↦
        curry1CLM V W (iteratedFDeriv ℝ 1 (g_y y) u₀) :=
      funext fun y ↦ (curry1CLM_iteratedFDeriv (g_y y) u₀).symm
    rw [hEq1]; exact (curry1CLM V W).integrable_comp (hint_iter 1 (by omega))
  have hint2 : Integrable (fun y ↦ fderiv ℝ (fderiv ℝ (g_y y)) u₀) μ := by
    have hEq2 : (fun y ↦ fderiv ℝ (fderiv ℝ (g_y y)) u₀) = fun y ↦
        curry2CLM V W (iteratedFDeriv ℝ 2 (g_y y) u₀) :=
      funext fun y ↦ (curry2CLM_iteratedFDeriv (g_y y) u₀).symm
    rw [hEq2]; exact (curry2CLM V W).integrable_comp (hint_iter 2 le_rfl)
  have hf1 : fderiv ℝ (fun w ↦ ∫ y, g_y y w ∂μ) u₀ = ∫ y, fderiv ℝ (g_y y) u₀ ∂μ :=
    fderiv_integral_of_iteratedFDeriv_eq (hiter_comm 1 (by omega)) (hint_iter 1 (by omega))
  have hf2 : fderiv ℝ (fderiv ℝ (fun w ↦ ∫ y, g_y y w ∂μ)) u₀ =
      ∫ y, fderiv ℝ (fderiv ℝ (g_y y)) u₀ ∂μ :=
    fderiv_fderiv_integral_of_iteratedFDeriv_eq (hiter_comm 2 le_rfl) (hint_iter 2 le_rfl)
  have hσ_int : ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      (∫ y, F y z ∂μ) = ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ((∫ y, g_y y (Qx.norm.chartToV z) ∂μ) b) • Qx.spinFrame b z := by
    filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds (Qx.norm.chartFromV_mem_frameSet hu₀)]
      with z hz
    have hzc : Qx.norm.chartToV z ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hz
    have hsum := ((Qx.spinBasisAt hz).sum_repr' (∫ y, F y z ∂μ)).symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Qx.spinBasisAt_apply hz b]
    congr 1
    have hint_z := integrable_spinHeatKernelApprox_apply C hN0 (by omega) ht hσ z
    have hframe_z : spinToFrame Qx hz (∫ y, F y z ∂μ) =
        ∫ y, g_y y (Qx.norm.chartToV z) ∂μ := by
      let _ : FiniteDimensional ℂ (SpinSpace P z) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) z
      let _ : FiniteDimensional ℝ (SpinSpace P z) := Module.Finite.trans ℂ _
      let _ : CompleteSpace (SpinSpace P z) := FiniteDimensional.completeSpace ℝ (SpinSpace P z)
      rw [← (spinToFrame Qx hz).integral_comp_comm hint_z]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hcongr : ∀ {z' : M} (hz' : z' ∈ Qx.norm.frameSet), z' = z →
          spinToFrame Qx hz (F y z) = spinToFrame Qx hz' (F y z') := by
        rintro _ _ rfl; rfl
      change spinToFrame Qx hz (F y z) = g_y y (Qx.norm.chartToV z)
      rw [hcongr _ (Qx.norm.chartFromV_chartToV hz)]
      exact hF_frame y hzc
    have hrepr : ⟪Qx.spinFrame b z, ∫ y, F y z ∂μ⟫_ℝ =
        (spinToFrame Qx hz (∫ y, F y z ∂μ)) b := by
      rw [spinToFrame_eq_toLp Qx hz]
    rw [hrepr]
    exact congrArg (fun f : W ↦ f b) hframe_z
  have hF_repr : ∀ (y : M) {z : M} (hz : z ∈ Qx.norm.frameSet),
      F y z = ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g_y y (Qx.norm.chartToV z) b) • Qx.spinFrame b z := fun y z hz ↦ by
    have hzc : Qx.norm.chartToV z ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hz
    have hsum := ((Qx.spinBasisAt hz).sum_repr' (F y z)).symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Qx.spinBasisAt_apply hz b]
    congr 1
    have hcongr : ∀ {z' : M} (hz' : z' ∈ Qx.norm.frameSet), z' = z →
        spinToFrame Qx hz (F y z) = spinToFrame Qx hz' (F y z') := by
      rintro _ _ rfl; rfl
    have hframe_z := hcongr (Qx.norm.chartFromV_mem_frameSet hzc)
      (Qx.norm.chartFromV_chartToV hz)
    rw [hF_frame y hzc] at hframe_z
    have hrepr : ⟪Qx.spinFrame b z, F y z⟫_ℝ = (spinToFrame Qx hz (F y z)) b := by
      rw [spinToFrame_eq_toLp Qx hz]
    rw [hrepr]
    exact congrArg (fun f : W ↦ f b) hframe_z
  have hσ_a : ∀ᵐ y ∂μ, ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      F y z = ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g_y y (Qx.norm.chartToV z) b) • Qx.spinFrame b z :=
    ae_of_all _ fun y ↦ by
      filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds (Qx.norm.chartFromV_mem_frameSet hu₀)]
        with z hz
      exact hF_repr y hz
  have hint_lap : Integrable
      (fun y ↦ spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu₀)
        (spinLaplacianFun P S (F y) (Qx.norm.chartFromV u₀))) μ := by
    have hEq_lap : (fun y ↦ spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu₀)
          (spinLaplacianFun P S (F y) (Qx.norm.chartFromV u₀))) =
        fun y ↦ spinLapJet0 Qx u₀ (g_y y u₀) + spinLapJet1 Qx u₀ (fderiv ℝ (g_y y) u₀) +
          spinLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ (g_y y)) u₀) := funext fun y ↦
      spinLaplacianFun_eq_clm_jet Qx hu₀ (hgy_cd y) (by
        filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds (Qx.norm.chartFromV_mem_frameSet hu₀)]
          with z hz
        exact hF_repr y hz)
    rw [hEq_lap]
    exact (((spinLapJet0 Qx u₀).integrable_comp hint0).add
      ((spinLapJet1 Qx u₀).integrable_comp hint1)).add
      ((spinLapJet2 Qx u₀).integrable_comp hint2)
  have hmain := spinLaplacianFun_integral_eq Qx hu₀ hG_cd (ae_of_all _ hgy_cd) hσ_int hσ_a
    hint0 hint1 hint2 hf1 hf2 hint_lap
  have hfun_op : spinHeatOpApprox C N t σ = fun z ↦ ∫ y, F y z ∂μ :=
    funext fun z ↦ spinHeatOpApprox_def C N t σ z
  rw [hfun_op]
  rw [show Qx.norm.chartFromV u₀ = x from Qx.norm.chartFromV_chartToV hx] at hmain
  exact hmain

/-- **Exact operator heat equation for `spinHeatOpApprox C N t σ`**:
for `2 * (k + 1) + 3 ≤ N`, `t₀ > 0`, `C^0` spinor section `σ`, and `x : M`:
`HasDerivAt (fun t ↦ spinHeatOpApprox C N t σ x)`
`(-spinLaplacianFun P S (spinHeatOpApprox C N t₀ σ) x) t₀`. -/
theorem hasDerivAt_spinHeatOpApprox {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {N : ℕ}
    (hN : 2 * (k + 1) + 3 ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) (x : M) :
    HasDerivAt (fun t ↦ spinHeatOpApprox C N t σ x)
      (-spinLaplacianFun P S (spinHeatOpApprox C N t₀ σ) x) t₀ := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℝ (SpinSpace P x) := Module.Finite.trans ℂ _
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ _
  have hN0 : 2 * (k + 1) ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * (k + 1)) := by omega
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let F : ℝ → M → SpinSpace P x := fun t y ↦ spinHeatKernelApprox C N t x y (σ y)
  let F' : ℝ → M → SpinSpace P x :=
    fun t y ↦ -spinLaplacianFun P S (fun z ↦ spinHeatKernelApprox C N t z y (σ y)) x
  let a : ℝ := t₀ / 2
  let b : ℝ := 3 * t₀ / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hball_sub : Metric.ball t₀ (t₀ / 2) ⊆ Set.Icc a b := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hball_nhds : Metric.ball t₀ (t₀ / 2) ∈ 𝓝 t₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith))
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_spinNorm P hσ).continuousOn
  let Mσ : ℝ := max M₀ 0
  have hσ_le : ∀ y : M, spinNorm P y (σ y) ≤ Mσ := fun y ↦ by
    have h1 := hM₀ y (Set.mem_univ y)
    rw [Real.norm_of_nonneg (spinNorm_nonneg P y _)] at h1
    exact h1.trans (le_max_left _ _)
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  obtain ⟨M_lap, hMlap_nn, hMlap⟩ := exists_bound_spinNorm_spinLaplacianFun_of_compact Qx
    isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let c1 : ℝ := ‖curry1CLM V W‖
  let c2 : ℝ := ‖curry2CLM V W‖
  have hpair_bd : ∀ r : Fin C.numPatches, ∃ Br : ℝ, 0 ≤ Br ∧
      ∀ t ∈ Set.Icc a b, ∀ y ∈ tsupport (C.pou r), ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx (C.patch r)
          (spinHeatKernelApprox C N t) u' y) u₀‖ ≤ Br := fun r ↦ by
    let Pr := C.patch r
    obtain ⟨Br, hBr_nn, hBr⟩ := exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc C hN0 hm2
      ha_pos hab Qx Pr isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
      (isCompact_tsupport_chartToV_spin C r) (tsupport_chartToV_subset_frameCoord_spin C r)
    refine ⟨Br, hBr_nn, fun t ht y hy j hj ↦ ?_⟩
    have hy_fr := Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)
    have h1 := hBr t ht u₀ rfl (Pr.norm.chartToV y) (Set.mem_image_of_mem _ hy) j hj
    rwa [Pr.norm.chartFromV_chartToV hy_fr] at h1
  choose Br hBr_nn hBr using hpair_bd
  let Bmax : ℝ := ∑ r : Fin C.numPatches, Br r
  let C_bound : ℝ := M_lap * ((1 + c1 + c2) * (Bmax * Mσ))
  have hF'_le : ∀ t ∈ Metric.ball t₀ (t₀ / 2), ∀ y : M, ‖F' t y‖ ≤ C_bound := fun t ht y ↦ by
    have ht_Icc := hball_sub ht
    have ht_pos : 0 < t := ha_pos.trans_le ht_Icc.1
    obtain ⟨r, hr⟩ := C.normCover.exists_mem_support y
    let Pr := C.patch r
    have hy_fr : y ∈ Pr.norm.frameSet :=
      Pr.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet r hr)
    have hsm : IsSmoothSpinor P 2 (fun z ↦ spinHeatKernelApprox C N t z y (σ y)) := by
      exact_mod_cast isSmoothSpinor_spinHeatKernelApprox_x C hN0 hm2 ht_pos y (σ y)
    let ev := ContinuousLinearMap.apply ℝ W (spinToFrame Pr hy_fr (σ y))
    have hev_le : ‖ev‖ ≤ Mσ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun L ↦ ?_
      have hfn : ‖spinToFrame Pr hy_fr (σ y)‖ ≤ Mσ := by
        change ‖(Pr.spinBasisAt hy_fr).repr (σ y)‖ ≤ Mσ
        rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P y]
        exact hσ_le y
      calc ‖L (spinToFrame Pr hy_fr (σ y))‖
          ≤ ‖L‖ * ‖spinToFrame Pr hy_fr (σ y)‖ := ContinuousLinearMap.le_opNorm L _
        _ ≤ ‖L‖ * Mσ := mul_le_mul_of_nonneg_left hfn (ContinuousLinearMap.opNorm_nonneg L)
        _ = Mσ * ‖L‖ := mul_comm _ _
    let G : V → W := fun w ↦ WithLp.toLp 2 (fun b ↦
      ⟪Qx.spinFrame b (Qx.norm.chartFromV w),
        spinHeatKernelApprox C N t (Qx.norm.chartFromV w) y (σ y)⟫_ℝ)
    have hcongr : G =ᶠ[𝓝 u₀]
        ev ∘ fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y := by
      filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu₀] with u' hu'
      dsimp only [G, Function.comp_apply, ev]
      rw [← spinToFrame_eq_toLp Qx (Qx.norm.chartFromV_mem_frameSet hu')]
      exact spinToFrame_kernel_apply_eq Qx Pr (spinHeatKernelApprox C N t) hu' hy_fr (σ y)
    have hiter : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G u₀‖ ≤ Bmax * Mσ := fun j hj ↦ by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hcongr j).eq_of_nhds]
      have hcd : ContDiffAt ℝ (j : WithTop ℕ∞)
          (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) u₀ :=
        ((contDiffOn_spinKernelInFrame_spinHeatKernelApprox_x C hN0 hm2 ht_pos Qx Pr
          hy_fr).contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le
            (by exact_mod_cast hj)
      rw [ev.iteratedFDeriv_comp_left hcd le_rfl]
      have hK_le : ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) u₀‖ ≤ Bmax :=
        (hBr r t ht_Icc y (subset_tsupport _ hr) j hj).trans
          (Finset.single_le_sum (fun r' _ ↦ hBr_nn r') (Finset.mem_univ r))
      calc ‖ev.compContinuousMultilinearMap _‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j
              (fun u' ↦ spinKernelInFrame Qx Pr (spinHeatKernelApprox C N t) u' y) u₀‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ Mσ * Bmax := mul_le_mul hev_le hK_le (norm_nonneg _) (le_max_right _ _)
        _ = Bmax * Mσ := mul_comm _ _
    have h0 := hiter 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at h0
    have h1 : ‖fderiv ℝ G u₀‖ ≤ c1 * (Bmax * Mσ) := by
      rw [← curry1CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter 1 (by omega)) (ContinuousLinearMap.opNorm_nonneg _))
    have h2 : ‖fderiv ℝ (fderiv ℝ G) u₀‖ ≤ c2 * (Bmax * Mσ) := by
      rw [← curry2CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter 2 le_rfl) (ContinuousLinearMap.opNorm_nonneg _))
    have hlap := hMlap u₀ rfl (fun z ↦ spinHeatKernelApprox C N t z y (σ y)) hsm
    dsimp only at hlap
    rw [Qx.norm.chartFromV_chartToV hx] at hlap
    have hGu0 : G u₀ = WithLp.toLp 2 (fun b ↦ ⟪Qx.spinFrame b x,
        spinHeatKernelApprox C N t x y (σ y)⟫_ℝ) := by
      dsimp only [G, u₀]
      rw [Qx.norm.chartFromV_chartToV hx]
    have hjet_sum : ‖WithLp.toLp 2 (fun b ↦ ⟪Qx.spinFrame b x,
          spinHeatKernelApprox C N t x y (σ y)⟫_ℝ)‖ +
        ‖fderiv ℝ (fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Qx.spinFrame b (Qx.norm.chartFromV w),
          spinHeatKernelApprox C N t (Qx.norm.chartFromV w) y (σ y)⟫_ℝ)) u₀‖ +
        ‖fderiv ℝ (fderiv ℝ (fun w ↦ WithLp.toLp 2 (fun b ↦
          ⟪Qx.spinFrame b (Qx.norm.chartFromV w),
            spinHeatKernelApprox C N t (Qx.norm.chartFromV w) y (σ y)⟫_ℝ))) u₀‖ ≤
        (1 + c1 + c2) * (Bmax * Mσ) := by
      rw [← hGu0]
      change ‖G u₀‖ + ‖fderiv ℝ G u₀‖ + ‖fderiv ℝ (fderiv ℝ G) u₀‖ ≤ _
      nlinarith
    dsimp only [F']
    rw [norm_neg, ← spinNorm_eq_norm P x]
    exact hlap.trans (mul_le_mul_of_nonneg_left hjet_sum hMlap_nn)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    filter_upwards [hball_nhds] with t ht
    exact (continuous_spinHeatKernelApprox_apply C hN0 (by omega)
      (ha_pos.trans_le (hball_sub ht).1) hσ x).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ :=
    integrable_spinHeatKernelApprox_apply C hN0 (by omega) ht₀ hσ x
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    let hn : ℕ → ℝ := fun n ↦ (t₀ / 4) / ((n : ℝ) + 1)
    have hn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by dsimp only [hn]; positivity
    have hn_tend : Tendsto hn atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hn, div_eq_mul_inv] using h0.const_mul (t₀ / 4)
    have hdiff_meas : ∀ n : ℕ,
        AEStronglyMeasurable (fun y ↦ (hn n)⁻¹ • (F (t₀ + hn n) y - F t₀ y)) μ := fun n ↦ by
      have ht_p : 0 < t₀ + hn n := by linarith [hn_pos n]
      exact (((continuous_spinHeatKernelApprox_apply C hN0 (by omega) ht_p hσ x).sub
        (continuous_spinHeatKernelApprox_apply C hN0 (by omega) ht₀ hσ x)).const_smul
          (hn n)⁻¹).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hdiff_meas (ae_of_all _ fun y ↦ ?_)
    have hderiv := (hasDerivAt_spinHeatKernelApprox C hN ht₀ x y (σ y)).tendsto_slope_zero_right
    have hn_within : Tendsto hn atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hn_tend, Eventually.of_forall hn_pos⟩
    exact hderiv.comp hn_within
  have hderiv_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (bound := fun _ ↦ C_bound) (s := Metric.ball t₀ (t₀ / 2))
    hball_nhds hF_meas hF_int hF'_meas
    (ae_of_all _ fun y t ht ↦ hF'_le t ht y)
    (integrable_const C_bound)
    (ae_of_all _ fun y t ht ↦ hasDerivAt_spinHeatKernelApprox C hN
      (ha_pos.trans_le (hball_sub ht).1) x y (σ y))
  have hlap_eq : ∫ y, F' t₀ y ∂μ = -spinLaplacianFun P S (spinHeatOpApprox C N t₀ σ) x := by
    dsimp only [F']
    rw [integral_neg, ← spinLaplacianFun_spinHeatOpApprox C hN ht₀ hσ x]
  simpa only [spinHeatOpApprox_def, F, hlap_eq] using hderiv_res.2

end SpinHeatPDE

end IndexTheory

end
