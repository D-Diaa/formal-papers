/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinParametrix
public import PaperLib.Geometry.IndexTheory.ParametrixBounds

/-!
# Joint Smoothness and Uniform `C^m` Remainder Bounds for the Spin Parametrix

Establishes frame-coordinate smoothness and uniform `C^m` `O(t²)` remainder bounds for the global
Minakshisundaram–Pleijel spin heat parametrix `spinParametrix C N` and its remainder
`spinParametrixRemainder C N` on a closed oriented smooth Riemannian `4(k + 1)`-manifold:
- `TauCeti.contDiffOn_spinKernelInFrame_spinParametrix_joint`,
  `TauCeti.contDiffOn_spinKernelInFrame_spinParametrixRemainder_joint`: joint `C^∞` regularity of
  `spinParametrix` and `spinParametrixRemainder` in `(t, u, w)` in local orthonormal spinor
  frame coordinates.
- `TauCeti.exists_bound_iteratedFDeriv_spinKernelInFrame_spinParametrixRemainder`,
  `TauCeti.exists_bound_hsNorm_spinParametrixRemainder`: uniform `O(t²)` bounds on all
  `x`-derivatives up to order `m` (whenever `m + 4 ≤ 2 * (N - 2 * (k + 1))`) and on the
  Hilbert–Schmidt norm of the spin heat remainder.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace)

/-! ### 1. Frame-coordinate algebra and joint `C^∞` smoothness -/

section SpinFrameCoordAndSmoothness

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

theorem spinKernelInFrame_sum {ι : Type*} (s : Finset ι) {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    (F : ι → (x y : M) → SpinKernelFiber P x y)
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) (y : M) :
    spinKernelInFrame Qx Py (fun x y' ↦ ∑ i ∈ s, F i x y') u y =
      ∑ i ∈ s, spinKernelInFrame Qx Py (F i) u y := by
  by_cases h : u ∈ Qx.norm.frameCoord ∧ y ∈ Py.norm.frameSet
  · rw [spinKernelInFrame_of_mem Qx Py _ h.1 h.2,
      spinFrameKernelCoord_sum s Qx Py (Qx.norm.chartFromV_mem_frameSet h.1) h.2 _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spinKernelInFrame_of_mem Qx Py _ h.1 h.2]
  · rw [spinKernelInFrame_of_not_mem Qx Py _ h]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ spinKernelInFrame_of_not_mem Qx Py _ h

theorem opNorm_spinMatToCLM_le_of_entry_le_one (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Fin d → Fin d → ℝ, (∀ b a, |Q b a| ≤ 1) →
      ‖spinMatToCLM (Matrix.of Q)‖ ≤ C := by
  let S : Set (Fin d → Fin d → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcd : Continuous (fun Q : Fin d → Fin d → ℝ ↦ spinMatToCLM (Matrix.of Q)) := by
    have hcd' :
        ContDiff ℝ ∞ (fun Q : Fin d → Fin d → ℝ ↦ spinMatToCLM (Matrix.of Q)) :=
      contDiffOn_univ.mp (contDiffOn_spinMatToCLM fun b a ↦
        ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) a).comp
          (contDiff_apply ℝ (fun _ : Fin d ↦ Fin d → ℝ) b)).contDiffOn)
    exact hcd'.continuous
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcd.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun Q hQ ↦ ?_⟩
  have hQS : Q ∈ S := fun b _ a _ ↦ abs_le.mp (hQ b a)
  have h1 := hC Q hQS
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

theorem contDiffOn_spinFrameInnerMatrix {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q₁ Q₂ : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ fun b a ↦
        ⟪Q₁.spinFrame b (Q₁.norm.chartFromV u),
          Q₂.spinFrame a (Q₁.norm.chartFromV u)⟫_ℝ)
      {u ∈ Q₁.norm.frameCoord | Q₁.norm.chartFromV u ∈ Q₂.norm.frameSet} := by
  refine contDiffOn_pi.mpr fun b ↦ contDiffOn_pi.mpr fun a ↦ ?_
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1))))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun u ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P)
        (Q₁.norm.chartFromV u) (Q₁.spinFrame b (Q₁.norm.chartFromV u)))
      {u ∈ Q₁.norm.frameCoord | Q₁.norm.chartFromV u ∈ Q₂.norm.frameSet} :=
    (Q₁.isLocalFrame_spin.contMDiffOn b).comp
      (Q₁.norm.contMDiffOn_chartFromV_frameCoord.mono fun _ hu ↦ hu.1)
      fun _ hu ↦ Q₁.norm.chartFromV_mem_frameSet hu.1
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1))))
      (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun u ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P)
        (Q₁.norm.chartFromV u) (Q₂.spinFrame a (Q₁.norm.chartFromV u)))
      {u ∈ Q₁.norm.frameCoord | Q₁.norm.chartFromV u ∈ Q₂.norm.frameSet} :=
    (Q₂.isLocalFrame_spin.contMDiffOn a).comp
      (Q₁.norm.contMDiffOn_chartFromV_frameCoord.mono fun _ hu ↦ hu.1)
      fun _ hu ↦ hu.2
  rw [← contMDiffOn_iff_contDiffOn]
  exact ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := Fpos × Fneg)
    (E := SpinSpace P) (b := Q₁.norm.chartFromV) h1 h2

private theorem contDiffOn_spinHeatPrefactor_joint {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        (((4 * Real.pi * p.1) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) p.1 p.2.2 *
          (Real.sqrt (Q.norm.jacobianCoord p.2))⁻¹) •
          spinMatToCLM (Q.spinRadialMat p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) := by
  have ht_pos : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom, 0 < p.1 := fun _ hp ↦ hp.1
  have hp_mem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom, p.2 ∈ Q.norm.paramDom :=
    fun _ hp ↦ hp.2
  have hsqrt_t : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ Real.sqrt p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    fun p hp ↦ (Real.contDiffAt_sqrt (ht_pos p hp).ne').comp_contDiffWithinAt p
      (contDiffOn_fst p hp)
  have hgauss : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ scaledGaussian (4 * (k + 1)) p.1 p.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) := by
    have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ scaledGaussian (4 * (k + 1)) p.1 p.2.2) =
        fun p ↦ stdGaussian (4 * (k + 1)) ((Real.sqrt p.1)⁻¹ • p.2.2) :=
      funext fun p ↦ scaledGaussian_def (4 * (k + 1)) p.1 p.2.2
    rw [hEq]
    exact (contDiff_stdGaussian (4 * (k + 1))).comp_contDiffOn
      ((hsqrt_t.inv fun p hp ↦ (Real.sqrt_pos.mpr (ht_pos p hp)).ne').smul
        ((contDiff_snd.comp contDiff_snd).contDiffOn))
  have hinv_t : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ ((4 * Real.pi * p.1) ^ (2 * (k + 1)))⁻¹)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    ((contDiffOn_const.mul contDiffOn_fst).pow (2 * (k + 1))).inv fun p hp ↦
      pow_ne_zero _ (by have := ht_pos p hp; positivity)
  have hjSqrt : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ Real.sqrt (Q.norm.jacobianCoord p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    fun p hp ↦ (Real.contDiffAt_sqrt
      (Q.norm.jacobianCoord_pos (hp_mem p hp)).ne').comp_contDiffWithinAt
      p ((Q.norm.contDiffOn_jacobianCoord.comp contDiffOn_snd hp_mem) p hp)
  have hsc : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        ((4 * Real.pi * p.1) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) p.1 p.2.2 *
          (Real.sqrt (Q.norm.jacobianCoord p.2))⁻¹)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    (hinv_t.mul hgauss).mul
      (hjSqrt.inv fun p hp ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos (hp_mem p hp))).ne')
  have hmat : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ spinMatToCLM (Q.spinRadialMat p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    (contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat).comp contDiffOn_snd hp_mem
  exact hsc.smul hmat

theorem contDiffOn_localSpinParametrixFrameEnd_joint {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        localSpinParametrixFrameEnd C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (C.patch i).norm.paramDom) := by
  let Q := C.patch i
  have hp_mem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom, p.2 ∈ Q.norm.paramDom :=
    fun _ hp ↦ hp.2
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ localSpinParametrixFrameEnd C i N p.1 p.2) =
      fun p ↦ ((((4 * Real.pi * p.1) ^ (2 * (k + 1)))⁻¹ *
          scaledGaussian (4 * (k + 1)) p.1 p.2.2 *
          (Real.sqrt (Q.norm.jacobianCoord p.2))⁻¹) •
          spinMatToCLM (Q.spinRadialMat p.2)).comp
        (localSpinParametrixPoly C i N p.1 p.2) :=
    funext fun p ↦ by rw [localSpinParametrixFrameEnd_def, ContinuousLinearMap.smul_comp]
  rw [hEq]
  have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ localSpinParametrixPoly C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) := by
    have hEqP : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ localSpinParametrixPoly C i N p.1 p.2) =
        fun p ↦ C.cutoff i p.2.2 • ∑ m ∈ Finset.range (N + 1),
          (p.1 ^ m) • Q.spinTransportCoeffCoord m p.2 :=
      funext fun p ↦ localSpinParametrixPoly_def C i N p.1 p.2
    rw [hEqP]
    exact (((C.cutoff i).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul
      (ContDiffOn.sum fun m _ ↦ (contDiffOn_fst.pow m).smul
        ((Q.contDiffOn_spinTransportCoeffCoord m).comp contDiffOn_snd hp_mem))
  exact (contDiffOn_spinHeatPrefactor_joint Q).clm_comp hpoly

theorem contDiffOn_localSpinRemainderFrameEnd_joint {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        localSpinRemainderFrameEnd C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (C.patch i).norm.paramDom) := by
  let Q := C.patch i
  let χ := C.cutoff i
  have ht_pos : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom, 0 < p.1 := fun _ hp ↦ hp.1
  have hp_mem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom, p.2 ∈ Q.norm.paramDom :=
    fun _ hp ↦ hp.2
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ localSpinRemainderFrameEnd C i N p.1 p.2) =
      fun p ↦ ((((4 * Real.pi * p.1) ^ (2 * (k + 1)))⁻¹ *
          scaledGaussian (4 * (k + 1)) p.1 p.2.2 *
          (Real.sqrt (Q.norm.jacobianCoord p.2))⁻¹) •
          spinMatToCLM (Q.spinRadialMat p.2)).comp
        (localSpinRemainderPoly C i N p.1 p.2) :=
    funext fun p ↦ by rw [localSpinRemainderFrameEnd_def, ContinuousLinearMap.smul_comp]
  rw [hEq]
  have hχ :
      ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ (χ : _ → ℝ) ξ) :=
    χ.contDiff
  have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) :=
    ((hχ.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_snd
  have ht1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ (p.1 ^ N * χ p.2.2) •
        Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord N) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    ((contDiffOn_fst.pow N).mul
      ((hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)).smul
      ((Q.contDiffOn_spinConjLaplacianCoord
        (Q.contDiffOn_spinTransportCoeffCoord N)).comp contDiffOn_snd hp_mem)
  have ht2 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        (p.1⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2.2 p.2.2) •
        ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) • Q.spinTransportCoeffCoord m p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    ((contDiffOn_fst.inv fun p hp ↦ (ht_pos p hp).ne').mul
      (hfd.comp contDiff_snd).contDiffOn).smul
      (ContDiffOn.sum fun m _ ↦ (contDiffOn_fst.pow m).smul
        ((Q.contDiffOn_spinTransportCoeffCoord m).comp contDiffOn_snd hp_mem))
  have ht3 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) •
        (Q.spinConjLaplacianCoord (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) p.2 -
          χ p.2.2 • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) :=
    ContDiffOn.sum fun m _ ↦ (contDiffOn_fst.pow m).smul
      (((Q.contDiffOn_spinConjLaplacianCoord
        ((hχ.comp contDiff_snd).contDiffOn.smul (Q.contDiffOn_spinTransportCoeffCoord m))).sub
        ((hχ.comp contDiff_snd).contDiffOn.smul
          (Q.contDiffOn_spinConjLaplacianCoord
            (Q.contDiffOn_spinTransportCoeffCoord m)))).comp contDiffOn_snd hp_mem)
  have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ localSpinRemainderPoly C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) := by
    have hEqR : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ localSpinRemainderPoly C i N p.1 p.2) =
        fun p ↦ (p.1 ^ N * χ p.2.2) •
            Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord N) p.2 +
          (p.1⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2.2 p.2.2) •
            ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) • Q.spinTransportCoeffCoord m p.2 +
          ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) •
            (Q.spinConjLaplacianCoord (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) p.2 -
              χ p.2.2 • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) p.2) :=
      funext fun p ↦ localSpinRemainderPoly_def C i N p.1 p.2
    rw [hEqR]
    exact (ht1.add ht2).add ht3
  exact (contDiffOn_spinHeatPrefactor_joint Q).clm_comp hpoly

private theorem exists_coord_eq_of_mem_dom {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {F : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg}
    (hF_cl : ∀ y (hy : y ∈ Q.norm.baseSet) ξ (hξ : ξ ∈ Metric.ball 0 Q.norm.radius),
      ∃ A : SpinKernelFiber P
        (riemannianExp 𝓘(ℝ, E) M y ((Q.norm.frameBasisAt
          (Q.norm.baseSet_subset_frameSet hy)).repr.symm ξ)) y,
        F (Q.norm.chartToV y, ξ) =
          spinFrameKernelCoord Q Q
            (Q.norm.exp_mapsTo y hy _ (by
              rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
              simpa [Metric.mem_ball, dist_zero_right] using hξ))
            (Q.norm.baseSet_subset_frameSet hy) A)
    {x y : M} (h : (y, x) ∈ Q.norm.dom) :
    ∃ A : SpinKernelFiber P x y,
      F (Q.norm.chartToV y, Q.norm.logMap (y, x)) =
        spinFrameKernelCoord Q Q (Q.norm.snd_mem_frameSet_of_mem_dom h)
          (Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff (y, x)).mp h).1) A := by
  have hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp h).1
  rcases ((Q.norm.mem_dom_iff (y, x)).mp h).2 with ⟨v, hv, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
  let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
  let ξ := e_y.repr v
  have hξ : ξ ∈ Metric.ball 0 Q.norm.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hv
  have hlog : Q.norm.logMap (y, x) = ξ := by
    rw [← hxv, Q.norm.logMap_eq y hy v hv, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
  have hpt : riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) = x := by
    rw [LinearIsometryEquiv.symm_apply_apply, hxv]
  obtain ⟨A₀, hA₀⟩ := hF_cl y hy ξ hξ
  have hcast : ∀ {z₁ z₂ : M} (_hz : z₁ = z₂)
      (hz₁ : z₁ ∈ Q.norm.frameSet) (hz₂ : z₂ ∈ Q.norm.frameSet)
      (B₁ : SpinKernelFiber P z₁ y),
      F (Q.norm.chartToV y, ξ) =
        spinFrameKernelCoord Q Q hz₁ (Q.norm.baseSet_subset_frameSet hy) B₁ →
      ∃ B₂ : SpinKernelFiber P z₂ y,
        F (Q.norm.chartToV y, ξ) =
          spinFrameKernelCoord Q Q hz₂ (Q.norm.baseSet_subset_frameSet hy) B₂ := by
    rintro _ _ rfl _ _ B₁ hB₁
    exact ⟨B₁, hB₁⟩
  rw [hlog]
  exact hcast hpt _ _ A₀ hA₀

private theorem contDiffOn_spinKernelInFrame_of_localEnd
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    {F : ℝ → EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ F p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (C.patch i).norm.paramDom))
    (hF_cl : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x y, (h : (y, x) ∈ (C.patch i).norm.dom) →
      ∃ A : SpinKernelFiber P x y,
        F t ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x)) =
          spinFrameKernelCoord (C.patch i) (C.patch i)
            ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
            ((C.patch i).norm.baseSet_subset_frameSet
              (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1) A)
    {K : ℝ → (x y : M) → SpinKernelFiber P x y}
    (hK_eq : ∀ t x y, (h : (y, x) ∈ (C.patch i).norm.dom) →
      K t x y = (C.pou i y) • spinFrameToKernel (C.patch i) (C.patch i)
        ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
        ((C.patch i).norm.baseSet_subset_frameSet
          (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1)
        (F t ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x))))
    (hK_zero : ∀ t x y, (x, y) ∉ C.normCover.paramSupport i → K t x y = 0)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (K p.1) p.2.1 (Py.norm.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  let Q := C.patch i
  intro p₀ hp₀
  rcases p₀ with ⟨t₀, u₀, w₀⟩
  rcases hp₀ with ⟨ht₀, hu₀, hw₀⟩
  let x₀ := Qx.norm.chartFromV u₀
  let y₀ := Py.norm.chartFromV w₀
  have hdom_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
    isOpen_Ioi.prod (Qx.norm.isOpen_frameCoord.prod Py.norm.isOpen_frameCoord)
  by_cases hdom : (y₀, x₀) ∈ Q.norm.dom
  · let W : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord |
        (Py.norm.chartFromV p.2.2, Qx.norm.chartFromV p.2.1) ∈ Q.norm.dom}
    have hW_open : IsOpen W := by
      have hcont : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
              EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
            (Py.norm.chartFromV p.2.2, Qx.norm.chartFromV p.2.1))
          (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
        ((Py.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
          (continuous_snd.comp continuous_snd).continuousOn
          fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) ↦
            hp.2.2).prodMk
          (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
            (continuous_fst.comp continuous_snd).continuousOn
            fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) ↦
              hp.2.1))
      exact hcont.isOpen_inter_preimage hdom_open Q.norm.isOpen_dom
    have hp₀W : (t₀, u₀, w₀) ∈ W := ⟨⟨ht₀, hu₀, hw₀⟩, hdom⟩
    have hQx_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E) ∞
        (fun p ↦ Qx.norm.chartFromV p.2.1) W :=
      Qx.norm.contMDiffOn_chartFromV_frameCoord.comp
        ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn) fun _ hp ↦ hp.1.2.1
    have hPy_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E) ∞
        (fun p ↦ Py.norm.chartFromV p.2.2) W :=
      Py.norm.contMDiffOn_chartFromV_frameCoord.comp
        ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn) fun _ hp ↦ hp.1.2.2
    have hpou_cd : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ C.pou i (Py.norm.chartFromV p.2.2)) W :=
      contMDiffOn_iff_contDiffOn.mp ((C.pou i).contMDiff.comp_contMDiffOn hPy_cd)
    have hchartQ : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ Q.norm.chartToV (Py.norm.chartFromV p.2.2)) W :=
      contMDiffOn_iff_contDiffOn.mp (Q.norm.contMDiffOn_chartToV.comp hPy_cd fun _ hp ↦
        Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff _).mp hp.2).1)
    have hlogQ : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          Q.norm.logMap (Py.norm.chartFromV p.2.2, Qx.norm.chartFromV p.2.1)) W :=
      contMDiffOn_iff_contDiffOn.mp (Q.norm.contMDiffOn_logMap.comp (hPy_cd.prodMk hQx_cd)
        fun _ hp ↦ hp.2)
    have hmapF : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          (p.1, Q.norm.chartToV (Py.norm.chartFromV p.2.2),
            Q.norm.logMap (Py.norm.chartFromV p.2.2, Qx.norm.chartFromV p.2.1)))
        W (Set.Ioi (0 : ℝ) ×ˢ Q.norm.paramDom) := fun p hp ↦ by
      refine ⟨hp.1.1, ?_⟩
      rcases ((Q.norm.mem_dom_iff _).mp hp.2).2 with ⟨v, hv, hxv⟩
      have hyb := ((Q.norm.mem_dom_iff _).mp hp.2).1
      refine ⟨Q.norm.chartToV_mem_baseCoord hyb, ?_⟩
      change riemannianExp 𝓘(ℝ, E) M (Py.norm.chartFromV p.2.2) v = Qx.norm.chartFromV p.2.1
        at hxv
      dsimp only
      rw [← hxv, Q.norm.logMap_eq _ hyb v hv, Metric.mem_ball, dist_zero_right,
        LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have hF_W : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          F p.1 (Q.norm.chartToV (Py.norm.chartFromV p.2.2),
            Q.norm.logMap (Py.norm.chartFromV p.2.2, Qx.norm.chartFromV p.2.1))) W :=
      hF.comp (contDiffOn_fst.prodMk (hchartQ.prodMk hlogQ)) hmapF
    have hQxMat : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinMatToCLM (fun b a ↦
            ⟪Qx.spinFrame b (Qx.norm.chartFromV p.2.1),
              Q.spinFrame a (Qx.norm.chartFromV p.2.1)⟫_ℝ)) W :=
      contDiffOn_spinMatToCLM fun b a ↦
        ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
          (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) b)).comp_contDiffOn
          ((contDiffOn_spinFrameInnerMatrix Qx Q).comp
            (contDiff_fst.comp contDiff_snd).contDiffOn
            fun p (hp : p ∈ W) ↦ ⟨hp.1.2.1, Q.norm.snd_mem_frameSet_of_mem_dom hp.2⟩)
    have hPyMat : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinMatToCLM (fun b a ↦
            ⟪Q.spinFrame b (Py.norm.chartFromV p.2.2),
              Py.spinFrame a (Py.norm.chartFromV p.2.2)⟫_ℝ)) W := by
      have hsym : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          fun b a ↦
            ⟪Q.spinFrame b (Py.norm.chartFromV w), Py.spinFrame a (Py.norm.chartFromV w)⟫_ℝ)
          {w ∈ Py.norm.frameCoord | Py.norm.chartFromV w ∈ Q.norm.frameSet} := by
        have h' := contDiffOn_spinFrameInnerMatrix Py Q
        refine contDiffOn_pi.mpr fun b ↦ contDiffOn_pi.mpr fun a ↦ ?_
        have hba := ((contDiff_apply ℝ (fun _ ↦ ℝ) b).comp
          (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) a)).comp_contDiffOn h'
        exact hba.congr fun w _ ↦ real_inner_comm _ _
      exact contDiffOn_spinMatToCLM fun b a ↦
        ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
          (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) b)).comp_contDiffOn
          (hsym.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun p (hp : p ∈ W) ↦
            ⟨hp.1.2.2, Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff _).mp hp.2).1⟩)
    let G : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg := fun p ↦
      (C.pou i (Py.norm.chartFromV p.2.2)) •
        ((spinMatToCLM (fun b a ↦
            ⟪Qx.spinFrame b (Qx.norm.chartFromV p.2.1),
              Q.spinFrame a (Qx.norm.chartFromV p.2.1)⟫_ℝ)).comp
          ((F p.1 (Q.norm.chartToV (Py.norm.chartFromV p.2.2),
              Q.norm.logMap (Py.norm.chartFromV p.2.2, Qx.norm.chartFromV p.2.1))).comp
            (spinMatToCLM (fun b a ↦
              ⟪Q.spinFrame b (Py.norm.chartFromV p.2.2),
                Py.spinFrame a (Py.norm.chartFromV p.2.2)⟫_ℝ))))
    have hG_cd : ContDiffOn ℝ ∞ G W :=
      hpou_cd.smul (hQxMat.clm_comp (hF_W.clm_comp hPyMat))
    refine ((hG_cd.contDiffAt (hW_open.mem_nhds hp₀W)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW_open.mem_nhds hp₀W] with p hp
    rw [spinKernelInFrame_of_mem Qx Py _ hp.1.2.1 (Py.norm.chartFromV_mem_frameSet hp.1.2.2),
      hK_eq p.1 _ _ hp.2, spinFrameKernelCoord_smul]
    obtain ⟨A, hA⟩ := hF_cl p.1 hp.1.1 _ _ hp.2
    rw [hA, spinFrameToKernel_spinFrameKernelCoord,
      spinFrameKernelCoord_change Qx Py Q (Qx.norm.chartFromV_mem_frameSet hp.1.2.1)
        (Py.norm.chartFromV_mem_frameSet hp.1.2.2)
        (Q.norm.snd_mem_frameSet_of_mem_dom hp.2)
        (Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff _).mp hp.2).1),
      ← hA]
  · have hnot : (x₀, y₀) ∉ C.normCover.paramSupport i :=
      fun hmem ↦ hdom (C.normCover.paramSupport_subset_swap_dom i hmem)
    let W : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord |
        (Qx.norm.chartFromV p.2.1, Py.norm.chartFromV p.2.2) ∉ C.normCover.paramSupport i}
    have hW_open : IsOpen W := by
      have hcont : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
              EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
            (Qx.norm.chartFromV p.2.1, Py.norm.chartFromV p.2.2))
          (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
        ((Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
          (continuous_fst.comp continuous_snd).continuousOn
          fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) ↦
            hp.2.1).prodMk
          (Py.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
            (continuous_snd.comp continuous_snd).continuousOn
            fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) ↦
              hp.2.2))
      exact hcont.isOpen_inter_preimage hdom_open
        (C.normCover.isClosed_paramSupport i).isOpen_compl
    have hp₀W : (t₀, u₀, w₀) ∈ W := ⟨⟨ht₀, hu₀, hw₀⟩, hnot⟩
    refine (contDiffAt_const (c := (0 : SpinEndCoord Fpos Fneg))
      |>.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW_open.mem_nhds hp₀W] with p hp
    rw [spinKernelInFrame_of_mem Qx Py _ hp.1.2.1 (Py.norm.chartFromV_mem_frameSet hp.1.2.2),
      hK_zero p.1 _ _ hp.2, spinFrameKernelCoord_zero]

/-- Joint `C^∞` regularity of a single spin parametrix term in `(t, u, w)`. -/
theorem contDiffOn_spinKernelInFrame_spinParametrixTerm_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinParametrixTerm C i N p.1) p.2.1
          (Py.norm.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
  contDiffOn_spinKernelInFrame_of_localEnd C i
    (contDiffOn_localSpinParametrixFrameEnd_joint C i N)
    (fun _ ht _ _ h ↦ exists_coord_eq_of_mem_dom (C.patch i)
      (fun _ hy _ hξ ↦ ⟨_, localSpinParametrixFrameEnd_eq_coord C i N ht hy hξ⟩) h)
    (fun t _ _ h ↦ spinParametrixTerm_of_mem_dom C i N t h)
    (fun t _ _ hnot ↦ spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) Qx Py

/-- Joint `C^∞` regularity of `spinParametrix C N` in `(t, u, w)` in any pair of frames. -/
theorem contDiffOn_spinKernelInFrame_spinParametrix_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (Qx Py : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinParametrix C N p.1) p.2.1 (Py.norm.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  classical
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinParametrix C N p.1) p.2.1 (Py.norm.chartFromV p.2.2)) =
      fun p ↦ ∑ i : Fin C.numPatches,
        spinKernelInFrame Qx Py (spinParametrixTerm C i N p.1) p.2.1
          (Py.norm.chartFromV p.2.2) :=
    funext fun p ↦ by
      have hsum : spinParametrix C N p.1 = fun x y ↦ ∑ i : Fin C.numPatches,
          spinParametrixTerm C i N p.1 x y :=
        funext fun x ↦ funext fun y ↦ spinParametrix_def C N p.1 x y
      rw [hsum]
      exact spinKernelInFrame_sum Finset.univ Qx Py (fun i ↦ spinParametrixTerm C i N p.1) _ _
  rw [hEq]
  exact ContDiffOn.sum fun i _ ↦ contDiffOn_spinKernelInFrame_spinParametrixTerm_joint C i N Qx Py

/-- Joint `C^∞` regularity of `spinParametrixRemainder C N` in `(t, u, w)`. -/
theorem contDiffOn_spinKernelInFrame_spinParametrixRemainder_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (Qx Py : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinParametrixRemainder C N p.1) p.2.1
          (Py.norm.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  classical
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinParametrixRemainder C N p.1) p.2.1
          (Py.norm.chartFromV p.2.2)) =
      fun p ↦ ∑ i : Fin C.numPatches,
        spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N p.1) p.2.1
          (Py.norm.chartFromV p.2.2) :=
    funext fun p ↦ by
      have hsum : spinParametrixRemainder C N p.1 = fun x y ↦ ∑ i : Fin C.numPatches,
          spinParametrixRemainderTerm C i N p.1 x y :=
        funext fun x ↦ funext fun y ↦ spinParametrixRemainder_def C N p.1 x y
      rw [hsum]
      exact spinKernelInFrame_sum Finset.univ Qx Py
        (fun i ↦ spinParametrixRemainderTerm C i N p.1) _ _
  rw [hEq]
  refine ContDiffOn.sum fun i _ ↦ contDiffOn_spinKernelInFrame_of_localEnd C i
    (contDiffOn_localSpinRemainderFrameEnd_joint C i N)
    (fun _ ht _ _ h ↦ exists_coord_eq_of_mem_dom (C.patch i)
      (fun _ hy _ hξ ↦ ⟨_, localSpinRemainderFrameEnd_eq_coord C i N ht hy hξ⟩) h)
    (fun t _ _ h ↦ spinParametrixRemainderTerm_of_mem_dom C i N t h)
    (fun t _ _ hnot ↦
      spinParametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) Qx Py

/-- For fixed `t > 0` and `y ∈ Py.norm.frameSet`,
`u ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N t) u y` is `C^∞` on
`Qx.norm.frameCoord`. -/
theorem contDiffOn_spinKernelInFrame_spinParametrixRemainder_x
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {t : ℝ} (ht : 0 < t)
    (Qx Py : SpinFramePatch hdim o P S) {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ ∞ (fun u ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N t) u y)
      Qx.norm.frameCoord := by
  have hj := contDiffOn_spinKernelInFrame_spinParametrixRemainder_joint C N Qx Py
  have hEq : (fun u ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N t) u y) =
      fun u ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N t) u
        (Py.norm.chartFromV (Py.norm.chartToV y)) := by
    funext u; rw [Py.norm.chartFromV_chartToV hy]
  rw [hEq]
  exact hj.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    fun u hu ↦ ⟨ht, hu, Py.norm.chartToV_mem_frameCoord hy⟩

end SpinFrameCoordAndSmoothness

/-! ### 2. Uniform `C^m` `O(t²)` spin remainder bounds -/

section SpinUniformRemainderBounds

private theorem norm_iteratedFDeriv_comp_add_sum_sum_le' {E₁ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F] {N j : ℕ} {u : E₁}
    (Ry : F →L[ℝ] F) {CRy : ℝ} (hCRy_nn : 0 ≤ CRy) (hRy : ‖Ry‖ ≤ CRy)
    {f₁ : E₁ → F} {f₂ f₃ : Fin (N + 1) → E₁ → F}
    (hf₁ : ContDiffAt ℝ ∞ f₁ u) (hf₂ : ∀ r, ContDiffAt ℝ ∞ (f₂ r) u)
    (hf₃ : ∀ r, ContDiffAt ℝ ∞ (f₃ r) u)
    {M₁ : ℝ} {M₂ M₃ : Fin (N + 1) → ℝ}
    (h1 : ‖iteratedFDeriv ℝ j f₁ u‖ ≤ M₁)
    (h2 : ∀ r, ‖iteratedFDeriv ℝ j (f₂ r) u‖ ≤ M₂ r)
    (h3 : ∀ r, ‖iteratedFDeriv ℝ j (f₃ r) u‖ ≤ M₃ r) :
    ‖iteratedFDeriv ℝ j (fun u' ↦ Ry (f₁ u' + (∑ r : Fin (N + 1), f₂ r u') +
      (∑ r : Fin (N + 1), f₃ r u'))) u‖ ≤
      CRy * (M₁ + (∑ r : Fin (N + 1), M₂ r) + (∑ r : Fin (N + 1), M₃ r)) := by
  let gsum : E₁ → F := fun u' ↦
    f₁ u' + (∑ r : Fin (N + 1), f₂ r u') + (∑ r : Fin (N + 1), f₃ r u')
  have hf2_sum : ContDiffAt ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f₂ r u') u :=
    (ContDiffAt.sum fun r _ ↦ hf₂ r).of_le (by simp)
  have hf3_sum : ContDiffAt ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f₃ r u') u :=
    (ContDiffAt.sum fun r _ ↦ hf₃ r).of_le (by simp)
  have hgsum_cd : ContDiffAt ℝ j gsum u :=
    ((hf₁.of_le (by simp)).add hf2_sum).add hf3_sum
  have hcompL : iteratedFDeriv ℝ j (Ry ∘ gsum) u =
      Ry.compContinuousMultilinearMap (iteratedFDeriv ℝ j gsum u) :=
    Ry.iteratedFDeriv_comp_left hgsum_cd le_rfl
  have h12 : iteratedFDeriv ℝ j gsum u =
      iteratedFDeriv ℝ j f₁ u +
      (∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₂ r) u) +
      (∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₃ r) u) := by
    rw [show gsum = (fun u' ↦ f₁ u' + ∑ r : Fin (N + 1), f₂ r u') +
        (fun u' ↦ ∑ r : Fin (N + 1), f₃ r u') from rfl,
      iteratedFDeriv_add_apply ((hf₁.of_le (by simp)).add hf2_sum) hf3_sum,
      show (fun u' ↦ f₁ u' + ∑ r : Fin (N + 1), f₂ r u') =
        f₁ + (fun u' ↦ ∑ r : Fin (N + 1), f₂ r u') from rfl,
      iteratedFDeriv_add_apply (hf₁.of_le (by simp)) hf2_sum,
      iteratedFDeriv_fun_sum_apply (fun r _ ↦ (hf₂ r).of_le (by simp)),
      iteratedFDeriv_fun_sum_apply (fun r _ ↦ (hf₃ r).of_le (by simp))]
  have hstep2 : ‖iteratedFDeriv ℝ j gsum u‖ ≤
      M₁ + (∑ r : Fin (N + 1), M₂ r) + (∑ r : Fin (N + 1), M₃ r) := by
    rw [h12]
    calc ‖iteratedFDeriv ℝ j f₁ u + ∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₂ r) u +
            ∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₃ r) u‖
        ≤ ‖iteratedFDeriv ℝ j f₁ u +
              ∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₂ r) u‖ +
            ‖∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₃ r) u‖ := norm_add_le _ _
      _ ≤ (‖iteratedFDeriv ℝ j f₁ u‖ +
              ‖∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₂ r) u‖) +
            ‖∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₃ r) u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ M₁ + (∑ r : Fin (N + 1), M₂ r) + (∑ r : Fin (N + 1), M₃ r) :=
          add_le_add (add_le_add h1
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ h2 r)))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ h3 r))
  calc ‖iteratedFDeriv ℝ j (Ry ∘ gsum) u‖
      = ‖Ry.compContinuousMultilinearMap (iteratedFDeriv ℝ j gsum u)‖ := by rw [hcompL]
    _ ≤ ‖Ry‖ * ‖iteratedFDeriv ℝ j gsum u‖ := Ry.norm_compContinuousMultilinearMap_le _
    _ ≤ CRy * ‖iteratedFDeriv ℝ j gsum u‖ := mul_le_mul_of_nonneg_right hRy (norm_nonneg _)
    _ ≤ CRy * (M₁ + (∑ r : Fin (N + 1), M₂ r) + (∑ r : Fin (N + 1), M₃ r)) :=
      mul_le_mul_of_nonneg_left hstep2 hCRy_nn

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

private theorem spinSyncCovDerivCoord_congr_of_eventuallyEq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    (i : Fin (4 * (k + 1)))
    {T₁ T₂ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg}
    {p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (h : T₁ =ᶠ[𝓝 p] T₂) :
    Q.spinSyncCovDerivCoord i T₁ p = Q.spinSyncCovDerivCoord i T₂ p := by
  simp only [SpinFramePatch.spinSyncCovDerivCoord_def, h.eq_of_nhds, h.fderiv_eq]

private theorem spinConjLaplacianCoord_congr_of_eventuallyEq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {T₁ T₂ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg}
    {p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (h : T₁ =ᶠ[𝓝 p] T₂) :
    Q.spinConjLaplacianCoord T₁ p = Q.spinConjLaplacianCoord T₂ p := by
  let S₀₁ : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg := fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T₁ z
  let S₀₂ : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg := fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T₂ z
  have hS : S₀₁ =ᶠ[𝓝 p] S₀₂ := by
    filter_upwards [h] with z hz
    simp only [S₀₁, S₀₂, hz]
  have hD1 :
      ∀ c, Q.spinSyncCovDerivCoord c S₀₁ =ᶠ[𝓝 p] Q.spinSyncCovDerivCoord c S₀₂ :=
    fun c ↦ by
      filter_upwards [hS.eventually_nhds] with z hz
      exact spinSyncCovDerivCoord_congr_of_eventuallyEq Q c hz
  have hD2 : ∀ i j,
      Q.spinSyncCovDerivCoord i (Q.spinSyncCovDerivCoord j S₀₁) p =
        Q.spinSyncCovDerivCoord i (Q.spinSyncCovDerivCoord j S₀₂) p :=
    fun i j ↦ spinSyncCovDerivCoord_congr_of_eventuallyEq Q i (hD1 j)
  dsimp only [SpinFramePatch.spinConjLaplacianCoord_def]
  have hS0p : (Real.sqrt (Q.norm.jacobianCoord p))⁻¹ • T₁ p =
      (Real.sqrt (Q.norm.jacobianCoord p))⁻¹ • T₂ p := hS.eq_of_nhds
  rw [show (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T₁ z) = S₀₁ from rfl,
    show (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T₂ z) = S₀₂ from rfl, hS0p]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  congr 1
  · exact hD2 i j
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [(hD1 c).eq_of_nhds]

private lemma norm_iteratedFDeriv_eq_zero_of_eventuallyEq_zero {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {u : V} (j : ℕ) (h : f =ᶠ[𝓝 u] 0) :
    ‖iteratedFDeriv ℝ j f u‖ = 0 := by
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]

private theorem exists_bound_iteratedFDeriv_spinKernelInFrame_spinParametrixRemainderTerm
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    {N m : ℕ} (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T) (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx,
      ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinParametrixRemainderTerm C i N t) u' y) u‖ ≤
          B * t ^ 2 := by
  classical
  let Q := C.patch i
  let χ := C.cutoff i
  let Opair : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    {p ∈ Qx.norm.frameCoord ×ˢ Q.norm.baseCoord |
      (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1) ∈ Q.norm.dom}
  have hOpair : IsOpen Opair := by
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1))
        (Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) :=
      (Q.norm.contMDiffOn_chartFromV.continuousOn.comp continuous_snd.continuousOn
        fun _ (hp : _ ∈ Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) ↦ hp.2).prodMk
        (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuous_fst.continuousOn
          fun _ (hp : _ ∈ Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) ↦ hp.1)
    exact hcont.isOpen_inter_preimage
      (Qx.norm.isOpen_frameCoord.prod Q.norm.isOpen_baseCoord) Q.norm.isOpen_dom
  let KyP : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    Q.norm.chartToV '' tsupport (C.pou i)
  have hKyP_compact : IsCompact KyP :=
    (C.normCover.isCompact_tsupport i).image_of_continuousOn
      (Q.norm.contMDiffOn_chartToV.continuousOn.mono
        ((C.normCover.tsupport_subset_baseSet i).trans Q.norm.baseSet_subset_frameSet))
  let Kpair : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    (Kx ×ˢ KyP) ∩
      (fun p ↦ (Qx.norm.chartFromV p.1, Q.norm.chartFromV p.2)) ⁻¹'
        C.normCover.paramSupport i
  have hKpair_compact : IsCompact Kpair := by
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          (Qx.norm.chartFromV p.1, Q.norm.chartFromV p.2)) (Kx ×ˢ KyP) :=
      (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuous_fst.continuousOn
        fun _ (hp : _ ∈ Kx ×ˢ KyP) ↦ hKx_sub hp.1).prodMk
        (Q.norm.contMDiffOn_chartFromV.continuousOn.comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ Kx ×ˢ KyP) ↦ by
            rcases hp.2 with ⟨y, hy, hyEq⟩
            rw [← hyEq]
            exact Q.norm.chartToV_mem_baseCoord (C.normCover.tsupport_subset_baseSet i hy))
    have hcl : IsClosed Kpair :=
      hcont.preimage_isClosed_of_isClosed (hKx.prod hKyP_compact).isClosed
        (C.normCover.isClosed_paramSupport i)
    exact (hKx.prod hKyP_compact).of_isClosed_subset hcl Set.inter_subset_left
  have hKpair_sub : Kpair ⊆ Opair := fun p hp ↦ by
    rcases hp with ⟨⟨hu, ⟨y, hy, hyEq⟩⟩, hsupp⟩
    refine ⟨⟨hKx_sub hu, ?_⟩, C.normCover.paramSupport_subset_swap_dom i hsupp⟩
    rw [← hyEq]
    exact Q.norm.chartToV_mem_baseCoord (C.normCover.tsupport_subset_baseSet i hy)
  let ψ : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun p ↦ Q.norm.logMap (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1)
  have hQx_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E) ∞
      (fun p ↦ Qx.norm.chartFromV p.1) Opair :=
    Qx.norm.contMDiffOn_chartFromV_frameCoord.comp contDiff_fst.contMDiff.contMDiffOn
      fun _ hp ↦ hp.1.1
  have hQ_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E) ∞
      (fun p ↦ Q.norm.chartFromV p.2) Opair :=
    Q.norm.contMDiffOn_chartFromV.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp ↦ hp.1.2
  have hψ_cd : ContDiffOn ℝ ∞ ψ Opair :=
    contMDiffOn_iff_contDiffOn.mp (Q.norm.contMDiffOn_logMap.comp (hQ_cd.prodMk hQx_cd)
      fun _ hp ↦ hp.2)
  have hmap_param : MapsTo (fun p ↦ (p.2, ψ p)) Opair Q.norm.paramDom := fun p hp ↦ by
    refine ⟨hp.1.2, ?_⟩
    rcases ((Q.norm.mem_dom_iff _).mp hp.2).2 with ⟨v0, hv0, hxv0⟩
    have hyb := ((Q.norm.mem_dom_iff _).mp hp.2).1
    change riemannianExp 𝓘(ℝ, E) M (Q.norm.chartFromV p.2) v0 = Qx.norm.chartFromV p.1 at hxv0
    dsimp only [ψ]
    rw [← hxv0, Q.norm.logMap_eq _ hyb v0 hv0, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hv0
  have hinv_j :
      ContDiffOn ℝ ∞ (fun p ↦ (Real.sqrt (Q.norm.jacobianCoord (p.2, ψ p)))⁻¹) Opair := by
    have hj : ContDiffOn ℝ ∞ (fun p ↦ Real.sqrt (Q.norm.jacobianCoord (p.2, ψ p))) Opair :=
      fun p hp ↦ (Real.contDiffAt_sqrt (Q.norm.jacobianCoord_pos
        (hmap_param hp)).ne').comp_contDiffWithinAt
        p ((Q.norm.contDiffOn_jacobianCoord.comp (contDiffOn_snd.prodMk hψ_cd) hmap_param) p hp)
    exact hj.inv fun p hp ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos (hmap_param hp))).ne'
  have hpou_cd : ContDiffOn ℝ ∞ (fun p ↦ C.pou i (Q.norm.chartFromV p.2)) Opair :=
    contMDiffOn_iff_contDiffOn.mp ((C.pou i).contMDiff.comp_contMDiffOn hQ_cd)
  have hQxMat : ContDiffOn ℝ ∞ (fun p ↦
      spinMatToCLM (fun b a ↦
        ⟪Qx.spinFrame b (Qx.norm.chartFromV p.1),
          Q.spinFrame a (Qx.norm.chartFromV p.1)⟫_ℝ)) Opair :=
    contDiffOn_spinMatToCLM fun b a ↦
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
        (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) b)).comp_contDiffOn
        ((contDiffOn_spinFrameInnerMatrix Qx Q).comp contDiffOn_fst fun p (hp : p ∈ Opair) ↦
          ⟨hp.1.1, Q.norm.snd_mem_frameSet_of_mem_dom hp.2⟩)
  have hradMat : ContDiffOn ℝ ∞ (fun p ↦ spinMatToCLM (Q.spinRadialMat (p.2, ψ p))) Opair :=
    (contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat).comp
      (contDiffOn_snd.prodMk hψ_cd) hmap_param
  let L : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg := fun p ↦
    (C.pou i (Q.norm.chartFromV p.2) * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
      (Real.sqrt (Q.norm.jacobianCoord (p.2, ψ p)))⁻¹) •
      ((spinMatToCLM (fun b a ↦
          ⟪Qx.spinFrame b (Qx.norm.chartFromV p.1),
            Q.spinFrame a (Qx.norm.chartFromV p.1)⟫_ℝ)).comp
        (spinMatToCLM (Q.spinRadialMat (p.2, ψ p))))
  have hL_cd : ContDiffOn ℝ ∞ L Opair :=
    ((hpou_cd.mul contDiffOn_const).mul hinv_j).smul (hQxMat.clm_comp hradMat)
  have hχ_cd : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ (χ : _ → ℝ) ξ) :=
    χ.contDiff
  let G₁ : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg := fun p ↦
    (χ (ψ p)) • (L p).comp (Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord N) (p.2, ψ p))
  have hG₁_cd : ContDiffOn ℝ ∞ G₁ Opair :=
    (hχ_cd.comp_contDiffOn hψ_cd).smul
      (hL_cd.clm_comp ((Q.contDiffOn_spinConjLaplacianCoord
        (Q.contDiffOn_spinTransportCoeffCoord N)).comp
        (contDiffOn_snd.prodMk hψ_cd) hmap_param))
  have hgauss1 : ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ t u v, (t, u, v) ∈ Set.Ioc 0 T ×ˢ Set.univ → 0 < t →
      ∀ l ≤ m, t ^ (N - 2 * (k + 1)) *
        ‖iteratedFDeriv ℝ l (scaledGaussian (4 * (k + 1)) t) (ψ (u, v))‖ ≤ Cg * t ^ 2 := by
    have hb : ∀ l : Fin (m + 1), ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ t ∈ Set.Ioc 0 T,
        ∀ ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))),
          t ^ (N - 2 * (k + 1)) *
              ‖iteratedFDeriv ℝ l.1 (scaledGaussian (4 * (k + 1)) t) ξ‖ ≤
            Cl * t ^ 2 :=
      fun l ↦ pow_mul_norm_iteratedFDeriv_scaledGaussian_le (4 * (k + 1)) l.1
        (N - 2 * (k + 1)) (by have := l.2; omega) hT
    choose Cl hCl_nn hCl_le using hb
    refine ⟨∑ l : Fin (m + 1), Cl l, Finset.sum_nonneg fun l _ ↦ hCl_nn l,
      fun t u v hS _ l hl ↦ (hCl_le ⟨l, Nat.lt_succ_of_le hl⟩ t hS.1 (ψ (u, v))).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Cl) (fun r _ ↦ hCl_nn r) (Finset.mem_univ _)) (sq_nonneg t)
  obtain ⟨B₁, hB₁_nn, hB₁_le⟩ := norm_iteratedFDeriv_smul_scaledGaussian_comp_le hOpair
    hKpair_compact hKpair_sub hψ_cd hG₁_cd m
    (w := fun t ↦ if 0 < t then t ^ (N - 2 * (k + 1)) else 0)
    (fun t ↦ by split_ifs with ht; exacts [pow_nonneg ht.le _, le_rfl])
    (by
      obtain ⟨Cg, hCg, hle⟩ := hgauss1
      exact ⟨Cg, hCg, fun t u v hS ht l hl ↦ by
        simpa [ht] using hle t u v hS ht l hl⟩)
  let δ : ℝ := Q.norm.radius / 3
  have hδ : 0 < δ := div_pos Q.norm.radius_pos (by norm_num)
  let S_ann : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    {p | p.1 ∈ Set.Ioc 0 T ∧ δ ≤ ‖ψ p.2‖}
  have hgauss_ann : ∀ p : ℕ, ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ t u v, (t, u, v) ∈ S_ann → 0 < t →
      ∀ l ≤ m, (t⁻¹) ^ p *
        ‖iteratedFDeriv ℝ l (scaledGaussian (4 * (k + 1)) t) (ψ (u, v))‖ ≤ Cg * t ^ 2 := by
    intro p
    choose Cl hCl_nn hCl_le using fun l : Fin (m + 1) ↦
      inv_pow_mul_norm_iteratedFDeriv_scaledGaussian_annulus_le (4 * (k + 1)) l.1 p hδ
    refine ⟨∑ l : Fin (m + 1), Cl l, Finset.sum_nonneg fun l _ ↦ hCl_nn l,
      fun t u v hS ht l hl ↦ ?_⟩
    exact (hCl_le ⟨l, Nat.lt_succ_of_le hl⟩ ht (ψ (u, v)) hS.2).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := Cl) (fun r _ ↦ hCl_nn r) (Finset.mem_univ _)) (sq_nonneg t))
  have hfd_χ : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ fderiv ℝ (fun ξ' ↦ χ ξ') ξ ξ) :=
    (hχ_cd.fderiv_right (by simp)).clm_apply contDiff_id
  let G₂ : ℕ → EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg := fun r p ↦
    (fderiv ℝ (fun ξ ↦ χ ξ) (ψ p) (ψ p)) •
      (L p).comp (Q.spinTransportCoeffCoord r (p.2, ψ p))
  have hG₂_cd : ∀ r : ℕ, ContDiffOn ℝ ∞ (G₂ r) Opair := fun r ↦
    (hfd_χ.comp_contDiffOn hψ_cd).smul
      (hL_cd.clm_comp ((Q.contDiffOn_spinTransportCoeffCoord r).comp
        (contDiffOn_snd.prodMk hψ_cd) hmap_param))
  have hB₂_ex : ∀ r : Fin (N + 1), ∃ B₂ : ℝ, 0 ≤ B₂ ∧
      ∀ t u v, (t, u, v) ∈ S_ann → 0 < t → (u, v) ∈ Kpair → ∀ j ≤ m,
        (t⁻¹) ^ (2 * (k + 1) + 1) *
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₂ r.1 (u', v)) u‖ ≤
          B₂ * t ^ 2 := fun r ↦ by
    obtain ⟨B₂, hB₂_nn, hB₂_le⟩ := norm_iteratedFDeriv_smul_scaledGaussian_comp_le hOpair
      hKpair_compact hKpair_sub hψ_cd (hG₂_cd r.1) m
      (w := fun t ↦ if 0 < t then (t⁻¹) ^ (2 * (k + 1) + 1) else 0)
      (fun t ↦ by split_ifs with ht; exacts [pow_nonneg (inv_nonneg.mpr ht.le) _, le_rfl])
      (by
        obtain ⟨Cg, hCg, hle⟩ := hgauss_ann (2 * (k + 1) + 1)
        exact ⟨Cg, hCg, fun t u v hS ht l hl ↦ by simpa [ht] using hle t u v hS ht l hl⟩)
    exact ⟨B₂, hB₂_nn, fun t u v hS ht hpK j hj ↦ by
      simpa [ht] using hB₂_le t u v hS ht hpK j hj⟩
  choose B₂ hB₂_nn hB₂_le using hB₂_ex
  let G₃ : ℕ → EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg := fun r p ↦
    (L p).comp
      (Q.spinConjLaplacianCoord (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord r q) (p.2, ψ p) -
        χ (ψ p) • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord r) (p.2, ψ p))
  have hG₃_cd : ∀ r : ℕ, ContDiffOn ℝ ∞ (G₃ r) Opair := fun r ↦
    hL_cd.clm_comp (((Q.contDiffOn_spinConjLaplacianCoord
      ((hχ_cd.comp contDiff_snd).contDiffOn.smul (Q.contDiffOn_spinTransportCoeffCoord r))).sub
      ((hχ_cd.comp contDiff_snd).contDiffOn.smul
        (Q.contDiffOn_spinConjLaplacianCoord
          (Q.contDiffOn_spinTransportCoeffCoord r)))).comp
      (contDiffOn_snd.prodMk hψ_cd) hmap_param)
  have hB₃_ex : ∀ r : Fin (N + 1), ∃ B₃ : ℝ, 0 ≤ B₃ ∧
      ∀ t u v, (t, u, v) ∈ S_ann → 0 < t → (u, v) ∈ Kpair → ∀ j ≤ m,
        (t⁻¹) ^ (2 * (k + 1)) *
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₃ r.1 (u', v)) u‖ ≤
          B₃ * t ^ 2 := fun r ↦ by
    obtain ⟨B₃, hB₃_nn, hB₃_le⟩ := norm_iteratedFDeriv_smul_scaledGaussian_comp_le hOpair
      hKpair_compact hKpair_sub hψ_cd (hG₃_cd r.1) m
      (w := fun t ↦ if 0 < t then (t⁻¹) ^ (2 * (k + 1)) else 0)
      (fun t ↦ by split_ifs with ht; exacts [pow_nonneg (inv_nonneg.mpr ht.le) _, le_rfl])
      (by
        obtain ⟨Cg, hCg, hle⟩ := hgauss_ann (2 * (k + 1))
        exact ⟨Cg, hCg, fun t u v hS ht l hl ↦ by simpa [ht] using hle t u v hS ht l hl⟩)
    exact ⟨B₃, hB₃_nn, fun t u v hS ht hpK j hj ↦ by
      simpa [ht] using hB₃_le t u v hS ht hpK j hj⟩
  choose B₃ hB₃_nn hB₃_le using hB₃_ex
  obtain ⟨Corth, hCorth_nn, hCorth_le⟩ :=
    opNorm_spinMatToCLM_le_of_entry_le_one (Module.finrank ℝ (Fpos × Fneg))
  let Btot : ℝ := Corth *
    (B₁ + ∑ r : Fin (N + 1), T ^ r.1 * B₂ r + ∑ r : Fin (N + 1), T ^ r.1 * B₃ r)
  have hBtot_nn : 0 ≤ Btot := by
    have h2 : 0 ≤ ∑ r : Fin (N + 1), T ^ r.1 * B₂ r :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hB₂_nn r)
    have h3 : 0 ≤ ∑ r : Fin (N + 1), T ^ r.1 * B₃ r :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hB₃_nn r)
    dsimp only [Btot]; positivity
  refine ⟨Btot, hBtot_nn, fun t ht y hyPy u huKx j hj ↦ ?_⟩
  by_cases hsupp : (Qx.norm.chartFromV u, y) ∈ C.normCover.paramSupport i
  · have hdom : (y, Qx.norm.chartFromV u) ∈ Q.norm.dom :=
      C.normCover.paramSupport_subset_swap_dom i hsupp
    have hyb : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff _).mp hdom).1
    have hyts : y ∈ tsupport (C.pou i) :=
      C.normCover.snd_mem_tsupport_of_mem_paramSupport i hsupp
    let v : EuclideanSpace ℝ (Fin (4 * (k + 1))) := Q.norm.chartToV y
    have hvy : Q.norm.chartFromV v = y :=
      Q.norm.chartFromV_chartToV (Q.norm.baseSet_subset_frameSet hyb)
    have hpK : (u, v) ∈ Kpair := ⟨⟨huKx, ⟨y, hyts, rfl⟩⟩, by simpa [hvy] using hsupp⟩
    have hpO : (u, v) ∈ Opair := hKpair_sub hpK
    let Uv : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) := {u' | (u', v) ∈ Opair}
    have hUv : IsOpen Uv := hOpair.preimage (continuous_id.prodMk continuous_const)
    have huUv : u ∈ Uv := hpO
    let QyMat : SpinEndCoord Fpos Fneg :=
      spinMatToCLM (fun b a ↦ ⟪Q.spinFrame b y, Py.spinFrame a y⟫_ℝ)
    let Ry : SpinEndCoord Fpos Fneg →L[ℝ] SpinEndCoord Fpos Fneg :=
      ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
        (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg) |>.flip QyMat
    have hRy_norm : ‖Ry‖ ≤ Corth := by
      refine ContinuousLinearMap.opNorm_le_bound Ry hCorth_nn fun A ↦ ?_
      change ‖A.comp QyMat‖ ≤ Corth * ‖A‖
      have hQentry : ∀ b a : Fin (Module.finrank ℝ (Fpos × Fneg)),
          |⟪Q.spinFrame b y, Py.spinFrame a y⟫_ℝ| ≤ 1 := fun b a ↦ by
        have h1 := abs_real_inner_le_norm (Q.spinFrame b y) (Py.spinFrame a y)
        have hQb : ‖Q.spinFrame b y‖ = 1 :=
          (Q.orthonormal_spin y (Q.norm.baseSet_subset_frameSet hyb)).1 b
        have hPya : ‖Py.spinFrame a y‖ = 1 := (Py.orthonormal_spin y hyPy).1 a
        rw [hQb, hPya, mul_one] at h1; exact h1
      have hQy : ‖QyMat‖ ≤ Corth := hCorth_le _ hQentry
      calc ‖A.comp QyMat‖
          ≤ ‖A‖ * ‖QyMat‖ := ContinuousLinearMap.opNorm_comp_le A QyMat
        _ ≤ ‖A‖ * Corth := mul_le_mul_of_nonneg_left hQy (norm_nonneg A)
        _ = Corth * ‖A‖ := mul_comm _ _
    let f₁ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg :=
      fun u' ↦ (t ^ (N - 2 * (k + 1))) •
        (scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₁ (u', v))
    let f₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg :=
      fun r u' ↦ (t ^ r.1 * (t⁻¹) ^ (2 * (k + 1) + 1)) •
        (scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₂ r.1 (u', v))
    let f₃ : Fin (N + 1) → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg :=
      fun r u' ↦ (t ^ r.1 * (t⁻¹) ^ (2 * (k + 1))) •
        (scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₃ r.1 (u', v))
    have ht0 : 0 < t := ht.1
    have hloc_eq :
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinParametrixRemainderTerm C i N t) u' y) =ᶠ[𝓝 u]
        fun u' ↦ Ry (f₁ u' + (∑ r : Fin (N + 1), f₂ r u') +
          (∑ r : Fin (N + 1), f₃ r u')) := by
      filter_upwards [hUv.mem_nhds huUv] with u' hu'
      have hdom' : (y, Qx.norm.chartFromV u') ∈ Q.norm.dom := by simpa [hvy] using hu'.2
      rw [spinKernelInFrame_of_mem Qx Py _ hu'.1.1 hyPy,
        spinParametrixRemainderTerm_of_mem_dom C i N t hdom', spinFrameKernelCoord_smul]
      obtain ⟨A₀, hA₀⟩ := exists_coord_eq_of_mem_dom Q
        (fun _ hy' _ hξ' ↦ ⟨_, localSpinRemainderFrameEnd_eq_coord C i N ht0 hy' hξ'⟩)
        hdom'
      rw [hA₀, spinFrameToKernel_spinFrameKernelCoord,
        spinFrameKernelCoord_change Qx Py Q (Qx.norm.chartFromV_mem_frameSet hu'.1.1) hyPy
          (Q.norm.snd_mem_frameSet_of_mem_dom hdom') (Q.norm.baseSet_subset_frameSet hyb),
        ← hA₀]
      change (C.pou i y) • ((spinMatToCLM (fun b a ↦
          ⟪Qx.spinFrame b (Qx.norm.chartFromV u'),
            Q.spinFrame a (Qx.norm.chartFromV u')⟫_ℝ)).comp
        ((localSpinRemainderFrameEnd C i N t
          (Q.norm.chartToV y, Q.norm.logMap (y, Qx.norm.chartFromV u'))).comp QyMat)) =
        (f₁ u' + (∑ r : Fin (N + 1), f₂ r u') + (∑ r : Fin (N + 1), f₃ r u')).comp QyMat
      have hpow1 : (t ^ (2 * (k + 1)))⁻¹ * t ^ N = t ^ (N - 2 * (k + 1)) := by
        rw [show t ^ N = t ^ (2 * (k + 1)) * t ^ (N - 2 * (k + 1)) by
            rw [← pow_add]; congr 1; omega,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0.ne'), one_mul]
      have hpow2 : (t ^ (2 * (k + 1)))⁻¹ * t⁻¹ = (t⁻¹) ^ (2 * (k + 1) + 1) := by
        rw [pow_succ, inv_pow]
      have hpow3 : (t ^ (2 * (k + 1)))⁻¹ = (t⁻¹) ^ (2 * (k + 1)) :=
        (inv_pow t (2 * (k + 1))).symm
      have hleft_eq : (C.pou i y) •
          ((spinMatToCLM (fun b a ↦
              ⟪Qx.spinFrame b (Qx.norm.chartFromV u'),
                Q.spinFrame a (Qx.norm.chartFromV u')⟫_ℝ)).comp
            (localSpinRemainderFrameEnd C i N t
              (Q.norm.chartToV y, Q.norm.logMap (y, Qx.norm.chartFromV u')))) =
          f₁ u' + (∑ r : Fin (N + 1), f₂ r u') + (∑ r : Fin (N + 1), f₃ r u') := by
        have hψ' : Q.norm.logMap (y, Qx.norm.chartFromV u') = ψ (u', v) := by simp [ψ, hvy]
        have hclm_sum : ∀ (S₀ : SpinEndCoord Fpos Fneg)
            (s : Finset ℕ) (g : ℕ → SpinEndCoord Fpos Fneg),
            S₀.comp (∑ r ∈ s, g r) = ∑ r ∈ s, S₀.comp (g r) := fun S₀ s g ↦ by
          ext w; simp [Finset.sum_apply, map_sum]
        let A : SpinEndCoord Fpos Fneg :=
          (spinMatToCLM (fun b a ↦
              ⟪Qx.spinFrame b (Qx.norm.chartFromV u'),
                Q.spinFrame a (Qx.norm.chartFromV u')⟫_ℝ)).comp
            (spinMatToCLM (Q.spinRadialMat (v, ψ (u', v))))
        let c₀ : ℝ := C.pou i y * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
          (Real.sqrt (Q.norm.jacobianCoord (v, ψ (u', v))))⁻¹
        have hL_eq : L (u', v) = c₀ • A := by simp only [L, c₀, A, hvy]
        have hsc : C.pou i y * (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
              scaledGaussian (4 * (k + 1)) t (ψ (u', v)) *
              (Real.sqrt (Q.norm.jacobianCoord (v, ψ (u', v))))⁻¹) =
            c₀ * (t ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t (ψ (u', v)) := by
          dsimp only [c₀]; rw [mul_pow, mul_inv]; ring
        rw [localSpinRemainderFrameEnd_def, localSpinRemainderPoly_def, hψ']
        change (C.pou i y) • ((spinMatToCLM (fun b a ↦
            ⟪Qx.spinFrame b (Qx.norm.chartFromV u'),
              Q.spinFrame a (Qx.norm.chartFromV u')⟫_ℝ)).comp
          ((((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t (ψ (u', v)) *
            (Real.sqrt (Q.norm.jacobianCoord (v, ψ (u', v))))⁻¹) •
            (spinMatToCLM (Q.spinRadialMat (v, ψ (u', v)))).comp _)) = _
        simp only [ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc, smul_smul,
          hsc]
        change (c₀ * (t ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t (ψ (u', v))) •
          A.comp _ = _
        simp only [ContinuousLinearMap.comp_add, hclm_sum, ContinuousLinearMap.comp_smul,
          smul_add, Finset.smul_sum, smul_smul]
        rw [Fin.sum_univ_eq_sum_range (f := fun r ↦ (t ^ r * (t⁻¹) ^ (2 * (k + 1) + 1)) •
            (scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₂ r (u', v))),
          Fin.sum_univ_eq_sum_range (f := fun r ↦ (t ^ r * (t⁻¹) ^ (2 * (k + 1))) •
            (scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G₃ r (u', v)))]
        simp only [f₁, G₁, G₂, G₃, hL_eq, ContinuousLinearMap.smul_comp, smul_smul]
        congr 1
        · congr 1
          · congr 1
            linear_combination
              (c₀ * scaledGaussian (4 * (k + 1)) t (ψ (u', v)) * χ (ψ (u', v))) * hpow1
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            linear_combination (c₀ * scaledGaussian (4 * (k + 1)) t (ψ (u', v)) *
              fderiv ℝ (fun ξ ↦ χ ξ) (ψ (u', v)) (ψ (u', v)) * t ^ r) * hpow2
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          linear_combination (c₀ * scaledGaussian (4 * (k + 1)) t (ψ (u', v)) * t ^ r) * hpow3
      rw [← hleft_eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
    have hψv : ContDiffOn ℝ ∞ (fun u' ↦ ψ (u', v)) Uv :=
      hψ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hgv : ContDiffOn ℝ ∞ (fun u' ↦ scaledGaussian (4 * (k + 1)) t (ψ (u', v))) Uv :=
      (contDiff_scaledGaussian (4 * (k + 1)) t).comp_contDiffOn hψv
    have hG₁v : ContDiffOn ℝ ∞ (fun u' ↦ G₁ (u', v)) Uv :=
      hG₁_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hG₂v : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (fun u' ↦ G₂ r.1 (u', v)) Uv :=
      fun r ↦ (hG₂_cd r.1).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hG₃v : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (fun u' ↦ G₃ r.1 (u', v)) Uv :=
      fun r ↦ (hG₃_cd r.1).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hnorm_f₁ : ‖iteratedFDeriv ℝ j f₁ u‖ ≤ B₁ * t ^ 2 := by
      rw [norm_iteratedFDeriv_const_smul_prod hUv huUv (pow_nonneg ht0.le _) hgv hG₁v j]
      simpa [ht0] using hB₁_le t u v ⟨ht, trivial⟩ ht0 hpK j hj
    have hnorm_f₂ : ∀ r : Fin (N + 1),
        ‖iteratedFDeriv ℝ j (f₂ r) u‖ ≤ T ^ r.1 * B₂ r * t ^ 2 := fun r ↦ by
      by_cases hann : δ ≤ ‖ψ (u, v)‖
      · rw [norm_iteratedFDeriv_const_smul_prod hUv huUv
          (mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg (inv_nonneg.mpr ht0.le) _))
          hgv (hG₂v r) j, mul_assoc]
        have h1 := hB₂_le r t u v ⟨ht, hann⟩ ht0 hpK j hj
        have htr : t ^ r.1 ≤ T ^ r.1 := pow_le_pow_left₀ ht0.le ht.2 r.1
        calc t ^ r.1 * ((t⁻¹) ^ (2 * (k + 1) + 1) * _)
            ≤ T ^ r.1 * (B₂ r * t ^ 2) :=
              mul_le_mul htr h1 (by positivity) (pow_nonneg hT.le _)
          _ = T ^ r.1 * B₂ r * t ^ 2 := by ring
      · push Not at hann
        have hball_open : IsOpen {u' ∈ Uv | ‖ψ (u', v)‖ < δ} :=
          ((hψv.continuousOn.norm).isOpen_inter_preimage hUv isOpen_Iio)
        have hzero_ev : f₂ r =ᶠ[𝓝 u] 0 := by
          filter_upwards [hball_open.mem_nhds ⟨huUv, hann⟩] with u' hu'
          have hmem_ball :
              ψ (u', v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) δ := by
            simpa [Metric.mem_ball, dist_zero_right] using hu'.2
          have hχ_ev :
              (fun ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ (χ : _ → ℝ) ξ) =ᶠ[
                𝓝 (ψ (u', v))] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hmem_ball] with ξ hξ
            have hξ' : ‖ξ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
            exact χ.one_of_mem_closedBall (by
              rw [C.cutoff_rIn i, Metric.mem_closedBall, dist_zero_right]; exact hξ'.le)
          have hfd0 : fderiv ℝ (fun ξ ↦ χ ξ) (ψ (u', v)) = 0 := by
            rw [hχ_ev.fderiv_eq]; simp
          simp [f₂, G₂, hfd0]
        rw [norm_iteratedFDeriv_eq_zero_of_eventuallyEq_zero j hzero_ev]
        exact mul_nonneg (mul_nonneg (pow_nonneg hT.le _) (hB₂_nn r)) (sq_nonneg t)
    have hnorm_f₃ : ∀ r : Fin (N + 1),
        ‖iteratedFDeriv ℝ j (f₃ r) u‖ ≤ T ^ r.1 * B₃ r * t ^ 2 := fun r ↦ by
      by_cases hann : δ ≤ ‖ψ (u, v)‖
      · rw [norm_iteratedFDeriv_const_smul_prod hUv huUv
          (mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg (inv_nonneg.mpr ht0.le) _))
          hgv (hG₃v r) j, mul_assoc]
        have h1 := hB₃_le r t u v ⟨ht, hann⟩ ht0 hpK j hj
        have htr : t ^ r.1 ≤ T ^ r.1 := pow_le_pow_left₀ ht0.le ht.2 r.1
        calc t ^ r.1 * ((t⁻¹) ^ (2 * (k + 1)) * _)
            ≤ T ^ r.1 * (B₃ r * t ^ 2) :=
              mul_le_mul htr h1 (by positivity) (pow_nonneg hT.le _)
          _ = T ^ r.1 * B₃ r * t ^ 2 := by ring
      · push Not at hann
        have hball_open : IsOpen {u' ∈ Uv | ‖ψ (u', v)‖ < δ} :=
          ((hψv.continuousOn.norm).isOpen_inter_preimage hUv isOpen_Iio)
        have hzero_ev : f₃ r =ᶠ[𝓝 u] 0 := by
          filter_upwards [hball_open.mem_nhds ⟨huUv, hann⟩] with u' hu'
          have hmem_ball :
              ψ (u', v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) δ := by
            simpa [Metric.mem_ball, dist_zero_right] using hu'.2
          have hχ1 : χ (ψ (u', v)) = 1 := χ.one_of_mem_closedBall (by
            rw [C.cutoff_rIn i, Metric.mem_closedBall, dist_zero_right]; exact hu'.2.le)
          have hq_ev : (fun q : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
                EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
                  χ q.2 • Q.spinTransportCoeffCoord r.1 q) =ᶠ[
                𝓝 (v, ψ (u', v))] Q.spinTransportCoeffCoord r.1 := by
            filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
              ⟨trivial, hmem_ball⟩] with q hq
            have hq2 : ‖q.2‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
            have hχq : χ q.2 = 1 := χ.one_of_mem_closedBall (by
              rw [C.cutoff_rIn i, Metric.mem_closedBall, dist_zero_right]; exact hq2.le)
            rw [hχq, one_smul]
          have hL_eq := spinConjLaplacianCoord_congr_of_eventuallyEq Q hq_ev
          simp [f₃, G₃, hL_eq, hχ1]
        rw [norm_iteratedFDeriv_eq_zero_of_eventuallyEq_zero j hzero_ev]
        exact mul_nonneg (mul_nonneg (pow_nonneg hT.le _) (hB₃_nn r)) (sq_nonneg t)
    rw [(hloc_eq.iteratedFDeriv ℝ j).eq_of_nhds]
    have hcomb := norm_iteratedFDeriv_comp_add_sum_sum_le' Ry
      hCorth_nn hRy_norm
      (contDiffAt_const_smul_prod hUv huUv _ hgv hG₁v)
      (fun r ↦ contDiffAt_const_smul_prod hUv huUv _ hgv (hG₂v r))
      (fun r ↦ contDiffAt_const_smul_prod hUv huUv _ hgv (hG₃v r))
      hnorm_f₁ hnorm_f₂ hnorm_f₃
    exact hcomb.trans_eq (by
      dsimp only [Btot]
      rw [← Finset.sum_mul, ← Finset.sum_mul]; ring)
  · have hopen : IsOpen {u' ∈ Qx.norm.frameCoord |
        (Qx.norm.chartFromV u', y) ∉ C.normCover.paramSupport i} :=
      (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.prodMk
        continuousOn_const).isOpen_inter_preimage Qx.norm.isOpen_frameCoord
        (C.normCover.isClosed_paramSupport i).isOpen_compl
    have hev : (fun u' ↦ spinKernelInFrame Qx Py
        (spinParametrixRemainderTerm C i N t) u' y) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hKx_sub huKx, hsupp⟩] with u' hu'
      rw [spinKernelInFrame_of_mem Qx Py _ hu'.1 hyPy,
        spinParametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hu'.2,
        spinFrameKernelCoord_zero]
      rfl
    rw [norm_iteratedFDeriv_eq_zero_of_eventuallyEq_zero j hev]
    exact mul_nonneg hBtot_nn (sq_nonneg t)

/-- **Uniform `C^m` `O(t²)` chart-frame derivative bound for the spin heat remainder**:
for `2 * (k + 1) ≤ N`, `m + 4 ≤ 2 * (N - 2 * (k + 1))`, and any compact
`Kx ⊆ Qx.norm.frameCoord`, all `x`-derivatives of
`spinKernelInFrame Qx Py (spinParametrixRemainder C N t) · y` up to order `m` are bounded by
`B * t²` uniformly in `t ∈ (0, T]`, `y ∈ Py.norm.frameSet`, and `u ∈ Kx`. -/
theorem exists_bound_iteratedFDeriv_spinKernelInFrame_spinParametrixRemainder
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hN : 2 * (k + 1) ≤ N)
    (hm : m + 4 ≤ 2 * (N - 2 * (k + 1))) {T : ℝ} (hT : 0 < T)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx,
      ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N t) u' y) u‖ ≤
          B * t ^ 2 := by
  classical
  choose B_i hB_i_nn hB_i_le using fun i : Fin C.numPatches ↦
    exists_bound_iteratedFDeriv_spinKernelInFrame_spinParametrixRemainderTerm C i hN hm hT Qx Py hKx
      hKx_sub
  refine ⟨∑ i : Fin C.numPatches, B_i i, Finset.sum_nonneg fun i _ ↦ hB_i_nn i,
    fun t ht y hy u hu j hj ↦ ?_⟩
  have hsum : (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N t) u' y) =
      fun u' ↦ ∑ i : Fin C.numPatches,
        spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N t) u' y :=
    funext fun u' ↦ by
      have hrem : spinParametrixRemainder C N t = fun x y' ↦ ∑ i : Fin C.numPatches,
          spinParametrixRemainderTerm C i N t x y' :=
        funext fun x ↦ funext fun y' ↦ spinParametrixRemainder_def C N t x y'
      rw [hrem]
      exact spinKernelInFrame_sum Finset.univ Qx Py
        (fun i ↦ spinParametrixRemainderTerm C i N t) u' y
  have hcd_i : ∀ i : Fin C.numPatches, ContDiffAt ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N t) u' y) u :=
    fun i ↦ by
    have hj_i := contDiffOn_spinKernelInFrame_of_localEnd C i
      (contDiffOn_localSpinRemainderFrameEnd_joint C i N)
      (fun _ hs _ _ h ↦ exists_coord_eq_of_mem_dom (C.patch i)
        (fun _ hy' _ hξ' ↦ ⟨_, localSpinRemainderFrameEnd_eq_coord C i N hs hy' hξ'⟩) h)
      (fun s _ _ h ↦ spinParametrixRemainderTerm_of_mem_dom C i N s h)
      (fun s _ _ hnot ↦
        spinParametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N s hnot)
      Qx Py
    have hx_i : ContDiffOn ℝ ∞
        (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N t) u' y)
        Qx.norm.frameCoord := by
      have hEq : (fun u' ↦ spinKernelInFrame Qx Py
            (spinParametrixRemainderTerm C i N t) u' y) =
          fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N t) u'
            (Py.norm.chartFromV (Py.norm.chartToV y)) :=
        funext fun u' ↦ by rw [Py.norm.chartFromV_chartToV hy]
      rw [hEq]
      exact hj_i.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
        fun u' hu' ↦ ⟨ht.1, hu', Py.norm.chartToV_mem_frameCoord hy⟩
    exact (hx_i.contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds (hKx_sub hu))).of_le (by simp)
  rw [hsum, iteratedFDeriv_fun_sum_apply (fun i _ ↦ hcd_i i)]
  calc ‖∑ i : Fin C.numPatches,
          iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N t) u' y) u‖
      ≤ ∑ i : Fin C.numPatches,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixRemainderTerm C i N t) u' y) u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin C.numPatches, B_i i * t ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hB_i_le i t ht y hy u hu j hj
    _ = (∑ i : Fin C.numPatches, B_i i) * t ^ 2 := (Finset.sum_mul _ _ _).symm

/-- **Uniform Hilbert–Schmidt `O(t²)` bound for the spin heat remainder**:
whenever `2 * (k + 1) + 2 ≤ N`,
`spinKernelHSNorm P (spinParametrixRemainder C N t x y) ≤ B * t²`
uniformly for `t ∈ (0, T]` and `x, y : M`. -/
theorem exists_bound_hsNorm_spinParametrixRemainder
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ} (hN : 2 * (k + 1) + 2 ≤ N)
    {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ x y : M,
      spinKernelHSNorm P (spinParametrixRemainder C N t x y) ≤ B * t ^ 2 := by
  classical
  have hpair : ∀ i j : Fin C.numPatches, ∃ B_ij : ℝ, 0 ≤ B_ij ∧
      ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ tsupport (C.pou i), ∀ y ∈ (C.patch j).norm.frameSet,
        ‖spinKernelInFrame (C.patch i) (C.patch j) (spinParametrixRemainder C N t)
          ((C.patch i).norm.chartToV x) y‖ ≤ B_ij * t ^ 2 := fun i j ↦ by
    let Ki : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      (C.patch i).norm.chartToV '' tsupport (C.pou i)
    have hKi : IsCompact Ki :=
      (C.normCover.isCompact_tsupport i).image_of_continuousOn
        ((C.patch i).norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet i).trans (C.patch i).norm.baseSet_subset_frameSet))
    have hKi_sub : Ki ⊆ (C.patch i).norm.frameCoord := by
      rintro _ ⟨x, hx, rfl⟩
      exact (C.patch i).norm.chartToV_mem_frameCoord
        ((C.patch i).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet i hx))
    obtain ⟨B_ij, hB_ij_nn, hB_ij_le⟩ :=
      exists_bound_iteratedFDeriv_spinKernelInFrame_spinParametrixRemainder C (N := N) (m := 0)
        (by omega) (by omega) hT (C.patch i) (C.patch j) hKi hKi_sub
    refine ⟨B_ij, hB_ij_nn, fun t ht x hx y hy ↦ ?_⟩
    have h0 := hB_ij_le t ht y hy ((C.patch i).norm.chartToV x) ⟨x, hx, rfl⟩ 0 le_rfl
    simpa only [norm_iteratedFDeriv_zero] using h0
  choose B_ij hB_ij_nn hB_ij_le using hpair
  let cdim : ℝ := Real.sqrt (Module.finrank ℝ (Fpos × Fneg))
  let Bmax : ℝ := ∑ i : Fin C.numPatches, ∑ j : Fin C.numPatches, B_ij i j
  refine ⟨cdim * Bmax, mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_ij_nn i j),
    fun t ht x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y
  have hx_fr : x ∈ (C.patch i).norm.frameSet :=
    (C.patch i).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  have hy_fr : y ∈ (C.patch j).norm.frameSet :=
    (C.patch j).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  have h1 := spinKernelHSNorm_le_of_spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
    (spinParametrixRemainder C N t x y)
  have hcoord : spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (spinParametrixRemainder C N t x y) =
      spinKernelInFrame (C.patch i) (C.patch j) (spinParametrixRemainder C N t)
        ((C.patch i).norm.chartToV x) y := by
    rw [spinKernelInFrame_of_mem (C.patch i) (C.patch j) _
      ((C.patch i).norm.chartToV_mem_frameCoord hx_fr) hy_fr]
    have hcongr : ∀ {x' : M} (hx' : x' ∈ (C.patch i).norm.frameSet), x' = x →
        spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
          (spinParametrixRemainder C N t x y) =
        spinFrameKernelCoord (C.patch i) (C.patch j) hx' hy_fr
          (spinParametrixRemainder C N t x' y) := by
      rintro _ _ rfl; rfl
    exact hcongr _ ((C.patch i).norm.chartFromV_chartToV hx_fr)
  have h2 : ‖spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (spinParametrixRemainder C N t x y)‖ ≤ Bmax * t ^ 2 := by
    rw [hcoord]
    refine (hB_ij_le i j t ht x (subset_tsupport _ hi) y hy_fr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
    exact (Finset.single_le_sum (f := fun j' ↦ B_ij i j') (fun j' _ ↦ hB_ij_nn i j')
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin C.numPatches, B_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_ij_nn i' j') (Finset.mem_univ i))
  calc spinKernelHSNorm P (spinParametrixRemainder C N t x y)
      ≤ cdim * ‖spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
          (spinParametrixRemainder C N t x y)‖ := h1
    _ ≤ cdim * (Bmax * t ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = cdim * Bmax * t ^ 2 := by ring

end SpinUniformRemainderBounds

end IndexTheory

end
