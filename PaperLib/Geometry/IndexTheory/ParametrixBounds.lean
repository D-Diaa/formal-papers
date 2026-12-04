/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormParametrix
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Joint Smoothness and Uniform `C^m` Remainder Bounds for the Form Parametrix

Establishes frame-coordinate smoothness and uniform `C^m` `O(t²)` remainder bounds for the global
Minakshisundaram–Pleijel heat parametrix `parametrix C N` and its remainder
`parametrixRemainder C N` on a closed oriented smooth Riemannian `4k`-manifold (`1 ≤ k`):
- `TauCeti.contDiffOn_kernelInFrame_parametrix_joint`,
  `TauCeti.contDiffOn_kernelInFrame_parametrixRemainder_joint`: joint `C^∞` regularity of
  `parametrix` and `parametrixRemainder` in `(t, u, w)` in local orthonormal frame coordinates.
- `TauCeti.exists_bound_iteratedFDeriv_kernelInFrame_parametrixRemainder`,
  `TauCeti.exists_bound_hsNorm_parametrixRemainder`: uniform `O(t²)` bounds on all `x`-derivatives
  up to order `m` (whenever `m + 4 ≤ 2 * (N - 2 * k)`) and on the Hilbert–Schmidt norm of the
  heat remainder.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 3. Frame-coordinate algebra and joint `C^∞` smoothness -/

section FrameCoordAndSmoothness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem extDegProj_comp_extDegProj (n p : ℕ) :
    (extDegProj n p).comp (extDegProj n p) = extDegProj n p := by
  ext v S
  have hv : v = ∑ R : Finset (Fin n), v R • extBasis R := by
    ext U; simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
    rw [Finset.sum_eq_single U (fun R _ hne ↦ by simp [hne.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, extDegProj_apply_extBasis]
  refine congrArg (fun w : ExteriorSpace n ↦ w S) (Finset.sum_congr rfl fun R _ ↦ ?_)
  split_ifs with hR
  · simp [hR]
  · simp

theorem frameKernelCoord_eq_proj_comp (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    (extDegProj (4 * k) (2 * k)).comp
      ((frameKernelCoord Qx Py hx hy A).comp (extDegProj (4 * k) (2 * k))) =
      frameKernelCoord Qx Py hx hy A := by
  conv_rhs => rw [← extEndToFormKernel_frameKernelCoord Qx Py hx hy A]
  rw [frameKernelCoord_extEndToFormKernel]

theorem frameKernelCoord_zero (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet) :
    frameKernelCoord Qx Py hx hy 0 = 0 := by
  have h0 : (0 : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) =
      extEndToFormKernel (Qx.frameBasisAt hx) (Py.frameBasisAt hy) (2 * k) 0 :=
    (extEndToFormKernel_zero _ _ _).symm
  rw [h0, frameKernelCoord_extEndToFormKernel]
  simp

theorem frameKernelCoord_smul (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet) (c : ℝ)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    frameKernelCoord Qx Py hx hy (c • A) = c • frameKernelCoord Qx Py hx hy A := by
  conv_lhs => rw [← extEndToFormKernel_frameKernelCoord Qx Py hx hy A]
  rw [← extEndToFormKernel_smul, frameKernelCoord_extEndToFormKernel,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    frameKernelCoord_eq_proj_comp]

theorem frameKernelCoord_add (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A B : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    frameKernelCoord Qx Py hx hy (A + B) =
      frameKernelCoord Qx Py hx hy A + frameKernelCoord Qx Py hx hy B := by
  have hadd : A + B = extEndToFormKernel (Qx.frameBasisAt hx) (Py.frameBasisAt hy) (2 * k)
      (frameKernelCoord Qx Py hx hy A + frameKernelCoord Qx Py hx hy B) := by
    ext α v
    rw [extEndToFormKernel_apply]
    change (A α) v + (B α) v =
      extToForm (Qx.frameBasisAt hx) (2 * k)
        (frameKernelCoord Qx Py hx hy A (formToExt (Py.frameBasisAt hy) (2 * k) α) +
         frameKernelCoord Qx Py hx hy B (formToExt (Py.frameBasisAt hy) (2 * k) α)) v
    rw [map_add, ContinuousAlternatingMap.add_apply]
    conv_lhs =>
      rw [← extEndToFormKernel_frameKernelCoord Qx Py hx hy A,
        ← extEndToFormKernel_frameKernelCoord Qx Py hx hy B]
    simp only [extEndToFormKernel_apply]
  rw [hadd, frameKernelCoord_extEndToFormKernel, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, frameKernelCoord_eq_proj_comp, frameKernelCoord_eq_proj_comp]

theorem frameKernelCoord_sum {ι : Type*} (s : Finset ι) (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (F : ι → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    frameKernelCoord Qx Py hx hy (∑ i ∈ s, F i) =
      ∑ i ∈ s, frameKernelCoord Qx Py hx hy (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frameKernelCoord_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frameKernelCoord_add, ih]

theorem frameKernelCoord_extEndToFormKernel_change (Qx Py P : NormalFramePatch hdim o)
    {x y : M} (hxQ : x ∈ Qx.frameSet) (hyPy : y ∈ Py.frameSet)
    (hxP : x ∈ P.frameSet) (hyP : y ∈ P.frameSet)
    (T : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :
    frameKernelCoord Qx Py hxQ hyPy
      (extEndToFormKernel (P.frameBasisAt hxP) (P.frameBasisAt hyP) (2 * k) T) =
      (extDegProj (4 * k) (2 * k)).comp
        (((extMatrixAction (4 * k) (fun b a ↦ ⟪Qx.frame b x, P.frame a x⟫_ℝ)).comp
          (T.comp (extMatrixAction (4 * k) (fun b a ↦ ⟪P.frame b y, Py.frame a y⟫_ℝ)))).comp
          (extDegProj (4 * k) (2 * k))) := by
  rw [extEndToFormKernel_eq_extMatrixAction_left (P.frameBasisAt hxP) (Qx.frameBasisAt hxQ)
      (P.frameBasisAt hyP) (2 * k),
    extEndToFormKernel_eq_extMatrixAction_right (Qx.frameBasisAt hxQ)
      (P.frameBasisAt hyP) (Py.frameBasisAt hyPy) (2 * k),
    frameKernelCoord_extEndToFormKernel]
  have h1 : (fun b a ↦ ⟪Qx.frameBasisAt hxQ b, P.frameBasisAt hxP a⟫_ℝ) =
      fun b a ↦ ⟪Qx.frame b x, P.frame a x⟫_ℝ := funext fun b ↦ funext fun a ↦ by
    rw [NormalFramePatch.frameBasisAt_apply, NormalFramePatch.frameBasisAt_apply]
  have h2 : (fun b a ↦ ⟪P.frameBasisAt hyP b, Py.frameBasisAt hyPy a⟫_ℝ) =
      fun b a ↦ ⟪P.frame b y, Py.frame a y⟫_ℝ := funext fun b ↦ funext fun a ↦ by
    rw [NormalFramePatch.frameBasisAt_apply, NormalFramePatch.frameBasisAt_apply]
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_assoc]

theorem kernelInFrame_sum {ι : Type*} (s : Finset ι) (Qx Py : NormalFramePatch hdim o)
    (F : ι → (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y)
    (u : EuclideanSpace ℝ (Fin (4 * k))) (y : M) :
    kernelInFrame Qx Py (fun x y' ↦ ∑ i ∈ s, F i x y') u y =
      ∑ i ∈ s, kernelInFrame Qx Py (F i) u y := by
  by_cases h : u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet
  · rw [kernelInFrame_of_mem Qx Py _ h.1 h.2,
      frameKernelCoord_sum s Qx Py (Qx.chartFromV_mem_frameSet h.1) h.2 _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kernelInFrame_of_mem Qx Py _ h.1 h.2]
  · rw [kernelInFrame_of_not_mem Qx Py _ h]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ kernelInFrame_of_not_mem Qx Py _ h

private theorem contDiffOn_localHeatPrefactor_joint (P : NormalFramePatch hdim o) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        (((4 * Real.pi * p.1) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) p.1 p.2.2 *
          (Real.sqrt (P.jacobianCoord p.2))⁻¹) •
          extMatrixAction (4 * k) (P.radialMat p.2))
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) := by
  have ht_pos : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ P.paramDom, 0 < p.1 := fun _ hp ↦ hp.1
  have hp_mem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ P.paramDom, p.2 ∈ P.paramDom := fun _ hp ↦ hp.2
  have hsqrt_t : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ Real.sqrt p.1) (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    fun p hp ↦ (Real.contDiffAt_sqrt (ht_pos p hp).ne').comp_contDiffWithinAt p
      (contDiffOn_fst p hp)
  have hgauss : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ scaledGaussian (4 * k) p.1 p.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) := by
    have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
          EuclideanSpace ℝ (Fin (4 * k)) ↦ scaledGaussian (4 * k) p.1 p.2.2) =
        fun p ↦ stdGaussian (4 * k) ((Real.sqrt p.1)⁻¹ • p.2.2) :=
      funext fun p ↦ scaledGaussian_def (4 * k) p.1 p.2.2
    rw [hEq]
    exact (contDiff_stdGaussian (4 * k)).comp_contDiffOn
      ((hsqrt_t.inv fun p hp ↦ (Real.sqrt_pos.mpr (ht_pos p hp)).ne').smul
        ((contDiff_snd.comp contDiff_snd).contDiffOn))
  have hinv_t : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ ((4 * Real.pi * p.1) ^ (2 * k))⁻¹)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    ((contDiffOn_const.mul contDiffOn_fst).pow (2 * k)).inv fun p hp ↦
      pow_ne_zero _ (by have := ht_pos p hp; positivity)
  have hjSqrt : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ Real.sqrt (P.jacobianCoord p.2))
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    fun p hp ↦ (Real.contDiffAt_sqrt
      (P.jacobianCoord_pos (hp_mem p hp)).ne').comp_contDiffWithinAt
      p ((P.contDiffOn_jacobianCoord.comp contDiffOn_snd hp_mem) p hp)
  have hsc : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ ((4 * Real.pi * p.1) ^ (2 * k))⁻¹ *
        scaledGaussian (4 * k) p.1 p.2.2 * (Real.sqrt (P.jacobianCoord p.2))⁻¹)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    (hinv_t.mul hgauss).mul
      (hjSqrt.inv fun p hp ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos (hp_mem p hp))).ne')
  have hrad_cd : ContDiffOn ℝ ∞ P.radialMat P.paramDom := P.contDiffOn_radialMat
  have hmat : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ extMatrixAction (4 * k) (P.radialMat p.2))
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    ((contDiff_extMatrixAction (4 * k)).comp_contDiffOn hrad_cd).comp contDiffOn_snd hp_mem
  exact hsc.smul hmat

theorem contDiffOn_localParametrixFrameEnd_joint (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        localParametrixFrameEnd C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (C.patch i).paramDom) := by
  let P := C.patch i
  have hp_mem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ P.paramDom, p.2 ∈ P.paramDom := fun _ hp ↦ hp.2
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ localParametrixFrameEnd C i N p.1 p.2) =
      fun p ↦ ((((4 * Real.pi * p.1) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) p.1 p.2.2 *
          (Real.sqrt (P.jacobianCoord p.2))⁻¹) •
          extMatrixAction (4 * k) (P.radialMat p.2)).comp
        (localParametrixPoly C i N p.1 p.2) :=
    funext fun p ↦ by rw [localParametrixFrameEnd_def, ContinuousLinearMap.smul_comp]
  rw [hEq]
  have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ localParametrixPoly C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) := by
    have hEqP : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
          EuclideanSpace ℝ (Fin (4 * k)) ↦ localParametrixPoly C i N p.1 p.2) =
        fun p ↦ C.cutoff i p.2.2 • ∑ m ∈ Finset.range (N + 1),
          (p.1 ^ m) • P.transportCoeffCoord m p.2 :=
      funext fun p ↦ localParametrixPoly_def C i N p.1 p.2
    rw [hEqP]
    exact (((C.cutoff i).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul
      (ContDiffOn.sum fun m _ ↦ (contDiffOn_fst.pow m).smul
        ((P.contDiffOn_transportCoeffCoord m).comp contDiffOn_snd hp_mem))
  exact (contDiffOn_localHeatPrefactor_joint P).clm_comp hpoly

theorem contDiffOn_localRemainderFrameEnd_joint (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        localRemainderFrameEnd C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (C.patch i).paramDom) := by
  let P := C.patch i
  let χ := C.cutoff i
  have ht_pos : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ P.paramDom, 0 < p.1 := fun _ hp ↦ hp.1
  have hp_mem : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ P.paramDom, p.2 ∈ P.paramDom := fun _ hp ↦ hp.2
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ localRemainderFrameEnd C i N p.1 p.2) =
      fun p ↦ ((((4 * Real.pi * p.1) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) p.1 p.2.2 *
          (Real.sqrt (P.jacobianCoord p.2))⁻¹) •
          extMatrixAction (4 * k) (P.radialMat p.2)).comp
        (localRemainderPoly C i N p.1 p.2) :=
    funext fun p ↦ by rw [localRemainderFrameEnd_def, ContinuousLinearMap.smul_comp]
  rw [hEq]
  have hχ : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin (4 * k)) ↦ (χ : _ → ℝ) ξ) :=
    χ.contDiff
  have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) :=
    ((hχ.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_snd
  have ht1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ (p.1 ^ N * χ p.2.2) •
        P.normalConjLaplacianCoord (P.transportCoeffCoord N) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    ((contDiffOn_fst.pow N).mul
      ((hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)).smul
      ((P.contDiffOn_normalConjLaplacianCoord_transportCoeff N).comp contDiffOn_snd hp_mem)
  have ht2 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦
        (p.1⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2.2 p.2.2) •
        ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) • P.transportCoeffCoord m p.2)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    ((contDiffOn_fst.inv fun p hp ↦ (ht_pos p hp).ne').mul
      (hfd.comp contDiff_snd).contDiffOn).smul
      (ContDiffOn.sum fun m _ ↦ (contDiffOn_fst.pow m).smul
        ((P.contDiffOn_transportCoeffCoord m).comp contDiffOn_snd hp_mem))
  have ht3 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) •
        (P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord m q) p.2 -
          χ p.2.2 • P.normalConjLaplacianCoord (P.transportCoeffCoord m) p.2))
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) :=
    ContDiffOn.sum fun m _ ↦ (contDiffOn_fst.pow m).smul
      (((P.contDiffOn_normalConjLaplacianCoord
        ((hχ.comp contDiff_snd).contDiffOn.smul (P.contDiffOn_transportCoeffCoord m))).sub
        ((hχ.comp contDiff_snd).contDiffOn.smul
          (P.contDiffOn_normalConjLaplacianCoord_transportCoeff m))).comp contDiffOn_snd hp_mem)
  have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k)) ↦ localRemainderPoly C i N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) := by
    have hEqR : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
          EuclideanSpace ℝ (Fin (4 * k)) ↦ localRemainderPoly C i N p.1 p.2) =
        fun p ↦ (p.1 ^ N * χ p.2.2) •
            P.normalConjLaplacianCoord (P.transportCoeffCoord N) p.2 +
          (p.1⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2.2 p.2.2) •
            ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) • P.transportCoeffCoord m p.2 +
          ∑ m ∈ Finset.range (N + 1), (p.1 ^ m) •
            (P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord m q) p.2 -
              χ p.2.2 • P.normalConjLaplacianCoord (P.transportCoeffCoord m) p.2) :=
      funext fun p ↦ localRemainderPoly_def C i N p.1 p.2
    rw [hEqR]
    exact (ht1.add ht2).add ht3
  exact (contDiffOn_localHeatPrefactor_joint P).clm_comp hpoly

theorem contDiffOn_frameInnerMatrix (P₁ P₂ : NormalFramePatch hdim o) :
    ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (4 * k)) ↦ fun b a : Fin (4 * k) ↦
        ⟪P₁.frame b (P₁.chartFromV u), P₂.frame a (P₁.chartFromV u)⟫_ℝ)
      {u ∈ P₁.frameCoord | P₁.chartFromV u ∈ P₂.frameSet} := by
  refine contDiffOn_pi.mpr fun b ↦ contDiffOn_pi.mpr fun a ↦ ?_
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) (𝓘(ℝ, E).tangent) ∞
      (fun u ↦ TotalSpace.mk' E (P₁.chartFromV u) (P₁.frame b (P₁.chartFromV u)))
      {u ∈ P₁.frameCoord | P₁.chartFromV u ∈ P₂.frameSet} :=
    (P₁.isLocalFrame.contMDiffOn b).comp
      (P₁.contMDiffOn_chartFromV_frameCoord.mono fun _ hu ↦ hu.1)
      fun _ hu ↦ P₁.chartFromV_mem_frameSet hu.1
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) (𝓘(ℝ, E).tangent) ∞
      (fun u ↦ TotalSpace.mk' E (P₁.chartFromV u) (P₂.frame a (P₁.chartFromV u)))
      {u ∈ P₁.frameCoord | P₁.chartFromV u ∈ P₂.frameSet} :=
    (P₂.isLocalFrame.contMDiffOn a).comp
      (P₁.contMDiffOn_chartFromV_frameCoord.mono fun _ hu ↦ hu.1)
      fun _ hu ↦ hu.2
  rw [← contMDiffOn_iff_contDiffOn]
  exact ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
    (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) (b := P₁.chartFromV) h1 h2

private theorem contDiffOn_kernelInFrame_of_localEnd [CompactSpace M]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches)
    {F : ℝ → EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ F p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (C.patch i).paramDom))
    {K : ℝ → (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hK_eq : ∀ t x y, (h : (y, x) ∈ (C.patch i).dom) →
      K t x y = (C.pou i y) • extEndToFormKernel
        ((C.patch i).frameBasisAt ((C.patch i).snd_mem_frameSet_of_mem_dom h))
        ((C.patch i).frameBasisAt ((C.patch i).baseSet_subset_frameSet
          (((C.patch i).mem_dom_iff (y, x)).mp h).1)) (2 * k)
        (F t ((C.patch i).chartToV y, (C.patch i).logMap (y, x))))
    (hK_zero : ∀ t x y, (x, y) ∉ C.paramSupport i → K t x y = 0)
    (Qx Py : NormalFramePatch hdim o) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (K p.1) p.2.1 (Py.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := by
  let P := C.patch i
  intro p₀ hp₀
  rcases p₀ with ⟨t₀, u₀, w₀⟩
  rcases hp₀ with ⟨ht₀, hu₀, hw₀⟩
  let x₀ := Qx.chartFromV u₀
  let y₀ := Py.chartFromV w₀
  have hdom_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
    isOpen_Ioi.prod (Qx.isOpen_frameCoord.prod Py.isOpen_frameCoord)
  by_cases hdom : (y₀, x₀) ∈ P.dom
  · let W : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord |
        (Py.chartFromV p.2.2, Qx.chartFromV p.2.1) ∈ P.dom}
    have hW_open : IsOpen W := by
      have hcont : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
            (Py.chartFromV p.2.2, Qx.chartFromV p.2.1))
          (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
        ((Py.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
          (continuous_snd.comp continuous_snd).continuousOn
          fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) ↦ hp.2.2).prodMk
          (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
            (continuous_fst.comp continuous_snd).continuousOn
            fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) ↦ hp.2.1))
      exact hcont.isOpen_inter_preimage hdom_open P.isOpen_dom
    have hp₀W : (t₀, u₀, w₀) ∈ W := ⟨⟨ht₀, hu₀, hw₀⟩, hdom⟩
    have hQx_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) ∞ (fun p ↦ Qx.chartFromV p.2.1) W :=
      Qx.contMDiffOn_chartFromV_frameCoord.comp
        ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn) fun _ hp ↦ hp.1.2.1
    have hPy_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) ∞ (fun p ↦ Py.chartFromV p.2.2) W :=
      Py.contMDiffOn_chartFromV_frameCoord.comp
        ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn) fun _ hp ↦ hp.1.2.2
    have hpou_cd : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ C.pou i (Py.chartFromV p.2.2)) W :=
      contMDiffOn_iff_contDiffOn.mp ((C.pou i).contMDiff.comp_contMDiffOn hPy_cd)
    have hchartP : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ P.chartToV (Py.chartFromV p.2.2)) W :=
      contMDiffOn_iff_contDiffOn.mp (P.contMDiffOn_chartToV.comp hPy_cd fun _ hp ↦
        P.baseSet_subset_frameSet ((P.mem_dom_iff _).mp hp.2).1)
    have hlogP : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
          P.logMap (Py.chartFromV p.2.2, Qx.chartFromV p.2.1)) W :=
      contMDiffOn_iff_contDiffOn.mp (P.contMDiffOn_logMap.comp (hPy_cd.prodMk hQx_cd)
        fun _ hp ↦ hp.2)
    have hmapF : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
          (p.1, P.chartToV (Py.chartFromV p.2.2),
            P.logMap (Py.chartFromV p.2.2, Qx.chartFromV p.2.1)))
        W (Set.Ioi (0 : ℝ) ×ˢ P.paramDom) := fun p hp ↦ by
      refine ⟨hp.1.1, ?_⟩
      rcases ((P.mem_dom_iff _).mp hp.2).2 with ⟨v, hv, hxv⟩
      have hyb := ((P.mem_dom_iff _).mp hp.2).1
      refine ⟨P.chartToV_mem_baseCoord hyb, ?_⟩
      change riemannianExp 𝓘(ℝ, E) M (Py.chartFromV p.2.2) v = Qx.chartFromV p.2.1 at hxv
      dsimp only
      rw [← hxv, P.logMap_eq _ hyb v hv, Metric.mem_ball, dist_zero_right,
        LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have hF_W : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
          F p.1 (P.chartToV (Py.chartFromV p.2.2),
            P.logMap (Py.chartFromV p.2.2, Qx.chartFromV p.2.1))) W :=
      hF.comp (contDiffOn_fst.prodMk (hchartP.prodMk hlogP)) hmapF
    have hQxMat : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
          extMatrixAction (4 * k) (fun b a ↦
            ⟪Qx.frame b (Qx.chartFromV p.2.1), P.frame a (Qx.chartFromV p.2.1)⟫_ℝ)) W :=
      (contDiff_extMatrixAction (4 * k)).comp_contDiffOn
        ((contDiffOn_frameInnerMatrix Qx P).comp (contDiff_fst.comp contDiff_snd).contDiffOn
          fun p hp ↦ ⟨hp.1.2.1, P.snd_mem_frameSet_of_mem_dom hp.2⟩)
    have hPyMat : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
          extMatrixAction (4 * k) (fun b a ↦
            ⟪P.frame b (Py.chartFromV p.2.2), Py.frame a (Py.chartFromV p.2.2)⟫_ℝ)) W := by
      have hsym : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (4 * k)) ↦
          fun b a : Fin (4 * k) ↦
            ⟪P.frame b (Py.chartFromV w), Py.frame a (Py.chartFromV w)⟫_ℝ)
          {w ∈ Py.frameCoord | Py.chartFromV w ∈ P.frameSet} := by
        have h' := contDiffOn_frameInnerMatrix Py P
        refine contDiffOn_pi.mpr fun b ↦ contDiffOn_pi.mpr fun a ↦ ?_
        have hba := ((contDiff_apply ℝ _ b).comp (contDiff_apply ℝ _ a)).comp_contDiffOn h'
        exact hba.congr fun w _ ↦ real_inner_comm _ _
      exact (contDiff_extMatrixAction (4 * k)).comp_contDiffOn
        (hsym.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun p hp ↦
          ⟨hp.1.2.2, P.baseSet_subset_frameSet ((P.mem_dom_iff _).mp hp.2).1⟩)
    let G : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun p ↦
      (C.pou i (Py.chartFromV p.2.2)) •
        ((extDegProj (4 * k) (2 * k)).comp
          (((extMatrixAction (4 * k) (fun b a ↦
              ⟪Qx.frame b (Qx.chartFromV p.2.1), P.frame a (Qx.chartFromV p.2.1)⟫_ℝ)).comp
            ((F p.1 (P.chartToV (Py.chartFromV p.2.2),
                P.logMap (Py.chartFromV p.2.2, Qx.chartFromV p.2.1))).comp
              (extMatrixAction (4 * k) (fun b a ↦
                ⟪P.frame b (Py.chartFromV p.2.2), Py.frame a (Py.chartFromV p.2.2)⟫_ℝ)))).comp
            (extDegProj (4 * k) (2 * k))))
    have hG_cd : ContDiffOn ℝ ∞ G W :=
      hpou_cd.smul (contDiffOn_const.clm_comp
        ((hQxMat.clm_comp (hF_W.clm_comp hPyMat)).clm_comp contDiffOn_const))
    refine ((hG_cd.contDiffAt (hW_open.mem_nhds hp₀W)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW_open.mem_nhds hp₀W] with p hp
    rw [kernelInFrame_of_mem Qx Py _ hp.1.2.1 (Py.chartFromV_mem_frameSet hp.1.2.2),
      hK_eq p.1 _ _ hp.2, frameKernelCoord_smul,
      frameKernelCoord_extEndToFormKernel_change Qx Py P]
  · have hnot : (x₀, y₀) ∉ C.paramSupport i :=
      fun hmem ↦ hdom (C.paramSupport_subset_swap_dom i hmem)
    let W : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord |
        (Qx.chartFromV p.2.1, Py.chartFromV p.2.2) ∉ C.paramSupport i}
    have hW_open : IsOpen W := by
      have hcont : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
            (Qx.chartFromV p.2.1, Py.chartFromV p.2.2))
          (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
        ((Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
          (continuous_fst.comp continuous_snd).continuousOn
          fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) ↦ hp.2.1).prodMk
          (Py.contMDiffOn_chartFromV_frameCoord.continuousOn.comp
            (continuous_snd.comp continuous_snd).continuousOn
            fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) ↦ hp.2.2))
      exact hcont.isOpen_inter_preimage hdom_open (C.isClosed_paramSupport i).isOpen_compl
    have hp₀W : (t₀, u₀, w₀) ∈ W := ⟨⟨ht₀, hu₀, hw₀⟩, hnot⟩
    refine (contDiffAt_const (c := (0 : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)))
      |>.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW_open.mem_nhds hp₀W] with p hp
    rw [kernelInFrame_of_mem Qx Py _ hp.1.2.1 (Py.chartFromV_mem_frameSet hp.1.2.2),
      hK_zero p.1 _ _ hp.2, frameKernelCoord_zero]

/-- Joint `C^∞` regularity of a single parametrix term `parametrixTerm C i N` in `(t, u, w)`. -/
theorem contDiffOn_kernelInFrame_parametrixTerm_joint [CompactSpace M]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    (Qx Py : NormalFramePatch hdim o) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (parametrixTerm C i N p.1) p.2.1 (Py.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
  contDiffOn_kernelInFrame_of_localEnd C i
    (contDiffOn_localParametrixFrameEnd_joint C i N)
    (fun t _ _ h ↦ parametrixTerm_of_mem_dom C i N t h)
    (fun t _ _ hnot ↦ parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) Qx Py

/-- Joint `C^∞` regularity of `parametrix C N` in `(t, u, w)` in any pair of patch frames. -/
theorem contDiffOn_kernelInFrame_parametrix_joint [CompactSpace M]
    (C : NormalFrameCover hdim o) (N : ℕ) (Qx Py : NormalFramePatch hdim o) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (parametrix C N p.1) p.2.1 (Py.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := by
  classical
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (parametrix C N p.1) p.2.1 (Py.chartFromV p.2.2)) =
      fun p ↦ ∑ i : Fin C.numPatches,
        kernelInFrame Qx Py (parametrixTerm C i N p.1) p.2.1 (Py.chartFromV p.2.2) :=
    funext fun p ↦ by
      have hsum : parametrix C N p.1 = fun x y ↦ ∑ i : Fin C.numPatches,
          parametrixTerm C i N p.1 x y :=
        funext fun x ↦ funext fun y ↦ parametrix_def C N p.1 x y
      rw [hsum]
      exact kernelInFrame_sum Finset.univ Qx Py (fun i ↦ parametrixTerm C i N p.1) _ _
  rw [hEq]
  exact ContDiffOn.sum fun i _ ↦ contDiffOn_kernelInFrame_parametrixTerm_joint C i N Qx Py

/-- Joint `C^∞` regularity of `parametrixRemainder C N` in `(t, u, w)` in any pair of frames. -/
theorem contDiffOn_kernelInFrame_parametrixRemainder_joint [CompactSpace M]
    (C : NormalFrameCover hdim o) (N : ℕ) (Qx Py : NormalFramePatch hdim o) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (parametrixRemainder C N p.1) p.2.1 (Py.chartFromV p.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := by
  classical
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (parametrixRemainder C N p.1) p.2.1 (Py.chartFromV p.2.2)) =
      fun p ↦ ∑ i : Fin C.numPatches,
        kernelInFrame Qx Py (parametrixRemainderTerm C i N p.1) p.2.1 (Py.chartFromV p.2.2) :=
    funext fun p ↦ by
      have hsum : parametrixRemainder C N p.1 = fun x y ↦ ∑ i : Fin C.numPatches,
          parametrixRemainderTerm C i N p.1 x y :=
        funext fun x ↦ funext fun y ↦ parametrixRemainder_def C N p.1 x y
      rw [hsum]
      exact kernelInFrame_sum Finset.univ Qx Py (fun i ↦ parametrixRemainderTerm C i N p.1) _ _
  rw [hEq]
  refine ContDiffOn.sum fun i _ ↦ contDiffOn_kernelInFrame_of_localEnd C i
    (contDiffOn_localRemainderFrameEnd_joint C i N)
    (fun t _ _ h ↦ parametrixRemainderTerm_of_mem_dom C i N t h)
    (fun t _ _ hnot ↦ parametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) Qx Py

/-- For fixed `t > 0` and `y ∈ Py.frameSet`,
`u ↦ kernelInFrame Qx Py (parametrixRemainder C N t) u y` is `C^∞` on `Qx.frameCoord`. -/
theorem contDiffOn_kernelInFrame_parametrixRemainder_x [CompactSpace M]
    (C : NormalFrameCover hdim o) (N : ℕ) {t : ℝ} (ht : 0 < t)
    (Qx Py : NormalFramePatch hdim o) {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ ∞ (fun u ↦ kernelInFrame Qx Py (parametrixRemainder C N t) u y)
      Qx.frameCoord := by
  have hj := contDiffOn_kernelInFrame_parametrixRemainder_joint C N Qx Py
  have hEq : (fun u ↦ kernelInFrame Qx Py (parametrixRemainder C N t) u y) =
      fun u ↦ kernelInFrame Qx Py (parametrixRemainder C N t) u
        (Py.chartFromV (Py.chartToV y)) := by
    funext u; rw [Py.chartFromV_chartToV hy]
  rw [hEq]
  exact hj.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    fun u hu ↦ ⟨ht, hu, Py.chartToV_mem_frameCoord hy⟩

end FrameCoordAndSmoothness

/-! ### 4. Uniform `C^m` `O(t²)` remainder bounds -/

section UniformRemainderBounds

/-- Restricting a `C^∞` function of `(u, v)` to the first variable `u` does not increase the norm
of any iterated Fréchet derivative. -/
theorem norm_iteratedFDeriv_curry_left_le {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (E₁ × E₂)} (hO : IsOpen O)
    {H : E₁ × E₂ → F} (hH : ContDiffOn ℝ ∞ H O) {u : E₁} {v : E₂}
    (huv : (u, v) ∈ O) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun u' ↦ H (u', v)) u‖ ≤
      ‖iteratedFDeriv ℝ r H (u, v)‖ := by
  let g : E₁ →ᴬ[ℝ] E₁ × E₂ :=
    { toFun := fun u' ↦ (u', v)
      linear := LinearMap.inl ℝ E₁ E₂
      map_vadd' := fun _ _ ↦ by simp
      cont := continuous_id.prodMk continuous_const }
  let U₁ : Set E₁ := g ⁻¹' O
  have hU₁ : IsOpen U₁ := hO.preimage g.continuous
  have hu₁ : u ∈ U₁ := huv
  have htay : HasFTaylorSeriesUpToOn r H (ftaylorSeriesWithin ℝ H O) O :=
    (hH.of_le (by simp)).ftaylorSeriesWithin hO.uniqueDiffOn
  have htay_comp : HasFTaylorSeriesUpToOn r (H ∘ g)
      (fun u' i ↦ (ftaylorSeriesWithin ℝ H O (g u') i).compContinuousLinearMap
        (fun _ ↦ g.contLinear)) U₁ :=
    (htay.comp_continuousAffineMap g).mono fun _ hz ↦ hz
  have hEq : iteratedFDeriv ℝ r (fun u' ↦ H (u', v)) u =
      (iteratedFDeriv ℝ r H (u, v)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ E₁ E₂) := by
    rw [← iteratedFDerivWithin_of_isOpen r hU₁ hu₁]
    change iteratedFDerivWithin ℝ r (H ∘ g) U₁ u = _
    rw [← htay_comp.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hU₁.uniqueDiffOn hu₁]
    change (iteratedFDerivWithin ℝ r H O (u, v)).compContinuousLinearMap
        (fun _ ↦ g.contLinear) = _
    rw [iteratedFDerivWithin_of_isOpen r hO huv]
    rfl
  rw [hEq]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin r, ‖ContinuousLinearMap.inl ℝ E₁ E₂‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E₁ E₂)
  simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Uniform operator-norm bound for `extMatrixAction n Q` whenever all matrix entries satisfy
`|Q b a| ≤ 1` (in particular, for every orthogonal matrix `Q`). -/
theorem opNorm_extMatrixAction_le_of_entry_le_one (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Fin n → Fin n → ℝ, (∀ b a, |Q b a| ≤ 1) →
      ‖extMatrixAction n Q‖ ≤ C := by
  let S : Set (Fin n → Fin n → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    ((contDiff_extMatrixAction n).continuous.norm.continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun Q hQ ↦ ?_⟩
  have hQS : Q ∈ S := fun b _ a _ ↦ abs_le.mp (hQ b a)
  have h1 := hC Q hQS
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

theorem norm_iteratedFDeriv_smul_scaledGaussian_comp_le
    {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKO : K ⊆ O) {ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)} (hψ : ContDiffOn ℝ ∞ ψ O)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → F}
    (hG : ContDiffOn ℝ ∞ G O)
    (m : ℕ) {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hgauss : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t u v, (t, u, v) ∈ S → 0 < t →
      ∀ l ≤ m,
        w t * ‖iteratedFDeriv ℝ l (scaledGaussian n t) (ψ (u, v))‖ ≤ Cg * t ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t u v, (t, u, v) ∈ S → 0 < t → (u, v) ∈ K → ∀ j ≤ m,
      w t * ‖iteratedFDeriv ℝ j
        (fun u' ↦ scaledGaussian n t (ψ (u', v)) • G (u', v)) u‖ ≤
        B * t ^ 2 := by
  obtain ⟨Cg, hCg, hgauss_le⟩ := hgauss
  have hψ_b : ∀ r : Fin (m + 1), ∃ D_r : ℝ, 0 ≤ D_r ∧
      ∀ p ∈ K, ‖iteratedFDeriv ℝ r.1 ψ p‖ ≤ D_r :=
    fun r ↦ exists_bound_iteratedFDeriv_on_compact hO hK hKO hψ (by simp)
  choose D_r hDr_nn hDr_le using hψ_b
  let D : ℝ := 1 + ∑ r : Fin (m + 1), D_r r
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ r : Fin (m + 1), D_r r := Finset.sum_nonneg fun r _ ↦ hDr_nn r
    linarith
  have hG_b : ∀ r : Fin (m + 1), ∃ M_r : ℝ, 0 ≤ M_r ∧
      ∀ p ∈ K, ‖iteratedFDeriv ℝ r.1 G p‖ ≤ M_r :=
    fun r ↦ exists_bound_iteratedFDeriv_on_compact hO hK hKO hG (by simp)
  choose M_r hMr_nn hMr_le using hG_b
  let M : ℝ := ∑ r : Fin (m + 1), M_r r
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun r _ ↦ hMr_nn r
  let B : ℝ := (2 ^ m : ℝ) * ((m ! : ℝ) * Cg * D ^ m) * M
  refine ⟨B, by positivity, fun t u v hS ht hpK j hj ↦ ?_⟩
  have hpO : (u, v) ∈ O := hKO hpK
  let Uv : Set (EuclideanSpace ℝ (Fin n)) := {u' | (u', v) ∈ O}
  have hUv : IsOpen Uv := hO.preimage (continuous_id.prodMk continuous_const)
  have huUv : u ∈ Uv := hpO
  have hψv : ContDiffOn ℝ ∞ (fun u' ↦ ψ (u', v)) Uv :=
    hψ.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
  have hGv : ContDiffOn ℝ ∞ (fun u' ↦ G (u', v)) Uv :=
    hG.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
  have hgv : ContDiffOn ℝ ∞ (fun u' ↦ scaledGaussian n t (ψ (u', v))) Uv :=
    (contDiff_scaledGaussian n t).comp_contDiffOn hψv
  have hleib := norm_iteratedFDerivWithin_smul_le hgv hGv hUv.uniqueDiffOn huUv (n := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hUv huUv] at hleib
  have hterm : ∀ i ∈ Finset.range (j + 1),
      w t * ((j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) Uv u‖ *
        ‖iteratedFDerivWithin ℝ (j - i) (fun u' ↦ G (u', v)) Uv u‖) ≤
      (j.choose i : ℝ) * (((m ! : ℝ) * Cg * D ^ m) * M) * t ^ 2 := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have him : i ≤ m := hij.trans hj
    have hji_m : j - i ≤ m := (Nat.sub_le j i).trans hj
    rw [iteratedFDerivWithin_of_isOpen i hUv huUv,
      iteratedFDerivWithin_of_isOpen (j - i) hUv huUv]
    have hG_bound : ‖iteratedFDeriv ℝ (j - i) (fun u' ↦ G (u', v)) u‖ ≤ M :=
      (norm_iteratedFDeriv_curry_left_le hO hG hpO (j - i)).trans
        ((hMr_le ⟨j - i, Nat.lt_succ_of_le hji_m⟩ (u, v) hpK).trans
          (Finset.single_le_sum (f := M_r) (fun r _ ↦ hMr_nn r) (Finset.mem_univ _)))
    have hD_bound : ∀ l, 1 ≤ l → l ≤ i →
        ‖iteratedFDerivWithin ℝ l (fun u' ↦ ψ (u', v)) Uv u‖ ≤ D ^ l :=
      fun l hl1 hli ↦ by
      rw [iteratedFDerivWithin_of_isOpen l hUv huUv]
      have hlm : l ≤ m := hli.trans him
      have h1 : ‖iteratedFDeriv ℝ l (fun u' ↦ ψ (u', v)) u‖ ≤ D :=
        (norm_iteratedFDeriv_curry_left_le hO hψ hpO l).trans
          ((hDr_le ⟨l, Nat.lt_succ_of_le hlm⟩ (u, v) hpK).trans (by
            have hle := Finset.single_le_sum (f := D_r) (fun r _ ↦ hDr_nn r)
              (Finset.mem_univ (⟨l, Nat.lt_succ_of_le hlm⟩ : Fin (m + 1)))
            dsimp only [D]; linarith))
      exact h1.trans (le_self_pow₀ hD1 (by omega))
    by_cases hw0 : w t = 0
    · rw [hw0, zero_mul]; positivity
    · have hw_pos : 0 < w t := lt_of_le_of_ne (hw t) (Ne.symm hw0)
      have hC_bound : ∀ l, l ≤ i →
          ‖iteratedFDerivWithin ℝ l (scaledGaussian n t) Set.univ (ψ (u, v))‖ ≤
            (Cg * t ^ 2) / w t := fun l hli ↦ by
        rw [iteratedFDerivWithin_univ, le_div_iff₀ hw_pos, mul_comm]
        exact hgauss_le t u v hS ht l (hli.trans him)
      have hcomp := norm_iteratedFDerivWithin_comp_le
        (contDiff_scaledGaussian n t).contDiffOn hψv (by simp) uniqueDiffOn_univ
        hUv.uniqueDiffOn (mapsTo_univ _ _) huUv hC_bound hD_bound
      rw [iteratedFDerivWithin_of_isOpen i hUv huUv] at hcomp
      have hgi : w t * ‖iteratedFDeriv ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) u‖ ≤
          (m ! : ℝ) * Cg * D ^ m * t ^ 2 := by
        have h1 :
            w t * ‖iteratedFDeriv ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) u‖ ≤
            (i ! : ℝ) * Cg * D ^ i * t ^ 2 := by
          calc w t * ‖iteratedFDeriv ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) u‖
              ≤ w t * ((i ! : ℝ) * (Cg * t ^ 2 / w t) * D ^ i) :=
                mul_le_mul_of_nonneg_left hcomp hw_pos.le
            _ = (i ! : ℝ) * Cg * D ^ i * t ^ 2 := by field_simp [hw_pos.ne']
        have hfac : (i ! : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le him
        have hpow : D ^ i ≤ D ^ m := pow_le_pow_right₀ hD1 him
        refine h1.trans ?_
        have hmul : (i ! : ℝ) * Cg * D ^ i ≤ (m ! : ℝ) * Cg * D ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hCg) hpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hmul (sq_nonneg t)
      calc w t * ((j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) u‖ *
            ‖iteratedFDeriv ℝ (j - i) (fun u' ↦ G (u', v)) u‖)
          = (j.choose i : ℝ) *
            (w t * ‖iteratedFDeriv ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) u‖) *
            ‖iteratedFDeriv ℝ (j - i) (fun u' ↦ G (u', v)) u‖ := by ring
        _ ≤ (j.choose i : ℝ) * ((m ! : ℝ) * Cg * D ^ m * t ^ 2) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgi (Nat.cast_nonneg _)) hG_bound
              (norm_nonneg _) (by positivity)
        _ = (j.choose i : ℝ) * (((m ! : ℝ) * Cg * D ^ m) * M) * t ^ 2 := by ring
  calc w t * ‖iteratedFDeriv ℝ j (fun u' ↦ scaledGaussian n t (ψ (u', v)) • G (u', v)) u‖
      ≤ w t * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) Uv u‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun u' ↦ G (u', v)) Uv u‖ :=
        mul_le_mul_of_nonneg_left hleib (hw t)
    _ = ∑ i ∈ Finset.range (j + 1), w t * ((j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun u' ↦ scaledGaussian n t (ψ (u', v))) Uv u‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun u' ↦ G (u', v)) Uv u‖) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (((m ! : ℝ) * Cg * D ^ m) * M) * t ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
          (((m ! : ℝ) * Cg * D ^ m) * M) * t ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 ^ j : ℝ) * (((m ! : ℝ) * Cg * D ^ m) * M) * t ^ 2 := by
        have hch : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 ^ j : ℝ) := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hch]
    _ ≤ B * t ^ 2 := by
        have h2 : (2 ^ j : ℝ) ≤ (2 ^ m : ℝ) := pow_le_pow_right₀ (by norm_num) hj
        have hB_eq : B = (2 ^ m : ℝ) * (((m ! : ℝ) * Cg * D ^ m) * M) := by dsimp only [B]; ring
        rw [hB_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (by positivity)) (sq_nonneg t)

section ManifoldRemainderBounds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem contDiffAt_const_smul_prod {E₁ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E₁} (hU : IsOpen U) {u : E₁} (hu : u ∈ U) (c : ℝ)
    {g : E₁ → ℝ} (hg : ContDiffOn ℝ ∞ g U) {H : E₁ → F} (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffAt ℝ ∞ (fun u' ↦ c • (g u' • H u')) u :=
  ((contDiffOn_const (c := c)).smul (hg.smul hH)).contDiffAt (hU.mem_nhds hu)

theorem norm_iteratedFDeriv_const_smul_prod {E₁ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E₁} (hU : IsOpen U) {u : E₁} (hu : u ∈ U) {c : ℝ} (hc : 0 ≤ c)
    {g : E₁ → ℝ} (hg : ContDiffOn ℝ ∞ g U) {H : E₁ → F} (hH : ContDiffOn ℝ ∞ H U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun u' ↦ c • (g u' • H u')) u‖ =
      c * ‖iteratedFDeriv ℝ j (fun u' ↦ g u' • H u') u‖ := by
  have hprod : ContDiffAt ℝ j (fun u' ↦ g u' • H u') u :=
    ((hg.smul hH).contDiffAt (hU.mem_nhds hu)).of_le (by simp)
  rw [show (fun u' ↦ c • (g u' • H u')) = c • (fun u' ↦ g u' • H u') from rfl,
    iteratedFDeriv_const_smul_apply hprod, norm_smul, Real.norm_of_nonneg hc]

private theorem norm_iteratedFDeriv_comp_add_sum_sum_le {E₁ F : Type*} [NormedAddCommGroup E₁]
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
        ≤ ‖iteratedFDeriv ℝ j f₁ u + ∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₂ r) u‖ +
            ‖∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₃ r) u‖ := norm_add_le _ _
      _ ≤ (‖iteratedFDeriv ℝ j f₁ u‖ + ‖∑ r : Fin (N + 1), iteratedFDeriv ℝ j (f₂ r) u‖) +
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

private theorem exists_bound_iteratedFDeriv_kernelInFrame_parametrixRemainderTerm
    [CompactSpace M] (C : NormalFrameCover hdim o) (i : Fin C.numPatches)
    {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    {T : ℝ} (hT : 0 < T) (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx,
      ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) u‖ ≤
          B * t ^ 2 := by
  classical
  let P := C.patch i
  let χ := C.cutoff i
  -- Compact pair domain `Kpair ⊆ Opair` on `paramSupport`.
  let Opair : Set (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    {p ∈ Qx.frameCoord ×ˢ P.baseCoord | (P.chartFromV p.2, Qx.chartFromV p.1) ∈ P.dom}
  have hOpair : IsOpen Opair := by
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ (P.chartFromV p.2, Qx.chartFromV p.1))
        (Qx.frameCoord ×ˢ P.baseCoord) :=
      (P.contMDiffOn_chartFromV.continuousOn.comp continuous_snd.continuousOn
        fun _ (hp : _ ∈ Qx.frameCoord ×ˢ P.baseCoord) ↦ hp.2).prodMk
        (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuous_fst.continuousOn
          fun _ (hp : _ ∈ Qx.frameCoord ×ˢ P.baseCoord) ↦ hp.1)
    exact hcont.isOpen_inter_preimage (Qx.isOpen_frameCoord.prod P.isOpen_baseCoord) P.isOpen_dom
  let KyP : Set (EuclideanSpace ℝ (Fin (4 * k))) := P.chartToV '' tsupport (C.pou i)
  have hKyP_compact : IsCompact KyP :=
    (C.isCompact_tsupport i).image_of_continuousOn
      (P.contMDiffOn_chartToV.continuousOn.mono
        ((C.tsupport_subset_baseSet i).trans P.baseSet_subset_frameSet))
  let Kpair : Set (EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    (Kx ×ˢ KyP) ∩
      (fun p ↦ (Qx.chartFromV p.1, P.chartFromV p.2)) ⁻¹' C.paramSupport i
  have hKpair_compact : IsCompact Kpair := by
    have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) ↦ (Qx.chartFromV p.1, P.chartFromV p.2)) (Kx ×ˢ KyP) :=
      (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuous_fst.continuousOn
        fun _ (hp : _ ∈ Kx ×ˢ KyP) ↦ hKx_sub hp.1).prodMk
        (P.contMDiffOn_chartFromV.continuousOn.comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ Kx ×ˢ KyP) ↦ by
            rcases hp.2 with ⟨y, hy, hyEq⟩
            rw [← hyEq]
            exact P.chartToV_mem_baseCoord (C.tsupport_subset_baseSet i hy))
    have hcl : IsClosed Kpair :=
      hcont.preimage_isClosed_of_isClosed (hKx.prod hKyP_compact).isClosed
        (C.isClosed_paramSupport i)
    exact (hKx.prod hKyP_compact).of_isClosed_subset hcl Set.inter_subset_left
  have hKpair_sub : Kpair ⊆ Opair := fun p hp ↦ by
    rcases hp with ⟨⟨hu, ⟨y, hy, hyEq⟩⟩, hsupp⟩
    refine ⟨⟨hKx_sub hu, ?_⟩, C.paramSupport_subset_swap_dom i hsupp⟩
    rw [← hyEq]
    exact P.chartToV_mem_baseCoord (C.tsupport_subset_baseSet i hy)
  -- Smooth coordinate map `ψ(u, v) = P.logMap (P.chartFromV v, Qx.chartFromV u)` on `Opair`.
  let ψ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      EuclideanSpace ℝ (Fin (4 * k)) :=
    fun p ↦ P.logMap (P.chartFromV p.2, Qx.chartFromV p.1)
  have hQx_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) ∞ (fun p ↦ Qx.chartFromV p.1) Opair :=
    Qx.contMDiffOn_chartFromV_frameCoord.comp contDiff_fst.contMDiff.contMDiffOn
      fun _ hp ↦ hp.1.1
  have hP_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k)) ×
      EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) ∞ (fun p ↦ P.chartFromV p.2) Opair :=
    P.contMDiffOn_chartFromV.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp ↦ hp.1.2
  have hψ_cd : ContDiffOn ℝ ∞ ψ Opair :=
    contMDiffOn_iff_contDiffOn.mp (P.contMDiffOn_logMap.comp (hP_cd.prodMk hQx_cd)
      fun _ hp ↦ hp.2)
  have hmap_param : MapsTo (fun p ↦ (p.2, ψ p)) Opair P.paramDom := fun p hp ↦ by
    refine ⟨hp.1.2, ?_⟩
    rcases ((P.mem_dom_iff _).mp hp.2).2 with ⟨v0, hv0, hxv0⟩
    have hyb := ((P.mem_dom_iff _).mp hp.2).1
    change riemannianExp 𝓘(ℝ, E) M (P.chartFromV p.2) v0 = Qx.chartFromV p.1 at hxv0
    dsimp only [ψ]
    rw [← hxv0, P.logMap_eq _ hyb v0 hv0, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hv0
  -- Common smooth left prefactor `L(u, v)`.
  have hinv_j :
      ContDiffOn ℝ ∞ (fun p ↦ (Real.sqrt (P.jacobianCoord (p.2, ψ p)))⁻¹) Opair := by
    have hj : ContDiffOn ℝ ∞ (fun p ↦ Real.sqrt (P.jacobianCoord (p.2, ψ p))) Opair :=
      fun p hp ↦ (Real.contDiffAt_sqrt (P.jacobianCoord_pos
        (hmap_param hp)).ne').comp_contDiffWithinAt
        p ((P.contDiffOn_jacobianCoord.comp (contDiffOn_snd.prodMk hψ_cd) hmap_param) p hp)
    exact hj.inv fun p hp ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos (hmap_param hp))).ne'
  have hpou_cd : ContDiffOn ℝ ∞ (fun p ↦ C.pou i (P.chartFromV p.2)) Opair :=
    contMDiffOn_iff_contDiffOn.mp ((C.pou i).contMDiff.comp_contMDiffOn hP_cd)
  have hQxMat : ContDiffOn ℝ ∞ (fun p ↦
      extMatrixAction (4 * k) (fun b a ↦
        ⟪Qx.frame b (Qx.chartFromV p.1), P.frame a (Qx.chartFromV p.1)⟫_ℝ)) Opair :=
    (contDiff_extMatrixAction (4 * k)).comp_contDiffOn
      ((contDiffOn_frameInnerMatrix Qx P).comp contDiffOn_fst fun p hp ↦
        ⟨hp.1.1, P.snd_mem_frameSet_of_mem_dom hp.2⟩)
  have hrad_cd : ContDiffOn ℝ ∞ P.radialMat P.paramDom := P.contDiffOn_radialMat
  have hradMat : ContDiffOn ℝ ∞ (fun p ↦ extMatrixAction (4 * k) (P.radialMat (p.2, ψ p)))
      Opair :=
    ((contDiff_extMatrixAction (4 * k)).comp_contDiffOn hrad_cd).comp
      (contDiffOn_snd.prodMk hψ_cd) hmap_param
  let L : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun p ↦
    (C.pou i (P.chartFromV p.2) * ((4 * Real.pi) ^ (2 * k))⁻¹ *
      (Real.sqrt (P.jacobianCoord (p.2, ψ p)))⁻¹) •
      ((extDegProj (4 * k) (2 * k)).comp
        ((extMatrixAction (4 * k) (fun b a ↦
            ⟪Qx.frame b (Qx.chartFromV p.1), P.frame a (Qx.chartFromV p.1)⟫_ℝ)).comp
          (extMatrixAction (4 * k) (P.radialMat (p.2, ψ p)))))
  have hL_cd : ContDiffOn ℝ ∞ L Opair :=
    ((hpou_cd.mul contDiffOn_const).mul hinv_j).smul
      (contDiffOn_const.clm_comp (hQxMat.clm_comp hradMat))
  have hχ_cd : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin (4 * k)) ↦ (χ : _ → ℝ) ξ) :=
    χ.contDiff
  -- Term 1 (`G₁`): interior `t^N` term, weighted by `t^(N - 2k)`.
  let G₁ : EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun p ↦
    (χ (ψ p)) • (L p).comp (P.normalConjLaplacianCoord (P.transportCoeffCoord N) (p.2, ψ p))
  have hG₁_cd : ContDiffOn ℝ ∞ G₁ Opair :=
    (hχ_cd.comp_contDiffOn hψ_cd).smul
      (hL_cd.clm_comp ((P.contDiffOn_normalConjLaplacianCoord_transportCoeff N).comp
        (contDiffOn_snd.prodMk hψ_cd) hmap_param))
  have hgauss1 : ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ t u v, (t, u, v) ∈ Set.Ioc 0 T ×ˢ Set.univ → 0 < t →
      ∀ l ≤ m, t ^ (N - 2 * k) *
        ‖iteratedFDeriv ℝ l (scaledGaussian (4 * k) t) (ψ (u, v))‖ ≤ Cg * t ^ 2 := by
    have hb : ∀ l : Fin (m + 1), ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ t ∈ Set.Ioc 0 T,
        ∀ ξ : EuclideanSpace ℝ (Fin (4 * k)),
          t ^ (N - 2 * k) * ‖iteratedFDeriv ℝ l.1 (scaledGaussian (4 * k) t) ξ‖ ≤
            Cl * t ^ 2 :=
      fun l ↦ pow_mul_norm_iteratedFDeriv_scaledGaussian_le (4 * k) l.1 (N - 2 * k)
        (by have := l.2; omega) hT
    choose Cl hCl_nn hCl_le using hb
    refine ⟨∑ l : Fin (m + 1), Cl l, Finset.sum_nonneg fun l _ ↦ hCl_nn l,
      fun t u v hS _ l hl ↦ (hCl_le ⟨l, Nat.lt_succ_of_le hl⟩ t hS.1 (ψ (u, v))).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Cl) (fun r _ ↦ hCl_nn r) (Finset.mem_univ _)) (sq_nonneg t)
  obtain ⟨B₁, hB₁_nn, hB₁_le⟩ := norm_iteratedFDeriv_smul_scaledGaussian_comp_le hOpair
    hKpair_compact hKpair_sub hψ_cd hG₁_cd m
    (w := fun t ↦ if 0 < t then t ^ (N - 2 * k) else 0)
    (fun t ↦ by split_ifs with ht; exacts [pow_nonneg ht.le _, le_rfl])
    (by
      obtain ⟨Cg, hCg, hle⟩ := hgauss1
      exact ⟨Cg, hCg, fun t u v hS ht l hl ↦ by
        simpa [ht] using hle t u v hS ht l hl⟩)
  -- Annulus Gaussian bound `(t⁻¹)^p * ‖D^l scaledGaussian‖ ≤ C_ann * t²` on `‖ψ‖ ≥ r/3`.
  let δ : ℝ := P.radius / 3
  have hδ : 0 < δ := div_pos P.radius_pos (by norm_num)
  let S_ann : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    {p | p.1 ∈ Set.Ioc 0 T ∧ δ ≤ ‖ψ p.2‖}
  have hgauss_ann : ∀ p_pow : ℕ, ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ t u v, (t, u, v) ∈ S_ann → 0 < t →
      ∀ l ≤ m, (t⁻¹) ^ p_pow *
        ‖iteratedFDeriv ℝ l (scaledGaussian (4 * k) t) (ψ (u, v))‖ ≤ Cg * t ^ 2 := by
    intro p_pow
    have hb : ∀ l : Fin (m + 1), ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ {t : ℝ}, 0 < t →
        ∀ ξ : EuclideanSpace ℝ (Fin (4 * k)), δ ≤ ‖ξ‖ →
          (t⁻¹) ^ p_pow * ‖iteratedFDeriv ℝ l.1 (scaledGaussian (4 * k) t) ξ‖ ≤
            Cl * t ^ 2 :=
      fun l ↦ inv_pow_mul_norm_iteratedFDeriv_scaledGaussian_annulus_le (4 * k) l.1 p_pow hδ
    choose Cl hCl_nn hCl_le using hb
    refine ⟨∑ l : Fin (m + 1), Cl l, Finset.sum_nonneg fun l _ ↦ hCl_nn l,
      fun t u v hS ht l hl ↦
        (hCl_le ⟨l, Nat.lt_succ_of_le hl⟩ ht (ψ (u, v)) hS.2).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Cl) (fun r _ ↦ hCl_nn r) (Finset.mem_univ _)) (sq_nonneg t)
  -- Term 2 (`G₂ r`): radial-cutoff derivative terms, weighted by `(t⁻¹)^(2k+1) * t^r`.
  have hfd_χ : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin (4 * k)) ↦ fderiv ℝ (fun ξ' ↦ χ ξ') ξ ξ) :=
    (hχ_cd.fderiv_right (by simp)).clm_apply contDiff_id
  let G₂ : ℕ → EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun r p ↦
    (fderiv ℝ (fun ξ ↦ χ ξ) (ψ p) (ψ p)) •
      (L p).comp (P.transportCoeffCoord r (p.2, ψ p))
  have hG₂_cd : ∀ r : ℕ, ContDiffOn ℝ ∞ (G₂ r) Opair := fun r ↦
    (hfd_χ.comp_contDiffOn hψ_cd).smul
      (hL_cd.clm_comp ((P.contDiffOn_transportCoeffCoord r).comp
        (contDiffOn_snd.prodMk hψ_cd) hmap_param))
  have hB₂_ex : ∀ r : Fin (N + 1), ∃ B₂ : ℝ, 0 ≤ B₂ ∧
      ∀ t u v, (t, u, v) ∈ S_ann → 0 < t → (u, v) ∈ Kpair → ∀ j ≤ m,
        (t⁻¹) ^ (2 * k + 1) *
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ scaledGaussian (4 * k) t (ψ (u', v)) • G₂ r.1 (u', v)) u‖ ≤
          B₂ * t ^ 2 := fun r ↦ by
    obtain ⟨B₂, hB₂_nn, hB₂_le⟩ := norm_iteratedFDeriv_smul_scaledGaussian_comp_le hOpair
      hKpair_compact hKpair_sub hψ_cd (hG₂_cd r.1) m
      (w := fun t ↦ if 0 < t then (t⁻¹) ^ (2 * k + 1) else 0)
      (fun t ↦ by split_ifs with ht; exacts [pow_nonneg (inv_nonneg.mpr ht.le) _, le_rfl])
      (by
        obtain ⟨Cg, hCg, hle⟩ := hgauss_ann (2 * k + 1)
        exact ⟨Cg, hCg, fun t u v hS ht l hl ↦ by simpa [ht] using hle t u v hS ht l hl⟩)
    exact ⟨B₂, hB₂_nn, fun t u v hS ht hpK j hj ↦ by
      simpa [ht] using hB₂_le t u v hS ht hpK j hj⟩
  choose B₂ hB₂_nn hB₂_le using hB₂_ex
  -- Term 3 (`G₃ r`): Laplacian-cutoff commutator terms, weighted by `(t⁻¹)^(2k) * t^r`.
  let G₃ : ℕ → EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun r p ↦
    (L p).comp
      (P.normalConjLaplacianCoord (fun q ↦ χ q.2 • P.transportCoeffCoord r q) (p.2, ψ p) -
        χ (ψ p) • P.normalConjLaplacianCoord (P.transportCoeffCoord r) (p.2, ψ p))
  have hG₃_cd : ∀ r : ℕ, ContDiffOn ℝ ∞ (G₃ r) Opair := fun r ↦
    hL_cd.clm_comp (((P.contDiffOn_normalConjLaplacianCoord
      ((hχ_cd.comp contDiff_snd).contDiffOn.smul (P.contDiffOn_transportCoeffCoord r))).sub
      ((hχ_cd.comp contDiff_snd).contDiffOn.smul
        (P.contDiffOn_normalConjLaplacianCoord_transportCoeff r))).comp
      (contDiffOn_snd.prodMk hψ_cd) hmap_param)
  have hB₃_ex : ∀ r : Fin (N + 1), ∃ B₃ : ℝ, 0 ≤ B₃ ∧
      ∀ t u v, (t, u, v) ∈ S_ann → 0 < t → (u, v) ∈ Kpair → ∀ j ≤ m,
        (t⁻¹) ^ (2 * k) *
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ scaledGaussian (4 * k) t (ψ (u', v)) • G₃ r.1 (u', v)) u‖ ≤
          B₃ * t ^ 2 := fun r ↦ by
    obtain ⟨B₃, hB₃_nn, hB₃_le⟩ := norm_iteratedFDeriv_smul_scaledGaussian_comp_le hOpair
      hKpair_compact hKpair_sub hψ_cd (hG₃_cd r.1) m
      (w := fun t ↦ if 0 < t then (t⁻¹) ^ (2 * k) else 0)
      (fun t ↦ by split_ifs with ht; exacts [pow_nonneg (inv_nonneg.mpr ht.le) _, le_rfl])
      (by
        obtain ⟨Cg, hCg, hle⟩ := hgauss_ann (2 * k)
        exact ⟨Cg, hCg, fun t u v hS ht l hl ↦ by simpa [ht] using hle t u v hS ht l hl⟩)
    exact ⟨B₃, hB₃_nn, fun t u v hS ht hpK j hj ↦ by
      simpa [ht] using hB₃_le t u v hS ht hpK j hj⟩
  choose B₃ hB₃_nn hB₃_le using hB₃_ex
  -- Orthogonal right-frame change bound (independent of `u` and `y`!).
  obtain ⟨Corth, hCorth_nn, hCorth_le⟩ := opNorm_extMatrixAction_le_of_entry_le_one (4 * k)
  let Cproj : ℝ := ‖extDegProj (4 * k) (2 * k)‖
  let Btot : ℝ := (Corth * Cproj) *
    (B₁ + ∑ r : Fin (N + 1), T ^ r.1 * B₂ r + ∑ r : Fin (N + 1), T ^ r.1 * B₃ r)
  have hBtot_nn : 0 ≤ Btot := by
    have h2 : 0 ≤ ∑ r : Fin (N + 1), T ^ r.1 * B₂ r :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hB₂_nn r)
    have h3 : 0 ≤ ∑ r : Fin (N + 1), T ^ r.1 * B₃ r :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hB₃_nn r)
    have hCproj : 0 ≤ Cproj := norm_nonneg _
    dsimp only [Btot]; positivity
  refine ⟨Btot, hBtot_nn, fun t ht y hyPy u huKx j hj ↦ ?_⟩
  by_cases hsupp : (Qx.chartFromV u, y) ∈ C.paramSupport i
  · have hdom : (y, Qx.chartFromV u) ∈ P.dom := C.paramSupport_subset_swap_dom i hsupp
    have hyb : y ∈ P.baseSet := ((P.mem_dom_iff _).mp hdom).1
    have hyts : y ∈ tsupport (C.pou i) := C.snd_mem_tsupport_of_mem_paramSupport i hsupp
    let v : EuclideanSpace ℝ (Fin (4 * k)) := P.chartToV y
    have hvy : P.chartFromV v = y := P.chartFromV_chartToV (P.baseSet_subset_frameSet hyb)
    have hpK : (u, v) ∈ Kpair := ⟨⟨huKx, ⟨y, hyts, rfl⟩⟩, by simpa [hvy] using hsupp⟩
    have hpO : (u, v) ∈ Opair := hKpair_sub hpK
    let Uv : Set (EuclideanSpace ℝ (Fin (4 * k))) := {u' | (u', v) ∈ Opair}
    have hUv : IsOpen Uv := hOpair.preimage (continuous_id.prodMk continuous_const)
    have huUv : u ∈ Uv := hpO
    -- Constant right-multiplication CLM `R_y(A) = A ∘ QyMat(y) ∘ extDegProj`.
    let QyMat : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
      (extMatrixAction (4 * k) (fun b a ↦ ⟪P.frame b y, Py.frame a y⟫_ℝ)).comp
        (extDegProj (4 * k) (2 * k))
    let Ry : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
        (ExteriorSpace (4 * k)) |>.flip QyMat
    have hRy_norm : ‖Ry‖ ≤ Corth * Cproj := by
      refine ContinuousLinearMap.opNorm_le_bound Ry (mul_nonneg hCorth_nn (norm_nonneg _))
        fun A ↦ ?_
      change ‖A.comp QyMat‖ ≤ Corth * Cproj * ‖A‖
      have hQentry : ∀ b a : Fin (4 * k), |⟪P.frame b y, Py.frame a y⟫_ℝ| ≤ 1 :=
        fun b a ↦ by
        have h1 := abs_real_inner_le_norm (P.frame b y) (Py.frame a y)
        have hPb : ‖P.frame b y‖ = 1 :=
          (P.orthonormal y (P.baseSet_subset_frameSet hyb)).1 b
        have hPya : ‖Py.frame a y‖ = 1 := (Py.orthonormal y hyPy).1 a
        rw [hPb, hPya, mul_one] at h1; exact h1
      have hQy : ‖QyMat‖ ≤ Corth * Cproj :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hCorth_le _ hQentry) (norm_nonneg _))
      calc ‖A.comp QyMat‖
          ≤ ‖A‖ * ‖QyMat‖ := ContinuousLinearMap.opNorm_comp_le A QyMat
        _ ≤ ‖A‖ * (Corth * Cproj) := mul_le_mul_of_nonneg_left hQy (norm_nonneg A)
        _ = Corth * Cproj * ‖A‖ := mul_comm _ _
    -- Express `kernelInFrame` near `u` as `Ry ∘ (f₁ + ∑ f₂ + ∑ f₃)`.
    let f₁ : EuclideanSpace ℝ (Fin (4 * k)) →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun u' ↦ (t ^ (N - 2 * k)) • (scaledGaussian (4 * k) t (ψ (u', v)) • G₁ (u', v))
    let f₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin (4 * k)) →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun r u' ↦ (t ^ r.1 * (t⁻¹) ^ (2 * k + 1)) •
        (scaledGaussian (4 * k) t (ψ (u', v)) • G₂ r.1 (u', v))
    let f₃ : Fin (N + 1) → EuclideanSpace ℝ (Fin (4 * k)) →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      fun r u' ↦ (t ^ r.1 * (t⁻¹) ^ (2 * k)) •
        (scaledGaussian (4 * k) t (ψ (u', v)) • G₃ r.1 (u', v))
    have ht0 : 0 < t := ht.1
    have hloc_eq :
        (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) =ᶠ[𝓝 u]
        fun u' ↦ Ry (f₁ u' + (∑ r : Fin (N + 1), f₂ r u') +
          (∑ r : Fin (N + 1), f₃ r u')) := by
      filter_upwards [hUv.mem_nhds huUv] with u' hu'
      have hdom' : (y, Qx.chartFromV u') ∈ P.dom := by simpa [hvy] using hu'.2
      rw [kernelInFrame_of_mem Qx Py _ hu'.1.1 hyPy,
        parametrixRemainderTerm_of_mem_dom C i N t hdom', frameKernelCoord_smul,
        frameKernelCoord_extEndToFormKernel_change Qx Py P (Qx.chartFromV_mem_frameSet hu'.1.1)
          hyPy (P.snd_mem_frameSet_of_mem_dom hdom') (P.baseSet_subset_frameSet hyb)]
      change _ =
        (f₁ u' + (∑ r : Fin (N + 1), f₂ r u') + (∑ r : Fin (N + 1), f₃ r u')).comp QyMat
      have hpow1 : (t ^ (2 * k))⁻¹ * t ^ N = t ^ (N - 2 * k) := by
        rw [show t ^ N = t ^ (2 * k) * t ^ (N - 2 * k) by rw [← pow_add]; congr 1; omega,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0.ne'), one_mul]
      have hpow2 : (t ^ (2 * k))⁻¹ * t⁻¹ = (t⁻¹) ^ (2 * k + 1) := by
        rw [pow_succ, inv_pow]
      have hpow3 : (t ^ (2 * k))⁻¹ = (t⁻¹) ^ (2 * k) := (inv_pow t (2 * k)).symm
      have hleft_eq : (C.pou i y) •
          ((extDegProj (4 * k) (2 * k)).comp
            ((extMatrixAction (4 * k) (fun b a ↦
                ⟪Qx.frame b (Qx.chartFromV u'), P.frame a (Qx.chartFromV u')⟫_ℝ)).comp
              (localRemainderFrameEnd C i N t
                (P.chartToV y, P.logMap (y, Qx.chartFromV u'))))) =
          f₁ u' + (∑ r : Fin (N + 1), f₂ r u') + (∑ r : Fin (N + 1), f₃ r u') := by
        have hψ' : P.logMap (y, Qx.chartFromV u') = ψ (u', v) := by simp [ψ, hvy]
        have hclm_sum : ∀ (S : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))
            (s : Finset ℕ) (g : ℕ → ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)),
            S.comp (∑ r ∈ s, g r) = ∑ r ∈ s, S.comp (g r) := fun S s g ↦ by
          ext w; simp [Finset.sum_apply, map_sum]
        let A : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
          (extDegProj (4 * k) (2 * k)).comp
            ((extMatrixAction (4 * k) (fun b a ↦
                ⟪Qx.frame b (Qx.chartFromV u'), P.frame a (Qx.chartFromV u')⟫_ℝ)).comp
              (extMatrixAction (4 * k) (P.radialMat (v, ψ (u', v)))))
        let c₀ : ℝ := C.pou i y * ((4 * Real.pi) ^ (2 * k))⁻¹ *
          (Real.sqrt (P.jacobianCoord (v, ψ (u', v))))⁻¹
        have hL_eq : L (u', v) = c₀ • A := by simp only [L, c₀, A, hvy]
        have hsc : C.pou i y * (((4 * Real.pi * t) ^ (2 * k))⁻¹ *
              scaledGaussian (4 * k) t (ψ (u', v)) *
              (Real.sqrt (P.jacobianCoord (v, ψ (u', v))))⁻¹) =
            c₀ * (t ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t (ψ (u', v)) := by
          dsimp only [c₀]; rw [mul_pow, mul_inv]; ring
        rw [localRemainderFrameEnd_def, localRemainderPoly_def, hψ']
        change (C.pou i y) • ((extDegProj (4 * k) (2 * k)).comp
          ((extMatrixAction (4 * k) (fun b a ↦
              ⟪Qx.frame b (Qx.chartFromV u'), P.frame a (Qx.chartFromV u')⟫_ℝ)).comp
            ((((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t (ψ (u', v)) *
              (Real.sqrt (P.jacobianCoord (v, ψ (u', v))))⁻¹) •
              (extMatrixAction (4 * k) (P.radialMat (v, ψ (u', v)))).comp _))) = _
        simp only [ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc, smul_smul, hsc]
        change (c₀ * (t ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t (ψ (u', v))) • A.comp _ = _
        simp only [ContinuousLinearMap.comp_add, hclm_sum, ContinuousLinearMap.comp_smul,
          smul_add, Finset.smul_sum, smul_smul]
        rw [Fin.sum_univ_eq_sum_range (f := fun r ↦ (t ^ r * (t⁻¹) ^ (2 * k + 1)) •
            (scaledGaussian (4 * k) t (ψ (u', v)) • G₂ r (u', v))),
          Fin.sum_univ_eq_sum_range (f := fun r ↦ (t ^ r * (t⁻¹) ^ (2 * k)) •
            (scaledGaussian (4 * k) t (ψ (u', v)) • G₃ r (u', v)))]
        simp only [f₁, G₁, G₂, G₃, hL_eq, ContinuousLinearMap.smul_comp, smul_smul]
        congr 1
        · congr 1
          · congr 1
            linear_combination (c₀ * scaledGaussian (4 * k) t (ψ (u', v)) * χ (ψ (u', v))) * hpow1
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            linear_combination (c₀ * scaledGaussian (4 * k) t (ψ (u', v)) *
              fderiv ℝ (fun ξ ↦ χ ξ) (ψ (u', v)) (ψ (u', v)) * t ^ r) * hpow2
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          linear_combination (c₀ * scaledGaussian (4 * k) t (ψ (u', v)) * t ^ r) * hpow3
      rw [← hleft_eq]
      simp only [QyMat, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
      rfl
    -- Differentiability and `iteratedFDeriv` bounds of `f₁, f₂, f₃`.
    have hψv : ContDiffOn ℝ ∞ (fun u' ↦ ψ (u', v)) Uv :=
      hψ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hgv : ContDiffOn ℝ ∞ (fun u' ↦ scaledGaussian (4 * k) t (ψ (u', v))) Uv :=
      (contDiff_scaledGaussian (4 * k) t).comp_contDiffOn hψv
    have hG₁v : ContDiffOn ℝ ∞ (fun u' ↦ G₁ (u', v)) Uv :=
      hG₁_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hG₂v : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (fun u' ↦ G₂ r.1 (u', v)) Uv := fun r ↦
      (hG₂_cd r.1).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hG₃v : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (fun u' ↦ G₃ r.1 (u', v)) Uv := fun r ↦
      (hG₃_cd r.1).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hnorm_f₁ : ‖iteratedFDeriv ℝ j f₁ u‖ ≤ B₁ * t ^ 2 := by
      rw [norm_iteratedFDeriv_const_smul_prod hUv huUv (pow_nonneg ht0.le _) hgv hG₁v j]
      simpa [ht0] using hB₁_le t u v ⟨ht, trivial⟩ ht0 hpK j hj
    have hnorm_f₂ : ∀ r : Fin (N + 1),
        ‖iteratedFDeriv ℝ j (f₂ r) u‖ ≤ T ^ r.1 * B₂ r * t ^ 2 := fun r ↦ by
      by_cases hann : δ ≤ ‖ψ (u, v)‖
      · rw [norm_iteratedFDeriv_const_smul_prod hUv huUv
          (mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg (inv_nonneg.mpr ht0.le) _)) hgv (hG₂v r) j,
          mul_assoc]
        have h1 := hB₂_le r t u v ⟨ht, hann⟩ ht0 hpK j hj
        have htr : t ^ r.1 ≤ T ^ r.1 := pow_le_pow_left₀ ht0.le ht.2 r.1
        calc t ^ r.1 * ((t⁻¹) ^ (2 * k + 1) * _)
            ≤ T ^ r.1 * (B₂ r * t ^ 2) :=
              mul_le_mul htr h1 (by positivity) (pow_nonneg hT.le _)
          _ = T ^ r.1 * B₂ r * t ^ 2 := by ring
      · push Not at hann
        have hball_open : IsOpen {u' ∈ Uv | ‖ψ (u', v)‖ < δ} :=
          ((hψv.continuousOn.norm).isOpen_inter_preimage hUv isOpen_Iio)
        have hzero_ev : f₂ r =ᶠ[𝓝 u] 0 := by
          filter_upwards [hball_open.mem_nhds ⟨huUv, hann⟩] with u' hu'
          have hmem_ball :
              ψ (u', v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) δ := by
            simpa [Metric.mem_ball, dist_zero_right] using hu'.2
          have hχ_ev : (fun ξ : EuclideanSpace ℝ (Fin (4 * k)) ↦ (χ : _ → ℝ) ξ) =ᶠ[
              𝓝 (ψ (u', v))] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hmem_ball] with ξ hξ
            have hξ' : ‖ξ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
            exact χ.one_of_mem_closedBall (by
              rw [C.cutoff_rIn i, Metric.mem_closedBall, dist_zero_right]; exact hξ'.le)
          have hfd0 : fderiv ℝ (fun ξ ↦ χ ξ) (ψ (u', v)) = 0 := by
            rw [hχ_ev.fderiv_eq]; simp
          simp [f₂, G₂, hfd0]
        rw [(hzero_ev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
          norm_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg hT.le _) (hB₂_nn r)) (sq_nonneg t)
    have hnorm_f₃ : ∀ r : Fin (N + 1),
        ‖iteratedFDeriv ℝ j (f₃ r) u‖ ≤ T ^ r.1 * B₃ r * t ^ 2 := fun r ↦ by
      by_cases hann : δ ≤ ‖ψ (u, v)‖
      · rw [norm_iteratedFDeriv_const_smul_prod hUv huUv
          (mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg (inv_nonneg.mpr ht0.le) _)) hgv (hG₃v r) j,
          mul_assoc]
        have h1 := hB₃_le r t u v ⟨ht, hann⟩ ht0 hpK j hj
        have htr : t ^ r.1 ≤ T ^ r.1 := pow_le_pow_left₀ ht0.le ht.2 r.1
        calc t ^ r.1 * ((t⁻¹) ^ (2 * k) * _)
            ≤ T ^ r.1 * (B₃ r * t ^ 2) :=
              mul_le_mul htr h1 (by positivity) (pow_nonneg hT.le _)
          _ = T ^ r.1 * B₃ r * t ^ 2 := by ring
      · push Not at hann
        have hball_open : IsOpen {u' ∈ Uv | ‖ψ (u', v)‖ < δ} :=
          ((hψv.continuousOn.norm).isOpen_inter_preimage hUv isOpen_Iio)
        have hzero_ev : f₃ r =ᶠ[𝓝 u] 0 := by
          filter_upwards [hball_open.mem_nhds ⟨huUv, hann⟩] with u' hu'
          have hmem_ball :
              ψ (u', v) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) δ := by
            simpa [Metric.mem_ball, dist_zero_right] using hu'.2
          have hχ1 : χ (ψ (u', v)) = 1 := χ.one_of_mem_closedBall (by
            rw [C.cutoff_rIn i, Metric.mem_closedBall, dist_zero_right]; exact hu'.2.le)
          have hq_ev : (fun q : EuclideanSpace ℝ (Fin (4 * k)) ×
                EuclideanSpace ℝ (Fin (4 * k)) ↦ χ q.2 • P.transportCoeffCoord r.1 q) =ᶠ[
                𝓝 (v, ψ (u', v))] P.transportCoeffCoord r.1 := by
            filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
              ⟨trivial, hmem_ball⟩] with q hq
            have hq2 : ‖q.2‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
            have hχq : χ q.2 = 1 := χ.one_of_mem_closedBall (by
              rw [C.cutoff_rIn i, Metric.mem_closedBall, dist_zero_right]; exact hq2.le)
            rw [hχq, one_smul]
          have hL_eq := P.normalConjLaplacianCoord_congr_of_eventuallyEq hq_ev
          simp [f₃, G₃, hL_eq, hχ1]
        rw [(hzero_ev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
          norm_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg hT.le _) (hB₃_nn r)) (sq_nonneg t)
    rw [(hloc_eq.iteratedFDeriv ℝ j).eq_of_nhds]
    have hcomb := norm_iteratedFDeriv_comp_add_sum_sum_le Ry
      (mul_nonneg hCorth_nn (norm_nonneg _)) hRy_norm
      (contDiffAt_const_smul_prod hUv huUv _ hgv hG₁v)
      (fun r ↦ contDiffAt_const_smul_prod hUv huUv _ hgv (hG₂v r))
      (fun r ↦ contDiffAt_const_smul_prod hUv huUv _ hgv (hG₃v r))
      hnorm_f₁ hnorm_f₂ hnorm_f₃
    exact hcomb.trans_eq (by
      dsimp only [Btot]
      rw [← Finset.sum_mul, ← Finset.sum_mul]; ring)
  · have hopen : IsOpen {u' ∈ Qx.frameCoord | (Qx.chartFromV u', y) ∉ C.paramSupport i} :=
      (Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.prodMk
        continuousOn_const).isOpen_inter_preimage Qx.isOpen_frameCoord
        (C.isClosed_paramSupport i).isOpen_compl
    have hev : (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) =ᶠ[𝓝 u]
        0 := by
      filter_upwards [hopen.mem_nhds ⟨hKx_sub huKx, hsupp⟩] with u' hu'
      rw [kernelInFrame_of_mem Qx Py _ hu'.1 hyPy,
        parametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hu'.2,
        frameKernelCoord_zero]
      rfl
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hBtot_nn (sq_nonneg t)

/-- **Uniform `C^m` `O(t²)` chart-frame derivative bound for the heat remainder**:
for `2 * k ≤ N`, `m + 4 ≤ 2 * (N - 2 * k)`, and any compact `Kx ⊆ Qx.frameCoord`, all
`x`-derivatives of `kernelInFrame Qx Py (parametrixRemainder C N t) · y` up to order `m` are
bounded by `B * t²` uniformly in `t ∈ (0, T]`, `y ∈ Py.frameSet`, and `u ∈ Kx`. -/
theorem exists_bound_iteratedFDeriv_kernelInFrame_parametrixRemainder [CompactSpace M]
    (C : NormalFrameCover hdim o) {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    {T : ℝ} (hT : 0 < T) (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx,
      ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py (parametrixRemainder C N t) u' y) u‖ ≤
          B * t ^ 2 := by
  classical
  choose B_i hB_i_nn hB_i_le using fun i : Fin C.numPatches ↦
    exists_bound_iteratedFDeriv_kernelInFrame_parametrixRemainderTerm C i hN hm hT Qx Py hKx
      hKx_sub
  refine ⟨∑ i : Fin C.numPatches, B_i i, Finset.sum_nonneg fun i _ ↦ hB_i_nn i,
    fun t ht y hy u hu j hj ↦ ?_⟩
  have hsum : (fun u' ↦ kernelInFrame Qx Py (parametrixRemainder C N t) u' y) =
      fun u' ↦ ∑ i : Fin C.numPatches,
        kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y :=
    funext fun u' ↦ by
      have hrem : parametrixRemainder C N t = fun x y' ↦ ∑ i : Fin C.numPatches,
          parametrixRemainderTerm C i N t x y' :=
        funext fun x ↦ funext fun y' ↦ parametrixRemainder_def C N t x y'
      rw [hrem]
      exact kernelInFrame_sum Finset.univ Qx Py
        (fun i ↦ parametrixRemainderTerm C i N t) u' y
  have hcd_i : ∀ i : Fin C.numPatches, ContDiffAt ℝ j
      (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) u := fun i ↦ by
    have hj_i := contDiffOn_kernelInFrame_of_localEnd C i
      (contDiffOn_localRemainderFrameEnd_joint C i N)
      (fun s _ _ h ↦ parametrixRemainderTerm_of_mem_dom C i N s h)
      (fun s _ _ hnot ↦ parametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N s hnot)
      Qx Py
    have hx_i : ContDiffOn ℝ ∞
        (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) Qx.frameCoord := by
      have hEq : (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) =
          fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u'
            (Py.chartFromV (Py.chartToV y)) := funext fun u' ↦ by rw [Py.chartFromV_chartToV hy]
      rw [hEq]
      exact hj_i.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
        fun u' hu' ↦ ⟨ht.1, hu', Py.chartToV_mem_frameCoord hy⟩
    exact (hx_i.contDiffAt (Qx.isOpen_frameCoord.mem_nhds (hKx_sub hu))).of_le (by simp)
  rw [hsum, iteratedFDeriv_fun_sum_apply (fun i _ ↦ hcd_i i)]
  calc ‖∑ i : Fin C.numPatches,
          iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) u‖
      ≤ ∑ i : Fin C.numPatches,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py (parametrixRemainderTerm C i N t) u' y) u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin C.numPatches, B_i i * t ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hB_i_le i t ht y hy u hu j hj
    _ = (∑ i : Fin C.numPatches, B_i i) * t ^ 2 := (Finset.sum_mul _ _ _).symm

/-- **Uniform Hilbert–Schmidt `O(t²)` bound for the heat remainder**:
whenever `2 * k + 2 ≤ N`, `formKernelHSNorm (parametrixRemainder C N t x y) ≤ B * t²` uniformly
for `t ∈ (0, T]` and `x, y : M`. -/
theorem exists_bound_hsNorm_parametrixRemainder [CompactSpace M]
    (C : NormalFrameCover hdim o) {N : ℕ} (hN : 2 * k + 2 ≤ N) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ x y : M,
      formKernelHSNorm (parametrixRemainder C N t x y) ≤ B * t ^ 2 := by
  classical
  have hpair : ∀ i j : Fin C.numPatches, ∃ B_ij : ℝ, 0 ≤ B_ij ∧
      ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ tsupport (C.pou i), ∀ y ∈ (C.patch j).frameSet,
        ‖kernelInFrame (C.patch i) (C.patch j) (parametrixRemainder C N t)
          ((C.patch i).chartToV x) y‖ ≤ B_ij * t ^ 2 := fun i j ↦ by
    let Ki : Set (EuclideanSpace ℝ (Fin (4 * k))) := (C.patch i).chartToV '' tsupport (C.pou i)
    have hKi : IsCompact Ki :=
      (C.isCompact_tsupport i).image_of_continuousOn
        ((C.patch i).contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet i).trans (C.patch i).baseSet_subset_frameSet))
    have hKi_sub : Ki ⊆ (C.patch i).frameCoord := by
      rintro _ ⟨x, hx, rfl⟩
      exact (C.patch i).chartToV_mem_frameCoord
        ((C.patch i).baseSet_subset_frameSet (C.tsupport_subset_baseSet i hx))
    obtain ⟨B_ij, hB_ij_nn, hB_ij_le⟩ :=
      exists_bound_iteratedFDeriv_kernelInFrame_parametrixRemainder C (N := N) (m := 0)
        (by omega) (by omega) hT (C.patch i) (C.patch j) hKi hKi_sub
    refine ⟨B_ij, hB_ij_nn, fun t ht x hx y hy ↦ ?_⟩
    have h0 := hB_ij_le t ht y hy ((C.patch i).chartToV x) ⟨x, hx, rfl⟩ 0 le_rfl
    simpa only [norm_iteratedFDeriv_zero] using h0
  choose B_ij hB_ij_nn hB_ij_le using hpair
  let cdim : ℝ := Real.sqrt (Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k)))
  let Bmax : ℝ := ∑ i : Fin C.numPatches, ∑ j : Fin C.numPatches, B_ij i j
  refine ⟨cdim * Bmax, mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_ij_nn i j),
    fun t ht x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.exists_mem_support x
  obtain ⟨j, hj⟩ := C.exists_mem_support y
  have hx_fr : x ∈ (C.patch i).frameSet :=
    (C.patch i).baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  have hy_fr : y ∈ (C.patch j).frameSet :=
    (C.patch j).baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  have h1 := formKernelHSNorm_le_of_frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
    (parametrixRemainder C N t x y)
  have hcoord : frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (parametrixRemainder C N t x y) =
      kernelInFrame (C.patch i) (C.patch j) (parametrixRemainder C N t)
        ((C.patch i).chartToV x) y := by
    rw [kernelInFrame_of_mem (C.patch i) (C.patch j) _
      ((C.patch i).chartToV_mem_frameCoord hx_fr) hy_fr]
    have hcongr : ∀ {x' : M} (hx' : x' ∈ (C.patch i).frameSet), x' = x →
        frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
          (parametrixRemainder C N t x y) =
        frameKernelCoord (C.patch i) (C.patch j) hx' hy_fr
          (parametrixRemainder C N t x' y) := by
      rintro _ _ rfl; rfl
    exact hcongr _ ((C.patch i).chartFromV_chartToV hx_fr)
  have h2 : ‖frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (parametrixRemainder C N t x y)‖ ≤ Bmax * t ^ 2 := by
    rw [hcoord]
    refine (hB_ij_le i j t ht x (subset_tsupport _ hi) y hy_fr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
    exact (Finset.single_le_sum (f := fun j' ↦ B_ij i j') (fun j' _ ↦ hB_ij_nn i j')
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin C.numPatches, B_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_ij_nn i' j') (Finset.mem_univ i))
  calc formKernelHSNorm (parametrixRemainder C N t x y)
      ≤ cdim * ‖frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
          (parametrixRemainder C N t x y)‖ := h1
    _ ≤ cdim * (Bmax * t ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = cdim * Bmax * t ^ 2 := by ring

end ManifoldRemainderBounds

end UniformRemainderBounds

end TauCeti

end
