/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryChartJac

import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Boundary-Flattened Velocity Pullback with Zero Dirichlet Trace

This module constructs the pulled-back, cutoff $W^{2,q}(H) \cap W^{1,q}_0(H)$ velocity field
(`boundary_cutoff_vel_field`) on the model half-space $H = \mathrm{normalHalfSpace}\, 0$ from
an exterior Oseen velocity field with `HasZeroDirichletTraceOn` and `HasWeakSpatialHessVec`,
building on the rotated Jacobian and pressure pullback infrastructure in `BoundaryChartJac`.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.memLp_cutoff_hess_halfSpace`: $L^q$ membership of the
  cutoff Hessian on any subset $S \subseteq \mathrm{Half3}$ for a compactly supported smooth cutoff.
* `PaperLib.Analysis.StokesOseenExterior.exists_halfSpace_cutoff_w2p`: $W^{2,q}(H)$ cutoff
  construction for nested radii $0 < r_1 < r_2$.
* `PaperLib.Analysis.StokesOseenExterior.hasWeakFDerivOn_pullback_vel_hess`: second-order weak
  derivative formula for pulled-back rotated velocity components on $B(0, R) \cap H$.
* `PaperLib.Analysis.StokesOseenExterior.boundary_cutoff_vel_field`: pulled-back $W^{2,q}(H) \cap
  W^{1,q}_0(H)$ velocity fields with zero Dirichlet trace and explicit complex Hessian formula.
-/

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.Sobolev PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal Gradient InnerProductSpace LineDeriv NNReal Real Topology

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE

/-! ### Pulled-Back Cutoff Velocity Field with Zero Dirichlet Trace -/

section CutoffVelocity

/-- `MemLp` of the cutoff Hessian on any set `S ⊆ Half3` for a smooth cutoff `η` supported in a
compact set `K`, using the `half3Basis` decomposition to avoid higher-order CLM measurability
overhead. -/
public theorem memLp_cutoff_hess_halfSpace {S K : Set Half3} (hK : IsCompact K)
    {q : ℝ≥0∞} {η : Half3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ K)
    {u : Half3 → ℝ} {g : Half3 → Half3} {H : Half3 → Half3 →L[ℝ] Half3}
    (hu_mem : MemLp u q (volume.restrict S))
    (hg_mem : MemLp g q (volume.restrict S))
    (hH_mem : MemLp H q (volume.restrict S)) :
    MemLp (fun w ↦ (η w • H w + (fderiv ℝ η w).smulRight (g w)) +
        (u w • fderiv ℝ (∇ η) w + (innerSL ℝ (g w)).smulRight (∇ η w)))
      q (volume.restrict S) := by
  have hfdη_cd : ContDiff ℝ ∞ (fderiv ℝ η) := hη_cd.fderiv_right (by simp)
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Half3).symm.contDiff.comp hfdη_cd
  have hfdgr_cd : ContDiff ℝ ∞ (fderiv ℝ (∇ η)) := hgradη_cd.fderiv_right (by simp)
  have hfd0 : ∀ w ∉ K, fderiv ℝ η w = 0 := fun w hw ↦
    fderiv_of_notMem_tsupport ℝ fun hm ↦ hw (hη_supp hm)
  have hgr0 : ∀ w ∉ K, ∇ η w = 0 := fun w hw ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, hfd0 w hw, zero_apply, inner_zero_left]
  have hfgr0 : ∀ w ∉ K, fderiv ℝ (∇ η) w = 0 := fun w hw ↦ by
    have hev : ∇ η =ᶠ[𝓝 w] 0 := Filter.eventually_iff_exists_mem.2
      ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hw, hgr0⟩
    exact hev.fderiv_eq.trans (fderiv_const_apply 0)
  have hbd {F : Type} [NormedAddCommGroup F] {f : Half3 → F}
      (hf : Continuous f) (h0 : ∀ w ∉ K, f w = 0) : ∃ C, ∀ w, ‖f w‖ ≤ C :=
    (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
      by_contra fun h ↦ hw (h0 w h)).exists_bound_of_continuous hf
  obtain ⟨Cη, hCη⟩ := hbd hη_cd.continuous fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hη_supp hm)
  obtain ⟨Cfd, hCfd⟩ := hbd hfdη_cd.continuous hfd0
  obtain ⟨Cgr, hCgr⟩ := hbd hgradη_cd.continuous hgr0
  obtain ⟨C2, hC2⟩ := hbd hfdgr_cd.continuous hfgr0
  have hgj (j : Fin 3) : MemLp (fun w ↦ ⟪half3Basis j, g w⟫_ℝ) q (volume.restrict S) :=
    hg_mem.mono (((innerSL ℝ (half3Basis j)).continuous).comp_aestronglyMeasurable
      hg_mem.aestronglyMeasurable) (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by rw [norm_half3Basis, one_mul]))
  have hsmul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Half3 → ℝ}
      (hf : MemLp f q (volume.restrict S)) (c : F) :
      MemLp (fun w ↦ f w • c) q (volume.restrict S) :=
    (hf.norm.const_mul ‖c‖).mono' (hf.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun w ↦ by rw [norm_smul, mul_comm])
  have h1 : MemLp (fun w ↦ η w • H w) q (volume.restrict S) :=
    (hH_mem.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hH_mem.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη w) (norm_nonneg _))
  have h2 : MemLp (fun w ↦ (fderiv ℝ η w).smulRight (g w)) q (volume.restrict S) := by
    rw [show (fun w ↦ (fderiv ℝ η w).smulRight (g w)) = fun w ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      ((fderiv ℝ η w) (half3Basis k) * ⟪half3Basis j, g w⟫_ℝ) •
        ((innerSL ℝ (half3Basis k)).smulRight (half3Basis j)) from
      funext fun w ↦ smulRight_eq_sum_half3Basis _ _]
    refine memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦ hsmul ?_ _
    exact ((hgj j).norm.const_mul Cfd).mono'
      (((hfdη_cd.continuous.clm_apply continuous_const).aestronglyMeasurable).mul
        (hgj j).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (((fderiv ℝ η w).le_opNorm (half3Basis k)).trans (by
            rw [norm_half3Basis, mul_one]; exact hCfd w)) (norm_nonneg _))
  have h3 : MemLp (fun w ↦ u w • fderiv ℝ (∇ η) w) q (volume.restrict S) :=
    (hu_mem.norm.const_mul C2).mono'
      (hu_mem.aestronglyMeasurable.smul hfdgr_cd.continuous.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC2 w) (norm_nonneg _))
  have h4 : MemLp (fun w ↦ (innerSL ℝ (g w)).smulRight (∇ η w)) q (volume.restrict S) := by
    rw [show (fun w ↦ (innerSL ℝ (g w)).smulRight (∇ η w)) = fun w ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      (⟪half3Basis k, g w⟫_ℝ * ⟪half3Basis j, ∇ η w⟫_ℝ) •
        ((innerSL ℝ (half3Basis k)).smulRight (half3Basis j)) from
      funext fun w ↦ by
        rw [smulRight_eq_sum_half3Basis]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [innerSL_apply_apply, real_inner_comm (g w)]]
    refine memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦ hsmul ?_ _
    exact ((hgj k).norm.const_mul Cgr).mono'
      ((hgj k).aestronglyMeasurable.mul
        (((innerSL ℝ (half3Basis j)).continuous.comp hgradη_cd.continuous).aestronglyMeasurable))
      (ae_of_all _ fun w ↦ by
        rw [norm_mul, mul_comm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((abs_real_inner_le_norm _ _).trans (by rw [norm_half3Basis, one_mul]; exact hCgr w))
          (norm_nonneg _))
  exact (h1.add h2).add (h3.add h4)

/-- Extend a weak Fréchet derivative from `B(0, r₂) ∩ H` to `H = normalHalfSpace 0` for any
Banach target `F`, whenever both function and derivative vanish on
`(B(0, r₂) ∩ H) \ closedBall 0 r₁` for `0 < r₁ < r₂`. -/
private lemma hasWeakFDerivOn_halfSpace_of_nested_supp {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : Half3 → F} {D : Half3 → Half3 →L[ℝ] F}
    (hw : HasWeakFDerivOn volume
      ⟨ball (0 : Half3) r₂ ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩ u D)
    (hu0 : ∀ w ∈ ball (0 : Half3) r₂ ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      w ∉ closedBall (0 : Half3) r₁ → u w = 0)
    (hD0 : ∀ w ∈ ball (0 : Half3) r₂ ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      w ∉ closedBall (0 : Half3) r₁ → D w = 0)
    (hu_loc : LocallyIntegrableOn ((ball (0 : Half3) r₂).indicator u)
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume)
    (hD_loc : LocallyIntegrableOn ((ball (0 : Half3) r₂).indicator D)
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume) :
    HasWeakFDerivOn volume (normalHalfSpace (E := Euclid2) 0)
      ((ball (0 : Half3) r₂).indicator u) ((ball (0 : Half3) r₂).indicator D) := by
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  let B : Set Half3 := ball (0 : Half3) r₂
  let Bpos : Opens Half3 := ⟨B ∩ (H : Set Half3), isOpen_ball.inter H.isOpen⟩
  let K : Set Half3 := closedBall (0 : Half3) r₁
  let χ : ContDiffBump (0 : Half3) :=
    ⟨(2 * r₁ + r₂) / 3, (r₁ + 2 * r₂) / 3, by linarith, by linarith⟩
  have hχ_one : ∀ w ∈ K, χ w = 1 := fun w hw ↦
    χ.one_of_mem_closedBall
      (closedBall_subset_closedBall (by change r₁ ≤ (2 * r₁ + r₂) / 3; linarith) hw)
  have hχ_fd0 : ∀ w ∈ K, fderiv ℝ (χ : Half3 → ℝ) w = 0 := fun w hw ↦ by
    have hev : (χ : Half3 → ℝ) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := Filter.eventually_iff_exists_mem.2
      ⟨ball (0 : Half3) ((2 * r₁ + r₂) / 3),
        isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hw),
        fun y hy ↦ χ.one_of_mem_closedBall (ball_subset_closedBall hy)⟩
    exact hev.fderiv_eq.trans (fderiv_const_apply 1)
  have hχ_supp : tsupport (χ : Half3 → ℝ) ⊆ B :=
    χ.tsupport_eq.subset.trans (closedBall_subset_ball (by change (r₁ + 2 * r₂) / 3 < r₂; linarith))
  rw [hasWeakFDerivOn_iff]; intro d
  have hDd_loc : LocallyIntegrableOn (fun w ↦ B.indicator D w d) (H : Set Half3) volume :=
    (ContinuousLinearMap.apply ℝ F d).locallyIntegrableOn_comp hD_loc
  rw [hasWeakLineDerivOn_iff hu_loc hDd_loc]; intro φ hφ hφc hφs
  let ψ : Half3 → ℝ := fun w ↦ χ w * φ w
  have hψ_cd : ContDiff ℝ ∞ ψ := χ.contDiff.mul hφ
  have hψ_supp : tsupport ψ ⊆ (Bpos : Set Half3) := fun w hw ↦
    ⟨hχ_supp (tsupport_mul_subset_left hw), hφs (tsupport_mul_subset_right hw)⟩
  have hwd := hw.hasWeakLineDerivOn d
  obtain ⟨_, hu_b, hD_b, _⟩ := hasWeakLineDerivOn_iff_testFunction.1 hwd
  have hweak := (hasWeakLineDerivOn_iff hu_b hD_b).1 hwd ψ hψ_cd hφc.mul_left hψ_supp
  have hld0 {f : Half3 → ℝ} (hf : ContDiff ℝ ∞ f) {w : Half3} (hw : w ∉ tsupport f) :
      lineDeriv ℝ f w d = 0 := by
    rw [(hf.differentiable (by simp) w).lineDeriv_eq_fderiv,
      fderiv_of_notMem_tsupport ℝ hw, zero_apply]
  have hlhs : ∫ w, lineDeriv ℝ φ w d • B.indicator u w = ∫ w, lineDeriv ℝ ψ w d • u w := by
    congr 1; funext w
    by_cases hwH : w ∈ (H : Set Half3)
    · by_cases hwK : w ∈ K
      · have hwB : w ∈ B := closedBall_subset_ball hr₁₂ hwK
        have hld : lineDeriv ℝ ψ w d = lineDeriv ℝ φ w d := by
          have hdψ : HasFDerivAt ψ
              (χ w • fderiv ℝ φ w + φ w • fderiv ℝ (χ : Half3 → ℝ) w) w :=
            (((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) w).hasFDerivAt).mul
              (hφ.differentiable (by simp) w).hasFDerivAt
          rw [hdψ.differentiableAt.lineDeriv_eq_fderiv, hdψ.fderiv,
            (hφ.differentiable (by simp) w).hasFDerivAt.differentiableAt.lineDeriv_eq_fderiv]
          simp [hχ_one w hwK, hχ_fd0 w hwK]
        simp [Set.indicator_of_mem hwB, hld]
      · by_cases hwB : w ∈ B
        · simp [Set.indicator_of_mem hwB, hu0 w ⟨hwB, hwH⟩ hwK]
        · simp [Set.indicator_of_notMem hwB, hld0 hψ_cd fun hm ↦ hwB (hψ_supp hm).1]
    · simp [hld0 hφ fun hm ↦ hwH (hφs hm), hld0 hψ_cd fun hm ↦ hwH (hψ_supp hm).2]
  have hrhs : ∫ w, φ w • B.indicator D w d = ∫ w, ψ w • D w d := by
    congr 1; funext w
    by_cases hwH : w ∈ (H : Set Half3)
    · by_cases hwK : w ∈ K
      · have hwB : w ∈ B := closedBall_subset_ball hr₁₂ hwK
        simp [Set.indicator_of_mem hwB, ψ, hχ_one w hwK]
      · by_cases hwB : w ∈ B
        · simp [Set.indicator_of_mem hwB, hD0 w ⟨hwB, hwH⟩ hwK]
        · simp [Set.indicator_of_notMem hwB,
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hwB (hψ_supp hm).1 : w ∉ tsupport ψ)]
    · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hwH (hφs hm) : w ∉ tsupport φ),
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hwH (hψ_supp hm).2 : w ∉ tsupport ψ)]
  rw [hlhs, hrhs]; exact hweak

/-- Build a single real `W^{2,q}(H)` field from a `B(0, r₂) ∩ H` second-order weak derivative
cut off by `η` supported in `closedBall 0 r₁` for `0 < r₁ < r₂`. -/
public theorem exists_halfSpace_cutoff_w2p {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {η : Half3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    {u : Half3 → ℝ} {g : Half3 → Half3} {H : Half3 → Half3 →L[ℝ] Half3}
    (hu : HasWeakFDerivOn volume
      ⟨ball (0 : Half3) r₂ ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩ u (fun w ↦ innerSL ℝ (g w)))
    (hg : HasWeakFDerivOn volume
      ⟨ball (0 : Half3) r₂ ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩ g H)
    (hu_mem : MemLp u q (volume.restrict (ball (0 : Half3) r₂ ∩ halfSpaceSet)))
    (hg_mem : MemLp g q (volume.restrict (ball (0 : Half3) r₂ ∩ halfSpaceSet)))
    (hH_mem : MemLp H q (volume.restrict (ball (0 : Half3) r₂ ∩ halfSpaceSet))) :
    let B : Set Half3 := ball (0 : Half3) r₂
    let G1 : Half3 → Half3 := fun w ↦ η w • g w + u w • ∇ η w
    let H1 : Half3 → Half3 →L[ℝ] Half3 := fun w ↦
      (η w • H w + (fderiv ℝ η w).smulRight (g w)) +
        (u w • fderiv ℝ (∇ η) w + (innerSL ℝ (g w)).smulRight (∇ η w))
    ∃ w : Wkp (volume : Measure Half3) (normalHalfSpace 0) q 2,
      Wkp.value 2 w =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        B.indicator (fun y ↦ η y • u y) ∧
      W1p.gradient (Wkp.firstOrder 1 w) =ᵐ[
          volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        B.indicator G1 ∧
      Wkp.iteratedGradient 1 w =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        B.indicator H1 ∧
      (∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ closedBall (0 : Half3) r₁ →
        Wkp.value 2 w y = 0) := by
  intro B G1 H1
  let Hs : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  set K : Set Half3 := closedBall (0 : Half3) r₁
  have hK : IsCompact K := isCompact_closedBall 0 r₁
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Half3).symm.contDiff.comp (hη_cd.fderiv_right (by simp))
  have hη0 : ∀ w ∉ K, η w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hη_supp hm)
  have hfd0 : ∀ w ∉ K, fderiv ℝ η w = 0 := fun w hw ↦
    fderiv_of_notMem_tsupport ℝ fun hm ↦ hw (hη_supp hm)
  have hgr0 : ∀ w ∉ K, ∇ η w = 0 := fun w hw ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, hfd0 w hw, zero_apply, inner_zero_left]
  have hfgr0 : ∀ w ∉ K, fderiv ℝ (∇ η) w = 0 := fun w hw ↦ by
    have hev : ∇ η =ᶠ[𝓝 w] 0 := Filter.eventually_iff_exists_mem.2
      ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hw, hgr0⟩
    exact hev.fderiv_eq.trans (fderiv_const_apply 0)
  obtain ⟨Cη, hCη⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
    by_contra fun h ↦ hw (hη0 w h)).exists_bound_of_continuous hη_cd.continuous
  obtain ⟨Cgr, hCgr⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
    by_contra fun h ↦ hw (hgr0 w h)).exists_bound_of_continuous hgradη_cd.continuous
  have huB : MemLp (fun w ↦ η w • u w) q (volume.restrict (B ∩ halfSpaceSet)) :=
    (hu_mem.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hu_mem.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη w) (norm_nonneg _))
  have hG1B : MemLp G1 q (volume.restrict (B ∩ halfSpaceSet)) :=
    ((hg_mem.norm.const_mul Cη).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul hg_mem.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        change ‖η w • g w‖ ≤ Cη * ‖g w‖
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCη w) (norm_nonneg _))).add
      ((hu_mem.norm.const_mul Cgr).mono'
        (hu_mem.aestronglyMeasurable.smul hgradη_cd.continuous.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          change ‖u w • ∇ η w‖ ≤ Cgr * ‖u w‖
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCgr w) (norm_nonneg _)))
  have hrestrict_eq : (volume.restrict (Hs : Set Half3)).restrict B =
      volume.restrict (B ∩ halfSpaceSet) := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet, halfSpaceSet_eq_normalHalfSpace]
  have hind {F : Type} [NormedAddCommGroup F] {f : Half3 → F}
      (hf : MemLp f q (volume.restrict (B ∩ halfSpaceSet))) :
      MemLp (B.indicator f) q (volume.restrict (Hs : Set Half3)) :=
    (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2
      (hrestrict_eq ▸ hf)
  have huH_mem := hind huB
  have hG1H_mem := hind hG1B
  have hH1_mem := hind (memLp_cutoff_hess_halfSpace hK hη_cd hη_supp hu_mem hg_mem hH_mem)
  have huH_loc : LocallyIntegrableOn (B.indicator (fun w ↦ η w • u w)) (Hs : Set Half3) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (huH_mem.locallyIntegrable (Fact.out : 1 ≤ q))
  have hG1_loc : LocallyIntegrableOn (B.indicator G1) (Hs : Set Half3) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hG1H_mem.locallyIntegrable (Fact.out : 1 ≤ q))
  have hD_loc :
      LocallyIntegrableOn (B.indicator fun w ↦ innerSL ℝ (G1 w)) (Hs : Set Half3) volume := by
    have heq : (innerSL ℝ : Half3 →L[ℝ] Half3 →L[ℝ] ℝ) ∘ B.indicator G1 =
        B.indicator (fun w ↦ innerSL ℝ (G1 w)) := funext fun w ↦ by
      change innerSL ℝ (B.indicator G1 w) = B.indicator (fun y ↦ innerSL ℝ (G1 y)) w
      by_cases hw : w ∈ B <;> simp [hw]
    rw [← heq]
    exact (innerSL ℝ : Half3 →L[ℝ] Half3 →L[ℝ] ℝ).locallyIntegrableOn_comp hG1_loc
  have hwH : HasWeakFDerivOn volume Hs (B.indicator (fun w ↦ η w • u w))
      (fun w ↦ innerSL ℝ (B.indicator G1 w)) :=
    (hasWeakFDerivOn_halfSpace_of_nested_supp hr₁ hr₁₂ (hu.contDiff_smul_gradient hη_cd)
      (fun w _ hwK ↦ by simp [hη0 w hwK])
      (fun w _ hwK ↦ by simp [hη0 w hwK, hgr0 w hwK]) huH_loc hD_loc).congr_ae_deriv
      (ae_of_all _ fun w ↦ by
        change B.indicator (fun y ↦ innerSL ℝ (G1 y)) w = innerSL ℝ (B.indicator G1 w)
        by_cases hw : w ∈ B <;> simp [hw])
  have hwk1 : HasWeakFDerivOn volume Hs (huH_mem.toLp _) (fun w ↦ innerSL ℝ (hG1H_mem.toLp _ w)) :=
    (hwH.congr_ae huH_mem.coeFn_toLp.symm).congr_ae_deriv
      (hG1H_mem.coeFn_toLp.mono fun _ hw ↦ congrArg (innerSL ℝ) hw.symm)
  let u1 : W1p (volume : Measure Half3) Hs q := W1p.mk _ _ hwk1
  have hu1_val :
      W1p.value u1 =ᵐ[volume.restrict (Hs : Set Half3)] B.indicator (fun w ↦ η w • u w) :=
    congrArg (fun f : Lp ℝ q _ ↦ (f : Half3 → ℝ)) (W1p.value_mk _ _ hwk1) ▸ huH_mem.coeFn_toLp
  have hu1_grad : W1p.gradient u1 =ᵐ[volume.restrict (Hs : Set Half3)] B.indicator G1 :=
    congrArg (fun f : Lp Half3 q _ ↦ (f : Half3 → Half3)) (W1p.gradient_mk _ _ hwk1) ▸
      hG1H_mem.coeFn_toLp
  have hG1_weak : HasWeakFDerivOn volume Hs (B.indicator G1) (B.indicator H1) :=
    hasWeakFDerivOn_halfSpace_of_nested_supp hr₁ hr₁₂
      ((hg.contDiff_smul hη_cd).add (hu.smul_contDiff hgradη_cd))
      (fun w _ hwK ↦ by simp [G1, hη0 w hwK, hgr0 w hwK])
      (fun w _ hwK ↦ by simp [H1, hη0 w hwK, hfd0 w hwK, hgr0 w hwK, hfgr0 w hwK])
      hG1_loc
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (hH1_mem.locallyIntegrable (Fact.out : 1 ≤ q)))
  let u1' : Wkp (volume : Measure Half3) Hs q 1 := u1
  have hw2_w : HasWeakFDerivOn volume Hs (Wkp.iteratedGradient 0 u1') (hH1_mem.toLp _) :=
    (hG1_weak.congr_ae (congrArg (fun f : Lp Half3 q _ ↦ (f : Half3 → Half3))
      (Wkp.iteratedGradient_zero u1') ▸ hu1_grad.symm)).congr_ae_deriv hH1_mem.coeFn_toLp.symm
  let w : Wkp (volume : Measure Half3) Hs q 2 := Wkp.mk 0 u1' (hH1_mem.toLp _) hw2_w
  have hfo : Wkp.firstOrder 1 w = u1 := by rw [Wkp.firstOrder_one, Wkp.lowerOrder_mk]
  have hw_val : Wkp.value 2 w =ᵐ[volume.restrict (Hs : Set Half3)]
      B.indicator (fun y ↦ η y • u y) := by rw [← Wkp.value_firstOrder 1 w, hfo]; exact hu1_val
  have hw_grad : W1p.gradient (Wkp.firstOrder 1 w) =ᵐ[volume.restrict (Hs : Set Half3)]
      B.indicator G1 := by rw [hfo]; exact hu1_grad
  have hw_hess : Wkp.iteratedGradient 1 w =ᵐ[volume.restrict (Hs : Set Half3)] B.indicator H1 :=
    congrArg (fun f : Lp (Half3 →L[ℝ] Half3) q _ ↦ (f : Half3 → _))
      (Wkp.iteratedGradient_mk 0 u1' _ hw2_w) ▸ hH1_mem.coeFn_toLp
  refine ⟨w, hw_val, hw_grad, hw_hess, ?_⟩
  filter_upwards [hw_val.filter_mono (le_of_eq (congrArg ae (by
    rw [halfSpaceSet_eq_normalHalfSpace])))] with y hy hyK
  rw [hy]; by_cases hyB : y ∈ B
  · simp [Set.indicator_of_mem hyB, hη0 y hyK]
  · rw [Set.indicator_of_notMem hyB]

/-- Second-order weak derivative on `B(0, R) ∩ H` of the pulled-back rotated velocity component
(real or imaginary part, selected by `isIm : Bool`) for any `R ≤ fc.radius`. -/
public theorem hasWeakFDerivOn_pullback_vel_hess {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    {R : ℝ} (hR : R ≤ fc.radius)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (isIm : Bool) (i : Fin 3) :
    let part : ℂ → ℝ := if isIm then Complex.im else Complex.re
    let Bpos : Opens Half3 :=
      ⟨ball (0 : Half3) R ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
        isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩
    let uFlat : Half3 → ℝ := fun w ↦ part (rotVel fc Q v w i)
    let gFlat : Half3 → Half3 := fun w ↦
      ∑ b : Fin 3, part (rotJacGrad fc Q Dv w i b) • half3Basis b
    let HMat : Half3 → Fin 3 → Fin 3 → ℝ := fun w a b ↦
      ∑ m : Fin 3, ∑ n : Fin 3,
        chartJacEntry fc Q m b w * chartJacEntry fc Q n a w * part (rotHess fc Q D2v w i m n) +
        part (rotJacLineDeriv fc Q Dv w i a b)
    HasWeakFDerivOn volume Bpos uFlat (fun w ↦ innerSL ℝ (gFlat w)) ∧
    HasWeakFDerivOn volume Bpos gFlat (fun w ↦ half3MatCLM (HMat w)) := by
  intro part Bpos uFlat gFlat HMat
  have hpart_rotVel (w : Half3) :
      part (rotVel fc Q v w i) = ∑ j : Fin 3, chartRotMat Q j i * part (v (fc.map w) j) := by
    cases isIm <;> simp [part]
  have hpart_rotGrad (w : Half3) (m : Fin 3) :
      part (rotGrad fc Q Dv w i m) = ∑ j : Fin 3, ∑ k : Fin 3,
        chartRotMat Q j i * chartRotMat Q k m * part (Dv (fc.map w) (j, k)) := by
    cases isIm <;> simp [part]
  have hpart_rotHess (w : Half3) (m n : Fin 3) :
      part (rotHess fc Q D2v w i m n) = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        chartRotMat Q j i * chartRotMat Q k m * chartRotMat Q l n *
          part (D2v (fc.map w) (j, k, l)) := by
    cases isIm <;> simp [part]
  have hpart_rotJacGrad (w : Half3) (b : Fin 3) :
      part (rotJacGrad fc Q Dv w i b) =
        ∑ m : Fin 3, chartJacEntry fc Q m b w * part (rotGrad fc Q Dv w i m) := by
    cases isIm <;> simp [part]
  have hpart_rotJacLineDeriv (w : Half3) (a b : Fin 3) :
      part (rotJacLineDeriv fc Q Dv w i a b) =
        ∑ m : Fin 3, lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) *
          part (rotGrad fc Q Dv w i m) := by
    cases isIm <;> simp [part]
  have hv_w (j : Fin 3) : HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ part (v x j))
      (fun x ↦ innerSL ℝ (WithLp.toLp 2 fun k ↦ part (Dv x (j, k)))) := by
    refine hasWeakFDerivOn_of_hasMultiIndexWeakDeriv hΩ fun k ↦ ?_
    cases isIm
    · simpa [part] using (hhess.1 j k).1
    · simpa [part] using (hhess.1 j k).2
  have hDv_w (j k : Fin 3) : HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ part (Dv x (j, k)))
      (fun x ↦ innerSL ℝ (WithLp.toLp 2 fun l ↦ part (D2v x (j, k, l)))) := by
    refine hasWeakFDerivOn_of_hasMultiIndexWeakDeriv hΩ fun l ↦ ?_
    cases isIm
    · simpa [part] using (hhess.2 j k l).2.1
    · simpa [part] using (hhess.2 j k l).2.2
  have hfin3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {U : Opens Half3} {f : Fin 3 → Half3 → F} {D : Fin 3 → Half3 → Half3 →L[ℝ] F}
      (hf : ∀ j, HasWeakFDerivOn volume U (f j) (D j)) :
      HasWeakFDerivOn volume U (fun w ↦ ∑ j : Fin 3, f j w) (fun w ↦ ∑ j : Fin 3, D j w) := by
    simpa only [Fin.sum_univ_three, Pi.add_def] using ((hf 0).add (hf 1)).add (hf 2)
  have hfin3_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {U : Opens Half3} {d : Half3} {f f' : Fin 3 → Half3 → F}
      (hf : ∀ j, HasWeakLineDerivOn volume U (f j) (f' j) d) :
      HasWeakLineDerivOn volume U (fun w ↦ ∑ j : Fin 3, f j w) (fun w ↦ ∑ j : Fin 3, f' j w) d := by
    simpa only [Fin.sum_univ_three, Pi.add_def] using ((hf 0).add (hf 1)).add (hf 2)
  constructor
  · have h1 := hfin3 fun j ↦
      (hasWeakFDerivOn_comp_chartMap_scalar hΩ fc Q hR (hv_w j)).const_smul
        (chartRotMat Q j i)
    refine (h1.congr_ae (ae_of_all _ fun w ↦ ?_)).congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
    · simp only [uFlat, hpart_rotVel, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    · refine ContinuousLinearMap.ext fun y ↦ ?_
      simp only [sum_apply, Pi.smul_apply, smul_apply, innerSL_apply_apply, gFlat,
        hpart_rotJacGrad, hpart_rotGrad, smul_eq_mul, sum_inner, real_inner_smul_left]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have hrotGrad_line (m a : Fin 3) :
        HasWeakLineDerivOn volume Bpos (fun w ↦ part (rotGrad fc Q Dv w i m))
          (fun w ↦ ∑ n : Fin 3, chartJacEntry fc Q n a w * part (rotHess fc Q D2v w i m n))
          (half3Basis a) := by
      have hjk (j k : Fin 3) :=
        ((hasWeakFDerivOn_comp_chartMap_scalar hΩ fc Q hR
          (hDv_w j k)).hasWeakLineDerivOn (half3Basis a)).const_smul
          (chartRotMat Q j i * chartRotMat Q k m)
      have hsum := hfin3_line fun j ↦ hfin3_line fun k ↦ hjk j k
      refine (hsum.congr_ae (ae_of_all _ fun w ↦ ?_)).congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
      · simp only [hpart_rotGrad, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      · simp only [Pi.smul_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left,
          orthonormal_iff_ite.1 half3Basis.orthonormal, hpart_rotHess, smul_eq_mul]
        have hsing (j k : Fin 3) :
            ∑ a' : Fin 3,
              (∑ n : Fin 3, chartJacEntry fc Q n a' w *
                (∑ l : Fin 3, chartRotMat Q l n * part (D2v (fc.map w) (j, k, l)))) *
              (if a' = a then (1 : ℝ) else 0) =
            ∑ n : Fin 3, chartJacEntry fc Q n a w *
              (∑ l : Fin 3, chartRotMat Q l n * part (D2v (fc.map w) (j, k, l))) := by
          rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha']) (by simp)]; simp
        simp_rw [hsing, Finset.mul_sum]
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hcoord_line (b a : Fin 3) :
        HasWeakLineDerivOn volume Bpos (fun w ↦ part (rotJacGrad fc Q Dv w i b))
          (fun w ↦ HMat w a b) (half3Basis a) := by
      have hm (m : Fin 3) :=
        (hrotGrad_line m a).lipschitzWith_smul (lipschitzWith_chartJacEntry (Q := Q) hL_fwd m b)
      have hsum := hfin3_line hm
      refine (hsum.congr_ae (ae_of_all _ fun w ↦ ?_)).congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
      · simp only [hpart_rotJacGrad, smul_eq_mul]
      · simp only [HMat, hpart_rotJacLineDeriv, smul_eq_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    have hg_loc : LocallyIntegrableOn gFlat (Bpos : Set Half3) volume := by
      have h1 : ∀ b : Fin 3, LocallyIntegrableOn
          (fun w ↦ part (rotJacGrad fc Q Dv w i b) • half3Basis b) (Bpos : Set Half3) volume :=
        fun b ↦ (ContinuousLinearMap.toSpanSingleton ℝ (half3Basis b)).locallyIntegrableOn_comp
          (hcoord_line b 0).locallyIntegrableOn
      simpa only [gFlat, Fin.sum_univ_three, Pi.add_def] using ((h1 0).add (h1 1)).add (h1 2)
    refine half3Basis.toBasis.hasWeakFDerivOn_of_forall hg_loc fun a ↦ ?_
    have hline_b (b : Fin 3) :=
      (hcoord_line b a).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (half3Basis b))
    refine (hfin3_line hline_b).congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
    simp only [half3Basis.coe_toBasis, half3MatCLM_apply_basis,
      ContinuousLinearMap.toSpanSingleton_apply]

/-- Explicit gradient formula for a pulled-back smooth compactly supported test vector field. -/
private lemma grad_pullback_test_fun {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η) {R_tr : ℝ}
    {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn (truncatedDomain Ω R_tr) Φ)
    (isIm : Bool) (i : Fin 3) (w : Half3) :
    let part : ℂ → ℝ := if isIm then Complex.im else Complex.re
    ∇ (fun y ↦ η y * ∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map y) j)) w =
      η w • (∑ b : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m b w *
        (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
          part (classicalGradVec3C Φ (fc.map w) (j, k)))) • half3Basis b) +
      (∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map w) j)) • ∇ η w := by
  intro part
  have hd_g (x : Euclid3) : HasFDerivAt
      (fun y ↦ ∑ j : Fin 3, chartRotMat Q j i * part (Φ y j))
      (innerSL ℝ (WithLp.toLp 2 fun k ↦
        ∑ j : Fin 3, chartRotMat Q j i * part (classicalGradVec3C Φ x (j, k)))) x := by
    have hd_j (j : Fin 3) : HasFDerivAt (fun y ↦ part (Φ y j))
        (fderiv ℝ (fun y ↦ part (Φ y j)) x) x := by
      have hcd_j : ContDiff ℝ 1 (fun y ↦ part (Φ y j)) := by
        cases isIm
        · exact (hΦ j).1.2.1.of_le (by simp)
        · exact (hΦ j).2.2.1.of_le (by simp)
      exact (hcd_j.differentiable one_ne_zero x).hasFDerivAt
    have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hd_j j).const_mul (chartRotMat Q j i)
    convert hsum using 1
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hy : y = ∑ k : Fin 3, y k • euclid3Basis k := by
      simpa only [← real_inner_comm (euclid3Basis _), inner_euclid3Basis] using
        (euclid3Basis.sum_repr' y).symm
    conv_rhs => rw [hy, map_sum]
    simp only [sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, map_smul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hpd : fderiv ℝ (fun y ↦ part (Φ y j)) x (euclid3Basis k) =
        part (classicalGradVec3C Φ x (j, k)) := by
      rw [euclid3Basis_apply, ← partialDerivReal_apply]
      cases isIm <;> simp [part, classicalGradVec3C_apply]
    rw [hpd]
  have hd_comp : HasFDerivAt
      (fun y ↦ ∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map y) j))
      ((innerSL ℝ (WithLp.toLp 2 fun k ↦ ∑ j : Fin 3, chartRotMat Q j i *
        part (classicalGradVec3C Φ (fc.map w) (j, k)))).comp
        (fc.deriv w : Half3 →L[ℝ] Euclid3)) w :=
    (hd_g (fc.map w)).comp w (fc.hasFDerivAt_map w)
  have hd_η : HasFDerivAt η (fderiv ℝ η w) w :=
    (hη_cd.differentiable (by simp) w).hasFDerivAt
  have hd_φ := hd_η.mul hd_comp
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_gradient_left]
  change fderiv ℝ (η * fun y ↦ ∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map y) j)) w y = _
  rw [hd_φ.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left, inner_gradient_left]
  congr 1
  congr 1
  have hy : y = ∑ b : Fin 3, ⟪half3Basis b, y⟫_ℝ • half3Basis b :=
    (half3Basis.sum_repr' y).symm
  conv_lhs => rw [hy, map_sum, inner_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, real_inner_smul_right, real_inner_smul_left, mul_comm ⟪half3Basis b, y⟫_ℝ]
  congr 1
  set Gv : Euclid3 := WithLp.toLp 2 fun k ↦
    ∑ j : Fin 3, chartRotMat Q j i * part (classicalGradVec3C Φ (fc.map w) (j, k))
  have h1 : ⟪Gv, (fc.deriv w : Half3 →L[ℝ] Euclid3) (half3Basis b)⟫_ℝ =
      ⟪Q.symm Gv, chartJac fc Q w (half3Basis b)⟫_ℝ := by
    rw [← Q.symm.inner_map_map]; rfl
  conv_lhs => rw [h1, ← half3Basis.sum_repr' (chartJac fc Q w (half3Basis b)), inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_smul_right]
  have hQG : ⟪Q.symm Gv, half3Basis m⟫_ℝ =
      ∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
        part (classicalGradVec3C Φ (fc.map w) (j, k)) := by
    have hGv := (euclid3Basis.sum_repr' Gv).symm
    conv_lhs => rw [hGv, map_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, real_inner_smul_left, ← real_inner_comm (euclid3Basis k), inner_euclid3Basis,
      chartRotMat_eq_inner_symm]
    simp only [Gv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hQG]; rfl

/-- `MemLp` of the value and gradient differences `(ψ v - Φ, ∇(ψ v) - ∇Φ)` on `truncatedDomain`. -/
private lemma memLp_eVal_eGrad_truncatedDomain {Ω : Set Euclid3} {R_tr : ℝ}
    {pq : ℝ≥0∞} {ψ : Euclid3 → ℝ} (hψ_supp : IsSmoothCompactSupportedOn (ball (0 : Euclid3) R_tr) ψ)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv_tr : MemLp v pq (volume.restrict (truncatedDomain Ω R_tr)))
    (hDv_tr : MemLp Dv pq (volume.restrict (truncatedDomain Ω R_tr)))
    {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn (truncatedDomain Ω R_tr) Φ) :
    MemLp (fun x ↦ (ψ x : ℂ) • v x - Φ x) pq (volume.restrict (truncatedDomain Ω R_tr)) ∧
    MemLp (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
          classicalGradVec3C Φ x p)
      pq (volume.restrict (truncatedDomain Ω R_tr)) := by
  have hψ_cont : Continuous ψ := hψ_supp.2.1.continuous
  obtain ⟨Mψ, hMψ⟩ := hψ_supp.1.exists_bound_of_continuous hψ_cont
  have heVal_mem : MemLp (fun x ↦ (ψ x : ℂ) • v x - Φ x) pq
      (volume.restrict (truncatedDomain Ω R_tr)) := by
    have hψv : MemLp (fun x ↦ (ψ x : ℂ) • v x) pq (volume.restrict (truncatedDomain Ω R_tr)) :=
      (hv_tr.norm.const_mul Mψ).mono'
        ((Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable.smul
          hv_tr.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hMψ x) (norm_nonneg _))
    have hΦ_m : MemLp Φ pq (volume.restrict (truncatedDomain Ω R_tr)) := by
      have hcont : Continuous Φ := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
        have hc1 := (hΦ j).1.2.1.continuous
        have hc2 := (hΦ j).2.2.1.continuous
        have heq : (fun x ↦ Φ x j) = fun x ↦ ((Φ x j).re : ℂ) + Complex.I * ((Φ x j).im : ℂ) :=
          funext fun x ↦ (Complex.re_add_im (Φ x j)).symm.trans (by ring)
        rw [heq]
        exact (Complex.continuous_ofReal.comp hc1).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hc2))
      have hcs : HasCompactSupport Φ := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_iUnion fun j ↦ (hΦ j).1.1.union (hΦ j).2.1) fun x hx ↦ ?_
        by_contra hnot
        refine hx ?_; ext j
        have h1 : x ∉ tsupport (fun y ↦ (Φ y j).re) := fun h ↦
          hnot (mem_iUnion.2 ⟨j, Or.inl h⟩)
        have h2 : x ∉ tsupport (fun y ↦ (Φ y j).im) := fun h ↦
          hnot (mem_iUnion.2 ⟨j, Or.inr h⟩)
        exact Complex.ext (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φ y j).re) h1)
          (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (Φ y j).im) h2)
      exact (hcont.memLp_of_hasCompactSupport hcs).restrict _
    exact hψv.sub hΦ_m
  let eGrad : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p - classicalGradVec3C Φ x p
  have heGrad_mem : MemLp eGrad pq (volume.restrict (truncatedDomain Ω R_tr)) := by
    refine (memLp_finsetSum Finset.univ (f := fun (p : Fin 3 × Fin 3) x ↦ ‖eGrad x p‖)
        fun p _ ↦ ?_).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have hv1 : MemLp (fun x ↦ v x p.1) pq (volume.restrict (truncatedDomain Ω R_tr)) :=
        hv_tr.mono ((PiLp.continuous_apply 2 _ p.1).comp_aestronglyMeasurable
          hv_tr.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ _)
      have hDv1 : MemLp (fun x ↦ Dv x p) pq (volume.restrict (truncatedDomain Ω R_tr)) :=
        hDv_tr.mono ((PiLp.continuous_apply 2 _ p).comp_aestronglyMeasurable
          hDv_tr.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ _)
      have hpd_s := hψ_supp.partialDerivReal p.2
      obtain ⟨Md, hMd⟩ := hpd_s.1.exists_bound_of_continuous hpd_s.2.1.continuous
      have ht1 : MemLp (fun x ↦ v x p.1 * (partialDerivReal p.2 ψ x : ℂ)) pq
          (volume.restrict (truncatedDomain Ω R_tr)) :=
        (hv1.norm.const_mul Md).mono'
          (hv1.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp hpd_s.2.1.continuous).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, Complex.norm_real, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMd x) (norm_nonneg _))
      have ht2 : MemLp (fun x ↦ (ψ x : ℂ) * Dv x p) pq
          (volume.restrict (truncatedDomain Ω R_tr)) :=
        (hDv1.norm.const_mul Mψ).mono'
          ((Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable.mul
            hDv1.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (hMψ x) (norm_nonneg _))
      have ht3 : MemLp (fun x ↦ classicalGradVec3C Φ x p) pq
          (volume.restrict (truncatedDomain Ω R_tr)) := by
        have hc1 := ((hΦ p.1).1.partialDerivReal p.2).2.1.continuous
        have hc2 := ((hΦ p.1).2.partialDerivReal p.2).2.1.continuous
        have hcs : HasCompactSupport (fun x ↦ classicalGradVec3C Φ x p) :=
          HasCompactSupport.of_support_subset_isCompact
            (((hΦ p.1).1.partialDerivReal p.2).1.union ((hΦ p.1).2.partialDerivReal p.2).1)
            fun x hx ↦ by
              by_contra hnot; apply hx
              simp only [classicalGradVec3C_apply]
              rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (Or.inl h)),
                image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (Or.inr h))]
              simp
        exact (((Complex.continuous_ofReal.comp hc1).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hc2))).memLp_of_hasCompactSupport
          hcs).restrict _
      exact ((ht1.add ht2).sub ht3).norm
    · refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.2 (AEMeasurable.of_eval fun p ↦ ?_))
      have hv1 := ((PiLp.continuous_apply 2 _ p.1).comp_aestronglyMeasurable
        hv_tr.aestronglyMeasurable).aemeasurable
      have hDv1 := ((PiLp.continuous_apply 2 _ p).comp_aestronglyMeasurable
        hDv_tr.aestronglyMeasurable).aemeasurable
      have hc1 := (Complex.continuous_ofReal.comp
        (hψ_supp.partialDerivReal p.2).2.1.continuous).measurable.aemeasurable
          (μ := volume.restrict (truncatedDomain Ω R_tr))
      have hc2 := (Complex.continuous_ofReal.comp hψ_cont).measurable.aemeasurable
          (μ := volume.restrict (truncatedDomain Ω R_tr))
      have hc3 := ((Complex.continuous_ofReal.comp
        ((hΦ p.1).1.partialDerivReal p.2).2.1.continuous).add
        ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp
          ((hΦ p.1).2.partialDerivReal p.2).2.1.continuous))).measurable.aemeasurable
          (μ := volume.restrict (truncatedDomain Ω R_tr))
      exact ((hv1.mul hc1).add (hc2.mul hDv1)).sub hc3
    · have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        fun (p : Fin 3 × Fin 3) _ ↦ norm_nonneg (eGrad x p)
      rw [EuclideanSpace.norm_eq]
      exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, hsq⟩
  exact ⟨heVal_mem, heGrad_mem⟩

/-- Value `L^q` error bound between the pulled-back cutoff velocity and a smooth approximant. -/
private lemma norm_value_sub_pullback_le {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {pq : ℝ≥0∞} [Fact (1 ≤ pq)] {r₁ r₂ R₀ R_tr Cη : ℝ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    (hR₀_le : R₀ ≤ R_tr) (hCη_nn : 0 ≤ Cη)
    {η : Half3 → ℝ} (hη0 : ∀ w ∉ closedBall (0 : Half3) r₁, η w = 0)
    (hCη : ∀ w, ‖η w‖ ≤ Cη)
    {ψ : Euclid3 → ℝ} (hψ_one : ∀ x ∈ ball (0 : Euclid3) R₀, ψ x = 1)
    (hmap_ball : ∀ w ∈ ball (0 : Half3) r₂, fc.map w ∈ ball (0 : Euclid3) R₀)
    {v : Euclid3 → Vec3C} {Φ : Euclid3 → Vec3C} (isIm : Bool) (i : Fin 3)
    (heVal_mem : MemLp (fun x ↦ (ψ x : ℂ) • v x - Φ x) pq
      (volume.restrict (truncatedDomain Ω R_tr)))
    {u uΦ : W1p (volume : Measure Half3) (normalHalfSpace 0) pq}
    (hu_val : W1p.value u =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (ball (0 : Half3) r₂).indicator
        (fun w ↦ η w • (if isIm then Complex.im else Complex.re) (rotVel fc Q v w i)))
    (huΦ_val : W1p.value uΦ =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (fun w ↦ η w * ∑ j : Fin 3, chartRotMat Q j i *
        (if isIm then Complex.im else Complex.re) (Φ (fc.map w) j))) :
    ‖W1p.value (u - uΦ)‖ ≤
      (3 * Cη) * lpNorm (fun x ↦ (ψ x : ℂ) • v x - Φ x) pq
        (volume.restrict (truncatedDomain Ω R_tr)) := by
  let part : ℂ → ℝ := if isIm then Complex.im else Complex.re
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  let B : Set Half3 := ball (0 : Half3) r₂
  let K : Set Half3 := closedBall (0 : Half3) r₁
  let eVal : Euclid3 → Vec3C := fun x ↦ (ψ x : ℂ) • v x - Φ x
  have hpart_abs (z : ℂ) : |part z| ≤ ‖z‖ := by
    cases isIm
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  have hpart_rotVel (w : Half3) :
      part (rotVel fc Q v w i) = ∑ j : Fin 3, chartRotMat Q j i * part (v (fc.map w) j) := by
    cases isIm <;> simp [part]
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hrestrict_eq : (volume.restrict (H : Set Half3)).restrict B =
      volume.restrict (B ∩ halfSpaceSet) := by
    rw [Measure.restrict_restrict hB_meas, halfSpaceSet_eq_normalHalfSpace]
  have hmp_sub : eLpNorm ((fun x ↦ ‖eVal x‖) ∘ fc.map) pq (volume.restrict (B ∩ halfSpaceSet)) ≤
      eLpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) := by
    have hsub : Ω ∩ fc.map '' B ⊆ truncatedDomain Ω R_tr := fun x hx ↦ by
      obtain ⟨hxΩ, w, hwB, rfl⟩ := hx
      exact mem_truncatedDomain.2 ⟨hxΩ,
        mem_ball_zero_iff.1 (ball_subset_ball hR₀_le (hmap_ball w hwB))⟩
    have hmp : MeasurePreserving fc.map (volume.restrict (B ∩ halfSpaceSet))
        (volume.restrict (Ω ∩ fc.map '' B)) := by
      rw [← preimage_inter_chartMap_ball fc hr₂]
      exact fc.mp.restrict_preimage_emb fc.map.toMeasurableEquiv.measurableEmbedding _
    rw [eLpNorm_comp_measurePreserving (heVal_mem.norm.mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable hmp]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans_eq
      (eLpNorm_norm eVal heVal_mem.aestronglyMeasurable)
  rw [Lp.norm_def]
  have hae : ∀ᵐ w ∂(volume.restrict (H : Set Half3)),
      ‖(W1p.value (u - uΦ) : Half3 → ℝ) w‖ ≤
        B.indicator (fun y ↦ (3 * Cη) * ‖eVal (fc.map y)‖) w := by
    filter_upwards [W1p.value_sub_ae u uΦ, hu_val, huΦ_val] with w hsub hv1 hv2
    rw [hsub, Pi.sub_apply, hv1, hv2]
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, smul_eq_mul]
      have hsub_val : η w * part (rotVel fc Q v w i) -
          η w * ∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map w) j) =
          η w * ∑ j : Fin 3, chartRotMat Q j i * part (eVal (fc.map w) j) := by
        have hψ1 : ψ (fc.map w) = 1 := hψ_one _ (hmap_ball w hw)
        rw [hpart_rotVel, ← mul_sub]; congr 1
        simp only [eVal, PiLp.sub_apply, hψ1, Complex.ofReal_one, one_smul]
        cases isIm <;> simp [part, Finset.sum_sub_distrib, mul_sub]
      rw [hsub_val, Real.norm_eq_abs, abs_mul]
      calc |η w| * |∑ j : Fin 3, chartRotMat Q j i * part (eVal (fc.map w) j)|
          ≤ Cη * ∑ j : Fin 3, |chartRotMat Q j i * part (eVal (fc.map w) j)| :=
            mul_le_mul (hCη w) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hCη_nn
        _ ≤ Cη * ∑ _j : Fin 3, ‖eVal (fc.map w)‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              calc |chartRotMat Q j i| * |part (eVal (fc.map w) j)|
                  ≤ 1 * ‖eVal (fc.map w) j‖ :=
                    mul_le_mul (abs_chartRotMat_le_one Q j i) (hpart_abs _) (abs_nonneg _)
                      zero_le_one
                _ ≤ ‖eVal (fc.map w)‖ := by rw [one_mul]; exact PiLp.norm_apply_le _ j) hCη_nn
        _ = (3 * Cη) * ‖eVal (fc.map w)‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat]; ring
    · have hwK : w ∉ K := fun hm ↦ hw (closedBall_subset_ball hr₁₂ hm)
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
      simp [hη0 w hwK]
  have hdom : eLpNorm (W1p.value (u - uΦ) : Half3 → ℝ) pq (volume.restrict (H : Set Half3)) ≤
      ENNReal.ofReal (3 * Cη) * eLpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) :=
    calc eLpNorm (W1p.value (u - uΦ) : Half3 → ℝ) pq (volume.restrict (H : Set Half3))
        ≤ eLpNorm (B.indicator fun y ↦ (3 * Cη) * ‖eVal (fc.map y)‖) pq
            (volume.restrict (H : Set Half3)) :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hae
      _ = eLpNorm (fun y ↦ (3 * Cη) * ‖eVal (fc.map y)‖) pq (volume.restrict (B ∩ halfSpaceSet)) :=
          by rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet, hrestrict_eq]
      _ = ENNReal.ofReal (3 * Cη) * eLpNorm ((fun x ↦ ‖eVal x‖) ∘ fc.map) pq
            (volume.restrict (B ∩ halfSpaceSet)) := by
          rw [show (fun y ↦ (3 * Cη) * ‖eVal (fc.map y)‖) =
              (3 * Cη) • ((fun x ↦ ‖eVal x‖) ∘ fc.map) from rfl,
            eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      _ ≤ ENNReal.ofReal (3 * Cη) * eLpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) :=
          mul_le_mul_of_nonneg_left hmp_sub zero_le
  calc (eLpNorm (W1p.value (u - uΦ) : Half3 → ℝ) pq (volume.restrict (H : Set Half3))).toReal
      ≤ (ENNReal.ofReal (3 * Cη) * eLpNorm eVal pq
          (volume.restrict (truncatedDomain Ω R_tr))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top heVal_mem.eLpNorm_lt_top.ne)
          hdom
    _ = (3 * Cη) * lpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

/-- Gradient `L^q` error bound between the pulled-back cutoff velocity and a smooth approximant. -/
private lemma norm_gradient_sub_pullback_le {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {pq : ℝ≥0∞} [Fact (1 ≤ pq)] {r₁ r₂ R₀ R_tr Cη Cgr : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    (hR₀_le : R₀ ≤ R_tr) (hCη_nn : 0 ≤ Cη) (hCgr_nn : 0 ≤ Cgr)
    {η : Half3 → ℝ} (hη0 : ∀ w ∉ closedBall (0 : Half3) r₁, η w = 0)
    (hgr0 : ∀ w ∉ closedBall (0 : Half3) r₁, ∇ η w = 0)
    (hCη : ∀ w, ‖η w‖ ≤ Cη) (hCgr : ∀ w, ‖∇ η w‖ ≤ Cgr)
    {ψ : Euclid3 → ℝ} (hψ_one : ∀ x ∈ ball (0 : Euclid3) R₀, ψ x = 1)
    (hψ_pd0 : ∀ (k : Fin 3) (x : Euclid3), x ∈ ball (0 : Euclid3) R₀ → partialDerivReal k ψ x = 0)
    (hmap_ball : ∀ w ∈ ball (0 : Half3) r₂, fc.map w ∈ ball (0 : Euclid3) R₀)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {Φ : Euclid3 → Vec3C} (isIm : Bool) (i : Fin 3)
    (heVal_mem : MemLp (fun x ↦ (ψ x : ℂ) • v x - Φ x) pq
      (volume.restrict (truncatedDomain Ω R_tr)))
    (heGrad_mem : MemLp (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
          classicalGradVec3C Φ x p) pq (volume.restrict (truncatedDomain Ω R_tr)))
    {u uΦ : W1p (volume : Measure Half3) (normalHalfSpace 0) pq}
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (ball (0 : Half3) r₂).indicator (fun w ↦
        η w • (∑ b : Fin 3, (if isIm then Complex.im else Complex.re)
            (rotJacGrad fc Q Dv w i b) • half3Basis b) +
          (if isIm then Complex.im else Complex.re) (rotVel fc Q v w i) • ∇ η w))
    (huΦ_grad : W1p.gradient uΦ =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (fun w ↦ η w • (∑ b : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m b w *
          (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
            (if isIm then Complex.im else Complex.re)
              (classicalGradVec3C Φ (fc.map w) (j, k)))) • half3Basis b) +
        (∑ j : Fin 3, chartRotMat Q j i *
          (if isIm then Complex.im else Complex.re) (Φ (fc.map w) j)) • ∇ η w)) :
    ‖W1p.gradient (u - uΦ)‖ ≤
      (3 * Cgr) * lpNorm (fun x ↦ (ψ x : ℂ) • v x - Φ x) pq
          (volume.restrict (truncatedDomain Ω R_tr)) +
        81 * Cη * fc.derivBound * lpNorm (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
            classicalGradVec3C Φ x p) pq (volume.restrict (truncatedDomain Ω R_tr)) := by
  let part : ℂ → ℝ := if isIm then Complex.im else Complex.re
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  let B : Set Half3 := ball (0 : Half3) r₂
  let K : Set Half3 := closedBall (0 : Half3) r₁
  let eVal : Euclid3 → Vec3C := fun x ↦ (ψ x : ℂ) • v x - Φ x
  let eGrad : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p - classicalGradVec3C Φ x p
  have hpart_abs (z : ℂ) : |part z| ≤ ‖z‖ := by
    cases isIm
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  have hpart_rotVel (w : Half3) :
      part (rotVel fc Q v w i) = ∑ j : Fin 3, chartRotMat Q j i * part (v (fc.map w) j) := by
    cases isIm <;> simp [part]
  have hpart_rotJacGrad (w : Half3) (b : Fin 3) :
      part (rotJacGrad fc Q Dv w i b) = ∑ m : Fin 3, chartJacEntry fc Q m b w *
        ∑ j : Fin 3, ∑ k : Fin 3,
          chartRotMat Q j i * chartRotMat Q k m * part (Dv (fc.map w) (j, k)) := by
    cases isIm <;> simp [part]
  have hrestrict_eq : (volume.restrict (H : Set Half3)).restrict B =
      volume.restrict (B ∩ halfSpaceSet) := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet, halfSpaceSet_eq_normalHalfSpace]
  have hmp_sub (F : Type) [NormedAddCommGroup F] (f : Euclid3 → F)
      (hf : MemLp f pq (volume.restrict (truncatedDomain Ω R_tr))) :
      eLpNorm (f ∘ fc.map) pq (volume.restrict (B ∩ halfSpaceSet)) ≤
        eLpNorm f pq (volume.restrict (truncatedDomain Ω R_tr)) := by
    have hsub : Ω ∩ fc.map '' B ⊆ truncatedDomain Ω R_tr := fun x hx ↦ by
      obtain ⟨hxΩ, w, hwB, rfl⟩ := hx
      exact mem_truncatedDomain.2 ⟨hxΩ,
        mem_ball_zero_iff.1 (ball_subset_ball hR₀_le (hmap_ball w hwB))⟩
    have hmp : MeasurePreserving fc.map (volume.restrict (B ∩ halfSpaceSet))
        (volume.restrict (Ω ∩ fc.map '' B)) := by
      rw [← preimage_inter_chartMap_ball fc hr₂]
      exact fc.mp.restrict_preimage_emb fc.map.toMeasurableEquiv.measurableEmbedding _
    rw [eLpNorm_comp_measurePreserving (hf.mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable hmp]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  rw [Lp.norm_def]
  have hae : ∀ᵐ w ∂(volume.restrict (H : Set Half3)),
      ‖(W1p.gradient (u - uΦ) : Half3 → Half3) w‖ ≤
        B.indicator (fun y ↦ (3 * Cgr) * ‖eVal (fc.map y)‖ +
          (81 * Cη * fc.derivBound) * ‖eGrad (fc.map y)‖) w := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient uΦ), hu_grad, huΦ_grad]
      with w hsub hg1 hg2
    have hg_sub : (W1p.gradient (u - uΦ) : Half3 → Half3) w =
        (W1p.gradient u : Half3 → Half3) w - (W1p.gradient uΦ : Half3 → Half3) w := by
      rw [W1p.gradient_sub]; exact hsub
    rw [hg_sub, hg1, hg2]
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      have hψ1 : ψ (fc.map w) = 1 := hψ_one _ (hmap_ball w hw)
      have hψ0 (k : Fin 3) : partialDerivReal k ψ (fc.map w) = 0 := hψ_pd0 k _ (hmap_ball w hw)
      have hv_diff : part (rotVel fc Q v w i) -
          ∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map w) j) =
          ∑ j : Fin 3, chartRotMat Q j i * part (eVal (fc.map w) j) := by
        rw [hpart_rotVel]
        simp only [eVal, PiLp.sub_apply, hψ1, Complex.ofReal_one, one_smul]
        cases isIm <;> simp [part, Finset.sum_sub_distrib, mul_sub]
      have hg_diff (b : Fin 3) : part (rotJacGrad fc Q Dv w i b) -
          ∑ m : Fin 3, chartJacEntry fc Q m b w *
            (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
              part (classicalGradVec3C Φ (fc.map w) (j, k))) =
          ∑ m : Fin 3, chartJacEntry fc Q m b w *
            (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
              part (eGrad (fc.map w) (j, k))) := by
        rw [hpart_rotJacGrad]
        simp only [eGrad, hψ1, hψ0, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_add,
          one_mul]
        cases isIm <;> simp [part, Finset.sum_sub_distrib, mul_sub]
      have hsplit_g :
          (η w • (∑ b : Fin 3, part (rotJacGrad fc Q Dv w i b) • half3Basis b) +
              part (rotVel fc Q v w i) • ∇ η w) -
            (η w • (∑ b : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m b w *
                (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
                  part (classicalGradVec3C Φ (fc.map w) (j, k)))) • half3Basis b) +
              (∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map w) j)) • ∇ η w) =
          (∑ j : Fin 3, chartRotMat Q j i * part (eVal (fc.map w) j)) • ∇ η w +
            η w • ∑ b : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m b w *
              (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
                part (eGrad (fc.map w) (j, k)))) • half3Basis b := by
        rw [add_sub_add_comm, add_comm, ← sub_smul, hv_diff, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 2; refine Finset.sum_congr rfl fun b _ ↦ by rw [← sub_smul, hg_diff b]
      rw [hsplit_g]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        calc |∑ j : Fin 3, chartRotMat Q j i * part (eVal (fc.map w) j)| * ‖∇ η w‖
            ≤ (∑ j : Fin 3, |chartRotMat Q j i * part (eVal (fc.map w) j)|) * Cgr :=
              mul_le_mul (Finset.abs_sum_le_sum_abs _ _) (hCgr w) (norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          _ ≤ (∑ _j : Fin 3, ‖eVal (fc.map w)‖) * Cgr :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                calc |chartRotMat Q j i| * |part (eVal (fc.map w) j)|
                    ≤ 1 * ‖eVal (fc.map w) j‖ :=
                      mul_le_mul (abs_chartRotMat_le_one Q j i) (hpart_abs _) (abs_nonneg _)
                        zero_le_one
                  _ ≤ ‖eVal (fc.map w)‖ := by rw [one_mul]; exact PiLp.norm_apply_le _ j) hCgr_nn
          _ = (3 * Cgr) * ‖eVal (fc.map w)‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_ofNat]; ring
      · rw [norm_smul, Real.norm_eq_abs]
        have hterm : ‖∑ b : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m b w *
              (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
                part (eGrad (fc.map w) (j, k)))) • half3Basis b‖ ≤
            81 * fc.derivBound * ‖eGrad (fc.map w)‖ := by
          have hk_bd (j k m : Fin 3) :
              |chartRotMat Q j i * chartRotMat Q k m * part (eGrad (fc.map w) (j, k))| ≤
                ‖eGrad (fc.map w)‖ := by
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (abs_chartRotMat_le_one Q j i) (abs_chartRotMat_le_one Q k m)
              (abs_nonneg _) zero_le_one
            have h2 := mul_le_mul h1
              ((hpart_abs (eGrad (fc.map w) (j, k))).trans (PiLp.norm_apply_le _ (j, k)))
              (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
            simpa only [one_mul] using h2
          have hj_bd (m : Fin 3) : |∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i *
              chartRotMat Q k m * part (eGrad (fc.map w) (j, k))| ≤ 9 * ‖eGrad (fc.map w)‖ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine (Finset.sum_le_card_nsmul Finset.univ _ (3 * ‖eGrad (fc.map w)‖) fun j _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_eq (by norm_num; ring)
            exact (Finset.sum_le_card_nsmul Finset.univ _ ‖eGrad (fc.map w)‖
              fun k _ ↦ hk_bd j k m).trans_eq (by norm_num)
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_card_nsmul Finset.univ _ (27 * fc.derivBound * ‖eGrad (fc.map w)‖)
            fun b _ ↦ ?_).trans_eq (by norm_num; ring)
          rw [norm_smul, norm_half3Basis, mul_one, Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_card_nsmul Finset.univ _ (fc.derivBound * (9 * ‖eGrad (fc.map w)‖))
            fun m _ ↦ ?_).trans_eq (by norm_num; ring)
          rw [abs_mul]
          exact mul_le_mul (abs_chartJacEntry_le fc Q m b w) (hj_bd m)
            (abs_nonneg _) fc.derivBound_nonneg
        calc |η w| * ‖_‖ ≤ Cη * (81 * fc.derivBound * ‖eGrad (fc.map w)‖) :=
              mul_le_mul (hCη w) hterm (norm_nonneg _) hCη_nn
          _ = (81 * Cη * fc.derivBound) * ‖eGrad (fc.map w)‖ := by ring
    · have hwK : w ∉ K := fun hm ↦ hw (closedBall_subset_ball hr₁₂ hm)
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
      simp [hη0 w hwK, hgr0 w hwK]
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hdom : eLpNorm (W1p.gradient (u - uΦ) : Half3 → Half3) pq (volume.restrict (H : Set Half3)) ≤
      ENNReal.ofReal (3 * Cgr) * eLpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) +
        ENNReal.ofReal (81 * Cη * fc.derivBound) * eLpNorm eGrad pq
          (volume.restrict (truncatedDomain Ω R_tr)) := by
    have h1 : eLpNorm (W1p.gradient (u - uΦ) : Half3 → Half3) pq (volume.restrict (H : Set Half3)) ≤
        eLpNorm (fun y ↦ (3 * Cgr) * ‖(eVal ∘ fc.map) y‖ +
          (81 * Cη * fc.derivBound) * ‖(eGrad ∘ fc.map) y‖) pq
          (volume.restrict (B ∩ halfSpaceSet)) :=
      (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hae).trans_eq (by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet, hrestrict_eq]; rfl)
    have hadd : eLpNorm (fun y ↦ (3 * Cgr) * ‖(eVal ∘ fc.map) y‖ +
          (81 * Cη * fc.derivBound) * ‖(eGrad ∘ fc.map) y‖) pq
          (volume.restrict (B ∩ halfSpaceSet)) ≤
        eLpNorm (fun y ↦ (3 * Cgr) * ‖(eVal ∘ fc.map) y‖) pq
            (volume.restrict (B ∩ halfSpaceSet)) +
          eLpNorm (fun y ↦ (81 * Cη * fc.derivBound) * ‖(eGrad ∘ fc.map) y‖) pq
            (volume.restrict (B ∩ halfSpaceSet)) :=
      eLpNorm_add_le (Fact.out : 1 ≤ pq)
    refine h1.trans (hadd.trans (add_le_add ?_ ?_))
    · rw [show (fun y ↦ (3 * Cgr) * ‖(eVal ∘ fc.map) y‖) =
          (3 * Cgr) • ((fun x ↦ ‖eVal x‖) ∘ fc.map) from rfl,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      exact mul_le_mul_of_nonneg_left ((hmp_sub ℝ (fun x ↦ ‖eVal x‖) heVal_mem.norm).trans_eq
        (eLpNorm_norm eVal heVal_mem.aestronglyMeasurable)) zero_le
    · rw [show (fun y ↦ (81 * Cη * fc.derivBound) * ‖(eGrad ∘ fc.map) y‖) =
          (81 * Cη * fc.derivBound) • ((fun x ↦ ‖eGrad x‖) ∘ fc.map) from rfl,
        eLpNorm_const_smul,
        Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (by norm_num) hCη_nn) fc.derivBound_nonneg)]
      exact mul_le_mul_of_nonneg_left ((hmp_sub ℝ (fun x ↦ ‖eGrad x‖) heGrad_mem.norm).trans_eq
        (eLpNorm_norm eGrad heGrad_mem.aestronglyMeasurable)) zero_le
  have hfin_rhs : ENNReal.ofReal (3 * Cgr) * eLpNorm eVal pq
        (volume.restrict (truncatedDomain Ω R_tr)) +
      ENNReal.ofReal (81 * Cη * fc.derivBound) * eLpNorm eGrad pq
        (volume.restrict (truncatedDomain Ω R_tr)) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top heVal_mem.eLpNorm_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top heGrad_mem.eLpNorm_lt_top.ne⟩
  calc (eLpNorm (W1p.gradient (u - uΦ) : Half3 → Half3) pq (volume.restrict (H : Set Half3))).toReal
      ≤ (ENNReal.ofReal (3 * Cgr) * eLpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) +
          ENNReal.ofReal (81 * Cη * fc.derivBound) * eLpNorm eGrad pq
            (volume.restrict (truncatedDomain Ω R_tr))).toReal :=
        ENNReal.toReal_mono hfin_rhs hdom
    _ = (3 * Cgr) * lpNorm eVal pq (volume.restrict (truncatedDomain Ω R_tr)) +
          81 * Cη * fc.derivBound * lpNorm eGrad pq (volume.restrict (truncatedDomain Ω R_tr)) := by
        rw [ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top heVal_mem.eLpNorm_lt_top.ne)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top heGrad_mem.eLpNorm_lt_top.ne),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hCη_nn)
            fc.derivBound_nonneg)]
        rfl

/-- Pull back a smooth compactly supported test vector field `Φ` on `truncatedDomain Ω R_tr` into
an element of `w1p0Submodule volume (normalHalfSpace 0) pq` with explicit value and gradient. -/
private lemma exists_w1p0_pullback_test {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {pq : ℝ≥0∞} [Fact (1 ≤ pq)] (hqt : pq ≠ (∞ : ℝ≥0∞))
    {r₁ r₂ R_tr : ℝ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn (truncatedDomain Ω R_tr) Φ)
    (isIm : Bool) (i : Fin 3) :
    ∃ uΦ : W1p (volume : Measure Half3) (normalHalfSpace 0) pq,
      uΦ ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) pq ∧
      W1p.value uΦ =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        (fun w ↦ η w * ∑ j : Fin 3, chartRotMat Q j i *
          (if isIm then Complex.im else Complex.re) (Φ (fc.map w) j)) ∧
      W1p.gradient uΦ =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        (fun w ↦ η w • (∑ b : Fin 3, (∑ m : Fin 3, chartJacEntry fc Q m b w *
            (∑ j : Fin 3, ∑ k : Fin 3, chartRotMat Q j i * chartRotMat Q k m *
              (if isIm then Complex.im else Complex.re)
                (classicalGradVec3C Φ (fc.map w) (j, k)))) • half3Basis b) +
          (∑ j : Fin 3, chartRotMat Q j i *
            (if isIm then Complex.im else Complex.re) (Φ (fc.map w) j)) • ∇ η w) := by
  let part : ℂ → ℝ := if isIm then Complex.im else Complex.re
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  set K : Set Half3 := closedBall (0 : Half3) r₁
  have hK : IsCompact K := isCompact_closedBall 0 r₁
  have hη0 : ∀ w ∉ K, η w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hη_supp hm)
  let φVal : Half3 → ℝ := fun w ↦ η w * ∑ j : Fin 3, chartRotMat Q j i * part (Φ (fc.map w) j)
  have hφ_cd : ContDiff ℝ 1 φVal := by
    refine (hη_cd.of_le (by simp)).mul (ContDiff.sum fun j _ ↦ contDiff_const.mul ?_)
    have hj_cd : ContDiff ℝ 1 (fun x ↦ part (Φ x j)) := by
      cases isIm
      · exact ((hΦ j).1.2.1.of_le (by simp))
      · exact ((hΦ j).2.2.1.of_le (by simp))
    exact hj_cd.comp fc.contDiff_map
  let S : Set Euclid3 := ⋃ j : Fin 3, tsupport (fun x ↦ part (Φ x j))
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _
  have hS_sub : S ⊆ Ω := iUnion_subset fun j ↦ by
    cases isIm
    · exact (hΦ j).1.2.2.trans (truncatedDomain_subset Ω R_tr)
    · exact (hΦ j).2.2.2.trans (truncatedDomain_subset Ω R_tr)
  let Kn : Set Half3 := K ∩ fc.map ⁻¹' S
  have hKn_c : IsCompact Kn := hK.inter_right (hS_closed.preimage fc.map.continuous)
  have hKn_H : Kn ⊆ (H : Set Half3) := fun w hw ↦ (mem_normalHalfSpace (E := Euclid2) 0 w).2
    ((fc.mem_iff w (closedBall_subset_ball (hr₁₂.trans_le hr₂) hw.1)).1 (hS_sub hw.2))
  have hKn0 : ∀ w ∉ Kn, φVal w = 0 := fun w hw ↦ by
    by_cases hwK : w ∈ K
    · have hwS : fc.map w ∉ S := fun h ↦ hw ⟨hwK, h⟩
      have h0 : ∀ j : Fin 3, part (Φ (fc.map w) j) = 0 := fun j ↦
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ part (Φ x j))
          fun hm ↦ hwS (mem_iUnion.2 ⟨j, hm⟩)
      simp [φVal, h0]
    · simp [φVal, hη0 w hwK]
  have hcs_v : HasCompactSupport φVal :=
    HasCompactSupport.of_support_subset_isCompact hKn_c fun w hw ↦ by_contra fun h ↦ hw (hKn0 w h)
  have hcs_g : HasCompactSupport (∇ φVal) :=
    HasCompactSupport.of_support_subset_isCompact hKn_c fun w hw ↦ by
      by_contra hnot
      have hev : φVal =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := Filter.eventually_iff_exists_mem.2
        ⟨Knᶜ, hKn_c.isClosed.isOpen_compl.mem_nhds hnot, hKn0⟩
      exact hw (ext_inner_right ℝ fun y ↦ by
        rw [inner_gradient_left, hev.fderiv_eq, fderiv_const_apply, zero_apply, inner_zero_left])
  have hgr_cont : Continuous (∇ φVal) :=
    (InnerProductSpace.toDual ℝ Half3).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
  have hv_mem : MemLp φVal pq (volume.restrict (H : Set Half3)) :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hcs_v).restrict _
  have hg_mem : MemLp (∇ φVal) pq (volume.restrict (H : Set Half3)) :=
    (hgr_cont.memLp_of_hasCompactSupport hcs_g).restrict _
  have hwk : HasWeakFDerivOn volume H (hv_mem.toLp φVal)
      (fun w ↦ innerSL ℝ (hg_mem.toLp (∇ φVal) w)) :=
    ((hasWeakFDerivOn_gradient_of_contDiffOn hφ_cd.contDiffOn).congr_ae
      hv_mem.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem.coeFn_toLp.mono fun _ hw ↦ congrArg (innerSL ℝ) hw.symm)
  let uΦ : W1p (volume : Measure Half3) H pq := W1p.mk (hv_mem.toLp φVal) (hg_mem.toLp (∇ φVal)) hwk
  have huΦ_val : W1p.value uΦ =ᵐ[volume.restrict (H : Set Half3)] φVal := by
    have h1 : W1p.value uΦ = hv_mem.toLp φVal := W1p.value_mk _ _ hwk
    rw [h1]; exact hv_mem.coeFn_toLp
  have huΦ_grad : W1p.gradient uΦ =ᵐ[volume.restrict (H : Set Half3)] ∇ φVal := by
    have h1 : W1p.gradient uΦ = hg_mem.toLp (∇ φVal) := W1p.gradient_mk _ _ hwk
    rw [h1]; exact hg_mem.coeFn_toLp
  refine ⟨uΦ, W1p.mem_w1p0Submodule_of_isCompact hqt hKn_c hKn_H ?_, huΦ_val,
    huΦ_grad.mono fun w hw ↦ hw.trans (grad_pullback_test_fun fc Q hη_cd hΦ isIm i w)⟩
  filter_upwards [huΦ_val] with w hw hwK
  rw [hw, hKn0 w hwK]

/-- Existence of a smooth compactly supported bump function `ψ` equal to `1` on the chart image
of `ball 0 r₂`, supported inside `ball 0 R_tr`. -/
private lemma exists_chart_image_bump {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (r₂ : ℝ) :
    ∃ (R₀ R_tr : ℝ) (ψ : Euclid3 → ℝ),
      0 < R_tr ∧ R₀ ≤ R_tr ∧
      (∀ w ∈ ball (0 : Half3) r₂, fc.map w ∈ ball (0 : Euclid3) R₀) ∧
      IsSmoothCompactSupportedOn (ball (0 : Euclid3) R_tr) ψ ∧
      (∀ x ∈ ball (0 : Euclid3) R₀, ψ x = 1) ∧
      (∀ (k : Fin 3) (x : Euclid3), x ∈ ball (0 : Euclid3) R₀ → partialDerivReal k ψ x = 0) := by
  obtain ⟨R₀_raw, hR₀_raw⟩ :=
    ((isCompact_closedBall (0 : Half3) r₂).image fc.map.continuous).isBounded.subset_ball 0
  have hR₀_pos : 0 < max 1 R₀_raw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let bump : ContDiffBump (0 : Euclid3) :=
    ⟨max 1 R₀_raw, (3 / 2 : ℝ) * max 1 R₀_raw, hR₀_pos, by linarith⟩
  refine ⟨max 1 R₀_raw, 2 * max 1 R₀_raw, bump, by linarith, by linarith,
    fun w hw ↦ ball_subset_ball (le_max_right _ _) (hR₀_raw ⟨w, ball_subset_closedBall hw, rfl⟩),
    ⟨bump.hasCompactSupport, bump.contDiff, bump.tsupport_eq.subset.trans
      (closedBall_subset_ball (by change (3 / 2 : ℝ) * max 1 R₀_raw < 2 * max 1 R₀_raw; linarith))⟩,
    fun x hx ↦ bump.one_of_mem_closedBall (ball_subset_closedBall hx), fun k x hx ↦ ?_⟩
  have hev : (bump : Euclid3 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.eventually_iff_exists_mem.2
    ⟨ball (0 : Euclid3) (max 1 R₀_raw), isOpen_ball.mem_nhds hx,
      fun y hy ↦ bump.one_of_mem_closedBall (ball_subset_closedBall hy)⟩
  rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply (1 : ℝ), zero_apply]

/-- A point `u` in a normed space lies in a closed submodule `S` if it admits approximants in `S`
with error bounded by a sequence tending to `0`. -/
private lemma mem_closed_submodule_of_approx_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Submodule ℝ X} (hS : IsClosed (S : Set X)) {u : X}
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hstep : ∀ n : ℕ, ∃ y : X, y ∈ S ∧ ‖u - y‖ ≤ f n) : u ∈ S := by
  choose ySeq hy_mem hy_bd using hstep
  have hnorm : Tendsto (fun n ↦ ‖u - ySeq n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hy_bd hf
  have hlim : Tendsto ySeq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using hnorm
  exact hS.mem_of_tendsto hlim (Eventually.of_forall hy_mem)

/-- Single-step `W^{1,q}_0(H)` approximation bound for a fixed smooth compactly supported test
field `Φ` on `truncatedDomain Ω R_tr`. -/
private lemma exists_w1p0_approx_step {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {r₁ r₂ R₀ R_tr Cη Cgr : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius) (hR₀_le : R₀ ≤ R_tr)
    (hCη_nn : 0 ≤ Cη) (hCgr_nn : 0 ≤ Cgr)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    (hη0 : ∀ w ∉ closedBall (0 : Half3) r₁, η w = 0)
    (hgr0 : ∀ w ∉ closedBall (0 : Half3) r₁, ∇ η w = 0)
    (hCη : ∀ w, ‖η w‖ ≤ Cη) (hCgr : ∀ w, ‖∇ η w‖ ≤ Cgr)
    {ψ : Euclid3 → ℝ} (hψ_supp : IsSmoothCompactSupportedOn (ball (0 : Euclid3) R_tr) ψ)
    (hψ_one : ∀ x ∈ ball (0 : Euclid3) R₀, ψ x = 1)
    (hψ_pd0 : ∀ (k : Fin 3) (x : Euclid3), x ∈ ball (0 : Euclid3) R₀ → partialDerivReal k ψ x = 0)
    (hmap_ball : ∀ w ∈ ball (0 : Half3) r₂, fc.map w ∈ ball (0 : Euclid3) R₀)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv_tr : MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R_tr)))
    (hDv_tr : MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R_tr)))
    {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn (truncatedDomain Ω R_tr) Φ)
    (isIm : Bool) (i : Fin 3)
    {u : W1p (volume : Measure Half3) (normalHalfSpace 0) (ENNReal.ofReal q)}
    (hu_val : W1p.value u =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (ball (0 : Half3) r₂).indicator
        (fun w ↦ η w • (if isIm then Complex.im else Complex.re) (rotVel fc Q v w i)))
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (ball (0 : Half3) r₂).indicator (fun w ↦
        η w • (∑ b : Fin 3, (if isIm then Complex.im else Complex.re)
            (rotJacGrad fc Q Dv w i b) • half3Basis b) +
          (if isIm then Complex.im else Complex.re) (rotVel fc Q v w i) • ∇ η w)) :
    ∃ uΦ : W1p (volume : Measure Half3) (normalHalfSpace 0) (ENNReal.ofReal q),
      uΦ ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) (ENNReal.ofReal q) ∧
      ‖u - uΦ‖ ≤ max (3 * Cη + 3 * Cgr) (81 * Cη * fc.derivBound) *
        sobolevW1qNormOn q (truncatedDomain Ω R_tr)
          (fun x ↦ (ψ x : ℂ) • v x - Φ x)
          (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
              classicalGradVec3C Φ x p) := by
  obtain ⟨uΦ, huΦ_mem, huΦ_val, huΦ_grad⟩ :=
    exists_w1p0_pullback_test fc Q (pq := ENNReal.ofReal q) ENNReal.ofReal_ne_top hr₁₂ hr₂ hη_cd
      hη_supp hΦ isIm i
  obtain ⟨heVal_m, heGrad_m⟩ := memLp_eVal_eGrad_truncatedDomain hψ_supp hv_tr hDv_tr hΦ
  have hval_le := norm_value_sub_pullback_le fc Q hr₁₂ hr₂ hR₀_le hCη_nn hη0 hCη hψ_one
    hmap_ball isIm i heVal_m hu_val huΦ_val
  have hgrad_le := norm_gradient_sub_pullback_le fc Q hr₁₂ hr₂ hR₀_le hCη_nn hCgr_nn hη0 hgr0
    hCη hCgr hψ_one hψ_pd0 hmap_ball isIm i heVal_m heGrad_m hu_grad huΦ_grad
  refine ⟨uΦ, huΦ_mem, (W1p.norm_le_norm_value_add_norm_gradient (u - uΦ)).trans ?_⟩
  rw [sobolevW1qNormOn_def, mul_add]
  have h1 : ‖W1p.value (u - uΦ)‖ + ‖W1p.gradient (u - uΦ)‖ ≤
      (3 * Cη + 3 * Cgr) * lpNorm (fun x ↦ (ψ x : ℂ) • v x - Φ x) (ENNReal.ofReal q)
          (volume.restrict (truncatedDomain Ω R_tr)) +
        81 * Cη * fc.derivBound * lpNorm (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x p -
            classicalGradVec3C Φ x p) (ENNReal.ofReal q)
          (volume.restrict (truncatedDomain Ω R_tr)) :=
    (add_le_add hval_le hgrad_le).trans_eq (by rw [← add_assoc, ← add_mul])
  exact h1.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg))

/-- Transfer `HasZeroDirichletTraceOn` of `(v, Dv)` to `Wkp.firstOrder 1 w ∈ w1p0Submodule`
for the pulled-back cutoff velocity component (real or imaginary part). -/
private lemma mem_w1p0Submodule_pullback_vel {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    {q : ℝ} (_hq1 : 1 < q) {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (isIm : Bool) (i : Fin 3) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : W1p (volume : Measure Half3) (normalHalfSpace 0) (ENNReal.ofReal q)}
    (hu_val : W1p.value u =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (ball (0 : Half3) r₂).indicator
        (fun w ↦ η w • (if isIm then Complex.im else Complex.re) (rotVel fc Q v w i)))
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
      (ball (0 : Half3) r₂).indicator (fun w ↦
        η w • (∑ b : Fin 3, (if isIm then Complex.im else Complex.re)
            (rotJacGrad fc Q Dv w i b) • half3Basis b) +
          (if isIm then Complex.im else Complex.re) (rotVel fc Q v w i) • ∇ η w)) :
    u ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) (ENNReal.ofReal q) := by
  obtain ⟨R₀, R_tr, ψ, hRtr_pos, hR₀_le, hmap_ball, hψ_supp, hψ_one, hψ_pd0⟩ :=
    exists_chart_image_bump fc r₂
  obtain ⟨hv_tr, hDv_tr, happrox⟩ := htrace R_tr hRtr_pos
  obtain ⟨Φseq, hΦ, htend⟩ := happrox ψ hψ_supp
  have hK : IsCompact (closedBall (0 : Half3) r₁) := isCompact_closedBall 0 r₁
  have hη0 : ∀ w ∉ closedBall (0 : Half3) r₁, η w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hw (hη_supp hm)
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Half3).symm.contDiff.comp (hη_cd.fderiv_right (by simp))
  have hgr0 : ∀ w ∉ closedBall (0 : Half3) r₁, ∇ η w = 0 := fun w hw ↦
    ext_inner_right ℝ fun y ↦ by
      rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ fun hm ↦ hw (hη_supp hm), zero_apply,
        inner_zero_left]
  obtain ⟨Cη, hCη⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
    by_contra fun h ↦ hw (hη0 w h)).exists_bound_of_continuous hη_cd.continuous
  obtain ⟨Cgr, hCgr⟩ := (HasCompactSupport.of_support_subset_isCompact hK fun w hw ↦
    by_contra fun h ↦ hw (hgr0 w h)).exists_bound_of_continuous hgradη_cd.continuous
  have hCη_nn : 0 ≤ Cη := le_trans (norm_nonneg _) (hCη 0)
  have hCgr_nn : 0 ≤ Cgr := le_trans (norm_nonneg _) (hCgr 0)
  exact mem_closed_submodule_of_approx_bound
    (w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) (ENNReal.ofReal q)).isClosed
    (by simpa only [mul_zero] using
      htend.const_mul (max (3 * Cη + 3 * Cgr) (81 * Cη * fc.derivBound)))
    fun n ↦ exists_w1p0_approx_step fc Q hr₁₂ hr₂ hR₀_le hCη_nn hCgr_nn hη_cd hη_supp hη0 hgr0
      hCη hCgr hψ_supp hψ_one hψ_pd0 hmap_ball hv_tr hDv_tr (hΦ n) isIm i hu_val hu_grad

/-- Real or imaginary component construction for `boundary_cutoff_vel_field`. -/
private lemma boundary_cutoff_vel_part {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    {q : ℝ} (hq1 : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hvq : MemLp v (ENNReal.ofReal q) (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂)))
    (hDvq : MemLp Dv (ENNReal.ofReal q) (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂)))
    (hD2vq : MemLp D2v (ENNReal.ofReal q)
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂)))
    (isIm : Bool) (i : Fin 3) :
    let B : Set Half3 := ball (0 : Half3) r₂
    let pq : ℝ≥0∞ := ENNReal.ofReal q
    let part : ℂ → ℝ := if isIm then Complex.im else Complex.re
    let gFlat : Half3 → Half3 := fun w ↦
      ∑ b : Fin 3, part (rotJacGrad fc Q Dv w i b) • half3Basis b
    let HMat : Half3 → Fin 3 → Fin 3 → ℝ := fun w a b ↦
      ∑ m : Fin 3, ∑ n : Fin 3,
        chartJacEntry fc Q m b w * chartJacEntry fc Q n a w * part (rotHess fc Q D2v w i m n) +
        part (rotJacLineDeriv fc Q Dv w i a b)
    ∃ w : Wkp (volume : Measure Half3) (normalHalfSpace 0) pq 2,
      Wkp.firstOrder 1 w ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) pq ∧
      Wkp.iteratedGradient 1 w =ᵐ[
          volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)]
        B.indicator (fun y ↦
          (η y • half3MatCLM (HMat y) + (fderiv ℝ η y).smulRight (gFlat y)) +
            (part (rotVel fc Q v y i) • fderiv ℝ (∇ η) y +
              (innerSL ℝ (gFlat y)).smulRight (∇ η y))) ∧
      (∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ closedBall (0 : Half3) r₁ →
        Wkp.value 2 w y = 0) := by
  intro B pq part gFlat HMat
  set S : Set Half3 := B ∩ halfSpaceSet
  have hmul_J {m a : Fin 3} {f : Half3 → ℝ} (hf : MemLp f pq (volume.restrict S)) :
      MemLp (fun w ↦ chartJacEntry fc Q m a w * f w) pq (volume.restrict S) :=
    (hf.norm.const_mul fc.derivBound).mono'
      ((lipschitzWith_chartJacEntry hL_fwd m a).continuous.aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_chartJacEntry_le fc Q m a w) (norm_nonneg _))
  have hmul_ld {m a b : Fin 3} {f : Half3 → ℝ} (hf : MemLp f pq (volume.restrict S)) :
      MemLp (fun w ↦ lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) * f w) pq
        (volume.restrict S) := by
    have hld : MemLp (fun w ↦ lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a)) ⊤
        (volume.restrict S) :=
      ((lipschitzWith_chartJacEntry hL_fwd m b).memLp_lineDeriv (half3Basis a)).restrict S
    simpa only [Pi.mul_def, smul_eq_mul] using hld.smul (r := pq) hf
  have hsmul_clm (c : Half3 →L[ℝ] Half3) {f : Half3 → ℝ}
      (hf : MemLp f pq (volume.restrict S)) :
      MemLp (fun w ↦ f w • c) pq (volume.restrict S) :=
    (hf.norm.const_mul ‖c‖).mono' (hf.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun w ↦ by rw [norm_smul, mul_comm])
  have hv_p (j : Fin 3) : MemLp (fun w ↦ part (v (fc.map w) j)) pq (volume.restrict S) := by
    cases isIm
    · exact (memLp_real_comp_chartMap fc hr₂ hvq j).1
    · exact (memLp_real_comp_chartMap fc hr₂ hvq j).2
  have hDv_p (j k : Fin 3) :
      MemLp (fun w ↦ part (Dv (fc.map w) (j, k))) pq (volume.restrict S) := by
    cases isIm
    · exact (memLp_real_comp_chartMap fc hr₂ hDvq (j, k)).1
    · exact (memLp_real_comp_chartMap fc hr₂ hDvq (j, k)).2
  have hD2v_p (j k l : Fin 3) :
      MemLp (fun w ↦ part (D2v (fc.map w) (j, k, l))) pq (volume.restrict S) := by
    cases isIm
    · exact (memLp_real_comp_chartMap fc hr₂ hD2vq (j, k, l)).1
    · exact (memLp_real_comp_chartMap fc hr₂ hD2vq (j, k, l)).2
  have hu_mem : MemLp (fun w ↦ part (rotVel fc Q v w i)) pq (volume.restrict S) := by
    have heq : (fun w ↦ part (rotVel fc Q v w i)) =
        fun w ↦ ∑ j : Fin 3, chartRotMat Q j i * part (v (fc.map w) j) := by
      ext w; cases isIm <;> simp [part]
    rw [heq]; exact memLp_finsetSum Finset.univ fun j _ ↦ (hv_p j).const_mul _
  have hrotG_mem (m : Fin 3) :
      MemLp (fun w ↦ part (rotGrad fc Q Dv w i m)) pq (volume.restrict S) := by
    have heq : (fun w ↦ part (rotGrad fc Q Dv w i m)) =
        fun w ↦ ∑ j : Fin 3, ∑ k : Fin 3,
          chartRotMat Q j i * chartRotMat Q k m * part (Dv (fc.map w) (j, k)) := by
      ext w; cases isIm <;> simp [part]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      (hDv_p j k).const_mul _
  have hrotH_mem (m n : Fin 3) :
      MemLp (fun w ↦ part (rotHess fc Q D2v w i m n)) pq (volume.restrict S) := by
    have heq : (fun w ↦ part (rotHess fc Q D2v w i m n)) =
        fun w ↦ ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          chartRotMat Q j i * chartRotMat Q k m * chartRotMat Q l n *
            part (D2v (fc.map w) (j, k, l)) := by
      ext w; cases isIm <;> simp [part]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      memLp_finsetSum Finset.univ fun l _ ↦ (hD2v_p j k l).const_mul _
  have hg_mem : MemLp gFlat pq (volume.restrict S) :=
    memLp_half3_sum fun b ↦ by
      have heq : (fun w ↦ part (rotJacGrad fc Q Dv w i b)) =
          fun w ↦ ∑ m : Fin 3, chartJacEntry fc Q m b w * part (rotGrad fc Q Dv w i m) := by
        ext w; cases isIm <;> simp [part]
      rw [heq]; exact memLp_finsetSum Finset.univ fun m _ ↦ hmul_J (hrotG_mem m)
  have hH_mem : MemLp (fun w ↦ half3MatCLM (HMat w)) pq (volume.restrict S) := by
    refine memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ ?_
    refine hsmul_clm ((innerSL ℝ (half3Basis a)).smulRight (half3Basis b)) ?_
    refine (memLp_finsetSum Finset.univ fun m _ ↦ memLp_finsetSum Finset.univ fun n _ ↦ ?_).add ?_
    · simpa only [mul_assoc] using hmul_J (m := m) (a := b) (hmul_J (m := n) (a := a)
        (hrotH_mem m n))
    · have heq : (fun w ↦ part (rotJacLineDeriv fc Q Dv w i a b)) =
          fun w ↦ ∑ m : Fin 3, lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) *
            part (rotGrad fc Q Dv w i m) := by
        ext w; cases isIm <;> simp [part]
      rw [heq]; exact memLp_finsetSum Finset.univ fun m _ ↦ hmul_ld (hrotG_mem m)
  obtain ⟨hw_u, hw_g⟩ := hasWeakFDerivOn_pullback_vel_hess hΩ fc Q hL_fwd hr₂ hhess isIm i
  obtain ⟨w, hw_val, hw_grad, hw_hess, hw_supp⟩ :=
    exists_halfSpace_cutoff_w2p hr₁ hr₁₂ hη_cd hη_supp hw_u hw_g hu_mem hg_mem hH_mem
  have hw_zero := mem_w1p0Submodule_pullback_vel fc Q hq1 hr₁₂ hr₂ hη_cd hη_supp htrace isIm i
    (by rw [Wkp.value_firstOrder]; exact hw_val) hw_grad
  exact ⟨w, hw_zero, hw_hess, hw_supp⟩

/-- Construct the pulled-back cutoff velocity fields `wRe, wIm : Fin 3 → W^{2,q}(H)` with zero
Dirichlet boundary trace (`Wkp.firstOrder 1 (w i) ∈ w1p0Submodule`) for arbitrary nested radii
`0 < r₁ < r₂ ≤ fc.radius`, and prove their explicit complex second-derivative formula on
`halfSpaceSet`. -/
public theorem boundary_cutoff_vel_field {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    {q : ℝ} (hq1 : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ fc.radius)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ closedBall (0 : Half3) r₁)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hvq : MemLp v (ENNReal.ofReal q) (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂)))
    (hDvq : MemLp Dv (ENNReal.ofReal q) (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂)))
    (hD2vq : MemLp D2v (ENNReal.ofReal q)
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r₂))) :
    let B : Set Half3 := ball (0 : Half3) r₂
    let pq : ℝ≥0∞ := ENNReal.ofReal q
    ∃ wRe wIm : Fin 3 → Wkp (volume : Measure Half3) (normalHalfSpace 0) pq 2,
      (∀ i, Wkp.firstOrder 1 (wRe i) ∈
        w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) pq) ∧
      (∀ i, Wkp.firstOrder 1 (wIm i) ∈
        w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) pq) ∧
      (∀ i, ∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∉ closedBall (0 : Half3) r₁ →
        Wkp.value 2 (wRe i) w = 0) ∧
      (∀ i, ∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∉ closedBall (0 : Half3) r₁ →
        Wkp.value 2 (wIm i) w = 0) ∧
      ∀ i a b : Fin 3,
        (((hessEntryC (half3Basis a) (half3Basis b)).compLpL pq (volume.restrict halfSpaceSet)
              (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) pq (Wkp.iteratedGradient 1 (wRe i))) +
            Complex.I • (hessEntryC (half3Basis a) (half3Basis b)).compLpL pq
                (volume.restrict halfSpaceSet)
              (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) pq (Wkp.iteratedGradient 1 (wIm i))) :
            Lp ℂ pq (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[
              volume.restrict halfSpaceSet]
          B.indicator (fun w ↦
            (η w : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
                (chartJacEntry fc Q m b w : ℂ) * (chartJacEntry fc Q n a w : ℂ) *
                  rotHess fc Q D2v w i m n) +
              (η w : ℂ) * rotJacLineDeriv fc Q Dv w i a b +
              ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i b +
              ((fderiv ℝ η w (half3Basis b) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i a +
              ((⟪fderiv ℝ (∇ η) w (half3Basis a), half3Basis b⟫_ℝ : ℝ) : ℂ) *
                rotVel fc Q v w i) := by
  intro B pq
  have hbuild (isIm : Bool) (i : Fin 3) :=
    boundary_cutoff_vel_part hΩ fc Q hL_fwd hq1 hr₁ hr₁₂ hr₂ hη_cd hη_supp htrace hhess hvq hDvq
      hD2vq isIm i
  let wRe : Fin 3 → Wkp (volume : Measure Half3) (normalHalfSpace 0) pq 2 :=
    fun i ↦ (hbuild false i).choose
  let wIm : Fin 3 → Wkp (volume : Measure Half3) (normalHalfSpace 0) pq 2 :=
    fun i ↦ (hbuild true i).choose
  refine ⟨wRe, wIm, fun i ↦ (hbuild false i).choose_spec.1,
    fun i ↦ (hbuild true i).choose_spec.1, fun i ↦ (hbuild false i).choose_spec.2.2,
    fun i ↦ (hbuild true i).choose_spec.2.2, fun i a b ↦ ?_⟩
  let hL := (hessEntryC (half3Basis a) (half3Basis b)).compLpL pq (volume.restrict halfSpaceSet)
  let uRe := lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) pq (Wkp.iteratedGradient 1 (wRe i))
  let uIm := lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) pq (Wkp.iteratedGradient 1 (wIm i))
  have hRe_ae := (hbuild false i).choose_spec.2.1.filter_mono
    (le_of_eq (congrArg ae (congrArg volume.restrict halfSpaceSet_eq_normalHalfSpace)))
  have hIm_ae := (hbuild true i).choose_spec.2.1.filter_mono
    (le_of_eq (congrArg ae (congrArg volume.restrict halfSpaceSet_eq_normalHalfSpace)))
  have hinner_sum (c : Fin 3) (coeff : Fin 3 → ℝ) :
      ⟪half3Basis c, ∑ k : Fin 3, coeff k • half3Basis k⟫_ℝ = coeff c := by
    rw [inner_sum]
    simp only [real_inner_smul_right, orthonormal_iff_ite.1 half3Basis.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hinner_sum_left (c : Fin 3) (coeff : Fin 3 → ℝ) :
      ⟪∑ k : Fin 3, coeff k • half3Basis k, half3Basis c⟫_ℝ = coeff c := by
    rw [real_inner_comm, hinner_sum]
  filter_upwards [Lp.coeFn_add (hL uRe) (Complex.I • hL uIm), Lp.coeFn_smul Complex.I (hL uIm),
    (hessEntryC (half3Basis a) (half3Basis b)).coeFn_compLpL uRe,
    (hessEntryC (half3Basis a) (half3Basis b)).coeFn_compLpL uIm,
    coeFn_lpOfNormalHalfSpaceL (Wkp.iteratedGradient 1 (wRe i)),
    coeFn_lpOfNormalHalfSpaceL (Wkp.iteratedGradient 1 (wIm i)), hRe_ae, hIm_ae]
    with w e1 e2 e3 e4 e5 e6 e7 e8
  change ((hL uRe + Complex.I • hL uIm : Lp ℂ pq (volume.restrict halfSpaceSet)) : Half3 → ℂ) w = _
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, e6, e7, e8, hessEntryC_apply,
    hessEntryC_apply]
  dsimp only [B]
  by_cases hw : w ∈ ball (0 : Half3) r₂
  · simp only [Set.indicator_of_mem hw, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_right, real_inner_smul_right, inner_half3MatCLM_apply_basis, innerSL_apply_apply]
    have hgr_b : ⟪half3Basis b, ∇ η w⟫_ℝ = fderiv ℝ η w (half3Basis b) := by
      rw [real_inner_comm, inner_gradient_left]
    have hfd_comm : ⟪half3Basis b, fderiv ℝ (∇ η) w (half3Basis a)⟫_ℝ =
        ⟪fderiv ℝ (∇ η) w (half3Basis a), half3Basis b⟫_ℝ := real_inner_comm _ _
    simp only [hinner_sum, hinner_sum_left, hgr_b, hfd_comm]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Fin.sum_univ_three, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;>
      ring
  · simp only [Set.indicator_of_notMem hw, zero_apply, inner_zero_right, Complex.ofReal_zero,
      smul_zero, add_zero]

end CutoffVelocity

end PaperLib.Analysis.StokesOseenExterior
