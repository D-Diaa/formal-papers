/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryPullback
public import PaperLib.Analysis.StokesOseenExterior.ExteriorSobolev
import PaperLib.Analysis.StokesOseenExterior.HalfSpaceNeumann

import TauCeti.Analysis.Calculus.Rademacher

/-!
# Boundary $L^q \to L^{6/5}$ Stokes Bootstrap and Local $L^2$ Regularity

This module proves the boundary $L^q \to L^{6/5}$ Stokes regularity bootstrap
(`boundary_stokes_bootstrap_six_fifths`) and combines it with the interior bootstrap
(`StrongOseenPde.interior_stokes_bootstrap_six_fifths`), homogeneous exterior Sobolev embeddings
(`ExteriorSobolev`), and truncated-domain Sobolev embeddings (`TruncatedDomain`) to obtain local
$L^6 / L^2 / L^{6/5}$ regularity (`local_L2_regularity_truncatedDomain`) for every $q > 1$.
-/

@[expose] public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Analysis.Sobolev PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal Gradient InnerProductSpace LineDeriv NNReal Real Topology

namespace TauCeti.PDE

/-! ### Section 3: Boundary $L^q \to L^{6/5}$ Stokes Regularity Bootstrap -/

section BoundaryBootstrap

private lemma memLp_bpos_mono_exponent {r : ℝ} {p₁ p₂ : ℝ≥0∞} (hle : p₁ ≤ p₂)
    {E : Type*} [NormedAddCommGroup E] {f : Half3 → E}
    (hf : MemLp f p₂ (volume.restrict (ball (0 : Half3) (2 * r) ∩ halfSpaceSet))) :
    MemLp f p₁ (volume.restrict (ball (0 : Half3) (2 * r) ∩ halfSpaceSet)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Half3) (2 * r) ∩ halfSpaceSet)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top⟩
  exact hf.mono_exponent hle

private lemma boundary_cutoff_rhs_memLp {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    (hL_inv : LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)))
    {r : ℝ} (h2r : 2 * r ≤ fc.radius)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    {om s : ℝ} {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {p : Euclid3 → ℂ} (c : ℂ)
    {p65 : ℝ≥0∞}
    (hv65 : MemLp v p65 (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) (2 * r))))
    (hDv65 : MemLp Dv p65 (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) (2 * r))))
    (hp65 : MemLp (fun x ↦ p x - c) p65
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) (2 * r)))) :
    let B : Set Half3 := ball (0 : Half3) (2 * r)
    let EH : Fin 3 → Fin 3 → Fin 3 → Half3 → ℂ := fun i a b w ↦
      (η w : ℂ) * rotJacLineDeriv fc Q Dv w i a b +
        ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i b +
        ((fderiv ℝ η w (half3Basis b) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i a +
        ((⟪fderiv ℝ (∇ η) w (half3Basis a), half3Basis b⟫_ℝ : ℝ) : ℂ) * rotVel fc Q v w i
    let EP : Fin 3 → Half3 → ℂ := fun a w ↦
      ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * (p (fc.map w) - c)
    (∀ i a b : Fin 3, MemLp (B.indicator (EH i a b)) p65 (volume.restrict halfSpaceSet)) ∧
    (∀ i : Fin 3, MemLp (B.indicator fun w ↦
      -(η w : ℂ) * (∑ j : Fin 3, (chartRotMat Q j i : ℂ) *
          ((Complex.I * (s : ℂ)) * v (fc.map w) j +
            (om : ℂ) * rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w)) j)) -
        (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a α w : ℂ) * EH i a b w) +
        (∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) * EP a w))
      p65 (volume.restrict halfSpaceSet)) ∧
    (∀ β : Fin 3, MemLp (B.indicator fun w ↦
      ∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a β w : ℂ) * EH α a b w)
      p65 (volume.restrict halfSpaceSet)) := by
  intro B EH EP
  set S : Set Half3 := B ∩ halfSpaceSet
  have hμS : (volume.restrict halfSpaceSet).restrict B = volume.restrict S := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet]
  have hmul_cont {φ : Half3 → ℝ} (hφ : Continuous φ) {g : Half3 → ℂ}
      (hg : MemLp g p65 (volume.restrict S)) :
      MemLp (fun w ↦ (φ w : ℂ) * g w) p65 (volume.restrict S) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Half3) (2 * r)).exists_bound_of_continuousOn
      hφ.continuousOn
    exact (hg.norm.const_mul C).mono'
      ((Complex.continuous_ofReal.comp hφ).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      ((ae_restrict_iff' (isOpen_ball.inter isOpen_halfSpaceSet).measurableSet).2
        (ae_of_all _ fun w hw ↦ by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hC w (ball_subset_closedBall hw.1)) (norm_nonneg _)))
  have hv_comp := memLp_comp_chartMap_bpos fc h2r hv65
  have hDv_comp := memLp_comp_chartMap_bpos fc h2r hDv65
  have hp_comp := memLp_comp_chartMap_bpos fc h2r hp65
  have hv_i (j : Fin 3) : MemLp (fun w ↦ v (fc.map w) j) p65 (volume.restrict S) :=
    hv_comp.mono ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
      hv_comp.aestronglyMeasurable) (ae_of_all _ fun w ↦ PiLp.norm_apply_le _ j)
  have hDv_jk (j k : Fin 3) : MemLp (fun w ↦ Dv (fc.map w) (j, k)) p65 (volume.restrict S) :=
    hDv_comp.mono ((PiLp.continuous_apply 2 _ (j, k)).comp_aestronglyMeasurable
      hDv_comp.aestronglyMeasurable) (ae_of_all _ fun w ↦ PiLp.norm_apply_le _ (j, k))
  have hrotVel_mem (i : Fin 3) : MemLp (fun w ↦ rotVel fc Q v w i) p65 (volume.restrict S) :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hv_i j).const_mul (chartRotMat Q j i : ℂ)
  have hrotGrad_mem (i m : Fin 3) :
      MemLp (fun w ↦ rotGrad fc Q Dv w i m) p65 (volume.restrict S) :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      (hDv_jk j k).const_mul ((chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ))
  have hrotJacGrad_mem (i b : Fin 3) :
      MemLp (fun w ↦ rotJacGrad fc Q Dv w i b) p65 (volume.restrict S) :=
    memLp_finsetSum Finset.univ fun m _ ↦
      hmul_cont (lipschitzWith_chartJacEntry hL_fwd m b).continuous (hrotGrad_mem i m)
  have hrotJacLD_mem (i a b : Fin 3) :
      MemLp (fun w ↦ rotJacLineDeriv fc Q Dv w i a b) p65 (volume.restrict S) :=
    memLp_finsetSum Finset.univ fun m _ ↦ by
      have hld : MemLp (fun w ↦ lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a)) ⊤
          (volume.restrict S) :=
        ((lipschitzWith_chartJacEntry hL_fwd m b).memLp_lineDeriv (half3Basis a)).restrict S
      have hldC : MemLp (fun w ↦
          ((lineDeriv ℝ (chartJacEntry fc Q m b) w (half3Basis a) : ℝ) : ℂ)) ⊤
          (volume.restrict S) :=
        hld.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hld.aestronglyMeasurable)
          (ae_of_all _ fun w ↦ by rw [Complex.norm_real])
      simpa only [Pi.mul_def, smul_eq_mul] using hldC.smul (r := p65) (hrotGrad_mem i m)
  have hfdη_cont (a : Fin 3) : Continuous (fun w ↦ fderiv ℝ η w (half3Basis a)) :=
    (ContinuousLinearMap.apply ℝ ℝ (half3Basis a)).continuous.comp
      (hη_cd.fderiv_right (m := ∞) (by simp)).continuous
  have hgradη_cd : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ Half3).symm.contDiff.comp (hη_cd.fderiv_right (m := ∞) (by simp))
  have hhessη_cont (a b : Fin 3) :
      Continuous (fun w ↦ ⟪fderiv ℝ (∇ η) w (half3Basis a), half3Basis b⟫_ℝ) :=
    ((ContinuousLinearMap.apply ℝ Half3 (half3Basis a)).continuous.comp
      (hgradη_cd.fderiv_right (m := ∞) (by simp)).continuous).inner continuous_const
  have hEH_mem (i a b : Fin 3) : MemLp (EH i a b) p65 (volume.restrict S) :=
    (((hmul_cont hη_cd.continuous (hrotJacLD_mem i a b)).add
      (hmul_cont (hfdη_cont a) (hrotJacGrad_mem i b))).add
      (hmul_cont (hfdη_cont b) (hrotJacGrad_mem i a))).add
      (hmul_cont (hhessη_cont a b) (hrotVel_mem i))
  have hEP_mem (a : Fin 3) : MemLp (EP a) p65 (volume.restrict S) :=
    hmul_cont (hfdη_cont a) hp_comp
  have hdrift_mem (j : Fin 3) :
      MemLp (fun w ↦ rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w)) j) p65
        (volume.restrict S) := by
    obtain ⟨M_x, hM_x⟩ := (isCompact_closedBall (0 : Half3) (2 * r)).exists_bound_of_continuousOn
      fc.map.continuous.continuousOn
    have hvec : MemLp (fun w ↦ rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w))) p65
        (volume.restrict S) :=
      (hv_comp.norm.add (hDv_comp.norm.const_mul M_x)).mono'
        (continuous_rotationalDriftVal.comp_aestronglyMeasurable
          (fc.map.continuous.aestronglyMeasurable.prodMk
            (hv_comp.aestronglyMeasurable.prodMk hDv_comp.aestronglyMeasurable)))
        ((ae_restrict_iff' (isOpen_ball.inter isOpen_halfSpaceSet).measurableSet).2
          (ae_of_all _ fun w hw ↦
            (norm_rotationalDriftVal_le (fc.map w) (v (fc.map w)) (Dv (fc.map w))).trans
              (add_le_add_right (mul_le_mul_of_nonneg_right
                (hM_x w (ball_subset_closedBall hw.1)) (norm_nonneg _)) _)))
    exact hvec.mono ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
      hvec.aestronglyMeasurable) (ae_of_all _ fun w ↦ PiLp.norm_apply_le _ j)
  have hmul_Jinv (a α : Fin 3) {g : Half3 → ℂ} (hg : MemLp g p65 (volume.restrict S)) :
      MemLp (fun w ↦ (chartJacInvEntry fc Q a α w : ℂ) * g w) p65 (volume.restrict S) :=
    hmul_cont (lipschitzWith_chartJacInvEntry hL_inv a α).continuous hg
  refine ⟨fun i a b ↦ ?_, fun i ↦ ?_, fun β ↦ ?_⟩
  · rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS]
    exact hEH_mem i a b
  · rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS]
    have h1 : MemLp (fun w ↦ -(η w : ℂ) * (∑ j : Fin 3, (chartRotMat Q j i : ℂ) *
        ((Complex.I * (s : ℂ)) * v (fc.map w) j +
          (om : ℂ) * rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w)) j)))
        p65 (volume.restrict S) := by
      have h := (hmul_cont hη_cd.continuous (memLp_finsetSum Finset.univ fun j _ ↦
        (((hv_i j).const_mul (Complex.I * (s : ℂ))).add
          ((hdrift_mem j).const_mul (om : ℂ))).const_mul (chartRotMat Q j i : ℂ))).neg
      convert h using 1; ext w; simp only [Pi.neg_apply, Pi.add_apply]; ring
    have h2 : MemLp (fun w ↦ ∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a α w : ℂ) * EH i a b w)
        p65 (volume.restrict S) :=
      memLp_finsetSum Finset.univ fun α _ ↦ memLp_finsetSum Finset.univ fun a _ ↦
        memLp_finsetSum Finset.univ fun b _ ↦ by
          simpa only [mul_assoc] using hmul_Jinv b α (hmul_Jinv a α (hEH_mem i a b))
    have h3 : MemLp (fun w ↦ ∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) * EP a w)
        p65 (volume.restrict S) :=
      memLp_finsetSum Finset.univ fun a _ ↦ hmul_Jinv a i (hEP_mem a)
    exact (h1.sub h2).add h3
  · rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS]
    exact memLp_finsetSum Finset.univ fun α _ ↦ memLp_finsetSum Finset.univ fun a _ ↦
      memLp_finsetSum Finset.univ fun b _ ↦ by
        simpa only [mul_assoc] using hmul_Jinv b α (hmul_Jinv a β (hEH_mem α a b))

private lemma sum_chartJacInv_rotHess {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    (D2v : Euclid3 → Hess3C) (w : Half3) (i α β : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a β w : ℂ) *
        (∑ m : Fin 3, ∑ n : Fin 3,
          (chartJacEntry fc Q m b w : ℂ) * (chartJacEntry fc Q n a w : ℂ) *
            rotHess fc Q D2v w i m n)) =
      rotHess fc Q D2v w i α β := by
  calc ∑ a : Fin 3, ∑ b : Fin 3,
          (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a β w : ℂ) *
            (∑ m : Fin 3, ∑ n : Fin 3,
              (chartJacEntry fc Q m b w : ℂ) * (chartJacEntry fc Q n a w : ℂ) *
                rotHess fc Q D2v w i m n)
      = ∑ m : Fin 3, ∑ n : Fin 3,
          (∑ b : Fin 3, (chartJacInvEntry fc Q b α w : ℂ) * (chartJacEntry fc Q m b w : ℂ)) *
          (∑ a : Fin 3, (chartJacInvEntry fc Q a β w : ℂ) * (chartJacEntry fc Q n a w : ℂ)) *
            rotHess fc Q D2v w i m n := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, b]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        conv_lhs => enter [2, b]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = rotHess fc Q D2v w i α β := by
        simp_rw [sum_chartJacInvEntry_mul_chartJacEntry_complex]
        simp

private lemma sum_chartJacInv_rotGradP {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    (Dp : Euclid3 → Vec3C) (w : Half3) (i : Fin 3) :
    (∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) *
      (∑ m : Fin 3, (chartJacEntry fc Q m a w : ℂ) * rotGradP fc Q Dp w m)) =
      rotGradP fc Q Dp w i := by
  calc ∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) *
          (∑ m : Fin 3, (chartJacEntry fc Q m a w : ℂ) * rotGradP fc Q Dp w m)
      = ∑ m : Fin 3,
          (∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) * (chartJacEntry fc Q m a w : ℂ)) *
            rotGradP fc Q Dp w m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = rotGradP fc Q Dp w i := by
        simp_rw [sum_chartJacInvEntry_mul_chartJacEntry_complex]
        simp

private lemma sum_rotHess_diag {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    (D2v : Euclid3 → Hess3C) (w : Half3) (i : Fin 3) :
    (∑ α : Fin 3, rotHess fc Q D2v w i α α) =
      ∑ j : Fin 3, (chartRotMat Q j i : ℂ) * ∑ k : Fin 3, D2v (fc.map w) (j, k, k) := by
  change (∑ α : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (chartRotMat Q j i : ℂ) * (chartRotMat Q k α : ℂ) * (chartRotMat Q l α : ℂ) *
        D2v (fc.map w) (j, k, l)) = _
  conv_lhs =>
    enter [2, α, 2, j, 2, k, 2, l]
    rw [show (chartRotMat Q j i : ℂ) * (chartRotMat Q k α : ℂ) * (chartRotMat Q l α : ℂ) *
        D2v (fc.map w) (j, k, l) =
      (chartRotMat Q j i : ℂ) * ((chartRotMat Q k α : ℂ) * (chartRotMat Q l α : ℂ)) *
        D2v (fc.map w) (j, k, l) by ring]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : (∑ l : Fin 3, ∑ α : Fin 3,
      (chartRotMat Q j i : ℂ) * ((chartRotMat Q k α : ℂ) * (chartRotMat Q l α : ℂ)) *
        D2v (fc.map w) (j, k, l)) =
      (chartRotMat Q j i : ℂ) * D2v (fc.map w) (j, k, k) := by
    calc ∑ l : Fin 3, ∑ α : Fin 3,
            (chartRotMat Q j i : ℂ) * ((chartRotMat Q k α : ℂ) * (chartRotMat Q l α : ℂ)) *
              D2v (fc.map w) (j, k, l)
        = ∑ l : Fin 3, (chartRotMat Q j i : ℂ) *
            (∑ α : Fin 3, (chartRotMat Q k α : ℂ) * (chartRotMat Q l α : ℂ)) *
              D2v (fc.map w) (j, k, l) := by
          refine Finset.sum_congr rfl fun l _ ↦ by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = (chartRotMat Q j i : ℂ) * D2v (fc.map w) (j, k, k) := by
          simp_rw [sum_chartRotMat_mul_right_complex]
          simp
  exact hinner

private lemma sum_rotHess_div {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    (D2v : Euclid3 → Hess3C) (w : Half3) (β : Fin 3) :
    (∑ α : Fin 3, rotHess fc Q D2v w α α β) =
      ∑ l : Fin 3, (chartRotMat Q l β : ℂ) * ∑ j : Fin 3, D2v (fc.map w) (j, j, l) := by
  change (∑ α : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (chartRotMat Q j α : ℂ) * (chartRotMat Q k α : ℂ) * (chartRotMat Q l β : ℂ) *
        D2v (fc.map w) (j, k, l)) = _
  rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, j, 2, k]; rw [Finset.sum_comm]
  have h1 : ∀ j k : Fin 3,
      (∑ l : Fin 3, ∑ α : Fin 3,
        (chartRotMat Q j α : ℂ) * (chartRotMat Q k α : ℂ) * (chartRotMat Q l β : ℂ) *
          D2v (fc.map w) (j, k, l)) =
      ∑ l : Fin 3, (if j = k then (1 : ℂ) else 0) * (chartRotMat Q l β : ℂ) *
        D2v (fc.map w) (j, k, l) := fun j k ↦
    Finset.sum_congr rfl fun l _ ↦ by
      rw [← sum_chartRotMat_mul_right_complex Q j k]
      simp_rw [Finset.sum_mul]
  simp_rw [h1]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]

private lemma invert_rotGradP {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    (Dp : Euclid3 → Vec3C) (w : Half3) (k : Fin 3) :
    Dp (fc.map w) k = ∑ m : Fin 3, (chartRotMat Q k m : ℂ) * rotGradP fc Q Dp w m := by
  change _ = ∑ m : Fin 3, (chartRotMat Q k m : ℂ) *
      ∑ k' : Fin 3, (chartRotMat Q k' m : ℂ) * Dp (fc.map w) k'
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ k' : Fin 3,
      (∑ m : Fin 3, (chartRotMat Q k m : ℂ) * ((chartRotMat Q k' m : ℂ) * Dp (fc.map w) k')) =
      (if k = k' then (1 : ℂ) else 0) * Dp (fc.map w) k' := fun k' ↦ by
    rw [← sum_chartRotMat_mul_right_complex Q k k', Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [h]; simp

private lemma invert_rotHess {Ω : Set Euclid3} {z₀ : Euclid3}
    (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3)
    (D2v : Euclid3 → Hess3C) (w : Half3) (j k l : Fin 3) :
    D2v (fc.map w) (j, k, l) =
      ∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
        (chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * (chartRotMat Q l n : ℂ) *
          rotHess fc Q D2v w i m n := by
  change _ = ∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      (chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * (chartRotMat Q l n : ℂ) *
        (∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
          (chartRotMat Q j' i : ℂ) * (chartRotMat Q k' m : ℂ) * (chartRotMat Q l' n : ℂ) *
            D2v (fc.map w) (j', k', l'))
  have h1 : ∀ j' k' l' : Fin 3,
      (∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
        ((chartRotMat Q j i : ℂ) * (chartRotMat Q j' i : ℂ)) *
        ((chartRotMat Q k m : ℂ) * (chartRotMat Q k' m : ℂ)) *
        ((chartRotMat Q l n : ℂ) * (chartRotMat Q l' n : ℂ)) *
        D2v (fc.map w) (j', k', l')) =
      (if j = j' then (1 : ℂ) else 0) * (if k = k' then (1 : ℂ) else 0) *
        (if l = l' then (1 : ℂ) else 0) * D2v (fc.map w) (j', k', l') := fun j' k' l' ↦ by
    rw [← sum_chartRotMat_mul_right_complex Q j j',
      ← sum_chartRotMat_mul_right_complex Q k k',
      ← sum_chartRotMat_mul_right_complex Q l l']
    trans ∑ i : Fin 3, ((chartRotMat Q j i : ℂ) * (chartRotMat Q j' i : ℂ)) *
        (∑ m : Fin 3, ((chartRotMat Q k m : ℂ) * (chartRotMat Q k' m : ℂ)) *
          (∑ n : Fin 3, ((chartRotMat Q l n : ℂ) * (chartRotMat Q l' n : ℂ)) *
            D2v (fc.map w) (j', k', l')))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    · simp_rw [← Finset.sum_mul]
      ring
  have hswap :
      (∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
        (chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * (chartRotMat Q l n : ℂ) *
          ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
            (chartRotMat Q j' i : ℂ) * (chartRotMat Q k' m : ℂ) * (chartRotMat Q l' n : ℂ) *
              D2v (fc.map w) (j', k', l')) =
      ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
        ∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
          ((chartRotMat Q j i : ℂ) * (chartRotMat Q j' i : ℂ)) *
          ((chartRotMat Q k m : ℂ) * (chartRotMat Q k' m : ℂ)) *
          ((chartRotMat Q l n : ℂ) * (chartRotMat Q l' n : ℂ)) *
          D2v (fc.map w) (j', k', l') := by
    simp_rw [Finset.mul_sum]
    calc ∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
            (chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * (chartRotMat Q l n : ℂ) *
              ((chartRotMat Q j' i : ℂ) * (chartRotMat Q k' m : ℂ) * (chartRotMat Q l' n : ℂ) *
                D2v (fc.map w) (j', k', l'))
        = ∑ i : Fin 3, ∑ m : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3, ∑ n : Fin 3,
            ((chartRotMat Q j i : ℂ) * (chartRotMat Q j' i : ℂ)) *
            ((chartRotMat Q k m : ℂ) * (chartRotMat Q k' m : ℂ)) *
            ((chartRotMat Q l n : ℂ) * (chartRotMat Q l' n : ℂ)) *
            D2v (fc.map w) (j', k', l') := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      _ = ∑ i : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
            ((chartRotMat Q j i : ℂ) * (chartRotMat Q j' i : ℂ)) *
            ((chartRotMat Q k m : ℂ) * (chartRotMat Q k' m : ℂ)) *
            ((chartRotMat Q l n : ℂ) * (chartRotMat Q l' n : ℂ)) *
            D2v (fc.map w) (j', k', l') := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3, ∑ i : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
            ((chartRotMat Q j i : ℂ) * (chartRotMat Q j' i : ℂ)) *
            ((chartRotMat Q k m : ℂ) * (chartRotMat Q k' m : ℂ)) *
            ((chartRotMat Q l n : ℂ) * (chartRotMat Q l' n : ℂ)) *
            D2v (fc.map w) (j', k', l') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [h1]
  simp

private lemma memLp_piLp_of_entries_gen {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {p : ℝ≥0∞} {f : α → EuclideanSpace ℂ ι}
    (hf : ∀ i : ι, MemLp (fun x ↦ f x i) p μ) :
    MemLp f p μ := by
  classical
  have hmeas : AEStronglyMeasurable f μ := by
    rw [show f = fun x ↦ ∑ i : ι, (f x i) •
        (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ ι) by
      ext x i; simp [Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hf i).aestronglyMeasurable.smul_const
        (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ ι)
  refine (memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hsq : ‖f x‖ ^ 2 ≤ (∑ i : ι, ‖f x i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖f x i‖ ^ 2
        ≤ ∑ i : ι, ‖f x i‖ * ∑ i' : ι, ‖f x i'‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i' : ι ↦ ‖f x i'‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
      _ = (∑ i : ι, ‖f x i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

private def pertF {p : ℝ≥0∞} {δ : ℝ}
    {m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ}
    {m2 : Fin 3 → Fin 3 → Half3 → ℝ}
    (hm4 : ∀ α β a b, AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet))
    (hbd4 : ∀ α β a b, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ)
    (hm2 : ∀ a i, AEStronglyMeasurable (m2 a i) (volume.restrict halfSpaceSet))
    (hbd2 : ∀ a i, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m2 a i w| ≤ δ)
    (P : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (H : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (i : Fin 3) : Lp ℂ p (volume.restrict halfSpaceSet) :=
  (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, mulRealLp (hm4 α α a b) (hbd4 α α a b) (H i a b)) -
    ∑ a : Fin 3, mulRealLp (hm2 a i) (hbd2 a i) (P a)

private def pertG {p : ℝ≥0∞} {δ : ℝ}
    {m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ}
    (hm4 : ∀ α β a b, AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet))
    (hbd4 : ∀ α β a b, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ)
    (H : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (β : Fin 3) : Lp ℂ p (volume.restrict halfSpaceSet) :=
  -(∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, mulRealLp (hm4 α β a b) (hbd4 α β a b) (H α a b))

private lemma norm_pertFG_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 ≤ δ)
    {m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ}
    {m2 : Fin 3 → Fin 3 → Half3 → ℝ}
    (hm4 : ∀ α β a b, AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet))
    (hbd4 : ∀ α β a b, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ)
    (hm2 : ∀ a i, AEStronglyMeasurable (m2 a i) (volume.restrict halfSpaceSet))
    (hbd2 : ∀ a i, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m2 a i w| ≤ δ)
    (P : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (H : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) :
    (∑ i : Fin 3, ‖pertF hm4 hbd4 hm2 hbd2 P H i‖) +
      (∑ β : Fin 3, ‖pertG hm4 hbd4 H β‖) ≤
        6 * δ * ((∑ a : Fin 3, ‖P a‖) + ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H i a b‖) := by
  have hF : (∑ i : Fin 3, ‖pertF hm4 hbd4 hm2 hbd2 P H i‖) ≤
      3 * δ * (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H i a b‖) +
        3 * δ * (∑ a : Fin 3, ‖P a‖) := by
    calc ∑ i : Fin 3, ‖pertF hm4 hbd4 hm2 hbd2 P H i‖
        ≤ ∑ i : Fin 3,
            ((∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, δ * ‖H i a b‖) +
              ∑ a : Fin 3, δ * ‖P a‖) := by
          refine Finset.sum_le_sum fun i _ ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
              norm_mulRealLp_le (hm4 α α a b) hδ (hbd4 α α a b) (H i a b))
          · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
              norm_mulRealLp_le (hm2 a i) hδ (hbd2 a i) (P a))
      _ = 3 * δ * (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H i a b‖) +
            3 * δ * (∑ a : Fin 3, ‖P a‖) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]; ring
  have hG : (∑ β : Fin 3, ‖pertG hm4 hbd4 H β‖) ≤
      3 * δ * (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H α a b‖) := by
    calc ∑ β : Fin 3, ‖pertG hm4 hbd4 H β‖
        ≤ ∑ _β : Fin 3, (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, δ * ‖H α a b‖) := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [pertG, norm_neg]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
            norm_mulRealLp_le (hm4 α β a b) hδ (hbd4 α β a b) (H α a b))
      _ = 3 * δ * (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖H α a b‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.mul_sum]; ring
  have hP0 : 0 ≤ ∑ a : Fin 3, ‖P a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith

private lemma pertF_sub {p : ℝ≥0∞} {δ : ℝ}
    {m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ}
    {m2 : Fin 3 → Fin 3 → Half3 → ℝ}
    (hm4 : ∀ α β a b, AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet))
    (hbd4 : ∀ α β a b, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ)
    (hm2 : ∀ a i, AEStronglyMeasurable (m2 a i) (volume.restrict halfSpaceSet))
    (hbd2 : ∀ a i, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m2 a i w| ≤ δ)
    (P₁ P₂ : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet))
    (H₁ H₂ : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i : Fin 3) :
    pertF hm4 hbd4 hm2 hbd2 (P₁ - P₂) (H₁ - H₂) i =
      pertF hm4 hbd4 hm2 hbd2 P₁ H₁ i - pertF hm4 hbd4 hm2 hbd2 P₂ H₂ i := by
  simp only [pertF, Pi.sub_apply, mulRealLp_sub, Finset.sum_sub_distrib]
  abel

private lemma pertG_sub {p : ℝ≥0∞} {δ : ℝ}
    {m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ}
    (hm4 : ∀ α β a b, AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet))
    (hbd4 : ∀ α β a b, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ)
    (H₁ H₂ : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (β : Fin 3) :
    pertG hm4 hbd4 (H₁ - H₂) β = pertG hm4 hbd4 H₁ β - pertG hm4 hbd4 H₂ β := by
  simp only [pertG, Pi.sub_apply, mulRealLp_sub, Finset.sum_sub_distrib, neg_sub, sub_neg_eq_add]
  abel

private lemma pertFG_ae_congr {p₁ p₂ : ℝ≥0∞} {δ : ℝ}
    {m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ}
    {m2 : Fin 3 → Fin 3 → Half3 → ℝ}
    (hm4 : ∀ α β a b, AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet))
    (hbd4 : ∀ α β a b, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ)
    (hm2 : ∀ a i, AEStronglyMeasurable (m2 a i) (volume.restrict halfSpaceSet))
    (hbd2 : ∀ a i, ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m2 a i w| ≤ δ)
    {P₁ : Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {P₂ : Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)}
    {H₁ : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₁ (volume.restrict halfSpaceSet)}
    {H₂ : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p₂ (volume.restrict halfSpaceSet)}
    (hP : ∀ a, (P₁ a : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (P₂ a : Half3 → ℂ))
    (hH : ∀ i a b, (H₁ i a b : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (H₂ i a b : Half3 → ℂ)) :
    (∀ i, (pertF hm4 hbd4 hm2 hbd2 P₁ H₁ i : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (pertF hm4 hbd4 hm2 hbd2 P₂ H₂ i : Half3 → ℂ)) ∧
    (∀ β, (pertG hm4 hbd4 H₁ β : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (pertG hm4 hbd4 H₂ β : Half3 → ℂ)) := by
  have hsum3 {q₁ q₂ : ℝ≥0∞} {f₁ : Fin 3 → Lp ℂ q₁ (volume.restrict halfSpaceSet)}
      {f₂ : Fin 3 → Lp ℂ q₂ (volume.restrict halfSpaceSet)}
      (hf : ∀ k, (f₁ k : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (f₂ k : Half3 → ℂ)) :
      ((∑ k : Fin 3, f₁ k : Lp ℂ q₁ (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[
          volume.restrict halfSpaceSet]
        ((∑ k : Fin 3, f₂ k : Lp ℂ q₂ (volume.restrict halfSpaceSet)) : Half3 → ℂ) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ f₁, Lp.coeFn_finsetSum Finset.univ f₂,
      ae_all_iff.2 hf] with w e1 e2 he
    rw [e1, e2, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ he k
  constructor
  · intro i
    have h1 := hsum3 fun α ↦ hsum3 fun a ↦ hsum3 fun b ↦
      mulRealLp_ae_congr (hm4 α α a b) (hbd4 α α a b) (hH i a b)
    have h2 := hsum3 fun a ↦ mulRealLp_ae_congr (hm2 a i) (hbd2 a i) (hP a)
    dsimp only [pertF]
    filter_upwards [Lp.coeFn_sub
        (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α α a b) (hbd4 α α a b) (H₁ i a b))
        (∑ a : Fin 3, mulRealLp (hm2 a i) (hbd2 a i) (P₁ a)),
      Lp.coeFn_sub
        (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α α a b) (hbd4 α α a b) (H₂ i a b))
        (∑ a : Fin 3, mulRealLp (hm2 a i) (hbd2 a i) (P₂ a)),
      h1, h2] with w e1 e2 hs1 hs2
    rw [e1, e2, Pi.sub_apply, Pi.sub_apply, hs1, hs2]
  · intro β
    have h1 := hsum3 fun α ↦ hsum3 fun a ↦ hsum3 fun b ↦
      mulRealLp_ae_congr (hm4 α β a b) (hbd4 α β a b) (hH α a b)
    dsimp only [pertG]
    filter_upwards [Lp.coeFn_neg
        (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α β a b) (hbd4 α β a b) (H₁ α a b)),
      Lp.coeFn_neg
        (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α β a b) (hbd4 α β a b) (H₂ α a b)),
      h1] with w e1 e2 hs1
    rw [e1, e2, Pi.neg_apply, Pi.neg_apply, hs1]

private lemma boundary_stokes_neumann_step {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hQ : (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap)
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    (hL_inv : LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)))
    {pq p65 : ℝ≥0∞} [Fact (1 ≤ pq)] [Fact (1 ≤ p65)]
    (h1q : (1 : ℝ≥0∞) < pq) (hqt : pq ≠ (∞ : ℝ≥0∞))
    (h165 : (1 : ℝ≥0∞) < p65) (h65t : p65 ≠ (∞ : ℝ≥0∞)) (hpq_le : pq ≤ p65)
    {Cq C65 r δ : ℝ} (hCq_nn : 0 ≤ Cq) (hC65_nn : 0 ≤ C65) (hr : 0 < r) (h2r : 2 * r ≤ fc.radius)
    (hδ_def : δ = 2 * (fc.derivBound + 1) * ((L : ℝ) + 1) * r)
    (hCq_δ : Cq * (6 * δ) ≤ 1 / 2) (hC65_δ : C65 * (6 * δ) ≤ 1 / 2)
    (hbd_q : ∀ (f G : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet)),
      (∑ a : Fin 3, ‖stokesHalfSpaceGradP h1q hqt f G a‖) +
      (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖stokesHalfSpaceHess h1q hqt f G i a b‖) ≤
        Cq * ((∑ i : Fin 3, ‖f i‖) + ∑ β : Fin 3, ‖G β‖))
    (hbd_65 : ∀ (f G : Fin 3 → Lp ℂ p65 (volume.restrict halfSpaceSet)),
      (∑ a : Fin 3, ‖stokesHalfSpaceGradP h165 h65t f G a‖) +
      (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖stokesHalfSpaceHess h165 h65t f G i a b‖) ≤
        C65 * ((∑ i : Fin 3, ‖f i‖) + ∑ β : Fin 3, ‖G β‖))
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_one : EqOn η 1 (closedBall (0 : Half3) r))
    (hη_zero_fd : ∀ w ∈ ball (0 : Half3) r, fderiv ℝ η w = 0)
    {om s : ℝ} {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (c : ℂ)
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hv65_B : MemLp v p65 (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) (2 * r))))
    (hDv65_B : MemLp Dv p65 (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) (2 * r))))
    (hp65_B : MemLp (fun x ↦ p x - c) p65
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) (2 * r))))
    (PLp : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet))
    (HLp : Fin 3 → Fin 3 → Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet))
    (hDpr_ae : ∀ a : Fin 3, ∀ᵐ w ∂(volume.restrict halfSpaceSet),
      (PLp a : Half3 → ℂ) w = (ball (0 : Half3) (2 * r)).indicator (fun w ↦
        (η w : ℂ) * (∑ m : Fin 3, (chartJacEntry fc Q m a w : ℂ) * rotGradP fc Q Dp w m) +
          ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * (p (fc.map w) - c)) w)
    (hD2w_ae : ∀ i a b : Fin 3, ∀ᵐ w ∂(volume.restrict halfSpaceSet),
      (HLp i a b : Half3 → ℂ) w = (ball (0 : Half3) (2 * r)).indicator (fun w ↦
        (η w : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
          (chartJacEntry fc Q m b w : ℂ) * (chartJacEntry fc Q n a w : ℂ) *
            rotHess fc Q D2v w i m n) +
          (η w : ℂ) * rotJacLineDeriv fc Q Dv w i a b +
          ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i b +
          ((fderiv ℝ η w (half3Basis b) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i a +
          ((⟪fderiv ℝ (∇ η) w (half3Basis a), half3Basis b⟫_ℝ : ℝ) : ℂ) *
            rotVel fc Q v w i) w)
    (hrep_P : ∀ a : Fin 3, PLp a =
      stokesHalfSpaceGradP h1q hqt (fun i ↦ -(∑ α : Fin 3, HLp i α α) + PLp i)
        (fun β ↦ ∑ α : Fin 3, HLp α β α) a)
    (hrep_H : ∀ i a b : Fin 3, HLp i a b =
      stokesHalfSpaceHess h1q hqt (fun i ↦ -(∑ α : Fin 3, HLp i α α) + PLp i)
        (fun β ↦ ∑ α : Fin 3, HLp α β α) i a b) :
    MemLp D2v p65 (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r)) ∧
    MemLp Dp p65 (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r)) := by
  have hDB_pos : 0 < fc.derivBound + 1 := by linarith [fc.derivBound_nonneg]
  have hδ : 0 ≤ δ := by rw [hδ_def]; positivity
  set B : Set Half3 := ball (0 : Half3) (2 * r)
  let fLp : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet) :=
    fun i ↦ -(∑ α : Fin 3, HLp i α α) + PLp i
  let GLp : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet) := fun β ↦ ∑ α : Fin 3, HLp α β α
  -- Perturbation multipliers `m4` and `m2` supported on `B`, bounded by `δ`.
  let m4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Half3 → ℝ := fun α β a b ↦
    B.indicator fun w ↦ chartJacInvEntry fc Q b α w * chartJacInvEntry fc Q a β w -
      (if b = α then (1 : ℝ) else 0) * (if a = β then (1 : ℝ) else 0)
  let m2 : Fin 3 → Fin 3 → Half3 → ℝ := fun a i ↦
    B.indicator fun w ↦ chartJacInvEntry fc Q a i w - if a = i then (1 : ℝ) else 0
  have hm4 (α β a b : Fin 3) :
      AEStronglyMeasurable (m4 α β a b) (volume.restrict halfSpaceSet) :=
    (((lipschitzWith_chartJacInvEntry hL_inv b α).continuous.mul
      (lipschitzWith_chartJacInvEntry hL_inv a β).continuous).sub
      continuous_const).aestronglyMeasurable.indicator isOpen_ball.measurableSet
  have hbd4 (α β a b : Fin 3) :
      ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m4 α β a b w| ≤ δ := ae_of_all _ fun w ↦ by
    dsimp only [m4]
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw]
      have hw_lt : ‖w‖ ≤ 2 * r := le_of_lt (by simpa [B, dist_zero_right] using hw)
      calc |chartJacInvEntry fc Q b α w * chartJacInvEntry fc Q a β w -
              (if b = α then (1 : ℝ) else 0) * (if a = β then (1 : ℝ) else 0)|
          ≤ (fc.derivBound + 1) * (L : ℝ) * ‖w‖ :=
            abs_chartJacInvEntry_mul_sub_delta_le hQ hL_inv b α a β w
        _ ≤ (fc.derivBound + 1) * ((L : ℝ) + 1) * (2 * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hDB_pos.le) hw_lt
              (norm_nonneg _) (by positivity)
        _ = δ := by rw [hδ_def]; ring
    · rw [Set.indicator_of_notMem hw, abs_zero]; exact hδ
  have hm2 (a i : Fin 3) : AEStronglyMeasurable (m2 a i) (volume.restrict halfSpaceSet) :=
    ((lipschitzWith_chartJacInvEntry hL_inv a i).continuous.sub
      continuous_const).aestronglyMeasurable.indicator isOpen_ball.measurableSet
  have hbd2 (a i : Fin 3) : ∀ᵐ w ∂(volume.restrict halfSpaceSet), |m2 a i w| ≤ δ :=
    ae_of_all _ fun w ↦ by
      dsimp only [m2]
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw]
        have hw_lt : ‖w‖ ≤ 2 * r := le_of_lt (by simpa [B, dist_zero_right] using hw)
        calc |chartJacInvEntry fc Q a i w - if a = i then (1 : ℝ) else 0|
            ≤ (L : ℝ) * ‖w‖ := abs_chartJacInvEntry_sub_delta_le hQ hL_inv a i w
          _ ≤ (fc.derivBound + 1) * ((L : ℝ) + 1) * (2 * r) := by
              have h1 : (L : ℝ) ≤ (fc.derivBound + 1) * ((L : ℝ) + 1) := by
                nlinarith [fc.derivBound_nonneg, NNReal.coe_nonneg L]
              exact mul_le_mul h1 hw_lt (norm_nonneg _) (by positivity)
          _ = δ := by rw [hδ_def]; ring
      · rw [Set.indicator_of_notMem hw, abs_zero]; exact hδ
  -- Remainder terms `RfFun`, `RGFun` in both `L^{6/5}(H)` and `L^q(H)`.
  let EH : Fin 3 → Fin 3 → Fin 3 → Half3 → ℂ := fun i a b w ↦
    (η w : ℂ) * rotJacLineDeriv fc Q Dv w i a b +
      ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i b +
      ((fderiv ℝ η w (half3Basis b) : ℝ) : ℂ) * rotJacGrad fc Q Dv w i a +
      ((⟪fderiv ℝ (∇ η) w (half3Basis a), half3Basis b⟫_ℝ : ℝ) : ℂ) * rotVel fc Q v w i
  let EP : Fin 3 → Half3 → ℂ := fun a w ↦
    ((fderiv ℝ η w (half3Basis a) : ℝ) : ℂ) * (p (fc.map w) - c)
  let RfFun : Fin 3 → Half3 → ℂ := fun i ↦ B.indicator fun w ↦
    -(η w : ℂ) * (∑ j : Fin 3, (chartRotMat Q j i : ℂ) *
        ((Complex.I * (s : ℂ)) * v (fc.map w) j +
          (om : ℂ) * rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w)) j)) -
      (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a α w : ℂ) * EH i a b w) +
      (∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) * EP a w)
  let RGFun : Fin 3 → Half3 → ℂ := fun β ↦ B.indicator fun w ↦
    ∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a β w : ℂ) * EH α a b w
  obtain ⟨hEH65, hRf65, hRG65⟩ :=
    boundary_cutoff_rhs_memLp fc Q hL_fwd hL_inv h2r hη_cd c hv65_B hDv65_B hp65_B
  have hμS : (volume.restrict halfSpaceSet).restrict B = volume.restrict (B ∩ halfSpaceSet) := by
    rw [Measure.restrict_restrict isOpen_ball.measurableSet]
  have hRfq (i : Fin 3) : MemLp (RfFun i) pq (volume.restrict halfSpaceSet) := by
    rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS]
    exact memLp_bpos_mono_exponent hpq_le (by
      have h := hRf65 i
      rwa [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS] at h)
  have hRGq (β : Fin 3) : MemLp (RGFun β) pq (volume.restrict halfSpaceSet) := by
    rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS]
    exact memLp_bpos_mono_exponent hpq_le (by
      have h := hRG65 β
      rwa [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet, hμS] at h)
  -- Pull strong PDE and `∑ j, D2v (j, j, l) = 0` back to `B ∩ halfSpaceSet`.
  obtain ⟨hdiv_ae, hpde_ae⟩ := strong_oseen_pde_ae hΩ hsol hhess hgradp
  have hpre_eq : fc.map ⁻¹' (Ω ∩ fc.map '' B) = B ∩ halfSpaceSet :=
    preimage_inter_chartMap_ball fc h2r
  have hmp_inv : MeasurePreserving fc.map (volume.restrict (B ∩ halfSpaceSet))
      (volume.restrict (Ω ∩ fc.map '' B)) := by
    rw [← hpre_eq]
    exact fc.mp.restrict_preimage_emb fc.map.toMeasurableEquiv.measurableEmbedding _
  have hpde_pull : ∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∈ B →
      ∀ j : Fin 3, -(∑ k : Fin 3, D2v (fc.map w) (j, k, k)) + Dp (fc.map w) j =
        -((Complex.I * (s : ℂ)) * v (fc.map w) j +
          (om : ℂ) * rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w)) j) := by
    have h1 := hmp_inv.quasiMeasurePreserving.tendsto_ae.eventually
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hpde_ae)
    rw [← hμS, ae_restrict_iff' isOpen_ball.measurableSet] at h1
    refine h1.mono fun w hw hwB j ↦ ?_
    have hj := congrFun (congrArg WithLp.ofLp (hw hwB)) j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      laplacianOfHess_apply] at hj
    linear_combination hj
  have hdh_pull : ∀ᵐ w ∂(volume.restrict halfSpaceSet), w ∈ B →
      ∀ l : Fin 3, ∑ j : Fin 3, D2v (fc.map w) (j, j, l) = 0 := by
    have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ l : Fin 3, ∑ j : Fin 3, D2v x (j, j, l) = 0 :=
      ae_all_iff.2 fun l ↦ sum_hess_div_ae_eq_zero hΩ hhess hdiv_ae l
    have h1 := hmp_inv.quasiMeasurePreserving.tendsto_ae.eventually
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hall)
    rw [← hμS, ae_restrict_iff' isOpen_ball.measurableSet] at h1
    exact h1
  -- Identify `fLp i = pertF PLp HLp i + Rf_q i` and `GLp β = pertG HLp β + RG_q β`.
  let RfqLp : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet) := fun i ↦ (hRfq i).toLp (RfFun i)
  let RGqLp : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet) := fun β ↦ (hRGq β).toLp (RGFun β)
  let Rf65Lp : Fin 3 → Lp ℂ p65 (volume.restrict halfSpaceSet) := fun i ↦ (hRf65 i).toLp (RfFun i)
  let RG65Lp : Fin 3 → Lp ℂ p65 (volume.restrict halfSpaceSet) := fun β ↦ (hRG65 β).toLp (RGFun β)
  have hf_eq : fLp = fun i ↦ pertF hm4 hbd4 hm2 hbd2 PLp HLp i + RfqLp i := by
    ext1 i
    refine Lp.ext ?_
    have hpert_ae : ∀ᵐ w ∂(volume.restrict halfSpaceSet),
        (pertF hm4 hbd4 hm2 hbd2 PLp HLp i : Half3 → ℂ) w =
          (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, (m4 α α a b w : ℂ) * (HLp i a b : Half3 → ℂ) w) -
            ∑ a : Fin 3, (m2 a i w : ℂ) * (PLp a : Half3 → ℂ) w := by
      let Hsum : Lp ℂ pq (volume.restrict halfSpaceSet) :=
        ∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α α a b) (hbd4 α α a b) (HLp i a b)
      let Psum : Lp ℂ pq (volume.restrict halfSpaceSet) :=
        ∑ a : Fin 3, mulRealLp (hm2 a i) (hbd2 a i) (PLp a)
      filter_upwards [Lp.coeFn_sub Hsum Psum,
        Lp.coeFn_finsetSum Finset.univ (fun α : Fin 3 ↦ ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α α a b) (hbd4 α α a b) (HLp i a b)),
        ae_all_iff.2 (fun α ↦ Lp.coeFn_finsetSum Finset.univ (fun a : Fin 3 ↦ ∑ b : Fin 3,
          mulRealLp (hm4 α α a b) (hbd4 α α a b) (HLp i a b))),
        ae_all_iff.2 (fun α ↦ ae_all_iff.2 (fun a ↦ Lp.coeFn_finsetSum Finset.univ (fun b : Fin 3 ↦
          mulRealLp (hm4 α α a b) (hbd4 α α a b) (HLp i a b)))),
        ae_all_iff.2 (fun α ↦ ae_all_iff.2 (fun a ↦ ae_all_iff.2 (fun b ↦
          coeFn_mulRealLp (hm4 α α a b) (hbd4 α α a b) (HLp i a b)))),
        Lp.coeFn_finsetSum Finset.univ (fun a : Fin 3 ↦
          mulRealLp (hm2 a i) (hbd2 a i) (PLp a)),
        ae_all_iff.2 (fun a ↦ coeFn_mulRealLp (hm2 a i) (hbd2 a i) (PLp a))]
        with w esub e1 e2 e3 e4 e5 e6
      change ((Hsum - Psum : Lp ℂ pq (volume.restrict halfSpaceSet)) : Half3 → ℂ) w = _
      rw [esub, Pi.sub_apply, e1, e5, Finset.sum_apply, Finset.sum_apply]
      congr 1
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [e2 α, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [e3 α a, Finset.sum_apply]
        exact Finset.sum_congr rfl fun b _ ↦ e4 α a b
      · exact Finset.sum_congr rfl fun a _ ↦ e6 a
    filter_upwards [Lp.coeFn_add (-(∑ α : Fin 3, HLp i α α)) (PLp i),
      Lp.coeFn_neg (∑ α : Fin 3, HLp i α α),
      Lp.coeFn_finsetSum Finset.univ (fun α : Fin 3 ↦ HLp i α α),
      Lp.coeFn_add (pertF hm4 hbd4 hm2 hbd2 PLp HLp i) (RfqLp i),
      hpert_ae, (hRfq i).coeFn_toLp,
      ae_all_iff.2 (fun a ↦ ae_all_iff.2 (fun b ↦ hD2w_ae i a b)),
      ae_all_iff.2 hDpr_ae, hpde_pull] with w ea en es ea2 ep erf hH_w hP_w hpde_w
    dsimp only [fLp]
    rw [ea, Pi.add_apply, en, Pi.neg_apply, es, Finset.sum_apply, ea2, Pi.add_apply, ep, erf]
    have hH_w' (a b : Fin 3) : (HLp i a b : Half3 → ℂ) w = B.indicator (fun y ↦
        (η y : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
            (chartJacEntry fc Q m b y : ℂ) * (chartJacEntry fc Q n a y : ℂ) *
              rotHess fc Q D2v y i m n) + EH i a b y) w := by
      simpa only [EH, add_assoc] using hH_w a b
    have hP_w' (a : Fin 3) : (PLp a : Half3 → ℂ) w = B.indicator (fun y ↦
        (η y : ℂ) * (∑ m : Fin 3, (chartJacEntry fc Q m a y : ℂ) * rotGradP fc Q Dp y m) +
          EP a y) w := hP_w a
    simp_rw [hH_w', hP_w']
    dsimp only [RfFun, m4, m2]
    by_cases hw : w ∈ B
    · simp only [Set.indicator_of_mem hw, Complex.ofReal_sub, Complex.ofReal_mul]
      have hH_split :
          (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ((chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a α w : ℂ) -
              ((if b = α then (1 : ℝ) else 0 : ℝ) : ℂ) *
                ((if a = α then (1 : ℝ) else 0 : ℝ) : ℂ)) *
              ((η w : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
                  (chartJacEntry fc Q m b w : ℂ) * (chartJacEntry fc Q n a w : ℂ) *
                    rotHess fc Q D2v w i m n) + EH i a b w)) =
          (η w : ℂ) * (∑ α : Fin 3, rotHess fc Q D2v w i α α) +
            (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a α w : ℂ) * EH i a b w) -
            ∑ α : Fin 3, ((η w : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
              (chartJacEntry fc Q m α w : ℂ) * (chartJacEntry fc Q n α w : ℂ) *
                rotHess fc Q D2v w i m n) + EH i α α w) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← sum_chartJacInv_rotHess fc Q D2v w i α α, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        · refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_eq_single α (fun a _ ha ↦ by simp [ha])
              (fun h ↦ (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single α (fun b _ hb ↦ by simp [hb])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
      have hP_split :
          (∑ a : Fin 3, ((chartJacInvEntry fc Q a i w : ℂ) -
              ((if a = i then (1 : ℝ) else 0 : ℝ) : ℂ)) *
            ((η w : ℂ) * (∑ m : Fin 3, (chartJacEntry fc Q m a w : ℂ) * rotGradP fc Q Dp w m) +
              EP a w)) =
          (η w : ℂ) * rotGradP fc Q Dp w i +
            (∑ a : Fin 3, (chartJacInvEntry fc Q a i w : ℂ) * EP a w) -
            ((η w : ℂ) * (∑ m : Fin 3, (chartJacEntry fc Q m i w : ℂ) * rotGradP fc Q Dp w m) +
              EP i w) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [← sum_chartJacInv_rotGradP fc Q Dp w i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        · rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
      have hpde_rot :
          -(∑ α : Fin 3, rotHess fc Q D2v w i α α) + rotGradP fc Q Dp w i =
            -(∑ j : Fin 3, (chartRotMat Q j i : ℂ) *
              ((Complex.I * (s : ℂ)) * v (fc.map w) j +
                (om : ℂ) * rotationalDriftVal (fc.map w) (v (fc.map w)) (Dv (fc.map w)) j)) := by
        rw [sum_rotHess_diag, show rotGradP fc Q Dp w i =
          ∑ j : Fin 3, (chartRotMat Q j i : ℂ) * Dp (fc.map w) j from rfl,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hpde_w hw j
        linear_combination (chartRotMat Q j i : ℂ) * hj
      rw [hH_split, hP_split]
      linear_combination (η w : ℂ) * hpde_rot
    · simp only [Set.indicator_of_notMem hw, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
        neg_zero, add_zero, sub_zero]
  have hG_eq : GLp = fun β ↦ pertG hm4 hbd4 HLp β + RGqLp β := by
    ext1 β
    refine Lp.ext ?_
    have hpert_ae : ∀ᵐ w ∂(volume.restrict halfSpaceSet),
        (pertG hm4 hbd4 HLp β : Half3 → ℂ) w =
          -(∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            (m4 α β a b w : ℂ) * (HLp α a b : Half3 → ℂ) w) := by
      let Gsum : Lp ℂ pq (volume.restrict halfSpaceSet) :=
        ∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α β a b) (hbd4 α β a b) (HLp α a b)
      filter_upwards [Lp.coeFn_neg Gsum,
        Lp.coeFn_finsetSum Finset.univ (fun α : Fin 3 ↦ ∑ a : Fin 3, ∑ b : Fin 3,
          mulRealLp (hm4 α β a b) (hbd4 α β a b) (HLp α a b)),
        ae_all_iff.2 (fun α ↦ Lp.coeFn_finsetSum Finset.univ (fun a : Fin 3 ↦ ∑ b : Fin 3,
          mulRealLp (hm4 α β a b) (hbd4 α β a b) (HLp α a b))),
        ae_all_iff.2 (fun α ↦ ae_all_iff.2 (fun a ↦ Lp.coeFn_finsetSum Finset.univ (fun b : Fin 3 ↦
          mulRealLp (hm4 α β a b) (hbd4 α β a b) (HLp α a b)))),
        ae_all_iff.2 (fun α ↦ ae_all_iff.2 (fun a ↦ ae_all_iff.2 (fun b ↦
          coeFn_mulRealLp (hm4 α β a b) (hbd4 α β a b) (HLp α a b))))]
        with w en e1 e2 e3 e4
      change ((-Gsum : Lp ℂ pq (volume.restrict halfSpaceSet)) : Half3 → ℂ) w = _
      rw [en, Pi.neg_apply, e1, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [e2 α, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [e3 α a, Finset.sum_apply]
      exact Finset.sum_congr rfl fun b _ ↦ e4 α a b
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun α : Fin 3 ↦ HLp α β α),
      Lp.coeFn_add (pertG hm4 hbd4 HLp β) (RGqLp β),
      hpert_ae, (hRGq β).coeFn_toLp,
      ae_all_iff.2 (fun α ↦ ae_all_iff.2 (fun a ↦ ae_all_iff.2 (fun b ↦ hD2w_ae α a b))),
      hdh_pull] with w es ea ep erg hH_w hdh_w
    dsimp only [GLp]
    rw [es, Finset.sum_apply, ea, Pi.add_apply, ep, erg]
    have hH_w' (α a b : Fin 3) : (HLp α a b : Half3 → ℂ) w = B.indicator (fun y ↦
        (η y : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
            (chartJacEntry fc Q m b y : ℂ) * (chartJacEntry fc Q n a y : ℂ) *
              rotHess fc Q D2v y α m n) + EH α a b y) w := by
      simpa only [EH, add_assoc] using hH_w α a b
    simp_rw [hH_w']
    dsimp only [RGFun, m4]
    by_cases hw : w ∈ B
    · simp only [Set.indicator_of_mem hw, Complex.ofReal_sub, Complex.ofReal_mul]
      have hH_split :
          (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ((chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a β w : ℂ) -
              ((if b = α then (1 : ℝ) else 0 : ℝ) : ℂ) *
                ((if a = β then (1 : ℝ) else 0 : ℝ) : ℂ)) *
              ((η w : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
                  (chartJacEntry fc Q m b w : ℂ) * (chartJacEntry fc Q n a w : ℂ) *
                    rotHess fc Q D2v w α m n) + EH α a b w)) =
          (η w : ℂ) * (∑ α : Fin 3, rotHess fc Q D2v w α α β) +
            (∑ α : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              (chartJacInvEntry fc Q b α w : ℂ) * (chartJacInvEntry fc Q a β w : ℂ) * EH α a b w) -
            ∑ α : Fin 3, ((η w : ℂ) * (∑ m : Fin 3, ∑ n : Fin 3,
              (chartJacEntry fc Q m α w : ℂ) * (chartJacEntry fc Q n β w : ℂ) *
                rotHess fc Q D2v w α m n) + EH α β α w) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← sum_chartJacInv_rotHess fc Q D2v w α α β, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        · refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_eq_single β (fun a _ ha ↦ by simp [ha])
              (fun h ↦ (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single α (fun b _ hb ↦ by simp [hb])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
      have hdiv0 : ∑ α : Fin 3, rotHess fc Q D2v w α α β = 0 := by
        rw [sum_rotHess_div]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hdh_w hw l, mul_zero]
      rw [hH_split, hdiv0, mul_zero, zero_add]
      ring
    · simp only [Set.indicator_of_notMem hw, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
        neg_zero, add_zero]
  -- Run the Neumann series upgrade to lift `PLp` and `HLp` to `L^{6/5}(H)`.
  obtain ⟨hP65, hH65⟩ := halfSpace_stokes_neumann_upgrade (P := PLp) (H := HLp)
    h1q hqt h165 h65t hCq_nn hC65_nn (by positivity : 0 ≤ 6 * δ) (by positivity : 0 ≤ 6 * δ)
    (by linarith : Cq * (6 * δ) < 1) (by linarith : C65 * (6 * δ) < 1)
    hbd_q hbd_65
    (Δf₁ := pertF hm4 hbd4 hm2 hbd2) (ΔG₁ := fun _ H ↦ pertG hm4 hbd4 H)
    (Δf₂ := pertF hm4 hbd4 hm2 hbd2) (ΔG₂ := fun _ H ↦ pertG hm4 hbd4 H)
    (fun P₁ P₂ H₁ H₂ ↦ by
      simpa only [pertF_sub, pertG_sub, Pi.sub_apply] using
        norm_pertFG_le hδ hm4 hbd4 hm2 hbd2 (P₁ - P₂) (H₁ - H₂))
    (fun P₁ P₂ H₁ H₂ ↦ by
      simpa only [pertF_sub, pertG_sub, Pi.sub_apply] using
        norm_pertFG_le hδ hm4 hbd4 hm2 hbd2 (P₁ - P₂) (H₁ - H₂))
    (fun _ _ _ _ hP hH ↦ pertFG_ae_congr hm4 hbd4 hm2 hbd2 hP hH)
    (fun i ↦ (hRfq i).coeFn_toLp.trans (hRf65 i).coeFn_toLp.symm)
    (fun β ↦ (hRGq β).coeFn_toLp.trans (hRG65 β).coeFn_toLp.symm)
    (fun a ↦ by rw [← hf_eq, ← hG_eq]; exact hrep_P a)
    (fun i a b ↦ by rw [← hf_eq, ← hG_eq]; exact hrep_H i a b)
  -- Restrict to `ball 0 r ∩ halfSpaceSet` (where `η ≡ 1`, `∇η = 0`, `D²η = 0`) and invert back.
  set Br : Set Half3 := ball (0 : Half3) r
  have hBr_sub : Br ⊆ B := ball_subset_ball (by linarith)
  have hSr_sub : Br ∩ halfSpaceSet ⊆ halfSpaceSet := inter_subset_right
  have hmul_Jinv_r (a α : Fin 3) {g : Half3 → ℂ}
      (hg : MemLp g p65 (volume.restrict (Br ∩ halfSpaceSet))) :
      MemLp (fun w ↦ (chartJacInvEntry fc Q a α w : ℂ) * g w) p65
        (volume.restrict (Br ∩ halfSpaceSet)) :=
    (hg.norm.const_mul fc.derivBound).mono'
      ((Complex.continuous_ofReal.comp
        (lipschitzWith_chartJacInvEntry hL_inv a α).continuous).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_chartJacInvEntry_le fc Q a α w) (norm_nonneg _))
  have hrotGradP_65 (m : Fin 3) :
      MemLp (fun w ↦ rotGradP fc Q Dp w m) p65 (volume.restrict (Br ∩ halfSpaceSet)) := by
    have hsum_mem : MemLp (fun w ↦ ∑ a : Fin 3, (chartJacInvEntry fc Q a m w : ℂ) *
        (PLp a : Half3 → ℂ) w) p65 (volume.restrict (Br ∩ halfSpaceSet)) :=
      memLp_finsetSum Finset.univ fun a _ ↦
        hmul_Jinv_r a m ((hP65 a).mono_measure (Measure.restrict_mono hSr_sub le_rfl))
    refine hsum_mem.ae_eq ?_
    rw [Filter.EventuallyEq, ← Measure.restrict_restrict isOpen_ball.measurableSet,
      ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [ae_all_iff.2 hDpr_ae] with w hP_w hwBr
    have hP_sim (a : Fin 3) : (PLp a : Half3 → ℂ) w =
        ∑ m' : Fin 3, (chartJacEntry fc Q m' a w : ℂ) * rotGradP fc Q Dp w m' := by
      have h := hP_w a
      rw [Set.indicator_of_mem (hBr_sub hwBr), hη_one (ball_subset_closedBall hwBr),
        hη_zero_fd w hwBr] at h
      simpa using h
    simp_rw [hP_sim]
    exact sum_chartJacInv_rotGradP fc Q Dp w m
  have hrotHess_65 (i m n : Fin 3) :
      MemLp (fun w ↦ rotHess fc Q D2v w i m n) p65 (volume.restrict (Br ∩ halfSpaceSet)) := by
    have hsum_mem : MemLp (fun w ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        (chartJacInvEntry fc Q b m w : ℂ) * (chartJacInvEntry fc Q a n w : ℂ) *
          ((HLp i a b : Half3 → ℂ) w - B.indicator (EH i a b) w))
        p65 (volume.restrict (Br ∩ halfSpaceSet)) :=
      memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ by
        simpa only [Pi.sub_apply, mul_assoc] using hmul_Jinv_r b m (hmul_Jinv_r a n
          (((hH65 i a b).sub (hEH65 i a b)).mono_measure (Measure.restrict_mono hSr_sub le_rfl)))
    refine hsum_mem.ae_eq ?_
    rw [Filter.EventuallyEq, ← Measure.restrict_restrict isOpen_ball.measurableSet,
      ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [ae_all_iff.2 (fun a ↦ ae_all_iff.2 (fun b ↦ hD2w_ae i a b))] with w hH_w hwBr
    have hH_sim (a b : Fin 3) : (HLp i a b : Half3 → ℂ) w - B.indicator (EH i a b) w =
        ∑ m' : Fin 3, ∑ n' : Fin 3,
          (chartJacEntry fc Q m' b w : ℂ) * (chartJacEntry fc Q n' a w : ℂ) *
            rotHess fc Q D2v w i m' n' := by
      have h := hH_w a b
      rw [Set.indicator_of_mem (hBr_sub hwBr)] at h ⊢
      have h' : (HLp i a b : Half3 → ℂ) w =
          (η w : ℂ) * (∑ m' : Fin 3, ∑ n' : Fin 3,
            (chartJacEntry fc Q m' b w : ℂ) * (chartJacEntry fc Q n' a w : ℂ) *
              rotHess fc Q D2v w i m' n') + EH i a b w := by
        simpa only [EH, add_assoc] using h
      rw [hη_one (ball_subset_closedBall hwBr)] at h'
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at h'
      linear_combination h'
    simp_rw [hH_sim]
    exact sum_chartJacInv_rotHess fc Q D2v w i m n
  have hDp_comp : MemLp (Dp ∘ fc.map) p65 (volume.restrict (Br ∩ halfSpaceSet)) :=
    memLp_piLp_of_entries_gen fun k ↦
      (memLp_finsetSum Finset.univ fun m _ ↦
        (hrotGradP_65 m).const_mul (chartRotMat Q k m : ℂ)).ae_eq
        (ae_of_all _ fun w ↦ (invert_rotGradP fc Q Dp w k).symm)
  have hD2v_comp : MemLp (D2v ∘ fc.map) p65 (volume.restrict (Br ∩ halfSpaceSet)) :=
    memLp_piLp_of_entries_gen fun ⟨j, k, l⟩ ↦
      (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun m _ ↦
        memLp_finsetSum Finset.univ fun n _ ↦
          (hrotHess_65 i m n).const_mul
            ((chartRotMat Q j i : ℂ) * (chartRotMat Q k m : ℂ) * (chartRotMat Q l n : ℂ))).ae_eq
        (ae_of_all _ fun w ↦ (invert_rotHess fc Q D2v w j k l).symm)
  exact ⟨memLp_of_comp_chartMap_bpos fc (by linarith : r ≤ fc.radius) hD2v_comp,
    memLp_of_comp_chartMap_bpos fc (by linarith : r ≤ fc.radius) hDp_comp⟩

/-- **Boundary $L^q \to L^{6/5}$ Stokes regularity bootstrap**: at any boundary point
$z_0 \in \partial\Omega$ with a $C^{1,1}$ flattening chart `fc`, if $1 < q < 6/5$ and
`(v, Dv, D2v, p, Dp)` solves the $\lambda = 0$ rotating Oseen equation with zero Dirichlet trace,
`v, Dv, p - c ∈ L^{6/5}(Ω ∩ fc.map '' ball 0 fc.radius)`, and
`D2v, Dp ∈ L^q(Ω ∩ fc.map '' ball 0 fc.radius)`, then there exists `0 < r` with `2 * r ≤ fc.radius`
such that `D2v, Dp ∈ L^{6/5}(Ω ∩ fc.map '' ball 0 r)`. -/
theorem boundary_stokes_bootstrap_six_fifths {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {z₀ : Euclid3} (fc : FlatBoundaryChart Ω z₀) (Q : Half3 ≃ₗᵢ[ℝ] Euclid3) {L : ℝ≥0}
    (hQ : (fc.deriv 0 : Half3 →L[ℝ] Euclid3) = Q.toContinuousLinearMap)
    (hL_fwd : LipschitzWith L (fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3)))
    (hL_inv : LipschitzWith L (fun w ↦ ((fc.deriv w).symm : Euclid3 →L[ℝ] Half3)))
    {q : ℝ} (hq1 : 1 < q) (hq65 : q < 6 / 5) {om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (c : ℂ)
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hv65 : MemLp v (ENNReal.ofReal (6 / 5))
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) fc.radius)))
    (hDv65 : MemLp Dv (ENNReal.ofReal (6 / 5))
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) fc.radius)))
    (hp65 : MemLp (fun x ↦ p x - c) (ENNReal.ofReal (6 / 5))
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) fc.radius)))
    (hD2vq : MemLp D2v (ENNReal.ofReal q)
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) fc.radius)))
    (hDpq : MemLp Dp (ENNReal.ofReal q)
      (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) fc.radius))) :
    ∃ r : ℝ, 0 < r ∧ 2 * r ≤ fc.radius ∧
      MemLp D2v (ENNReal.ofReal (6 / 5)) (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r)) ∧
      MemLp Dp (ENNReal.ofReal (6 / 5)) (volume.restrict (Ω ∩ fc.map '' ball (0 : Half3) r)) := by
  set pq : ℝ≥0∞ := ENNReal.ofReal q
  set p65 : ℝ≥0∞ := ENNReal.ofReal (6 / 5)
  have h1q : (1 : ℝ≥0∞) < pq := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hq1
  have hqt : pq ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h165 : (1 : ℝ≥0∞) < p65 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have h65t : p65 ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpq_le : pq ≤ p65 := ENNReal.ofReal_le_ofReal hq65.le
  have : Fact (1 ≤ pq) := ⟨h1q.le⟩
  have : Fact (1 ≤ p65) := ⟨h165.le⟩
  obtain ⟨Cq, hCq_nn, hbd_q⟩ := exists_norm_stokesHalfSpace_le h1q hqt
  obtain ⟨C65, hC65_nn, hbd_65⟩ := exists_norm_stokesHalfSpace_le h165 h65t
  let Cmax : ℝ := max Cq C65 + 1
  have hCmax_pos : 0 < Cmax := by
    have : 0 ≤ max Cq C65 := le_trans hCq_nn (le_max_left _ _)
    dsimp only [Cmax]; linarith
  have hDB_pos : 0 < fc.derivBound + 1 := by linarith [fc.derivBound_nonneg]
  have hL_pos : 0 < (L : ℝ) + 1 := by positivity
  let r : ℝ := min (fc.radius / 2) (1 / (24 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1)))
  have hr : 0 < r := lt_min (half_pos fc.radius_pos) (by positivity)
  have h2r : 2 * r ≤ fc.radius := by
    have := min_le_left (fc.radius / 2) (1 / (24 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1)))
    dsimp only [r]; linarith
  let δ : ℝ := 2 * (fc.derivBound + 1) * ((L : ℝ) + 1) * r
  have hCmax_δ : Cmax * (6 * δ) ≤ 1 / 2 := by
    have hr_le : r ≤ 1 / (24 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1)) := min_le_right _ _
    have hden_pos : 0 < 24 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1) := by positivity
    calc Cmax * (6 * δ)
        = (12 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1)) * r := by dsimp only [δ]; ring
      _ ≤ (12 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1)) *
            (1 / (24 * Cmax * (fc.derivBound + 1) * ((L : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hCq_δ : Cq * (6 * δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [Cmax]; linarith [le_max_left Cq C65])
      (by positivity)).trans hCmax_δ
  have hC65_δ : C65 * (6 * δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [Cmax]; linarith [le_max_right Cq C65])
      (by positivity)).trans hCmax_δ
  set B : Set Half3 := ball (0 : Half3) (2 * r)
  have hB_img_sub : Ω ∩ fc.map '' B ⊆ Ω ∩ fc.map '' ball (0 : Half3) fc.radius :=
    inter_subset_inter_right Ω (image_mono (ball_subset_ball h2r))
  have hv65_B := hv65.mono_measure (Measure.restrict_mono hB_img_sub le_rfl)
  have hDv65_B := hDv65.mono_measure (Measure.restrict_mono hB_img_sub le_rfl)
  have hp65_B := hp65.mono_measure (Measure.restrict_mono hB_img_sub le_rfl)
  have hD2vq_B := hD2vq.mono_measure (Measure.restrict_mono hB_img_sub le_rfl)
  have hDpq_B := hDpq.mono_measure (Measure.restrict_mono hB_img_sub le_rfl)
  have hvq_B : MemLp v pq (volume.restrict (Ω ∩ fc.map '' B)) :=
    memLp_of_comp_chartMap_bpos fc h2r
      (memLp_bpos_mono_exponent hpq_le (memLp_comp_chartMap_bpos fc h2r hv65_B))
  have hDvq_B : MemLp Dv pq (volume.restrict (Ω ∩ fc.map '' B)) :=
    memLp_of_comp_chartMap_bpos fc h2r
      (memLp_bpos_mono_exponent hpq_le (memLp_comp_chartMap_bpos fc h2r hDv65_B))
  have hpq_B : MemLp (fun x ↦ p x - c) pq (volume.restrict (Ω ∩ fc.map '' B)) :=
    memLp_of_comp_chartMap_bpos fc h2r
      (memLp_bpos_mono_exponent hpq_le (memLp_comp_chartMap_bpos fc h2r hp65_B))
  let bump : ContDiffBump (0 : Half3) := ⟨r, (3 / 2 : ℝ) * r, hr, by linarith⟩
  let η : Half3 → ℝ := bump
  have hη_cd : ContDiff ℝ ∞ η := bump.contDiff
  have hη_supp : tsupport η ⊆ closedBall (0 : Half3) ((3 / 2 : ℝ) * r) := bump.tsupport_eq.subset
  have hη_one : EqOn η 1 (closedBall (0 : Half3) r) := fun w hw ↦ bump.one_of_mem_closedBall hw
  have hη_zero_fd : ∀ w ∈ ball (0 : Half3) r, fderiv ℝ η w = 0 := fun w hw ↦ by
    have hev : η =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := Filter.eventually_iff_exists_mem.2
      ⟨ball (0 : Half3) r, isOpen_ball.mem_nhds hw, fun y hy ↦ hη_one (ball_subset_closedBall hy)⟩
    exact hev.fderiv_eq.trans (fderiv_const_apply 1)
  obtain ⟨prRe, prIm, hprRe_s, hprIm_s, hDpr_ae⟩ :=
    boundary_cutoff_pres_field hΩ fc Q hL_fwd (by positivity : 0 < (3 / 2 : ℝ) * r)
      (by linarith : (3 / 2 : ℝ) * r < 2 * r) h2r hη_cd hη_supp c hgradp hpq_B hDpq_B
  obtain ⟨wRe, wIm, hwRe0, hwIm0, hwRe_s, hwIm_s, hD2w_ae⟩ :=
    PaperLib.Analysis.StokesOseenExterior.boundary_cutoff_vel_field hΩ fc Q hL_fwd hq1
      (by positivity : 0 < (3 / 2 : ℝ) * r) (by linarith : (3 / 2 : ℝ) * r < 2 * r) h2r
      hη_cd hη_supp htrace hhess hvq_B hDvq_B hD2vq_B
  obtain ⟨hrep_P, hrep_H⟩ := stokesHalfSpace_rep_complex h1q hqt wRe wIm hwRe0 hwIm0 prRe prIm
    (isCompact_closedBall (0 : Half3) ((3 / 2 : ℝ) * r)) hwRe_s hwIm_s hprRe_s hprIm_s
  let PLp : Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet) := fun a ↦
    (gradEntryC (half3Basis a)).compLpL pq (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL Half3 pq (W1p.gradient prRe)) +
      Complex.I • (gradEntryC (half3Basis a)).compLpL pq (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL Half3 pq (W1p.gradient prIm))
  let HLp : Fin 3 → Fin 3 → Fin 3 → Lp ℂ pq (volume.restrict halfSpaceSet) := fun i a b ↦
    (hessEntryC (half3Basis a) (half3Basis b)).compLpL pq (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) pq (Wkp.iteratedGradient 1 (wRe i))) +
      Complex.I • (hessEntryC (half3Basis a) (half3Basis b)).compLpL pq
          (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) pq (Wkp.iteratedGradient 1 (wIm i)))
  exact ⟨r, hr, h2r, boundary_stokes_neumann_step hΩ fc Q hQ hL_fwd hL_inv h1q hqt h165 h65t hpq_le
    hCq_nn hC65_nn hr h2r rfl hCq_δ hC65_δ hbd_q hbd_65 hη_cd hη_one hη_zero_fd c hsol hhess hgradp
    hv65_B hDv65_B hp65_B PLp HLp hDpr_ae hD2w_ae hrep_P hrep_H⟩

end BoundaryBootstrap

/-! ### Section 4: Local $L^2$ / $L^6$ / $L^{6/5}$ Regularity on Truncated Exterior Domains -/

section LocalL2Regularity

private lemma memLp_real_upgrade_truncatedDomain {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {R : ℝ} (hR : 0 < R)
    (hcompl : (closedBall (0 : Euclid3) R)ᶜ ⊆ Ω)
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ (∞ : ℝ≥0∞))
    (hexp : pstar⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hu_mem : MemLp u p (volume.restrict (truncatedDomain Ω (2 * R))))
    (hg_mem : MemLp g p (volume.restrict (truncatedDomain Ω (2 * R)))) :
    MemLp u pstar (volume.restrict (truncatedDomain Ω (2 * R))) := by
  let ΩR : Opens Euclid3 := ⟨truncatedDomain Ω (2 * R), isOpen_truncatedDomain hΩ.isOpen (2 * R)⟩
  obtain ⟨r₀, M, hLip⟩ := hΩ.hasLipschitzBoundary
  obtain ⟨S, hS⟩ := exists_sobolevEmbedding_truncatedDomain (by omega) hLip hR.le
    (by linarith : R < 2 * R) hcompl hpstar hexp
  have hsub : (ΩR : Set Euclid3) ⊆ Ω := fun x hx ↦ (mem_truncatedDomain.1 hx).1
  have huR : HasWeakFDerivOn volume ΩR u (fun x ↦ innerSL ℝ (g x)) := hu.mono hsub
  have hwk : HasWeakFDerivOn volume ΩR (hu_mem.toLp u)
      (fun x ↦ innerSL ℝ (hg_mem.toLp g x)) :=
    (huR.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (innerSL ℝ) hx.symm)
  let w : W1p (volume : Measure Euclid3) ΩR p := W1p.mk (hu_mem.toLp u) (hg_mem.toLp g) hwk
  have hw_val : W1p.value w =ᵐ[volume.restrict (ΩR : Set Euclid3)] u := by
    have h1 : W1p.value w = hu_mem.toLp u := W1p.value_mk _ _ hwk
    rw [h1]; exact hu_mem.coeFn_toLp
  exact (Lp.memLp (S w)).ae_eq ((hS w).trans hw_val)

private lemma memLp_complex_upgrade_truncatedDomain {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {R : ℝ} (hR : 0 < R)
    (hcompl : (closedBall (0 : Euclid3) R)ᶜ ⊆ Ω)
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ (∞ : ℝ≥0∞))
    (hexp : pstar⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = p⁻¹)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hgrad : HasWeakGradScalarOn Ω f Df)
    (hf_mem : MemLp f p (volume.restrict (truncatedDomain Ω (2 * R))))
    (hDf_mem : MemLp Df p (volume.restrict (truncatedDomain Ω (2 * R)))) :
    MemLp f pstar (volume.restrict (truncatedDomain Ω (2 * R))) := by
  obtain ⟨hwRe, hwIm⟩ := hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ.isOpen hgrad
  have hfRe := hf_mem.mono (Complex.continuous_re.comp_aestronglyMeasurable
    hf_mem.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (f x))
  have hfIm := hf_mem.mono (Complex.continuous_im.comp_aestronglyMeasurable
    hf_mem.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (f x))
  have hRe_up := memLp_real_upgrade_truncatedDomain hΩ hR hcompl hpstar hexp hwRe hfRe
    (reVecC.comp_memLp' hDf_mem)
  have hIm_up := memLp_real_upgrade_truncatedDomain hΩ hR hcompl hpstar hexp hwIm hfIm
    (imVecC.comp_memLp' hDf_mem)
  have hreC : MemLp (fun x ↦ ((f x).re : ℂ)) pstar (volume.restrict (truncatedDomain Ω (2 * R))) :=
    hRe_up.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hRe_up.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [Complex.norm_real])
  have himC : MemLp (fun x ↦ ((f x).im : ℂ) * Complex.I) pstar
      (volume.restrict (truncatedDomain Ω (2 * R))) :=
    (hIm_up.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hIm_up.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [Complex.norm_real])).mul_const Complex.I
  exact (hreC.add himC).ae_eq (ae_of_all _ fun x ↦ Complex.re_add_im (f x))

private lemma memLp_truncatedDomain_mono_exponent {Ω : Set Euclid3} {R : ℝ}
    {p₁ p₂ : ℝ≥0∞} (hle : p₁ ≤ p₂) {E : Type*} [NormedAddCommGroup E] {f : Euclid3 → E}
    (hf : MemLp f p₂ (volume.restrict (truncatedDomain Ω R))) :
    MemLp f p₁ (volume.restrict (truncatedDomain Ω R)) := by
  have : IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_truncatedDomain Ω R).measure_lt_top⟩
  exact hf.mono_exponent hle

private lemma memLp_piLp_of_entries {ι : Type*} [Fintype ι] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace ℂ ι} (hf : ∀ i : ι, MemLp (fun x ↦ f x i) p μ) :
    MemLp f p μ :=
  memLp_piLp_of_entries_gen hf

/-- **Local $L^2$ / $L^6$ / $L^{6/5}$ regularity on truncated exterior domains**:
for any $q > 1$, $r \ge 1$, $\omega \ge 0$, $s \in \mathbb{R}$, and $R > 0$ with
$(\overline{B(0, R)})^c \subseteq \Omega$, any strong $\lambda = 0$ rotating Oseen solution
with zero Dirichlet trace satisfies $v \in L^6(\Omega_{2R})$, $Dv, p - c \in L^2(\Omega_{2R})$,
and $D^2 v, Dp \in L^{6/5}(\Omega_{2R})$ for some constant $c \in \mathbb{C}$. -/
theorem local_L2_regularity_truncatedDomain {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {R : ℝ} (hR : 0 < R)
    (hcompl : (closedBall (0 : Euclid3) R)ᶜ ⊆ Ω)
    {q r : ℝ} (hq1 : 1 < q) (hr1 : 1 ≤ r) {om s : ℝ}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hD2vq : MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω))
    (hDpq : MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω))
    (hvr : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    ∃ c : ℂ,
      MemLp v (ENNReal.ofReal 6) (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp Dv 2 (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp (fun x ↦ p x - c) 2 (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp D2v (ENNReal.ofReal (6 / 5)) (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp Dp (ENNReal.ofReal (6 / 5)) (volume.restrict (truncatedDomain Ω (2 * R))) := by
  set pq : ℝ≥0∞ := ENNReal.ofReal q
  set p65 : ℝ≥0∞ := ENNReal.ofReal (6 / 5)
  have h1q : (1 : ℝ≥0∞) ≤ pq := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
  have h165 : (1 : ℝ≥0∞) ≤ p65 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have : Fact (1 ≤ pq) := ⟨h1q⟩
  have : Fact (1 ≤ p65) := ⟨h165⟩
  have hΩ2R_sub : truncatedDomain Ω (2 * R) ⊆ Ω := fun x hx ↦ (mem_truncatedDomain.1 hx).1
  -- Step 1: Obtain `c` with `v, Dv, p - c, D2v, Dp ∈ L^{6/5}(Ω_{2R})`.
  have hstep1 : ∃ c : ℂ,
      MemLp v p65 (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp Dv p65 (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp (fun x ↦ p x - c) p65 (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp D2v p65 (volume.restrict (truncatedDomain Ω (2 * R))) ∧
      MemLp Dp p65 (volume.restrict (truncatedDomain Ω (2 * R))) := by
    by_cases hq65 : 6 / 5 ≤ q
    · have hle : p65 ≤ pq := ENNReal.ofReal_le_ofReal hq65
      obtain ⟨hvq, hDvq, _⟩ := htrace (2 * R) (by positivity)
      obtain ⟨r₀, M, hck⟩ := hΩ.hasCkHolderBoundary
      obtain ⟨hwRe, hwIm⟩ := hasWeakFDerivOn_re_im_of_hasWeakGradScalarOn hΩ.isOpen hgradp
      have hpRe_q := memLp_truncatedDomain_of_hasWeakFDerivOn hck ENNReal.ofReal_ne_top hwRe
        (reVecC.comp_memLp' hDpq) (2 * R)
      have hpIm_q := memLp_truncatedDomain_of_hasWeakFDerivOn hck ENNReal.ofReal_ne_top hwIm
        (imVecC.comp_memLp' hDpq) (2 * R)
      have hp_q : MemLp p pq (volume.restrict (truncatedDomain Ω (2 * R))) := by
        have hreC := hpRe_q.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hpRe_q.aestronglyMeasurable) (ae_of_all _ fun x ↦ by rw [Complex.norm_real])
        have himC := (hpIm_q.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hpIm_q.aestronglyMeasurable) (ae_of_all _ fun x ↦ by rw [Complex.norm_real])).mul_const
            Complex.I
        exact (hreC.add himC).ae_eq (ae_of_all _ fun x ↦ Complex.re_add_im (p x))
      refine ⟨0, memLp_truncatedDomain_mono_exponent hle hvq,
        memLp_truncatedDomain_mono_exponent hle hDvq,
        by simpa only [sub_zero] using memLp_truncatedDomain_mono_exponent hle hp_q,
        memLp_truncatedDomain_mono_exponent hle
          (hD2vq.mono_measure (Measure.restrict_mono hΩ2R_sub le_rfl)),
        memLp_truncatedDomain_mono_exponent hle
          (hDpq.mono_measure (Measure.restrict_mono hΩ2R_sub le_rfl))⟩
    · push Not at hq65
      obtain ⟨_, _, hpres_sob, hvel_sob⟩ := exterior_sobolev_conjunct1 hΩ q hq1 (by linarith)
      obtain ⟨c, hpres_mem, _⟩ := hpres_sob p Dp hgradp hDpq
      obtain ⟨hDv_sob, hv_sob, _⟩ := hvel_sob (by linarith) r v Dv D2v hr1 htrace hhess hD2vq hvr
      have hqstar_ge : 6 / 5 ≤ 3 * q / (3 - q) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hqstar2_ge : 6 / 5 ≤ 3 * q / (3 - 2 * q) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hle1 : p65 ≤ ENNReal.ofReal (3 * q / (3 - q)) := ENNReal.ofReal_le_ofReal hqstar_ge
      have hle2 : p65 ≤ ENNReal.ofReal (3 * q / (3 - 2 * q)) := ENNReal.ofReal_le_ofReal hqstar2_ge
      have hmem_bdd_65 : ∀ {S : Set Euclid3}, S ⊆ Ω → Bornology.IsBounded S →
          MemLp v p65 (volume.restrict S) ∧
          MemLp Dv p65 (volume.restrict S) ∧
          MemLp (fun x ↦ p x - c) p65 (volume.restrict S) := fun {S} hSΩ hSb ↦ by
        have : IsFiniteMeasure (volume.restrict S) :=
          ⟨by
            rw [Measure.restrict_apply_univ]
            exact hSb.measure_lt_top⟩
        exact ⟨(hv_sob.mono_measure (Measure.restrict_mono hSΩ le_rfl)).mono_exponent hle2,
          (hDv_sob.mono_measure (Measure.restrict_mono hSΩ le_rfl)).mono_exponent hle1,
          (hpres_mem.2.2.mono_measure (Measure.restrict_mono hSΩ le_rfl)).mono_exponent hle1⟩
      -- Local `L^{6/5}` upgrade of `(D2v, Dp)` around every point of `closure (Ω_{2R})`.
      have hlocal : ∀ x ∈ closure (truncatedDomain Ω (2 * R)),
          ∃ U : Set Euclid3, IsOpen U ∧ x ∈ U ∧
            MemLp D2v p65 (volume.restrict (U ∩ Ω)) ∧
            MemLp Dp p65 (volume.restrict (U ∩ Ω)) := by
        intro x hx
        by_cases hxΩ : x ∈ Ω
        · obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hΩ.isOpen x hxΩ
          let r0 : ℝ := ε / 3
          have hr0 : 0 < r0 := by positivity
          have hcb : closedBall x (2 * r0) ⊆ Ω :=
            (closedBall_subset_ball (by dsimp only [r0]; linarith)).trans hB
          have hBsub : ball x (2 * r0) ⊆ Ω := ball_subset_closedBall.trans hcb
          obtain ⟨hv_loc, hDv_loc, hp_loc⟩ := hmem_bdd_65 hBsub isBounded_ball
          obtain ⟨hD2_loc, hDp_loc⟩ := interior_stokes_bootstrap_six_fifths hΩ.isOpen hq1 hq65 c
            hr0 hcb hsol hhess hgradp hv_loc hDv_loc hp_loc
            (hD2vq.mono_measure (Measure.restrict_mono hBsub le_rfl))
            (hDpq.mono_measure (Measure.restrict_mono hBsub le_rfl))
          refine ⟨ball x r0, isOpen_ball, mem_ball_self hr0, ?_, ?_⟩
          · rwa [inter_eq_left.2 ((ball_subset_ball (by linarith)).trans hBsub)]
          · rwa [inter_eq_left.2 ((ball_subset_ball (by linarith)).trans hBsub)]
        · have hx_fr : x ∈ frontier Ω :=
            ⟨closure_mono hΩ2R_sub hx, by rwa [hΩ.isOpen.interior_eq]⟩
          obtain ⟨fc, Q, L, hQ, hL_fwd, hL_inv⟩ := exists_flatBoundaryChart_c11 hΩ hx_fr
          have hImg_bdd : Bornology.IsBounded (Ω ∩ fc.map '' ball (0 : Half3) fc.radius) :=
            (((isCompact_closedBall (0 : Half3) fc.radius).image fc.map.continuous).isBounded.subset
              (image_mono ball_subset_closedBall)).subset inter_subset_right
          obtain ⟨hv_loc, hDv_loc, hp_loc⟩ := hmem_bdd_65 inter_subset_left hImg_bdd
          obtain ⟨r0, hr0, _, hD2_loc, hDp_loc⟩ := boundary_stokes_bootstrap_six_fifths hΩ.isOpen
            fc Q hQ hL_fwd hL_inv hq1 hq65 c hsol htrace hhess hgradp hv_loc hDv_loc hp_loc
            (hD2vq.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
            (hDpq.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
          refine ⟨fc.map '' ball (0 : Half3) r0, fc.map.isOpenMap _ isOpen_ball,
            ⟨0, mem_ball_self hr0, fc.map_zero⟩, ?_, ?_⟩
          · rwa [inter_comm]
          · rwa [inter_comm]
      -- Compactness of `closure (Ω_{2R})` yields `D2v, Dp ∈ L^{6/5}(Ω_{2R})`.
      have hK : IsCompact (closure (truncatedDomain Ω (2 * R))) :=
        (isBounded_truncatedDomain Ω (2 * R)).isCompact_closure
      choose U hU using fun x : closure (truncatedDomain Ω (2 * R)) ↦ hlocal x.1 x.2
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : closure (truncatedDomain Ω (2 * R)) ↦ U x)
        (fun x ↦ (hU x).1) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, (hU ⟨x, hx⟩).2.1⟩
      have hsub_fin : truncatedDomain Ω (2 * R) ⊆ ⋃ i ∈ t, (U i ∩ Ω) := fun x hx ↦ by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (subset_closure hx))
        exact mem_iUnion₂.2 ⟨i, hi, hxi, hΩ2R_sub hx⟩
      have hunion : ∀ s : Finset (closure (truncatedDomain Ω (2 * R))),
          MemLp D2v p65 (volume.restrict (⋃ i ∈ s, (U i ∩ Ω))) ∧
          MemLp Dp p65 (volume.restrict (⋃ i ∈ s, (U i ∩ Ω))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s _ ih =>
          rw [Finset.set_biUnion_insert]
          exact ⟨((hU a).2.2.1.add_measure ih.1).mono_measure (Measure.restrict_union_le _ _),
            ((hU a).2.2.2.add_measure ih.2).mono_measure (Measure.restrict_union_le _ _)⟩
      obtain ⟨hv65_2R, hDv65_2R, hp65_2R⟩ :=
        hmem_bdd_65 hΩ2R_sub (isBounded_truncatedDomain Ω (2 * R))
      exact ⟨c, hv65_2R, hDv65_2R, hp65_2R,
        (hunion t).1.mono_measure (Measure.restrict_mono hsub_fin le_rfl),
        (hunion t).2.mono_measure (Measure.restrict_mono hsub_fin le_rfl)⟩
  -- Step 2: Upgrade `Dv, p - c, v` from `L^{6/5}` to `L^2`, then `v` from `L^2` to `L^6`.
  obtain ⟨c, hv65, hDv65, hp65, hD2v65, hDp65⟩ := hstep1
  have hfinrank : (Module.finrank ℝ Euclid3 : ℝ≥0∞) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hexp1 : (2 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = p65⁻¹ := by
    rw [hfinrank]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h2, h3, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hexp2 : (ENNReal.ofReal 6)⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [hfinrank]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h2, h3, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hp_sub_grad : HasWeakGradScalarOn Ω (fun x ↦ p x - c) Dp := fun k ↦ by
    have hc0 : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c) 0 := by
      refine ⟨?_, ?_⟩
      · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
          (contDiff_const (c := c.re))
        have hz : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.re) = 0 := by
          ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
        rwa [hz] at h
      · have h := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
          (contDiff_const (c := c.im))
        have hz : multiIndexPartialDeriv (unitMultiIndex k) (fun _ : Euclid3 ↦ c.im) = 0 := by
          ext x; simp [multiIndexPartialDeriv_unitMultiIndex]
        rwa [hz] at h
    simpa using (hgradp k).sub hc0
  have hp2 : MemLp (fun x ↦ p x - c) 2 (volume.restrict (truncatedDomain Ω (2 * R))) :=
    memLp_complex_upgrade_truncatedDomain hΩ hR hcompl (by norm_num) hexp1 hp_sub_grad hp65 hDp65
  have hDv2 : MemLp Dv 2 (volume.restrict (truncatedDomain Ω (2 * R))) := by
    refine memLp_piLp_of_entries fun ⟨i, j⟩ ↦ ?_
    have hgrad_ij : HasWeakGradScalarOn Ω (fun x ↦ Dv x (i, j))
        (fun x ↦ WithLp.toLp 2 fun k ↦ D2v x (i, j, k)) := fun k ↦ (hhess.2 i j k).2
    have hDv_ij : MemLp (fun x ↦ Dv x (i, j)) p65 (volume.restrict (truncatedDomain Ω (2 * R))) :=
      hDv65.mono ((PiLp.continuous_apply 2 _ (i, j)).comp_aestronglyMeasurable
        hDv65.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ (i, j))
    have hD2_ij : MemLp (fun x ↦ WithLp.toLp 2 fun k ↦ D2v x (i, j, k)) p65
        (volume.restrict (truncatedDomain Ω (2 * R))) :=
      memLp_piLp_of_entries fun k ↦ hD2v65.mono
        ((PiLp.continuous_apply 2 _ (i, j, k)).comp_aestronglyMeasurable
          hD2v65.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ (i, j, k))
    exact memLp_complex_upgrade_truncatedDomain hΩ hR hcompl (by norm_num) hexp1 hgrad_ij
      hDv_ij hD2_ij
  have hv2 : MemLp v 2 (volume.restrict (truncatedDomain Ω (2 * R))) := by
    refine memLp_piLp_of_entries fun i ↦ ?_
    have hgrad_i : HasWeakGradScalarOn Ω (fun x ↦ v x i)
        (fun x ↦ WithLp.toLp 2 fun k ↦ Dv x (i, k)) := fun k ↦ hhess.1 i k
    have hv_i : MemLp (fun x ↦ v x i) p65 (volume.restrict (truncatedDomain Ω (2 * R))) :=
      hv65.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        hv65.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ i)
    have hDv_i : MemLp (fun x ↦ WithLp.toLp 2 fun k ↦ Dv x (i, k)) p65
        (volume.restrict (truncatedDomain Ω (2 * R))) :=
      memLp_piLp_of_entries fun k ↦ hDv65.mono
        ((PiLp.continuous_apply 2 _ (i, k)).comp_aestronglyMeasurable
          hDv65.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ (i, k))
    exact memLp_complex_upgrade_truncatedDomain hΩ hR hcompl (by norm_num) hexp1 hgrad_i
      hv_i hDv_i
  have hv6 : MemLp v (ENNReal.ofReal 6) (volume.restrict (truncatedDomain Ω (2 * R))) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    refine memLp_piLp_of_entries fun i ↦ ?_
    have hgrad_i : HasWeakGradScalarOn Ω (fun x ↦ v x i)
        (fun x ↦ WithLp.toLp 2 fun k ↦ Dv x (i, k)) := fun k ↦ hhess.1 i k
    have hv_i : MemLp (fun x ↦ v x i) 2 (volume.restrict (truncatedDomain Ω (2 * R))) :=
      hv2.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        hv2.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ i)
    have hDv_i : MemLp (fun x ↦ WithLp.toLp 2 fun k ↦ Dv x (i, k)) 2
        (volume.restrict (truncatedDomain Ω (2 * R))) :=
      memLp_piLp_of_entries fun k ↦ hDv2.mono
        ((PiLp.continuous_apply 2 _ (i, k)).comp_aestronglyMeasurable
          hDv2.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ (i, k))
    exact memLp_complex_upgrade_truncatedDomain hΩ hR hcompl ENNReal.ofReal_ne_top hexp2 hgrad_i
      hv_i hDv_i
  exact ⟨c, hv6, hDv2, hp2, hD2v65, hDp65⟩

end LocalL2Regularity

end TauCeti.PDE
