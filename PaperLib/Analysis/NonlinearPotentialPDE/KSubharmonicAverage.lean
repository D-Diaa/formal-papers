/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KSubharmonicComparison
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Ellipsoid Mean-Value Inequalities and Local Integrability in $\Phi^k(\Omega)$

Using the viscosity touching lemma and $M$-harmonic comparison principle from
`KSubharmonicComparison`, this module establishes:

1. **Ellipsoid Mean-Value Inequality** for every $u \in \Phi^k(\Omega)$ and every SPD matrix $M$
   in the dual cone of $\overline{\Gamma}_k$.
2. **A.e. Finiteness and Local Integrability** ($u \neq -\infty$ a.e. and
   $u_{\mathbb{R}} \in L^1_{\mathrm{loc}}(\Omega)$) for every $u \in \Phi^k(\Omega)$ on a
   connected open set $\Omega \subseteq \mathbb{R}^N$.

## Main declarations

* `TauCeti.PDE.lintegral_sub_le_of_isKSubharmonicOn`: `ENNReal` ellipsoid mean-value bound.
* `TauCeti.PDE.exists_upper_bound_on_compact_of_isKSubharmonicOn`: compact upper bound.
* `TauCeti.PDE.ellipsoid_meanValue_toReal`, `TauCeti.PDE.ball_meanValue_toReal`: real-valued
  ellipsoid and ball mean-value inequalities.
* `TauCeti.PDE.ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic`: a.e. finiteness and
  local $L^1$ integrability of every $u \in \Phi^k(\Omega)$ on connected open $\Omega$.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
  Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

section EllipsoidMeanValue

variable {N : ℕ}

/-- Harmonic comparison property on an open set `U` for an `EReal`-valued function. -/
private def HasHarmonicComparisonOn (U : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin N), ∀ r : ℝ, 0 < r → closedBall c r ⊆ U →
    ∀ h : EuclideanSpace ℝ (Fin N) → ℝ,
      HarmonicOnNhd h (ball c r) → ContinuousOn h (closedBall c r) →
      (∀ y ∈ sphere c r, f y ≤ (h y : EReal)) →
      ∀ x ∈ ball c r, f x ≤ (h x : EReal)

/-- Pullback of a viscosity $k$-subharmonic function along $z \mapsto x_0 + S z$ (where $S^2 = M$
for an SPD dual-cone matrix $M$) satisfies harmonic comparison on the preimage open set. -/
private lemma hasHarmonicComparisonOn_pullback {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : IsKSubharmonicOn k Ω u)
    {M S Sinv : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (hM_dual : ∀ A : Matrix (Fin N) (Fin N) ℝ, IsKAdmissibleMatrix k A → 0 ≤ (M * A).trace)
    (hSherm : S.IsHermitian) (hSS : S * S = M) (hSSinv : S * Sinv = 1) (hSinvS : Sinv * S = 1)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    HasHarmonicComparisonOn {z | x₀ + matCLM S z ∈ Ω} (fun z ↦ u (x₀ + matCLM S z)) := by
  intro c r hr hball h hh_harm hh_cont hbdry z hz
  let e : EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N) :=
    { toFun := fun w ↦ x₀ + matCLM S w
      invFun := fun y ↦ matCLM Sinv (y - x₀)
      left_inv := fun w ↦ by simp [hSinvS]
      right_inv := fun y ↦ by simp [hSSinv]
      continuous_toFun := continuous_const.add (matCLM S).continuous
      continuous_invFun := (matCLM Sinv).continuous.comp (continuous_id.sub continuous_const) }
  set D : Set (EuclideanSpace ℝ (Fin N)) := e '' ball c r
  have hD_open : IsOpen D := e.isOpenMap _ isOpen_ball
  have hD_cl : closure D = e '' closure (ball c r) := (e.image_closure (ball c r)).symm
  have hD_comp : IsCompact (closure D) := by
    rw [hD_cl]
    exact (isCompact_closedBall c r |>.of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall).image e.continuous
  have hD_sub : closure D ⊆ Ω := by
    rw [hD_cl]
    rintro _ ⟨w, hw, rfl⟩
    exact hball (closure_ball_subset_closedBall hw)
  have hD : IsPrecompactSubdomain D Ω :=
    (isPrecompactSubdomain_iff D Ω).mpr ⟨hD_open, hD_comp, hD_sub⟩
  let hTilde : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ h (e.symm y)
  have hhTilde_c2 : ContDiffOn ℝ 2 hTilde D := by
    intro y hy
    rcases hy with ⟨w, hw, rfl⟩
    have hw_at : ContDiffAt ℝ 2 h w := (hh_harm w hw).1
    have hinv_c2 : ContDiffAt ℝ 2 (e.symm : EuclideanSpace ℝ (Fin N) → _) (e w) :=
      ((matCLM Sinv).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hw_at' : ContDiffAt ℝ 2 h (e.symm (e w)) := by rwa [e.symm_apply_apply]
    exact (hw_at'.comp (e w) hinv_c2).contDiffWithinAt
  have hhTilde_cont : ContinuousOn hTilde (closure D) := by
    rw [hD_cl]
    exact (hh_cont.mono closure_ball_subset_closedBall).comp e.symm.continuous.continuousOn
      fun y hy ↦ by rcases hy with ⟨w, hw, rfl⟩; simpa [e.symm_apply_apply] using hw
  have hhTilde_eq : ∀ y ∈ D, (M * euclidHessian hTilde y).trace = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_at : ContDiffAt ℝ 2 h w := (hh_harm w hw).1
    have hcomp_eq : (fun z ↦ hTilde (x₀ + matCLM S z)) = h := funext fun z ↦ by
      change h (e.symm (e z)) = h z; rw [e.symm_apply_apply]
    have hhTilde_at : ContDiffAt ℝ 2 hTilde (x₀ + matCLM S w) :=
      hhTilde_c2.contDiffAt (hD_open.mem_nhds ⟨w, hw, rfl⟩)
    have hhess := hessianMatrix_comp_affine S x₀ w hhTilde_at
    rw [hcomp_eq] at hhess
    have hlap0 : laplacian h w = 0 := (hh_harm w hw).2.self_of_nhds
    have htr0 : (euclidHessian h w).trace = 0 := by
      rw [← laplacian_eq_trace_hessianMatrix hw_at]; exact hlap0
    rw [hhess, Matrix.trace_mul_cycle] at htr0
    have hS_sym : Sᵀ = S := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSherm
    rw [hS_sym, hSS] at htr0
    exact htr0
  have hfr_eq : frontier D = e '' sphere c r := by
    rw [← frontier_ball c hr.ne', e.image_frontier (ball c r)]
  have hbdry' : ∀ y ∈ frontier D, u y ≤ (hTilde y : EReal) := by
    intro y hy
    rw [hfr_eq] at hy
    rcases hy with ⟨w, hw, rfl⟩
    simpa [hTilde, e, hSinvS] using hbdry w hw
  have hres := comparison_of_trace_mul_hessian_eq_zero hk1 hkN hu hM hM_dual hD hhTilde_c2
    hhTilde_cont hhTilde_eq hbdry' (e z) ⟨z, hz, rfl⟩
  simpa [hTilde, e, hSinvS] using hres

/-- If `f` satisfies harmonic comparison on `U` and `ψ` is continuous on `closedBall c R ⊆ U`
with `f ≤ ψ` there, then `f c` is at most the average of `ψ` over `ball c R`. -/
private lemma le_setAverage_ball_of_le_continuous (hN : N ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → EReal}
    (hf : HasHarmonicComparisonOn U f) {c : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hball : closedBall c R ⊆ U) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ_cont : ContinuousOn ψ (closedBall c R))
    (hψ_ge : ∀ y ∈ closedBall c R, f y ≤ (ψ y : EReal)) :
    f c ≤ ((⨍ y in ball c R, ψ y ∂volume : ℝ) : EReal) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
  have hmem_cl : ∀ s ∈ Icc (0 : ℝ) R, ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      c + s • (θ : EuclideanSpace ℝ (Fin N)) ∈ closedBall c R := fun s hs θ ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.1, norm_eq_of_mem_sphere θ, mul_one]
    exact hs.2
  have hsphere : ∀ s ∈ Ioo (0 : ℝ) R,
      f c ≤ (((volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)))⁻¹ *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ψ (c + s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere : ℝ) : EReal) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    let g : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
      fun θ ↦ ψ (c + s • (θ : EuclideanSpace ℝ (Fin N)))
    have hg_cont : Continuous g := by
      have hmap : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          c + s • (θ : EuclideanSpace ℝ (Fin N))) := by fun_prop
      exact hψ_cont.comp_continuous hmap fun θ ↦ hmem_cl s ⟨hs.1.le, hs.2.le⟩ θ
    obtain ⟨u₀, hu₀_harm, hu₀_cont, hu₀_bdry, hu₀_eq⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hg_cont
    let h : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u₀ (s⁻¹ • (x - c))
    have hmap_aff : ∀ x : EuclideanSpace ℝ (Fin N),
        s⁻¹ • (x - c) = (-s⁻¹ • c) + matCLM (s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) x := by
      intro x
      ext i
      simp [matCLM_apply, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg, add_comm]
    have hmap_ball : ∀ x ∈ ball c s, s⁻¹ • (x - c) ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      intro x hx
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le]
      have hx' : ‖x - c‖ < s := by simpa [mem_ball, dist_eq_norm] using hx
      rw [inv_mul_lt_iff₀ hs_pos, mul_one]
      exact hx'
    have hh_harm : HarmonicOnNhd h (ball c s) := by
      intro x hx
      have haff_c2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ s⁻¹ • (z - c)) := by
        fun_prop
      refine ⟨(hu₀_harm _ (hmap_ball x hx)).1.comp x haff_c2.contDiffAt, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      have hz_at : ContDiffAt ℝ 2 u₀ (s⁻¹ • (z - c)) := (hu₀_harm _ (hmap_ball z hz)).1
      have hh_at : ContDiffAt ℝ 2 h z := hz_at.comp z haff_c2.contDiffAt
      have heq_h : h = fun w ↦ u₀ ((-s⁻¹ • c) +
          matCLM (s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) w) := funext fun w ↦ by rw [← hmap_aff w]
      have hhess : euclidHessian h z =
          (s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ * euclidHessian u₀ (s⁻¹ • (z - c)) *
            (s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
        rw [heq_h]
        simpa [hmap_aff z] using hessianMatrix_comp_affine
          (s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) (-s⁻¹ • c) z (by simpa [hmap_aff z] using hz_at)
      have hlap0 : laplacian u₀ (s⁻¹ • (z - c)) = 0 := (hu₀_harm _ (hmap_ball z hz)).2.self_of_nhds
      rw [laplacian_eq_trace_hessianMatrix hh_at, hhess]
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        ← laplacian_eq_trace_hessianMatrix hz_at, hlap0, mul_zero]
      rfl
    have hh_cont : ContinuousOn h (closedBall c s) := by
      have hmap_c : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ s⁻¹ • (x - c)) := by fun_prop
      refine hu₀_cont.comp hmap_c.continuousOn fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le]
      exact inv_mul_le_one_of_le₀ (by simpa [mem_closedBall, dist_eq_norm] using hx) hs_pos.le
    have hh_bdry : ∀ y ∈ sphere c s, f y ≤ (h y : EReal) := by
      intro y hy
      have hy_cl : y ∈ closedBall c R :=
        (closedBall_subset_closedBall hs.2.le) (sphere_subset_closedBall hy)
      have hys : s⁻¹ • (y - c) ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le,
          show ‖y - c‖ = s from by simpa [mem_sphere, dist_eq_norm] using hy,
          inv_mul_cancel₀ hs_pos.ne']
      have hhy : h y = ψ y := by
        have := hu₀_bdry ⟨s⁻¹ • (y - c), hys⟩
        simpa [h, g, smul_smul, hs_pos.ne'] using this
      rw [hhy]
      exact hψ_ge y hy_cl
    have hfc_le : f c ≤ (h c : EReal) :=
      hf c s hs_pos ((closedBall_subset_closedBall hs.2.le).trans hball) h hh_harm hh_cont
        hh_bdry c (mem_ball_self hs_pos)
    have hhc_eq : h c =
        (volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)))⁻¹ *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, g θ ∂volume.toSphere := by
      have h0 : h c = TauCeti.ballPoissonIntegral g 0 := by
        simpa [h] using hu₀_eq (mem_ball_self zero_lt_one)
      rw [h0, TauCeti.ballPoissonIntegral_def]
      have hker : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          TauCeti.ballPoissonKernel N 0 θ =
            (volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)))⁻¹ := by
        intro θ
        rw [TauCeti.ballPoissonKernel_def, Measure.toSphere_real_apply_univ,
          finrank_euclideanSpace_fin]
        simp [norm_eq_of_mem_sphere θ]
      simp_rw [hker, integral_const_mul]
    rwa [hhc_eq] at hfc_le
  cases hfc : f c using EReal.rec with
  | bot => exact bot_le
  | top =>
    have hhalf := hsphere (R / 2) ⟨half_pos hR, half_lt_self hR⟩
    rw [hfc] at hhalf
    exact absurd hhalf (not_le.mpr (EReal.coe_lt_top _))
  | coe a =>
    rw [EReal.coe_le_coe_iff]
    have hvol_pos : 0 < volume.real (ball c R) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume c hR).ne' measure_ball_lt_top.ne
    have hsph_pos :
        0 < volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
      rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
      have h1 : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have h2 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
      positivity
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hvol_pos]
    have hshift : ∫ y in ball c R, ψ y ∂volume =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) R, ψ (c + z) ∂volume := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self _ c]
      congr 1; ext z
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
      · have hz' : c + z ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hz
        simp [hz, hz']
      · have hz' : c + z ∉ ball c R := by simpa [mem_ball, dist_eq_norm] using hz
        simp [hz, hz']
    have hint_shift : IntegrableOn (fun z ↦ ψ (c + z)) (ball (0 : EuclideanSpace ℝ (Fin N)) R)
        volume := by
      have hcont' : ContinuousOn (fun z ↦ ψ (c + z))
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :=
        hψ_cont.comp (continuous_const.add continuous_id).continuousOn fun z hz ↦ by
          simpa [mem_closedBall, dist_eq_norm] using hz
      exact (hcont'.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    rw [hshift, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_shift]
    have hrad_int : IntegrableOn (fun s : ℝ ↦
          s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) *
            (volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) * a))
        (Ioo 0 R) volume :=
      ((continuous_pow _).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_Icc (a := 0) (b := R)) |>.mono_set Ioo_subset_Icc_self
    have hrhs_int : IntegrableOn (fun s : ℝ ↦
          s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
            ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ψ (c + s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) (Ioo 0 R) volume := by
      have hcont_sph : ContinuousOn (fun s : ℝ ↦
            ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ψ (c + s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) (Icc 0 R) := by
        obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hψ_cont
        intro s₀ hs₀
        refine continuousWithinAt_of_dominated (bound := fun _ ↦ Mψ) ?_ ?_ (integrable_const Mψ) ?_
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_
          have hmap : Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
              c + s • (θ : EuclideanSpace ℝ (Fin N))) := by fun_prop
          exact (hψ_cont.comp_continuous hmap fun θ ↦ hmem_cl s hs θ).aestronglyMeasurable
        · exact Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
            Filter.Eventually.of_forall fun θ ↦ hMψ _ (hmem_cl s hs θ)
        · refine Filter.Eventually.of_forall fun θ ↦ ?_
          have hmap : Continuous (fun s : ℝ ↦ c + s • (θ : EuclideanSpace ℝ (Fin N))) := by
            fun_prop
          exact (hψ_cont _ (hmem_cl s₀ hs₀ θ)).comp
            (f := fun s : ℝ ↦ c + s • (θ : EuclideanSpace ℝ (Fin N))) hmap.continuousWithinAt
            fun s hs ↦ hmem_cl s hs θ
      exact (((continuous_pow _).continuousOn.smul hcont_sph).integrableOn_compact
        (isCompact_Icc (a := 0) (b := R))).mono_set Ioo_subset_Icc_self
    have hpt_le : ∀ s ∈ Ioo (0 : ℝ) R,
        s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) *
          (volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) * a) ≤
        s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            ψ (c + s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere := fun s hs ↦ by
      have h1 := hsphere s hs
      rw [hfc, EReal.coe_le_coe_iff, le_inv_mul_iff₀ hsph_pos] at h1
      rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hs.1.le _)
    have hvol_ball : volume.real (ball c R) =
        (∫ s in Ioo (0 : ℝ) R, s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1)) *
          volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
      rw [Measure.addHaar_real_ball_center, TauCeti.integral_Ioo_pow_mul_toSphere_real_univ]
    calc volume.real (ball c R) * a
        = ((∫ s in Ioo (0 : ℝ) R, s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1)) *
            volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1))) * a := by
          rw [hvol_ball]
      _ = ∫ s in Ioo (0 : ℝ) R,
            s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) *
              (volume.toSphere.real
                (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) * a) := by
          rw [mul_assoc, ← integral_mul_const]
      _ ≤ ∫ s in Ioo (0 : ℝ) R, s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) •
            ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ψ (c + s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere :=
          setIntegral_mono_on hrad_int hrhs_int measurableSet_Ioo hpt_le

/-- **Baire Decreasing Continuous Approximation** on a nonempty set `K`: for any upper
semicontinuous `f : ℝ^N → EReal` bounded above by `C` on `K`, there exists an antitone sequence
of continuous functions `ψ m : ℝ^N → ℝ` with `f ≤ ψ m ≤ C` on `K` and `ψ m x → f x` in `EReal`
at every `x ∈ K`. -/
private lemma exists_antitone_continuous_approx_of_usc
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKne : K.Nonempty)
    {f : EuclideanSpace ℝ (Fin N) → EReal} (hf_usc : UpperSemicontinuousOn f K)
    {C : ℝ} (hC : ∀ x ∈ K, f x ≤ (C : EReal)) :
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ m, Continuous (ψ m)) ∧
      (∀ m, ∀ x ∈ K, f x ≤ (ψ m x : EReal) ∧ ψ m x ≤ C) ∧
      (∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x, ψ n x ≤ ψ m x) ∧
      (∀ x ∈ K, ∀ b : ℝ, f x < (b : EReal) → ∃ m, ψ m x ≤ b) := by
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m y ↦
    (max (f y) ((-(m : ℝ) : ℝ) : EReal)).toReal
  have hg_ge : ∀ m : ℕ, ∀ y ∈ K, f y ≤ (g m y : EReal) := fun m y hy ↦ by
    have hle : max (f y) ((-(m : ℝ) : ℝ) : EReal) ≤ ((max C (-(m : ℝ)) : ℝ) : EReal) := by
      refine max_le ((hC y hy).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
        (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
    have hnt : max (f y) ((-(m : ℝ) : ℝ) : EReal) ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top _)).ne
    have hnb : max (f y) ((-(m : ℝ) : ℝ) : EReal) ≠ ⊥ := fun hb ↦
      EReal.coe_ne_bot (-(m : ℝ)) (le_bot_iff.mp ((le_max_right _ _).trans_eq hb))
    rw [show (g m y : EReal) = max (f y) ((-(m : ℝ) : ℝ) : EReal) from
      EReal.coe_toReal hnt hnb]
    exact le_max_left _ _
  have hg_le_C : ∀ m : ℕ, -(m : ℝ) ≤ C → ∀ y ∈ K, g m y ≤ C := fun m hmC y hy ↦ by
    have hle : max (f y) ((-(m : ℝ) : ℝ) : EReal) ≤ (C : EReal) :=
      max_le (hC y hy) (EReal.coe_le_coe_iff.mpr hmC)
    have hnt : max (f y) ((-(m : ℝ) : ℝ) : EReal) ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top _)).ne
    have hnb : max (f y) ((-(m : ℝ) : ℝ) : EReal) ≠ ⊥ := fun hb ↦
      EReal.coe_ne_bot (-(m : ℝ)) (le_bot_iff.mp ((le_max_right _ _).trans_eq hb))
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hnt hnb]
    exact hle
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (-C)
  let k : ℕ → ℕ := fun m ↦ m + M₀
  have hk_le : ∀ m, -((k m : ℕ) : ℝ) ≤ C := fun m ↦ by
    have : (M₀ : ℝ) ≤ (k m : ℝ) := Nat.cast_le.mpr (Nat.le_add_left M₀ m)
    linarith
  let ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    sSup ((fun y ↦ g (k m) y - (k m : ℝ) * ‖x - y‖) '' K)
  have hbdd : ∀ m x, BddAbove ((fun y ↦ g (k m) y - (k m : ℝ) * ‖x - y‖) '' K) := fun m x ↦
    ⟨C, by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hg_le_C (k m) (hk_le m) y hy
      have h2 : 0 ≤ (k m : ℝ) * ‖x - y‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      linarith⟩
  have hne : ∀ m x, ((fun y ↦ g (k m) y - (k m : ℝ) * ‖x - y‖) '' K).Nonempty := fun m x ↦
    hKne.image _
  have hψ_lip : ∀ m x₁ x₂, |ψ m x₁ - ψ m x₂| ≤ (k m : ℝ) * ‖x₁ - x₂‖ := fun m x₁ x₂ ↦ by
    have h1 : ∀ a b : EuclideanSpace ℝ (Fin N), ψ m a - ψ m b ≤ (k m : ℝ) * ‖a - b‖ := fun a b ↦ by
      rw [sub_le_iff_le_add]
      refine csSup_le (hne m a) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hle_b : g (k m) y - (k m : ℝ) * ‖b - y‖ ≤ ψ m b :=
        le_csSup (hbdd m b) ⟨y, hy, rfl⟩
      have htri : ‖b - y‖ ≤ ‖a - y‖ + ‖a - b‖ := by
        calc ‖b - y‖ = ‖(b - a) + (a - y)‖ := by abel_nf
          _ ≤ ‖b - a‖ + ‖a - y‖ := norm_add_le _ _
          _ = ‖a - y‖ + ‖a - b‖ := by rw [norm_sub_rev, add_comm]
      have hkm0 : (0 : ℝ) ≤ (k m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : ψ m x₂ - ψ m x₁ ≤ (k m : ℝ) * ‖x₁ - x₂‖ := by
      simpa [norm_sub_rev] using h1 x₂ x₁
    exact abs_le.mpr ⟨by linarith, h1 x₁ x₂⟩
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro m
    refine Metric.continuous_iff.mpr fun x ε hε ↦
      ⟨ε / ((k m : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hkm0 : (0 : ℝ) ≤ (k m : ℝ) := Nat.cast_nonneg _
    calc |ψ m y - ψ m x| ≤ (k m : ℝ) * ‖y - x‖ := hψ_lip m y x
      _ < (k m : ℝ) * (ε / ((k m : ℝ) + 1)) + 1 * (ε / ((k m : ℝ) + 1)) := by
          have hlt : ‖y - x‖ < ε / ((k m : ℝ) + 1) := by simpa [dist_eq_norm] using hy
          have h1 : (k m : ℝ) * ‖y - x‖ ≤ (k m : ℝ) * (ε / ((k m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlt.le hkm0
          have h2 : 0 < 1 * (ε / ((k m : ℝ) + 1)) := by positivity
          linarith
      _ = ε := by field_simp
  · intro m x hx
    refine ⟨(hg_ge (k m) x hx).trans (EReal.coe_le_coe_iff.mpr ?_), ?_⟩
    · have hmem : g (k m) x - (k m : ℝ) * ‖x - x‖ ∈
          (fun y ↦ g (k m) y - (k m : ℝ) * ‖x - y‖) '' K := ⟨x, hx, rfl⟩
      simpa using le_csSup (hbdd m x) hmem
    · refine csSup_le (hne m x) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hg_le_C (k m) (hk_le m) y hy
      have h2 : 0 ≤ (k m : ℝ) * ‖x - y‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      linarith
  · intro m n hmn x
    refine csSup_le (hne n x) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hkn_ge : (k m : ℝ) ≤ (k n : ℝ) := Nat.cast_le.mpr (Nat.add_le_add_right hmn M₀)
    have hg_mono : g (k n) y ≤ g (k m) y := by
      have hle : max (f y) ((-(k n : ℝ) : ℝ) : EReal) ≤
          max (f y) ((-(k m : ℝ) : ℝ) : EReal) :=
        max_le_max le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
      have hntm : max (f y) ((-(k m : ℝ) : ℝ) : EReal) ≠ ⊤ :=
        ((max_le (hC y hy) (EReal.coe_le_coe_iff.mpr (hk_le m))).trans_lt
          (EReal.coe_lt_top _)).ne
      have hntn : max (f y) ((-(k n : ℝ) : ℝ) : EReal) ≠ ⊤ :=
        ((max_le (hC y hy) (EReal.coe_le_coe_iff.mpr (hk_le n))).trans_lt
          (EReal.coe_lt_top _)).ne
      have hnbm : max (f y) ((-(k m : ℝ) : ℝ) : EReal) ≠ ⊥ := fun hb ↦
        EReal.coe_ne_bot _ (le_bot_iff.mp ((le_max_right _ _).trans_eq hb))
      have hnbn : max (f y) ((-(k n : ℝ) : ℝ) : EReal) ≠ ⊥ := fun hb ↦
        EReal.coe_ne_bot _ (le_bot_iff.mp ((le_max_right _ _).trans_eq hb))
      rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hntn hnbn, EReal.coe_toReal hntm hnbm]
    calc g (k n) y - (k n : ℝ) * ‖x - y‖
        ≤ g (k m) y - (k m : ℝ) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      _ ≤ ψ m x := le_csSup (hbdd m x) ⟨y, hy, rfl⟩
  · intro x hx b hb
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hf_usc x hx (b : EReal) hb)
    obtain ⟨m, hm⟩ := exists_nat_ge (max (-b) ((C - b) / δ))
    refine ⟨m, csSup_le (hne m x) ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hkm_ge_m : (m : ℝ) ≤ (k m : ℝ) := Nat.cast_le.mpr (Nat.le_add_right m M₀)
    have hneg_le : -((k m : ℕ) : ℝ) ≤ b := by
      have : -b ≤ (m : ℝ) := (le_max_left _ _).trans hm
      linarith
    by_cases hyx : ‖x - y‖ < δ
    · have hyb : f y < (b : EReal) :=
        hδ ⟨by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hyx, hy⟩
      have hgy : g (k m) y ≤ b := by
        have hle : max (f y) ((-(k m : ℝ) : ℝ) : EReal) ≤ (b : EReal) :=
          max_le hyb.le (EReal.coe_le_coe_iff.mpr hneg_le)
        have hnt : max (f y) ((-(k m : ℝ) : ℝ) : EReal) ≠ ⊤ :=
          (hle.trans_lt (EReal.coe_lt_top _)).ne
        have hnb : max (f y) ((-(k m : ℝ) : ℝ) : EReal) ≠ ⊥ := fun hbot ↦
          EReal.coe_ne_bot _ (le_bot_iff.mp ((le_max_right _ _).trans_eq hbot))
        rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hnt hnb]
      have h2 : 0 ≤ (k m : ℝ) * ‖x - y‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      linarith
    · push Not at hyx
      have h1 : g (k m) y ≤ C := hg_le_C (k m) (hk_le m) y hy
      have h2 : (C - b) / δ ≤ (k m : ℝ) := ((le_max_right _ _).trans hm).trans hkm_ge_m
      have h3 : C - b ≤ (k m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h2
      have h4 : (k m : ℝ) * δ ≤ (k m : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hyx (Nat.cast_nonneg _)
      linarith

/-- **`ENNReal` Ball Mean-Value Inequality** for any upper semicontinuous function with harmonic
comparison. -/
private lemma lintegral_sub_le_of_hasHarmonicComparisonOn (hN : N ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → EReal}
    (hf_usc : UpperSemicontinuousOn f U) (hf_comp : HasHarmonicComparisonOn U f)
    {c : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R) (hball : closedBall c R ⊆ U)
    {C : ℝ} (hC : ∀ y ∈ closedBall c R, f y ≤ (C : EReal)) :
    ∫⁻ y in ball c R, ((C : EReal) - f y).toENNReal ∂volume ≤
      volume (ball c R) * ((C : EReal) - f c).toENNReal := by
  obtain ⟨ψ, hψ_cont, hψ_bd, hψ_anti, hψ_lim⟩ :=
    exists_antitone_continuous_approx_of_usc ⟨c, mem_closedBall_self hR.le⟩
      (hf_usc.mono hball) hC
  let G : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun m y ↦ ENNReal.ofReal (C - ψ m y)
  have hG_meas : ∀ m, Measurable (G m) := fun m ↦
    ENNReal.continuous_ofReal.measurable.comp (continuous_const.sub (hψ_cont m)).measurable
  have hG_mono : Monotone G := fun m n hmn y ↦
    ENNReal.ofReal_le_ofReal (by linarith [hψ_anti hmn y])
  have hG_sup : ∀ y ∈ ball c R, (⨆ m, G m y) = ((C : EReal) - f y).toENNReal := by
    intro y hy
    have hy_cl : y ∈ closedBall c R := ball_subset_closedBall hy
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ ?_
      have h1 : (C : EReal) - (ψ m y : EReal) ≤ (C : EReal) - f y :=
        EReal.sub_le_sub le_rfl (hψ_bd m y hy_cl).1
      have h2 : ENNReal.ofReal (C - ψ m y) = ((C : EReal) - (ψ m y : EReal)).toENNReal := by
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [show G m y = ENNReal.ofReal (C - ψ m y) from rfl, h2]
      exact EReal.toENNReal_le_toENNReal h1
    · cases hfy : f y using EReal.rec with
      | top =>
        have := hC y hy_cl
        rw [hfy] at this
        exact absurd this (not_le.mpr (EReal.coe_lt_top C))
      | bot =>
        have htop : ((C : EReal) - ⊥).toENNReal = ⊤ := by simp
        rw [htop]
        refine eq_top_iff.mp (iSup_eq_top.mpr fun a ha ↦ ?_)
        obtain ⟨b, hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
        obtain ⟨m, hm⟩ := hψ_lim y hy_cl (C - b) (by rw [hfy]; exact EReal.bot_lt_coe _)
        refine ⟨m, hb.2.1.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩
      | coe a =>
        have heq : ((C : EReal) - (a : EReal)).toENNReal = ENNReal.ofReal (C - a) := by
          rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
        rw [heq]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        obtain ⟨m, hm⟩ := hψ_lim y hy_cl (a + (ε : ℝ))
          (by rw [hfy, EReal.coe_lt_coe_iff]; linarith)
        have hle : C - a ≤ (C - ψ m y) + (ε : ℝ) := by linarith
        calc ENNReal.ofReal (C - a)
            ≤ ENNReal.ofReal ((C - ψ m y) + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hle
          _ ≤ ENNReal.ofReal (C - ψ m y) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
          _ = G m y + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
          _ ≤ (⨆ n, G n y) + (ε : ℝ≥0∞) := by gcongr; exact le_iSup (fun n ↦ G n y) m
  have hlint_eq : ∫⁻ y in ball c R, ((C : EReal) - f y).toENNReal ∂volume =
      ⨆ m, ∫⁻ y in ball c R, G m y ∂volume := by
    rw [← lintegral_iSup (fun m ↦ hG_meas m) hG_mono]
    exact lintegral_congr_ae ((ae_restrict_iff' measurableSet_ball).mpr
      (Eventually.of_forall fun y hy ↦ (hG_sup y hy).symm))
  rw [hlint_eq]
  refine iSup_le fun m ↦ ?_
  have havg := le_setAverage_ball_of_le_continuous hN hf_comp hR hball (hψ_cont m).continuousOn
    (fun y hy ↦ (hψ_bd m y hy).1)
  cases hfc : f c using EReal.rec with
  | bot =>
    have htop : ((C : EReal) - ⊥).toENNReal = ⊤ := by simp
    rw [htop, ENNReal.mul_top (measure_ball_pos volume c hR).ne']
    exact le_top
  | top =>
    have := hC c (mem_closedBall_self hR.le)
    rw [hfc] at this
    exact absurd this (not_le.mpr (EReal.coe_lt_top C))
  | coe a =>
    rw [hfc, EReal.coe_le_coe_iff] at havg
    have hvol_pos : 0 < volume.real (ball c R) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume c hR).ne' measure_ball_lt_top.ne
    have hψ_int : IntegrableOn (ψ m) (ball c R) volume :=
      ((hψ_cont m).continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
        ball_subset_closedBall
    have hsub_int : IntegrableOn (fun y ↦ C - ψ m y) (ball c R) volume :=
      (integrableOn_const measure_ball_lt_top.ne).sub hψ_int
    have hsub_nn : 0 ≤ᵐ[volume.restrict (ball c R)] fun y ↦ C - ψ m y :=
      (ae_restrict_iff' measurableSet_ball).mpr
        (Eventually.of_forall fun y hy ↦ sub_nonneg.mpr (hψ_bd m y (ball_subset_closedBall hy)).2)
    rw [show ∫⁻ y in ball c R, G m y ∂volume =
        ENNReal.ofReal (∫ y in ball c R, (C - ψ m y) ∂volume) from
      (ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn).symm]
    rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hψ_int, setIntegral_const,
      smul_eq_mul]
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hvol_pos] at havg
    have hle_real : volume.real (ball c R) * C - ∫ y in ball c R, ψ m y ∂volume ≤
        volume.real (ball c R) * (C - a) := by linarith
    have heq_rhs : volume (ball c R) * ((C : EReal) - (a : EReal)).toENNReal =
        ENNReal.ofReal (volume.real (ball c R) * (C - a)) := by
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_mul (by positivity),
        measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [heq_rhs]
    exact ENNReal.ofReal_le_ofReal hle_real

/-- **`ENNReal` Ellipsoid Mean-Value Inequality**: for $1 \le k \le N$, any viscosity
$k$-subharmonic function $u$ on $\Omega$, any SPD matrix $M = S^2$ in the dual cone of
$\overline{\Gamma}_k$ with invertible symmetric square root $S$, and any upper bound $C$ on the
closed ellipsoid $x_0 + S(\overline{B_R(0)}) \subseteq \Omega$ ($R > 0$), the `ENNReal` integral
of $C - u(x_0 + S z)$ over `ball 0 R` is at most $\mathrm{vol}(B_R(0)) \cdot (C - u(x_0))$. -/
theorem lintegral_sub_le_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {M S Sinv : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (hM_dual : ∀ A : Matrix (Fin N) (Fin N) ℝ, IsKAdmissibleMatrix k A → 0 ≤ (M * A).trace)
    (hSherm : S.IsHermitian) (hSS : S * S = M) (hSSinv : S * Sinv = 1) (hSinvS : Sinv * S = 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hball : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, x₀ + matCLM S z ∈ Ω)
    {C : ℝ} (hC : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      u (x₀ + matCLM S z) ≤ (C : EReal)) :
    ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ((C : EReal) - u (x₀ + matCLM S z)).toENNReal ∂volume ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin N)) R) * ((C : EReal) - u x₀).toENNReal := by
  have hN : N ≠ 0 := by omega
  set U : Set (EuclideanSpace ℝ (Fin N)) := {z | x₀ + matCLM S z ∈ Ω}
  have hf_usc : UpperSemicontinuousOn (fun z ↦ u (x₀ + matCLM S z)) U :=
    hu.upperSemicontinuousOn.comp (continuous_const.add (matCLM S).continuous).continuousOn
      fun _ hz ↦ hz
  have hf_comp : HasHarmonicComparisonOn U (fun z ↦ u (x₀ + matCLM S z)) :=
    hasHarmonicComparisonOn_pullback hk1 hkN hu hM hM_dual hSherm hSS hSSinv hSinvS x₀
  have hres := lintegral_sub_le_of_hasHarmonicComparisonOn hN hf_usc hf_comp hR hball hC
  simpa using hres

/-- Every viscosity $k$-subharmonic function on $\Omega$ is bounded above on every compact
$K \subseteq \Omega$. -/
theorem exists_upper_bound_on_compact_of_isKSubharmonicOn {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ x ∈ K, u x ≤ (C : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by simp⟩
  · obtain ⟨a, haK, hmax⟩ := (hu.upperSemicontinuousOn.mono hKΩ).exists_isMaxOn hKne hK
    exact ⟨(u a).toReal, fun x hx ↦
      (hmax hx).trans (EReal.le_coe_toReal (hu.lt_top (hKΩ haK)).ne)⟩

/-- The identity matrix is positive definite on $\mathbb{R}^N$. -/
private lemma posDef_one : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  simp only [Matrix.one_mulVec, dotProduct, star_trivial]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun j ↦ x j * x j) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i))

/-- The identity matrix lies in the dual cone of $\overline{\Gamma}_k$ for $1 \le k \le N$. -/
private lemma one_in_dual_cone {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∀ A : Matrix (Fin N) (Fin N) ℝ, IsKAdmissibleMatrix k A →
      0 ≤ ((1 : Matrix (Fin N) (Fin N) ℝ) * A).trace := by
  intro A hA
  rw [Matrix.one_mul, ← elemSymmMatrix_one (hk1.trans hkN) A]
  exact ((isKAdmissibleMatrix_iff k A).mp hA).2 1 le_rfl hk1

/-- **Real-Valued Ellipsoid Mean-Value Inequality**: for $1 \le k \le N$, if $u$ is viscosity
$k$-subharmonic on $\Omega$, $M = S^2$ is SPD in the dual cone of $\overline{\Gamma}_k$ with
invertible symmetric square root $S$, $x_0 + S(\overline{B_R(0)}) \subseteq \Omega$ ($R > 0$),
and $u(x_0) \neq -\infty$, then $z \mapsto u_{\mathbb{R}}(x_0 + S z)$ is integrable on
`ball 0 R` and $u_{\mathbb{R}}(x_0)$ is at most its average over `ball 0 R`. -/
theorem ellipsoid_meanValue_toReal {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {M S Sinv : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (hM_dual : ∀ A : Matrix (Fin N) (Fin N) ℝ, IsKAdmissibleMatrix k A → 0 ≤ (M * A).trace)
    (hSherm : S.IsHermitian) (hSS : S * S = M) (hSSinv : S * Sinv = 1) (hSinvS : Sinv * S = 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hball : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, x₀ + matCLM S z ∈ Ω)
    (hx₀_fin : u x₀ ≠ ⊥) :
    IntegrableOn (fun z ↦ (u (x₀ + matCLM S z)).toReal)
        (ball (0 : EuclideanSpace ℝ (Fin N)) R) volume ∧
      (u x₀).toReal ≤
        ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) R, (u (x₀ + matCLM S z)).toReal ∂volume := by
  let φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun z ↦ x₀ + matCLM S z
  have hφ_cont : Continuous φ := continuous_const.add (matCLM S).continuous
  have hK : IsCompact (φ '' closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :=
    (isCompact_closedBall 0 R).image hφ_cont
  have hKΩ : φ '' closedBall (0 : EuclideanSpace ℝ (Fin N)) R ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩; exact hball z hz
  obtain ⟨C, hC'⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu hK hKΩ
  have hC : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, u (φ z) ≤ (C : EReal) :=
    fun z hz ↦ hC' (φ z) ⟨z, hz, rfl⟩
  have hlint := lintegral_sub_le_of_isKSubharmonicOn hk1 hkN hu hM hM_dual hSherm hSS hSSinv
    hSinvS hR hball hC
  have hx₀_mem : x₀ ∈ Ω := by simpa using hball 0 (mem_closedBall_self hR.le)
  have hx₀_eq : u x₀ = ((u x₀).toReal : EReal) :=
    (EReal.coe_toReal (hu.lt_top hx₀_mem).ne hx₀_fin).symm
  have hfin_rhs : volume (ball (0 : EuclideanSpace ℝ (Fin N)) R) *
      ((C : EReal) - u x₀).toENNReal < ⊤ := by
    rw [hx₀_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  have hlint_lt : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) R,
      ((C : EReal) - u (φ z)).toENNReal ∂volume < ⊤ := hlint.trans_lt hfin_rhs
  have hae_lt : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)),
      ((C : EReal) - u (φ z)).toENNReal < ⊤ := ae_lt_top'
    (by
      have hm_u : AEMeasurable (fun z ↦ u (φ z))
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) := by
        have husc : UpperSemicontinuousOn (fun z ↦ u (φ z))
            (ball (0 : EuclideanSpace ℝ (Fin N)) R) :=
          hu.upperSemicontinuousOn.comp hφ_cont.continuousOn fun z hz ↦
            hball z (ball_subset_closedBall hz)
        exact aemeasurable_restrict_of_measurable_subtype measurableSet_ball
          (upperSemicontinuousOn_iff_restrict.mpr husc).measurable
      exact (aemeasurable_const.sub hm_u).ereal_toENNReal) hlint_lt.ne
  have hae_ne_bot : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)),
      u (φ z) ≠ ⊥ := by
    filter_upwards [hae_lt] with z hz hbot
    rw [hbot] at hz
    simp at hz
  have hm_real : AEStronglyMeasurable (fun z ↦ (u (φ z)).toReal)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) := by
    have husc : UpperSemicontinuousOn (fun z ↦ u (φ z))
        (ball (0 : EuclideanSpace ℝ (Fin N)) R) :=
      hu.upperSemicontinuousOn.comp hφ_cont.continuousOn fun z hz ↦
        hball z (ball_subset_closedBall hz)
    exact (aemeasurable_restrict_of_measurable_subtype measurableSet_ball
      (upperSemicontinuousOn_iff_restrict.mpr husc).measurable).ereal_toReal.aestronglyMeasurable
  have hdiff_eq : (fun z ↦ ENNReal.ofReal (C - (u (φ z)).toReal)) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)]
      fun z ↦ ((C : EReal) - u (φ z)).toENNReal := by
    filter_upwards [hae_ne_bot, ae_restrict_mem measurableSet_ball] with z hnb hz
    have htop : u (φ z) ≠ ⊤ := (hu.lt_top (hball z (ball_subset_closedBall hz))).ne
    have hcoe : u (φ z) = ((u (φ z)).toReal : EReal) := (EReal.coe_toReal htop hnb).symm
    conv_rhs => rw [hcoe, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)]
      fun z ↦ C - (u (φ z)).toReal := by
    filter_upwards [hae_ne_bot, ae_restrict_mem measurableSet_ball] with z hnb hz
    have htop : u (φ z) ≠ ⊤ := (hu.lt_top (hball z (ball_subset_closedBall hz))).ne
    have hle : ((u (φ z)).toReal : EReal) ≤ (C : EReal) := by
      rw [EReal.coe_toReal htop hnb]; exact hC z (ball_subset_closedBall hz)
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hle)
  have hdiff_int : IntegrableOn (fun z ↦ C - (u (φ z)).toReal)
      (ball (0 : EuclideanSpace ℝ (Fin N)) R) volume := by
    refine ⟨aestronglyMeasurable_const.sub hm_real, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hdiff_nn, lintegral_congr_ae hdiff_eq]
    exact hlint_lt
  have hint_u : IntegrableOn (fun z ↦ (u (φ z)).toReal)
      (ball (0 : EuclideanSpace ℝ (Fin N)) R) volume := by
    have heq : (fun z ↦ (u (φ z)).toReal) = fun z ↦ C - (C - (u (φ z)).toReal) :=
      funext fun z ↦ by ring
    rw [heq]
    exact (integrableOn_const measure_ball_lt_top.ne).sub hdiff_int
  refine ⟨hint_u, ?_⟩
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hvol_pos]
  have hofReal : ENNReal.ofReal (∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (C - (u (φ z)).toReal) ∂volume) ≤
      ENNReal.ofReal
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R) * (C - (u x₀).toReal)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nn, lintegral_congr_ae hdiff_eq]
    have hrhs : ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R) *
          (C - (u x₀).toReal)) =
        volume (ball (0 : EuclideanSpace ℝ (Fin N)) R) * ((C : EReal) - u x₀).toENNReal := by
      conv_rhs => rw [hx₀_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hrhs]
    exact hlint
  have hC_ge : (u x₀).toReal ≤ C := by
    have h0 := hC 0 (mem_closedBall_self hR.le)
    simp only [φ, map_zero, add_zero] at h0
    rw [hx₀_eq, EReal.coe_le_coe_iff] at h0
    exact h0
  have hreal_le : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) R, (C - (u (φ z)).toReal) ∂volume ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R) * (C - (u x₀).toReal) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hvol_pos.le (sub_nonneg.mpr hC_ge))).mp hofReal
  rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hint_u, setIntegral_const,
    smul_eq_mul] at hreal_le
  linarith

/-- **Real-Valued Ball Mean-Value Inequality**: for $1 \le k \le N$, if $u$ is viscosity
$k$-subharmonic on $\Omega$, $\overline{B_R(x_0)} \subseteq \Omega$ ($R > 0$), and
$u(x_0) \neq -\infty$, then $u_{\mathbb{R}}$ is integrable on `ball x₀ R` and
$u_{\mathbb{R}}(x_0)$ is at most its average over `ball x₀ R`. -/
theorem ball_meanValue_toReal {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hball : closedBall x₀ R ⊆ Ω) (hx₀_fin : u x₀ ≠ ⊥) :
    IntegrableOn (fun y ↦ (u y).toReal) (ball x₀ R) volume ∧
      (u x₀).toReal ≤ ⨍ y in ball x₀ R, (u y).toReal ∂volume := by
  have hres := ellipsoid_meanValue_toReal hk1 hkN hu posDef_one
    (one_in_dual_cone hk1 hkN) Matrix.isHermitian_one (Matrix.one_mul 1) (Matrix.one_mul 1)
    (Matrix.one_mul 1) hR (fun z hz ↦ hball (by
      simpa [matCLM_one, mem_closedBall, dist_eq_norm] using hz)) hx₀_fin
  have hshift_eq : (fun z ↦ (u (x₀ + matCLM (1 : Matrix (Fin N) (Fin N) ℝ) z)).toReal) =
      fun z ↦ (u (x₀ + z)).toReal := funext fun z ↦ by simp [matCLM_one]
  rw [hshift_eq] at hres
  have hind : (ball x₀ R).indicator (fun y ↦ (u y).toReal) =
      fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
        (fun z ↦ (u (x₀ + z)).toReal) (-x₀ + y) := by
    ext y
    by_cases hy : y ∈ ball x₀ R
    · have hy' : -x₀ + y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
        simpa [mem_ball, dist_eq_norm, neg_add_eq_sub] using hy
      simp [hy, hy']
    · have hy' : -x₀ + y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
        simpa [mem_ball, dist_eq_norm, neg_add_eq_sub] using hy
      simp [hy, hy']
  have hint : IntegrableOn (fun y ↦ (u y).toReal) (ball x₀ R) volume := by
    rw [← integrable_indicator_iff measurableSet_ball, hind]
    have h0 : Integrable ((ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
        (fun z ↦ (u (x₀ + z)).toReal)) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hres.1
    exact h0.comp_add_left (-x₀)
  refine ⟨hint, ?_⟩
  have hvol_eq : volume.real (ball x₀ R) = volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) R) :=
    Measure.addHaar_real_ball_center volume x₀ R
  have hint_eq : ∫ y in ball x₀ R, (u y).toReal ∂volume =
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) R, (u (x₀ + z)).toReal ∂volume := by
    rw [← integral_indicator measurableSet_ball, hind, integral_add_left_eq_self,
      integral_indicator measurableSet_ball]
  simpa [setAverage_eq, hvol_eq, hint_eq] using hres.2

/-- If a viscosity $k$-subharmonic function is finite at $x_0$, then it is finite a.e. on every
ball $\overline{B_R(x_0)} \subseteq \Omega$. -/
private lemma ball_ae_ne_bot_of_ne_bot {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsKSubharmonicOn k Ω u) {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hball : closedBall x₀ R ⊆ Ω) (hx₀_fin : u x₀ ≠ ⊥) :
    ∀ᵐ y ∂(volume.restrict (ball x₀ R)), u y ≠ ⊥ := by
  obtain ⟨C, hC⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu
    (isCompact_closedBall x₀ R) hball
  have hball' : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      x₀ + matCLM (1 : Matrix (Fin N) (Fin N) ℝ) z ∈ Ω := fun z hz ↦ hball (by
    simpa [matCLM_one, mem_closedBall, dist_eq_norm] using hz)
  have hC' : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      u (x₀ + matCLM (1 : Matrix (Fin N) (Fin N) ℝ) z) ≤ (C : EReal) := fun z hz ↦ hC _ (by
    simpa [matCLM_one, mem_closedBall, dist_eq_norm] using hz)
  have hlint := lintegral_sub_le_of_isKSubharmonicOn hk1 hkN hu posDef_one
    (one_in_dual_cone hk1 hkN) Matrix.isHermitian_one (Matrix.one_mul 1) (Matrix.one_mul 1)
    (Matrix.one_mul 1) hR hball' hC'
  have hx₀_eq : u x₀ = ((u x₀).toReal : EReal) :=
    (EReal.coe_toReal (hu.lt_top (hball (mem_closedBall_self hR.le))).ne hx₀_fin).symm
  have hfin_rhs : volume (ball (0 : EuclideanSpace ℝ (Fin N)) R) *
      ((C : EReal) - u x₀).toENNReal < ⊤ := by
    rw [hx₀_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  have hcongr : (fun z ↦
        ((C : EReal) - u (x₀ + matCLM (1 : Matrix (Fin N) (Fin N) ℝ) z)).toENNReal) =
      fun z ↦ ((C : EReal) - u (x₀ + z)).toENNReal := funext fun z ↦ by simp [matCLM_one]
  rw [hcongr] at hlint
  have hshift : ∫⁻ y in ball x₀ R, ((C : EReal) - u y).toENNReal ∂volume =
      ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ((C : EReal) - u (x₀ + z)).toENNReal ∂volume := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ x₀]
    congr 1; ext z
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
    · have hz' : x₀ + z ∈ ball x₀ R := by simpa [mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
    · have hz' : x₀ + z ∉ ball x₀ R := by simpa [mem_ball, dist_eq_norm] using hz
      simp [hz, hz']
  have hlint_lt : ∫⁻ y in ball x₀ R, ((C : EReal) - u y).toENNReal ∂volume < ⊤ := by
    rw [hshift]; exact hlint.trans_lt hfin_rhs
  have hae_lt : ∀ᵐ y ∂(volume.restrict (ball x₀ R)),
      ((C : EReal) - u y).toENNReal < ⊤ := ae_lt_top'
    (by
      have hm : AEMeasurable u (volume.restrict (ball x₀ R)) :=
        aemeasurable_restrict_of_measurable_subtype measurableSet_ball
          (upperSemicontinuousOn_iff_restrict.mpr
            (hu.upperSemicontinuousOn.mono (ball_subset_closedBall.trans hball))).measurable
      exact (aemeasurable_const.sub hm).ereal_toENNReal) hlint_lt.ne
  filter_upwards [hae_lt] with y hy hbot
  rw [hbot] at hy; simp at hy

/-- **A.e. Finiteness and Local Integrability in $\Phi^k(\Omega)$**: for $1 \le k \le N$ and any
open connected set $\Omega \subseteq \mathbb{R}^N$, every $u \in \Phi^k(\Omega)$ satisfies
$u \neq -\infty$ a.e. on $\Omega$ and $u_{\mathbb{R}} \in L^1_{\mathrm{loc}}(\Omega)$. -/
theorem ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : u ∈ PhiKSubharmonic k Ω) :
    (∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥) ∧
      LocallyIntegrableOn (fun x ↦ (u x).toReal) Ω volume := by
  obtain ⟨hu_ksh, hu_ne⟩ := (mem_phiKSubharmonic_iff u).mp hu
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    {x ∈ Ω | ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ Ω ∧
      (∀ᵐ y ∂(volume.restrict (ball x r)), u y ≠ ⊥) ∧
      IntegrableOn (fun y ↦ (u y).toReal) (ball x r) volume}
  have hmem_of_ne_bot : ∀ x ∈ Ω, u x ≠ ⊥ → x ∈ S := fun x hx hfin ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
    have hcl : closedBall x (r / 2) ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    exact ⟨hx, r / 2, half_pos hr, hcl,
      ball_ae_ne_bot_of_ne_bot hk1 hkN hu_ksh (half_pos hr) hcl hfin,
      (ball_meanValue_toReal hk1 hkN hu_ksh (half_pos hr) hcl hfin).1⟩
  have hS_ne : (Ω ∩ S).Nonempty := by
    obtain ⟨x₀, hx₀, hfin⟩ := hu_ne
    exact ⟨x₀, hx₀, hmem_of_ne_bot x₀ hx₀ hfin⟩
  have hS_open : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun x ⟨_, r, hr, hcl, hae, hint⟩ ↦ ⟨r, hr, fun y hy ↦ ?_⟩
    have hδ : 0 < (r - dist y x) / 2 := by
      have : dist y x < r := by simpa [mem_ball] using hy
      linarith
    have hsub : closedBall y ((r - dist y x) / 2) ⊆ ball x r := fun z hz ↦ by
      have h1 : dist z y ≤ (r - dist y x) / 2 := mem_closedBall.mp hz
      have h2 : dist y x < r := mem_ball.mp hy
      exact mem_ball.mpr (by linarith [dist_triangle z y x])
    refine ⟨hcl (ball_subset_closedBall hy), (r - dist y x) / 2, hδ,
      hsub.trans (ball_subset_closedBall.trans hcl),
      ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub) hae,
      hint.mono_set (ball_subset_closedBall.trans hsub)⟩
  have hSc_open : IsOpen (Ω \ S) := by
    refine Metric.isOpen_iff.mpr fun x ⟨hxΩ, hxS⟩ ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    refine ⟨r / 4, by positivity, fun y hy ↦
      ⟨hball (ball_subset_ball (by linarith) hy), fun hyS ↦ ?_⟩⟩
    obtain ⟨_, r', hr', _, hae', _⟩ := hyS
    set ρ : ℝ := min r' (r / 4 - dist y x)
    have hρ_pos : 0 < ρ := lt_min hr' (by linarith [mem_ball.mp hy])
    have hρ_sub : ball y ρ ⊆ ball x (r / 4) := fun z hz ↦ by
      have h1 : dist z y < ρ := mem_ball.mp hz
      have h2 : ρ ≤ r / 4 - dist y x := min_le_right _ _
      exact mem_ball.mpr (by linarith [dist_triangle z y x])
    have hae_ρ : ∀ᵐ z ∂(volume.restrict (ball y ρ)), u z ≠ ⊥ :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _)) hae'
    have hpos_m : volume.restrict (ball y ρ) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]
      exact (measure_ball_pos volume y hρ_pos).ne'
    have hne_fin : ∃ z ∈ ball y ρ, u z ≠ ⊥ := by
      by_contra! hall
      have h0 : ∀ᵐ z ∂(volume.restrict (ball y ρ)), False := by
        filter_upwards [hae_ρ, ae_restrict_mem measurableSet_ball] with z hz1 hz2
        exact hz1 (hall z hz2)
      exact hpos_m (by simpa using h0)
    obtain ⟨z, hz_mem, hz_fin⟩ := hne_fin
    have hz_x : dist z x < r / 4 := mem_ball.mp (hρ_sub hz_mem)
    have hcl_z : closedBall z (r / 2) ⊆ Ω := fun w hw ↦ hball (by
      have h1 : dist w z ≤ r / 2 := mem_closedBall.mp hw
      exact mem_ball.mpr (by linarith [dist_triangle w z x]))
    have hx_sub : closedBall x (r / 8) ⊆ ball z (r / 2) := fun w hw ↦ by
      have h1 : dist w x ≤ r / 8 := mem_closedBall.mp hw
      have h2 : dist x z < r / 4 := by rwa [dist_comm]
      exact mem_ball.mpr (by linarith [dist_triangle w x z])
    have hae_z := ball_ae_ne_bot_of_ne_bot hk1 hkN hu_ksh (half_pos hr) hcl_z hz_fin
    have hmv_z := ball_meanValue_toReal hk1 hkN hu_ksh (half_pos hr) hcl_z hz_fin
    exact hxS ⟨hxΩ, r / 8, by positivity, hx_sub.trans (ball_subset_closedBall.trans hcl_z),
      ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hx_sub) hae_z,
      hmv_z.1.mono_set (ball_subset_closedBall.trans hx_sub)⟩
  have hΩ_sub_S : Ω ⊆ S := by
    intro x hx
    by_contra hxS
    have hcov : Ω ⊆ S ∪ (Ω \ S) := fun y hy ↦ by
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · exact Or.inr ⟨hy, hyS⟩
    have hpre : IsPreconnected Ω := hΩ_conn.isPreconnected
    have hne2 : (Ω ∩ (Ω \ S)).Nonempty := ⟨x, hx, hx, hxS⟩
    obtain ⟨y, _, hy1, hy2⟩ := hpre S (Ω \ S) hS_open hSc_open hcov hS_ne hne2
    exact hy2.2 hy1
  have hloc : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ Ω ∧
      (∀ᵐ y ∂(volume.restrict (ball x r)), u y ≠ ⊥) ∧
      IntegrableOn (fun y ↦ (u y).toReal) (ball x r) volume := fun x hx ↦ (hΩ_sub_S hx).2
  choose r hr_pos hr_cl hr_ae hr_int using hloc
  have hcov_ball : Ω ⊆ ⋃ x : Ω, ball (x : EuclideanSpace ℝ (Fin N)) (r x.1 x.2) :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
      (fun x : Ω ↦ ball (x : EuclideanSpace ℝ (Fin N)) (r x.1 x.2))
      (fun _ ↦ isOpen_ball) hcov_ball
  refine ⟨?_, ?_⟩
  · let U : Set (EuclideanSpace ℝ (Fin N)) :=
      ⋃ x ∈ t, ball (x : EuclideanSpace ℝ (Fin N)) (r x.1 x.2)
    have hU_meas : MeasurableSet U := MeasurableSet.biUnion ht_cnt fun _ _ ↦ measurableSet_ball
    have hae_biUnion : ∀ᵐ y ∂(volume.restrict U), u y ≠ ⊥ := by
      rw [ae_restrict_iff' hU_meas]
      have hzero : volume (U ∩ {y | u y = ⊥}) = 0 := by
        have hinter : U ∩ {y | u y = ⊥} =
            ⋃ x ∈ t, (ball (x : EuclideanSpace ℝ (Fin N)) (r x.1 x.2) ∩ {y | u y = ⊥}) := by
          ext y
          simp only [U, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
          exact ⟨fun ⟨⟨i, hi, hb⟩, h⟩ ↦ ⟨i, hi, hb, h⟩, fun ⟨i, hi, hb, h⟩ ↦ ⟨⟨i, hi, hb⟩, h⟩⟩
        rw [hinter]
        refine (measure_biUnion_null_iff ht_cnt).mpr fun x _ ↦ ?_
        have h1 := hr_ae x.1 x.2
        rw [ae_restrict_iff' measurableSet_ball, ae_iff] at h1
        convert h1 using 2
        ext y; simp [and_comm]
      rw [ae_iff]
      convert hzero using 2
      ext y; simp
    exact ae_restrict_of_ae_restrict_of_subset ht_cov hae_biUnion
  · intro x hx
    refine ⟨ball x (r x hx),
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr_pos x hx))),
      hr_int x hx⟩

end EllipsoidMeanValue

end TauCeti.PDE
