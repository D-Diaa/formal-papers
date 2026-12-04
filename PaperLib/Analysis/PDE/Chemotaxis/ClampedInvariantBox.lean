/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.ClampedForcing
public import PaperLib.Analysis.PDE.Chemotaxis.MildDuhamel

import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Ball-Uniform Clamped Invariant Box and Chemical Gradient Control

This module combines the scalar-duality homogeneous Neumann heat Duhamel bounds (`MildDuhamel`) with
active-locus drift comparison (`DriftComparison`) to prove ball-uniform invariant-box and
`W^{1,q}(Ω)` chemical-gradient bounds for smoothly clamped chemotaxis slab solutions on smooth
bounded connected domains `Ω ⊆ ℝⁿ` (`n ≥ 2`, `q > n`, `0 ≤ α`).

## Main results

* `PaperLib.Analysis.PDE.divVec_chemotaxis_flux_at`: expanded divergence identity for the chemotaxis
  flux `(u * Ψ(v)) • ∇v`.
* `PaperLib.Analysis.PDE.unslabFun_properties`: curried space-time evaluation and regularity of
  `ParabolicC2HolderSpace` maps.
* `PaperLib.Analysis.PDE.exists_uniform_clamped_horizon_and_box`: uniform positive horizon `δ₀ > 0`,
  clamp box `[0, B_u] × [η, B_v]`, and `W^{1,q}(Ω)` bound `M_w1q` depending only on the initial
  `(C⁰, inf v₀, W^{1,q})` bounds `(M_u, η₀, M_v, R_w1q)`.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107, Theorem 3.1.
* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller–Segel
  model*, J. Differential Equations 248 (2010), 2889–2905.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity (
  continuousOnClosureToLp coeFn_continuousOnClosureToLp
  continuousOnClosureVecToLp coeFn_continuousOnClosureVecToLp
  memLp_of_continuousOn_closure smoothingExponent smoothingExponent_lt_one
  duhamelKernelIntegral duhamelKernelIntegral_pos)
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

/-! ### Section 1: Pointwise Flux Divergence, `Lp` Norm Helpers, and Unslab Regularity -/

section HelpersAndUnslab

/-- Pointwise expanded divergence identity for `(u * Ψ(v)) • ∇v` from local `ContDiffAt`
regularity at `x`, together with `ContDiffAt ℝ 1` of the flux vector field. -/
theorem divVec_chemotaxis_flux_at {n : ℕ} {Ψ : ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiffAt ℝ 1 Ψ (v x)) (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 1 (fun y ↦ (u y * Ψ (v y)) • gradient v y) x ∧
    TauCeti.PDE.divVec (fun y ↦ (u y * Ψ (v y)) • gradient v y) x =
      Ψ (v x) * ⟪gradient u x, gradient v x⟫_ℝ +
        u x * deriv Ψ (v x) * ‖gradient v x‖ ^ 2 +
        u x * Ψ (v x) * Δ v x := by
  have hv1 : ContDiffAt ℝ 1 v x := hv.of_le one_le_two
  have hgv_cd : ContDiffAt ℝ 1 (gradient v) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
      (hv.fderiv_right (m := 1) (by norm_num))
  have hflux_cd : ContDiffAt ℝ 1 (fun y ↦ (u y * Ψ (v y)) • gradient v y) x :=
    (hu.mul (hΨ.comp x hv1)).smul hgv_cd
  have hu_d : DifferentiableAt ℝ u x := hu.differentiableAt one_ne_zero
  have hv_d : DifferentiableAt ℝ v x := hv1.differentiableAt one_ne_zero
  have hΨ_fd : HasFDerivAt Ψ
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Ψ (v x))) (v x) :=
    (hΨ.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt
  have hΨv_fd : HasFDerivAt (fun y ↦ Ψ (v y)) (deriv Ψ (v x) • fderiv ℝ v x) x :=
    (hΨ_fd.comp x hv_d.hasFDerivAt).congr_fderiv (by ext w; simp [mul_comm])
  have hf_fd : HasFDerivAt (fun y ↦ u y * Ψ (v y))
      (Ψ (v x) • fderiv ℝ u x + (u x * deriv Ψ (v x)) • fderiv ℝ v x) x :=
    (hu_d.hasFDerivAt.mul hΨv_fd).congr_fderiv (by ext w; simp; ring)
  have hgr_f : gradient (fun y ↦ u y * Ψ (v y)) x =
      Ψ (v x) • gradient u x + (u x * deriv Ψ (v x)) • gradient v x := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ x) = _
    rw [hf_fd.fderiv, map_add, map_smul, map_smul]; rfl
  refine ⟨hflux_cd, ?_⟩
  rw [TauCeti.PDE.divVec_smul_fun hf_fd.differentiableAt (hgv_cd.differentiableAt one_ne_zero),
    TauCeti.PDE.divVec_gradient_eq_laplacian hv, hgr_f, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Pointwise linearity of `TauCeti.PDE.divVec` on differences of differentiable vector fields. -/
theorem divVec_sub_at {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    TauCeti.PDE.divVec (fun y ↦ F y - G y) x =
      TauCeti.PDE.divVec F x - TauCeti.PDE.divVec G x := by
  have hzero : TauCeti.PDE.divVec (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      0 := by
    simpa using TauCeti.PDE.divVec_eq_sum_single (F := 0) (differentiableAt_const 0)
  have hsum : TauCeti.PDE.divVec G x + TauCeti.PDE.divVec (-G) x = 0 := by
    rw [← TauCeti.PDE.divVec_add hG hG.neg,
      show (fun y ↦ G y + (-G) y) = 0 from funext fun y ↦ add_neg_cancel (G y), hzero]
  have hsub : (fun y ↦ F y - G y) = fun y ↦ F y + (-G) y :=
    funext fun y ↦ sub_eq_add_neg (F y) (G y)
  rw [hsub, TauCeti.PDE.divVec_add hF hG.neg]
  linarith

/-- Supremum control of the `L^q(Ω)` norm of a scalar function continuous on `closure Ω`. -/
theorem norm_continuousOnClosureToLp_le_sup {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q M : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure Ω)) (hbd : ∀ x ∈ closure Ω, |φ x| ≤ M) :
    ‖continuousOnClosureToLp Ω (ENNReal.ofReal q) φ‖ ≤
      max 1 ((volume Ω).toReal ^ (1 / q)) * M := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  set qnn : ℝ≥0∞ := ENNReal.ofReal q
  have hq_tr : qnn.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hae := coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded qnn hφ
  have he : eLpNorm (continuousOnClosureToLp Ω qnn φ) qnn (volume.restrict Ω) ≤
      ENNReal.ofReal (C_vol * M) := by
    rw [eLpNorm_congr_ae hae]
    have hmeas_φ : AEStronglyMeasurable φ (volume.restrict Ω) :=
      (hφ.mono subset_closure).aestronglyMeasurable hΩ.isOpen.measurableSet
    have hbd_ae : ∀ᵐ x ∂volume.restrict Ω, ‖φ x‖ ≤ M :=
      (ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hbd x (subset_closure hx)
    have h1 := eLpNorm_le_of_ae_bound (p := qnn) (μ := volume.restrict Ω) hmeas_φ hbd_ae
    rw [Measure.restrict_apply_univ, hq_tr, ← one_div,
      ← ENNReal.ofReal_toReal (hΩ.isBounded.measure_lt_top (μ := volume)).ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) hM))
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCvol_pos.le hM))

/-- Pointwise norm domination implies `L^q(Ω)` norm domination on `closure Ω`. -/
theorem norm_continuousOnClosureVecToLp_pointwise_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    {W G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW : ContinuousOn W (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hpt : ∀ x ∈ closure Ω, ‖W x‖ ≤ C * ‖G x‖) :
    ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) W‖ ≤
      C * ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) G‖ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hW_pow := norm_rpow_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded hq hW
  have hG_pow := norm_rpow_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded hq hG
  have hintW : IntegrableOn (fun x ↦ ‖W x‖ ^ q) Ω :=
    (((hW.norm).rpow_const fun _ _ ↦ Or.inr hq_pos.le).integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hintG : IntegrableOn (fun x ↦ C ^ q * ‖G x‖ ^ q) Ω :=
    (((hG.norm).rpow_const fun _ _ ↦ Or.inr hq_pos.le).integrableOn_compact
      hΩ.isCompact_closure |>.mono_set subset_closure).const_mul (C ^ q)
  set LW := continuousOnClosureVecToLp Ω (ENNReal.ofReal q) W
  set LG := continuousOnClosureVecToLp Ω (ENNReal.ofReal q) G
  have hpow_le : ‖LW‖ ^ q ≤ (C * ‖LG‖) ^ q := by
    rw [hW_pow, Real.mul_rpow hC (norm_nonneg LG), hG_pow, ← integral_const_mul]
    refine setIntegral_mono_on hintW hintG hΩ.isOpen.measurableSet fun x hx ↦ ?_
    exact (Real.rpow_le_rpow (norm_nonneg _) (hpt x (subset_closure hx)) hq_pos.le).trans_eq
      (Real.mul_rpow hC (norm_nonneg _))
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg LW) q) hpow_le
    (inv_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul (norm_nonneg LW), ← Real.rpow_mul (mul_nonneg hC (norm_nonneg LG)),
    mul_inv_cancel₀ hq_pos.ne', Real.rpow_one, Real.rpow_one] at hr

/-- Triangle inequality in `L^q(Ω)` for vector fields continuous on `closure Ω`. -/
theorem norm_continuousOnClosureVecToLp_add_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q : ℝ} (hq : 1 ≤ q)
    {W₁ W₂ W₃ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW₁ : ContinuousOn W₁ (closure Ω)) (hW₂ : ContinuousOn W₂ (closure Ω))
    (hW₃ : ContinuousOn W₃ (closure Ω)) (heq : EqOn W₃ (fun x ↦ W₁ x + W₂ x) Ω) :
    ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) W₃‖ ≤
      ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) W₁‖ +
        ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) W₂‖ := by
  set qnn : ℝ≥0∞ := ENNReal.ofReal q
  have : Fact (1 ≤ qnn) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  let L₁ := continuousOnClosureVecToLp Ω qnn W₁
  let L₂ := continuousOnClosureVecToLp Ω qnn W₂
  let L₃ := continuousOnClosureVecToLp Ω qnn W₃
  have hL_eq : L₃ = L₁ + L₂ := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet
        hΩ.isBounded qnn hW₃,
      Lp.coeFn_add L₁ L₂,
      coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded qnn hW₁,
      coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded qnn hW₂,
      ae_restrict_mem hΩ.isOpen.measurableSet] with x hx3 hadd hx1 hx2 hxΩ
    rw [hx3, hadd, Pi.add_apply, hx1, hx2, heq hxΩ]
  change ‖L₃‖ ≤ ‖L₁‖ + ‖L₂‖
  rw [hL_eq]
  exact norm_add_le _ _

/-- `W^{1,q}(Ω)` extended-norm bound from `C¹(closure Ω)` regularity and `C⁰`/`L^q` bounds. -/
theorem domainW1pENorm_le_of_c1_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {q M_v M_gr : ℝ} (hq : 1 ≤ q) (hMv : 0 ≤ M_v) (_ : 0 ≤ M_gr)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cd1 : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 v x)
    (hv_grad : ContinuousOn (gradient v) (closure Ω))
    (hv_bd : ∀ x ∈ closure Ω, |v x| ≤ M_v)
    (hgr_bd : ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) (gradient v)‖ ≤ M_gr) :
    domainW1pENorm Ω (ENNReal.ofReal q) v ≤
      ENNReal.ofReal (max 1 ((volume Ω).toReal ^ (1 / q)) * M_v + M_gr) := by
  set qnn : ℝ≥0∞ := ENNReal.ofReal q
  have : Fact (1 ≤ qnn) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hv_cont : ContinuousOn v (closure Ω) :=
    fun x hx ↦ (hv_cd1 x hx).continuousAt.continuousWithinAt
  have hv_cd_on : ContDiffOn ℝ 1 v Ω :=
    fun x hx ↦ (hv_cd1 x (subset_closure hx)).contDiffWithinAt
  obtain ⟨V, hV_val, hV_gr⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := ⟨Ω, hΩ.isOpen⟩) (p := qnn) hv_cd_on
    (memLp_of_continuousOn_closure hΩ.isOpen.measurableSet hΩ.isBounded qnn hv_cont)
    (memLp_of_continuousOn_closure hΩ.isOpen.measurableSet hΩ.isBounded qnn hv_grad)
  change _ =ᵐ[volume.restrict Ω] _ at hV_val hV_gr
  rw [domainW1pENorm_eq_of_hasWeakFDerivOn hΩ.isOpen Fact.out
      ((Lp.memLp (TauCeti.W1p.value V)).ae_eq hV_val)
      (Lp.memLp (TauCeti.W1p.gradient V))
      ((TauCeti.W1p.hasWeakFDerivOn V).congr_ae hV_val)]
  have he1 : eLpNorm v qnn (volume.restrict Ω) =
      ENNReal.ofReal ‖continuousOnClosureToLp Ω qnn v‖ := by
    rw [← eLpNorm_congr_ae (coeFn_continuousOnClosureToLp
      hΩ.isOpen.measurableSet hΩ.isBounded qnn hv_cont), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  have he2 : eLpNorm (TauCeti.W1p.gradient V) qnn (volume.restrict Ω) =
      ENNReal.ofReal ‖continuousOnClosureVecToLp Ω qnn (gradient v)‖ := by
    rw [eLpNorm_congr_ae (hV_gr.trans (coeFn_continuousOnClosureVecToLp
      hΩ.isOpen.measurableSet hΩ.isBounded qnn hv_grad).symm), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  have hval_le := norm_continuousOnClosureToLp_le_sup hΩ hq hMv hv_cont hv_bd
  rw [he1, he2, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (add_le_add hval_le hgr_bd)

/-- Curried space-time evaluation of a `ParabolicC2HolderSpace` map via `timeExtension`. -/
def unslabFun {n : ℕ} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  timeExtension hab.le U x t

/-- Pointwise and regularity properties of `unslabFun U` on `[a, b]`. -/
theorem unslabFun_properties {n : ℕ} {a b : ℝ} {hab : a < b}
    (U : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ {t : ℝ} (ht : t ∈ Icc a b),
      unslabFun U x t = U (slabMk x ⟨t, ht⟩)) ∧
    Continuous (Function.uncurry (unslabFun U)) ∧
    (∀ {t : ℝ} (_ht : t ∈ Icc a b), ContDiff ℝ 2 (fun y ↦ unslabFun U y t)) ∧
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ unslabFun U y p.2) p.1)
      (univ ×ˢ Icc a b) ∧
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ unslabFun U y p.2) p.1)
      (univ ×ˢ Icc a b) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ {s : ℝ} (hs : s ∈ Ioo a b),
      HasDerivAt (unslabFun U x) (timeDerivL U (slabMk x ⟨s, Ioo_subset_Icc_self hs⟩)) s) := by
  have heval : ∀ x : EuclideanSpace ℝ (Fin n), ∀ {t : ℝ} (ht : t ∈ Icc a b),
      unslabFun U x t = U (slabMk x ⟨t, ht⟩) := fun x _ ht ↦ by
    dsimp only [unslabFun]
    rw [timeExtension_def]
    dsimp only
    rw [projIcc_of_mem hab.le ht]
  have hcont : Continuous (Function.uncurry (unslabFun U)) := by
    have hfun : Function.uncurry (unslabFun U) = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        U (slabMk p.1 (projIcc a b hab.le p.2)) :=
      funext fun p ↦ by dsimp only [Function.uncurry, unslabFun]; rw [timeExtension_def]
    rw [hfun]
    exact (valueL U).continuous.comp (continuous_slabMk.comp (continuous_fst.prodMk
      ((continuous_projIcc (h := hab.le)).comp continuous_snd)))
  have hcd2 : ∀ {t : ℝ} (ht : t ∈ Icc a b), ContDiff ℝ 2 (fun y ↦ unslabFun U y t) :=
    fun ht ↦ by
      have hf : (fun y ↦ unslabFun U y _) = fun y ↦ U (slabMk y ⟨_, ht⟩) :=
        funext fun y ↦ heval y ht
      rw [hf]; exact U.contDiff_spatialSlice ⟨_, ht⟩
  have hgrad_c : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ unslabFun U y p.2) p.1)
      (univ ×ˢ Icc a b) := by
    let g_amb : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (spatialFDerivL U (slabMk p.1 (projIcc a b hab.le p.2)))
    have hg_cont : Continuous g_amb :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((spatialFDerivL U).continuous.comp (continuous_slabMk.comp (continuous_fst.prodMk
          ((continuous_projIcc (h := hab.le)).comp continuous_snd))))
    refine hg_cont.continuousOn.congr fun p hp ↦ ?_
    have hp2 : p.2 ∈ Icc a b := hp.2
    have hf : (fun y ↦ unslabFun U y p.2) = fun y ↦ U (slabMk y ⟨p.2, hp2⟩) :=
      funext fun y ↦ heval y hp2
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ unslabFun U y p.2) p.1) =
      (InnerProductSpace.toDual ℝ _).symm (spatialFDerivL U (slabMk p.1 (projIcc a b hab.le p.2)))
    rw [hf, projIcc_of_mem hab.le hp2, ← U.fderiv_eq ⟨p.2, hp2⟩ p.1]
  have hlap_c : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ unslabFun U y p.2) p.1)
      (univ ×ˢ Icc a b) := by
    have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    let l_amb : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
      laplacianHolderL hα U (slabMk p.1 (projIcc a b hab.le p.2))
    have hl_cont : Continuous l_amb :=
      (laplacianHolderL hα U).continuous.comp (continuous_slabMk.comp
        (continuous_fst.prodMk ((continuous_projIcc (h := hab.le)).comp continuous_snd)))
    refine hl_cont.continuousOn.congr fun p hp ↦ ?_
    have hp2 : p.2 ∈ Icc a b := hp.2
    have hf : (fun y ↦ unslabFun U y p.2) = fun y ↦ U (slabMk y ⟨p.2, hp2⟩) :=
      funext fun y ↦ heval y hp2
    change Δ (fun y ↦ unslabFun U y p.2) p.1 =
      laplacianHolderL hα U (slabMk p.1 (projIcc a b hab.le p.2))
    rw [hf, laplacian_spatialSlice_eq_laplacianHolderL U ⟨p.2, hp2⟩ p.1,
      projIcc_of_mem hab.le hp2]
  exact ⟨heval, hcont, hcd2, hgrad_c, hlap_c, fun x s hs ↦
    (U.hasTimeDerivWithinAt x ⟨s, Ioo_subset_Icc_self hs⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

end HelpersAndUnslab

/-! ### Section 2: Ball-Uniform Clamped Invariant Box and `W^{1,q}` Control -/

section UniformInvariantBox

private lemma lower_barrier_pde_ineq {dt dx α val bar g0 : ℝ}
    (hpde : dt - dx + α * val = g0) (hg0 : 0 ≤ g0) :
    -α * (val - bar) ≤ (dt - -α * bar) - dx := by linarith

private lemma upper_barrier_pde_ineq {dt dx a g0 K : ℝ}
    (hpde : dt - dx + a = g0) (ha : 0 ≤ a) (hgK : g0 ≤ K) :
    (dt - K) - dx ≤ 0 := by linarith

private lemma dt_eq_of_v_pde {dt dx a g0 : ℝ} (hpde : dt - dx + a = g0) :
    dt = dx - a + g0 := by linarith

private lemma dt_eq_of_u_pde {dt dx dv f0 : ℝ} (hpde : dt - dx = -dv + f0) :
    dt = dx - dv + f0 := by linarith

private lemma clamped_chemical_lower_open {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v η₀ T t₁ : ℝ}
    (hd₂ : 0 < d₂) {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hg_cl_nn : ∀ u ≥ 0, ∀ v : ℝ, 0 ≤ clampG g B_u η B_v u v)
    (hT : 0 < T) (ht₁ : t₁ ∈ Ioo 0 T)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hv₀_lo : ∀ x ∈ closure Ω, η₀ ≤ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 t₁, η₀ * Real.exp (-α * t) ≤ unslabFun V x t := by
  obtain ⟨hV_ev, hV_cont, hV_cd2, -, -, hV_dt⟩ := unslabFun_properties V
  have ht₁_sub : Ioc 0 t₁ ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  let bar_lo : ℝ → ℝ := fun s ↦ η₀ * Real.exp (-α * s)
  have hlo_d : ∀ s : ℝ, HasDerivAt bar_lo (-α * bar_lo s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    exact (hlin.exp.const_mul η₀).congr_deriv (by dsimp [bar_lo]; ring)
  have hlo_all : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 t₁, 0 ≤ unslabFun V x t - bar_lo t :=
    parabolic_neumann_drift_min_nonneg hn hΩ
      (t₀ := 0) (T := t₁) (A := d₂) (B := 0) (L := -α)
      (α := fun _ _ ↦ d₂) (b := fun _ _ ↦ 0)
      (v := fun y s ↦ unslabFun V y s - bar_lo s)
      (fun _ _ _ _ ↦ hd₂.le) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp)
      (hV_cont.continuousOn.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).continuousOn)
      (fun y _ s hs ↦ ((hV_dt y (ht₁_sub hs)).sub (hlo_d s)).differentiableAt)
      (fun s hs y _ ↦
        (hV_cd2 (Ioo_subset_Icc_self (ht₁_sub hs))).contDiffAt.sub contDiffAt_const)
      (fun s hs y _ ↦ ((hV_cd2 (Ioo_subset_Icc_self (ht₁_sub hs))).differentiable
        (by norm_num) y).sub (differentiableAt_const _))
      (fun y hy s hs _ ↦ by
        have hs_oo := ht₁_sub hs
        have hs_cc := Ioo_subset_Icc_self hs_oo
        have hp_cl : (slabMk y ⟨s, hs_cc⟩ : ParabolicSpaceTime _).space ∈ closure Ω := by
          rw [space_slabMk]; exact subset_closure hy
        have hdt_eq : deriv (fun r ↦ unslabFun V y r - bar_lo r) s =
            timeDerivL V (slabMk y ⟨s, hs_cc⟩) - -α * bar_lo s :=
          ((hV_dt y hs_oo).sub (hlo_d s)).deriv
        have hlap_eq : Δ (fun z ↦ unslabFun V z s - bar_lo s) y =
            Δ (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) y := by
          have hf : (fun z ↦ unslabFun V z s - bar_lo s) =
              (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) - fun _ ↦ bar_lo s :=
            funext fun z ↦ by rw [hV_ev z hs_cc]; rfl
          rw [hf, (V.contDiff_spatialSlice ⟨s, hs_cc⟩).contDiffAt.laplacian_sub contDiffAt_const]
          simp [InnerProductSpace.laplacian_const]
        have hpde := hsol.2.2.2 (slabMk y ⟨s, hs_cc⟩) hp_cl
        simp only [space_slabMk, slabTime_slabMk] at hpde
        have hg0 := hg_cl_nn _ (hsol.1 _ hp_cl) (V (slabMk y ⟨s, hs_cc⟩))
        rw [hdt_eq, hlap_eq, hV_ev y hs_cc, inner_zero_left, add_zero]
        exact lower_barrier_pde_ineq hpde hg0)
      (fun y hy s hs _ ν hν ↦ by
        have hs_cc := Ioo_subset_Icc_self (ht₁_sub hs)
        have hf : (fun z ↦ unslabFun V z s - bar_lo s) =
            (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) - fun _ ↦ bar_lo s :=
          funext fun z ↦ by rw [hV_ev z hs_cc]; rfl
        have hgr : gradient (fun z ↦ unslabFun V z s - bar_lo s) y =
            gradient (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) y := by
          rw [hf, TauCeti.gradient_sub
            ((V.contDiff_spatialSlice ⟨s, hs_cc⟩).differentiable (by norm_num) y)
            (differentiableAt_const _)]
          simp [gradient]
        rw [hgr, (hsol.2.1 ⟨s, hs_cc⟩ y hy ν hν).2])
      (fun y hy ↦ by
        dsimp [bar_lo]
        rw [hV_ev y (left_mem_Icc.mpr hT.le), mul_zero, Real.exp_zero, mul_one]
        exact sub_nonneg.mpr (hv₀_lo y hy))
  exact fun x hx t ht ↦ sub_nonneg.mp (hlo_all x hx t ht)

private lemma clamped_chemical_upper_open {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K η₀ M_v T t₁ : ℝ}
    (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hη₀_pos : 0 < η₀)
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hK_G0 : ∀ p : ℝ × ℝ, |clampG g B_u η B_v p.1 p.2| ≤ K)
    (hT : 0 < T) (ht₁ : t₁ ∈ Ioo 0 T)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hlo : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 t₁, η₀ * Real.exp (-α * t) ≤ unslabFun V x t)
    (hv₀_hi : ∀ x ∈ closure Ω, V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ≤ M_v) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 t₁, unslabFun V x t ≤ M_v + K * t := by
  obtain ⟨hV_ev, hV_cont, hV_cd2, -, -, hV_dt⟩ := unslabFun_properties V
  have ht₁_sub : Ioc 0 t₁ ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  let bar_hi : ℝ → ℝ := fun s ↦ M_v + K * s
  have hhi_d : ∀ s : ℝ, HasDerivAt bar_hi K s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ K * r) K s := by
      simpa using (hasDerivAt_id s).const_mul K
    exact ((hasDerivAt_const s M_v).add hlin).congr_deriv (by ring)
  have hhi_all : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 t₁, unslabFun V x t - bar_hi t ≤ 0 :=
    parabolic_neumann_drift_max_nonpos hn hΩ
      (t₀ := 0) (T := t₁) (A := d₂) (B := 0) (L := 0)
      (α := fun _ _ ↦ d₂) (b := fun _ _ ↦ 0)
      (w := fun y s ↦ unslabFun V y s - bar_hi s)
      (fun _ _ _ _ ↦ hd₂.le) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp)
      (hV_cont.continuousOn.sub (continuous_const.add
        (continuous_const.mul continuous_snd)).continuousOn)
      (fun y _ s hs ↦ ((hV_dt y (ht₁_sub hs)).sub (hhi_d s)).differentiableAt)
      (fun s hs y _ ↦
        (hV_cd2 (Ioo_subset_Icc_self (ht₁_sub hs))).contDiffAt.sub contDiffAt_const)
      (fun s hs y _ ↦ ((hV_cd2 (Ioo_subset_Icc_self (ht₁_sub hs))).differentiable
        (by norm_num) y).sub (differentiableAt_const _))
      (fun y hy s hs _ ↦ by
        have hs_oo := ht₁_sub hs
        have hs_cc := Ioo_subset_Icc_self hs_oo
        have hy_cl : y ∈ closure Ω := subset_closure hy
        have hp_cl : (slabMk y ⟨s, hs_cc⟩ : ParabolicSpaceTime _).space ∈ closure Ω := by
          rw [space_slabMk]; exact hy_cl
        have hdt_eq : deriv (fun r ↦ unslabFun V y r - bar_hi r) s =
            timeDerivL V (slabMk y ⟨s, hs_cc⟩) - K :=
          ((hV_dt y hs_oo).sub (hhi_d s)).deriv
        have hlap_eq : Δ (fun z ↦ unslabFun V z s - bar_hi s) y =
            Δ (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) y := by
          have hf : (fun z ↦ unslabFun V z s - bar_hi s) =
              (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) - fun _ ↦ bar_hi s :=
            funext fun z ↦ by rw [hV_ev z hs_cc]; rfl
          rw [hf, (V.contDiff_spatialSlice ⟨s, hs_cc⟩).contDiffAt.laplacian_sub contDiffAt_const]
          simp [InnerProductSpace.laplacian_const]
        have hVp : 0 < V (slabMk y ⟨s, hs_cc⟩) := by
          rw [← hV_ev y hs_cc]
          exact (mul_pos hη₀_pos (Real.exp_pos _)).trans_le (hlo y hy_cl s ⟨hs.1.le, hs.2⟩)
        have hαV : 0 ≤ α * V (slabMk y ⟨s, hs_cc⟩) := mul_nonneg hα_nn hVp.le
        have hgK : clampG g B_u η B_v (U (slabMk y ⟨s, hs_cc⟩)) (V (slabMk y ⟨s, hs_cc⟩)) ≤ K :=
          (le_abs_self _).trans (hK_G0 (_, _))
        have hpde := hsol.2.2.2 (slabMk y ⟨s, hs_cc⟩) hp_cl
        simp only [space_slabMk, slabTime_slabMk] at hpde
        rw [hdt_eq, hlap_eq, inner_zero_left, add_zero, zero_mul]
        exact upper_barrier_pde_ineq hpde hαV hgK)
      (fun y hy s hs _ ν hν ↦ by
        have hs_cc := Ioo_subset_Icc_self (ht₁_sub hs)
        have hf : (fun z ↦ unslabFun V z s - bar_hi s) =
            (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) - fun _ ↦ bar_hi s :=
          funext fun z ↦ by rw [hV_ev z hs_cc]; rfl
        have hgr : gradient (fun z ↦ unslabFun V z s - bar_hi s) y =
            gradient (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) y := by
          rw [hf, TauCeti.gradient_sub
            ((V.contDiff_spatialSlice ⟨s, hs_cc⟩).differentiable (by norm_num) y)
            (differentiableAt_const _)]
          simp [gradient]
        rw [hgr, (hsol.2.1 ⟨s, hs_cc⟩ y hy ν hν).2])
      (fun y hy ↦ by
        dsimp [bar_hi]
        rw [hV_ev y (left_mem_Icc.mpr hT.le), mul_zero, add_zero]
        exact sub_nonpos.mpr (hv₀_hi y hy))
  exact fun x hx t ht ↦ sub_nonpos.mp (hhi_all x hx t ht)

private lemma clamped_chemical_barrier_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K η₀ M_v T : ℝ}
    (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (_hK_pos : 0 < K) (hη₀_pos : 0 < η₀)
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hg_cl_nn : ∀ u ≥ 0, ∀ v : ℝ, 0 ≤ clampG g B_u η B_v u v)
    (hK_G0 : ∀ p : ℝ × ℝ, |clampG g B_u η B_v p.1 p.2| ≤ K)
    (hT : 0 < T)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hv₀_bd : ∀ x ∈ closure Ω, η₀ ≤ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ∧
      V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ≤ M_v) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T,
      η₀ * Real.exp (-α * t) ≤ unslabFun V x t ∧ unslabFun V x t ≤ M_v + K * t := by
  have hV_cont := (unslabFun_properties V).2.1
  have hsub_open : ∀ t₁ ∈ Ioo 0 T, ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 t₁,
      η₀ * Real.exp (-α * t) ≤ unslabFun V x t ∧ unslabFun V x t ≤ M_v + K * t := fun t₁ ht₁ ↦ by
    have hlo := clamped_chemical_lower_open hn hΩ hd₂ hg_cl_nn hT ht₁ U V hsol
      fun x hx ↦ (hv₀_bd x hx).1
    have hhi := clamped_chemical_upper_open hn hΩ hd₂ hα_nn hη₀_pos hK_G0 hT ht₁ U V hsol hlo
      fun x hx ↦ (hv₀_bd x hx).2
    exact fun x hx t ht ↦ ⟨hlo x hx t ht, hhi x hx t ht⟩
  intro x hx t ht
  rcases ht.2.eq_or_lt with ht_eq | ht_lt
  · rw [ht_eq]
    have hne_bot : (𝓝[<] T).NeBot := nhdsLT_neBot T
    have hV_tend : Tendsto (unslabFun V x) (𝓝[<] T) (𝓝 (unslabFun V x T)) :=
      ((hV_cont.comp (continuous_const.prodMk continuous_id)).tendsto T).mono_left
        nhdsWithin_le_nhds
    have hlo_tend : Tendsto (fun s ↦ η₀ * Real.exp (-α * s)) (𝓝[<] T)
        (𝓝 (η₀ * Real.exp (-α * T))) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).tendsto T).mono_left nhdsWithin_le_nhds
    have hhi_tend : Tendsto (fun s ↦ M_v + K * s) (𝓝[<] T) (𝓝 (M_v + K * T)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto T).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] T,
        η₀ * Real.exp (-α * s) ≤ unslabFun V x s ∧ unslabFun V x s ≤ M_v + K * s := by
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact hsub_open s hs x hx s ⟨hs.1.le, le_rfl⟩
    exact ⟨le_of_tendsto_of_tendsto hlo_tend hV_tend (hev.mono fun _ h ↦ h.1),
           le_of_tendsto_of_tendsto hV_tend hhi_tend (hev.mono fun _ h ↦ h.2)⟩
  · let t₁ : ℝ := (t + T) / 2
    exact hsub_open t₁ ⟨by dsimp [t₁]; linarith [ht.1], by dsimp [t₁]; linarith⟩ x hx t
      ⟨ht.1, by dsimp [t₁]; linarith⟩

private lemma clamped_v_grad_lq_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q B_u η B_v K R_w1q T : ℝ}
    (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q) (hK_pos : 0 < K)
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hG_bd0 : ∀ p : ℝ × ℝ, |clampG g B_u η B_v p.1 p.2| ≤ K)
    {lam₁_v C_init C_forc : ℝ} (hlam_v : 0 < lam₁_v)
    (hCinit_pos : 0 < C_init) (hCforc_pos : 0 < C_forc)
    (hDuh_v : ∀ {d α t M_G : ℝ}, 0 < d → 0 ≤ α → 0 < t → 0 ≤ M_G →
      ∀ {w₀ : EuclideanSpace ℝ (Fin n) → ℝ}
        {w G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        ContinuousOn w₀ (closure Ω) →
        MemDomainW1p Ω (ENNReal.ofReal q) w₀ →
        ContinuousOn (Function.uncurry w) (closure Ω ×ˢ Icc 0 t) →
        (∀ x ∈ closure Ω, w x 0 = w₀ x) →
        (∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ContDiffAt ℝ 2 (fun y ↦ w y s) x) →
        (∀ x ∈ closure Ω, ContDiffAt ℝ 1 (fun y ↦ w y t) x) →
        ContinuousOn (gradient (fun y ↦ w y t)) (closure Ω) →
        ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ w y z.2) z.1)
          (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ frontier Ω, ∀ s ∈ Ioo 0 t, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
          ⟪gradient (fun y ↦ w y s) x, ν⟫_ℝ = 0) →
        ContinuousOn (Function.uncurry G) (closure Ω ×ˢ Ioo 0 t) →
        (∀ x ∈ Ω, ∀ s ∈ Ioo 0 t,
          HasDerivAt (w x) (d * Δ (fun y ↦ w y s) x - α * w x s + G x s) s) →
        (∀ s ∈ Ioo 0 t,
          ‖continuousOnClosureToLp Ω (ENNReal.ofReal q) (fun x ↦ G x s)‖ ≤ M_G) →
        ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
          (gradient (fun y ↦ w y t))‖ ≤
          C_init * (domainW1pENorm Ω (ENNReal.ofReal q) w₀).toReal +
            C_forc * M_G * min (t + d ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
              (d⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_v))
    (hT : 0 < T)
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hv₀_mem : MemDomainW1p Ω (ENNReal.ofReal q)
      (fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)))
    (hv₀_toReal : (domainW1pENorm Ω (ENNReal.ofReal q)
      (fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩))).toReal ≤ R_w1q) :
    ∀ t ∈ Ioc 0 T,
      ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
        (gradient (fun y ↦ unslabFun V y t))‖ ≤
      C_init * R_w1q + C_forc * (max 1 ((volume Ω).toReal ^ (1 / q)) * K) *
        (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_v) + 1 := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have _ := hlam_v
  let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hU_ev, hU_cont, -, -, -, -⟩ := unslabFun_properties U
  obtain ⟨hV_ev, hV_cont, hV_cd2, hV_grad_c, hV_lap_c, hV_dt⟩ := unslabFun_properties V
  intro t ht
  let G_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
    clampG g B_u η B_v (unslabFun U x s) (unslabFun V x s)
  have hG_cont : Continuous (Function.uncurry G_fn) :=
    hG_cd.continuous.comp (hU_cont.prodMk hV_cont)
  have hraw := hDuh_v hd₂ hα_nn ht.1 (mul_nonneg hCvol_pos.le hK_pos.le)
    (w₀ := fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩))
    (w := unslabFun V) (G := G_fn)
    ((V.contDiff_spatialSlice ⟨0, left_mem_Icc.mpr hT.le⟩).continuous.continuousOn)
    hv₀_mem
    hV_cont.continuousOn
    (fun x _ ↦ hV_ev x (left_mem_Icc.mpr hT.le))
    (fun s hs x _ ↦ (hV_cd2 ⟨hs.1.le, hs.2.le.trans ht.2⟩).contDiffAt)
    (fun x _ ↦ ((hV_cd2 ⟨ht.1.le, ht.2⟩).of_le one_le_two).contDiffAt)
    (hV_grad_c.comp (continuousOn_id.prodMk continuousOn_const)
      fun x _ ↦ ⟨trivial, ht.1.le, ht.2⟩)
    (hV_lap_c.mono (prod_mono (subset_univ _)
      (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩)))
    (fun x hx s hs ν hν ↦ by
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hf : (fun y ↦ unslabFun V y s) = fun y ↦ V (slabMk y ⟨s, hs_cc⟩) :=
        funext fun y ↦ hV_ev y hs_cc
      rw [hf]; exact (hsol.2.1 ⟨s, hs_cc⟩ x hx ν hν).2)
    hG_cont.continuousOn
    (fun x hx s hs ↦ by
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hs_cc := Ioo_subset_Icc_self hs_oo
      have hpde := hsol.2.2.2 (slabMk x ⟨s, hs_cc⟩)
        (by rw [space_slabMk]; exact subset_closure hx)
      simp only [space_slabMk, slabTime_slabMk] at hpde
      have hf : (fun y ↦ unslabFun V y s) = fun y ↦ V (slabMk y ⟨s, hs_cc⟩) :=
        funext fun y ↦ hV_ev y hs_cc
      refine (hV_dt x hs_oo).congr_deriv ?_
      dsimp only [G_fn]
      rw [hf, hU_ev x hs_cc, hV_ev x hs_cc]
      exact dt_eq_of_v_pde hpde)
    (fun s _ ↦ norm_continuousOnClosureToLp_le_sup hΩb hq1 hK_pos.le
      (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x _ ↦ hG_bd0 (_, _))
  have h1 := mul_le_mul_of_nonneg_left hv₀_toReal hCinit_pos.le
  have h2 := mul_le_mul_of_nonneg_left
    (min_le_right (t + d₂ ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
      (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_v))
    (mul_nonneg hCforc_pos.le (mul_nonneg hCvol_pos.le hK_pos.le))
  linarith

/-- **Ball-uniform clamped invariant box and `W^{1,q}(Ω)` bound** (`q > n`, `0 ≤ α`): given initial
bounds `(M_u, η₀, M_v, R_w1q)` with `0 ≤ M_u`, `0 < η₀ ≤ M_v`, `0 ≤ R_w1q`, there exist explicit
clamp thresholds `(B_u, η, B_v)` (`0 < B_u`, `0 < η`, `η < B_v`), a uniform horizon `δ₀ ∈ (0, 1]`,
and a `W^{1,q}` bound `M_w1q > 0` such that on `[0, B_u] × [η, B_v]` the clamped coefficients equal
`(Φ, f, g)`, and every `IsClampedChemotaxisSlabSol` on `[0, T]` (`0 < T ≤ δ₀`) with initial data in
that `(M_u, η₀, M_v, R_w1q)`-ball remains inside `[0, B_u] × [η, B_v]` and satisfies
`domainW1pENorm Ω (ENNReal.ofReal q) (V · t) ≤ ENNReal.ofReal M_w1q` for all `t ∈ [0, T]`.
Furthermore, `‖[∇V(·, t)]_q‖ ≤ M_w1q` for all `t ∈ (0, T]`. -/
theorem exists_uniform_clamped_horizon_and_box {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {M_u η₀ M_v R_w1q : ℝ} (hMu : 0 ≤ M_u) (hη₀ : 0 < η₀) (hMv : η₀ ≤ M_v)
    (hRw1q : 0 ≤ R_w1q) :
    ∃ (B_u η B_v δ₀ M_w1q : ℝ),
      0 < B_u ∧ 0 < η ∧ η < B_v ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < M_w1q ∧
      (∀ s ∈ Icc η B_v, clampPhi Φ η B_v s = Φ s) ∧
      (∀ u ∈ Icc 0 B_u, ∀ v ∈ Icc η B_v,
        clampF f B_u η B_v u v = f u v ∧ clampG g B_u η B_v u v = g u v) ∧
      ∀ {T : ℝ} (hT : 0 < T), T ≤ δ₀ →
        ∀ (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT),
          IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V →
          (∀ x ∈ closure Ω, U (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ≤ M_u ∧
            η₀ ≤ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ∧
            V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) ≤ M_v) →
          domainW1pENorm Ω (ENNReal.ofReal q)
            (fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)) ≤ ENNReal.ofReal R_w1q →
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
              0 ≤ U p ∧ U p ≤ B_u ∧ η ≤ V p ∧ V p ≤ B_v) ∧
          (∀ t : Icc 0 T,
            domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ V (slabMk x t)) ≤
              ENNReal.ofReal M_w1q) ∧
          (∀ t ∈ Ioc 0 T,
            ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (gradient (fun y ↦ unslabFun V y t))‖ ≤ M_w1q) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩ_ne : Ω.Nonempty := (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let B_u : ℝ := 2 * M_u + 2
  let η : ℝ := η₀ / 2
  let B_v : ℝ := M_v + 2
  have hBu : 0 < B_u := by dsimp [B_u]; linarith
  have hη : 0 < η := half_pos hη₀
  have hBv : η < B_v := by dsimp [η, B_v]; linarith
  obtain ⟨K, hK_pos, hPhi3, hF_cd, hG_cd, hPhi_eq, hFG_eq, -, hg_cl_nn, hK_Phi3, hK_FG⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  obtain ⟨hPhi_bd0, -, -⟩ := c2_lip_and_second_diff (hPhi3.of_le (by norm_num)) hK_pos.le
    fun k hk s ↦ hK_Phi3 k (by omega) s
  obtain ⟨hF_bd0, -, -⟩ := c2_lip_and_second_diff hF_cd hK_pos.le
    fun k hk p ↦ (hK_FG k hk p).1
  obtain ⟨hG_bd0, -, -⟩ := c2_lip_and_second_diff hG_cd hK_pos.le
    fun k hk p ↦ (hK_FG k hk p).2
  obtain ⟨lam₁_u, C_div, hlam_u, hCdiv_pos, hDuh_u⟩ :=
    linf_duhamel_div_forcing_bound hn hΩ hq
  obtain ⟨lam₁_v, C_init, C_forc, hlam_v, hCinit_pos, hCforc_pos, hDuh_v⟩ :=
    lq_grad_duhamel_scalar_forcing_bound hn hΩ hq
  set β : ℝ := smoothingExponent n q
  have hβ_lt1 : β < 1 := smoothingExponent_lt_one hq
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt1
  let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_wc_v : ℝ := d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_v
  have hKwcv_pos : 0 < K_wc_v := mul_pos (inv_pos.mpr hd₂)
    (duhamelKernelIntegral_pos (by norm_num) hlam_v)
  let M_grad : ℝ := C_init * R_w1q + C_forc * (C_vol * K) * K_wc_v + 1
  have hMgrad_pos : 0 < M_grad := by dsimp [M_grad]; positivity
  let A_flux : ℝ := C_div * K * M_grad + 1
  have hAflux_pos : 0 < A_flux := by dsimp [A_flux]; positivity
  let δ₁ : ℝ := min 1 (min (Real.log 2 / (α + 1)) (1 / (K + 1)))
  let δ₂ : ℝ := min (1 / (4 * A_flux))
    (((1 - β) / (4 * A_flux * (d₁ ^ (-β) + 1))) ^ ((1 - β)⁻¹))
  let δ₀ : ℝ := min δ₁ δ₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  let M_w1q : ℝ := max (R_w1q + 1) (C_vol * B_v + M_grad + 1)
  have hMw1q_pos : 0 < M_w1q := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨B_u, η, B_v, δ₀, M_w1q, hBu, hη, hBv, hδ₀_pos, hδ₀_le1, hMw1q_pos,
    fun s hs ↦ hPhi_eq s ⟨by linarith [hs.1], hs.2⟩,
    fun u hu v hv ↦ hFG_eq u hu v ⟨by linarith [hv.1], hv.2⟩, ?_⟩
  intro T hT hT_le U V hsol hinit_bd hv₀_w1q_le
  obtain ⟨hU_ev, hU_cont, hU_cd2, hU_grad_c, hU_lap_c, hU_dt⟩ := unslabFun_properties U
  obtain ⟨hV_ev, hV_cont, hV_cd2, hV_grad_c, hV_lap_c, _⟩ := unslabFun_properties V
  have hV_bar := clamped_chemical_barrier_bounds hn hΩb hd₂ hα_nn hK_pos hη₀ hg_cl_nn hG_bd0 hT U V
    hsol fun x hx ↦ ⟨(hinit_bd x hx).2.1, (hinit_bd x hx).2.2⟩
  have hV_box : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T,
      η ≤ unslabFun V x t ∧ unslabFun V x t ≤ B_v := fun x hx t ht ↦ by
    obtain ⟨hlo, hhi⟩ := hV_bar x hx t ht
    have ht_δ : t ≤ δ₀ := ht.2.trans hT_le
    have hδ_log : δ₀ ≤ Real.log 2 / (α + 1) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_K : δ₀ ≤ 1 / (K + 1) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hαt : α * t ≤ Real.log 2 := by
      calc α * t ≤ (α + 1) * δ₀ := mul_le_mul (by linarith) ht_δ ht.1 (by positivity)
        _ ≤ (α + 1) * (Real.log 2 / (α + 1)) :=
            mul_le_mul_of_nonneg_left hδ_log (by positivity)
        _ = Real.log 2 := mul_div_cancel₀ _ (by positivity)
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-α * t) := by
      have h1 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
      rw [← h1]; exact Real.exp_le_exp.mpr (by linarith)
    have hKt : K * t ≤ 1 := by
      calc K * t ≤ (K + 1) * δ₀ := mul_le_mul (by linarith) ht_δ ht.1 (by positivity)
        _ ≤ (K + 1) * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hδ_K (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    exact ⟨(by dsimp [η]; nlinarith : η ≤ η₀ * Real.exp (-α * t)).trans hlo,
           by dsimp [B_v]; linarith⟩
  have hv₀_mem : MemDomainW1p Ω (ENNReal.ofReal q)
      (fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)) :=
    domainW1pENorm_lt_top_iff.mp (hv₀_w1q_le.trans_lt ENNReal.ofReal_lt_top)
  have hv₀_toReal : (domainW1pENorm Ω (ENNReal.ofReal q)
      (fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩))).toReal ≤ R_w1q :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv₀_w1q_le).trans_eq (ENNReal.toReal_ofReal hRw1q)
  have hV_grad_lq : ∀ t ∈ Ioc 0 T,
      ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
        (gradient (fun y ↦ unslabFun V y t))‖ ≤ M_grad :=
    clamped_v_grad_lq_bound hn hΩ hd₂ hα_nn hq hK_pos hG_cd hG_bd0 hlam_v hCinit_pos hCforc_pos
      hDuh_v hT U V hsol hv₀_mem hv₀_toReal
  have hBv_nn : 0 ≤ B_v := (hη.trans hBv).le
  have hV_w1q_all : ∀ t : Icc 0 T,
      domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ V (slabMk x t)) ≤
        ENNReal.ofReal M_w1q := fun t ↦ by
    rcases t.2.1.eq_or_lt with ht0 | ht_pos
    · have ht_eq : t = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext ht0.symm
      rw [ht_eq]
      exact hv₀_w1q_le.trans (ENNReal.ofReal_le_ofReal
        ((by linarith : R_w1q ≤ R_w1q + 1).trans (le_max_left _ _)))
    · have hf : (fun x ↦ V (slabMk x t)) = fun x ↦ unslabFun V x t.1 :=
        funext fun x ↦ (hV_ev x t.2).symm
      rw [hf]
      have h1 := domainW1pENorm_le_of_c1_closure hΩb hq1 hBv_nn hMgrad_pos.le
        (fun x _ ↦ ((hV_cd2 t.2).of_le one_le_two).contDiffAt)
        (hV_grad_c.comp (continuousOn_id.prodMk continuousOn_const) fun x _ ↦ ⟨trivial, t.2⟩)
        (fun x hx ↦ abs_le.mpr ⟨by linarith [(hV_box x hx t.1 t.2).1, hη],
          (hV_box x hx t.1 t.2).2⟩)
        (hV_grad_lq t.1 ⟨ht_pos, t.2.2⟩)
      exact h1.trans (ENNReal.ofReal_le_ofReal
        ((by linarith : C_vol * B_v + M_grad ≤ C_vol * B_v + M_grad + 1).trans
          (le_max_right _ _)))
  obtain ⟨x₀_ne, hx₀_ne⟩ := hΩ_ne
  obtain ⟨⟨x_m, t_m⟩, ⟨hx_m, ht_m⟩, hmaxU⟩ :=
    (hΩb.isCompact_closure.prod isCompact_Icc).exists_isMaxOn
      ⟨(x₀_ne, 0), subset_closure hx₀_ne, left_mem_Icc.mpr hT.le⟩
      hU_cont.abs.continuousOn
  dsimp only at hx_m ht_m
  set S_U : ℝ := |unslabFun U x_m t_m|
  have hSU_nn : 0 ≤ S_U := abs_nonneg _
  have hU_le_SU : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T, |unslabFun U x s| ≤ S_U :=
    fun x hx s hs ↦ hmaxU (⟨hx, hs⟩ : (x, s) ∈ closure Ω ×ˢ Icc 0 T)
  have hSU_le_Bu : S_U ≤ B_u := by
    rcases ht_m.1.eq_or_lt with htm0 | htm_pos
    · have h0_nn : 0 ≤ U (slabMk x_m ⟨0, left_mem_Icc.mpr hT.le⟩) :=
        hsol.1 _ (by rw [space_slabMk]; exact hx_m)
      have h0_le : U (slabMk x_m ⟨0, left_mem_Icc.mpr hT.le⟩) ≤ M_u := (hinit_bd x_m hx_m).1
      have hSU0 : S_U ≤ M_u := by
        dsimp only [S_U]
        rw [← htm0, hU_ev x_m (left_mem_Icc.mpr hT.le), abs_of_nonneg h0_nn]
        exact h0_le
      dsimp only [B_u]; linarith
    · let W_fn : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x s ↦
        (unslabFun U x s * clampPhi Φ η B_v (unslabFun V x s)) •
          gradient (fun z ↦ unslabFun V z s) x
      let H_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
        clampF f B_u η B_v (unslabFun U x s) (unslabFun V x s)
      have hW_cont : ContinuousOn (Function.uncurry W_fn) (closure Ω ×ˢ Ioo 0 t_m) := by
        have hsc : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            unslabFun U p.1 p.2 * clampPhi Φ η B_v (unslabFun V p.1 p.2) :=
          hU_cont.mul ((hPhi3.continuous).comp hV_cont)
        exact hsc.continuousOn.smul (hV_grad_c.mono (prod_mono (subset_univ _)
          fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_m.2⟩))
      have hdivW_cont : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ TauCeti.PDE.divVec (fun y ↦ W_fn y z.2) z.1)
          (closure Ω ×ˢ Ioo 0 t_m) := by
        have hsub_cc : ∀ s ∈ Ioo 0 t_m, s ∈ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_m.2⟩
        let d_exp : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
          clampPhi Φ η B_v (unslabFun V p.1 p.2) *
              ⟪gradient (fun y ↦ unslabFun U y p.2) p.1,
                gradient (fun y ↦ unslabFun V y p.2) p.1⟫_ℝ +
            unslabFun U p.1 p.2 * deriv (clampPhi Φ η B_v) (unslabFun V p.1 p.2) *
              ‖gradient (fun y ↦ unslabFun V y p.2) p.1‖ ^ 2 +
            unslabFun U p.1 p.2 * clampPhi Φ η B_v (unslabFun V p.1 p.2) *
              Δ (fun y ↦ unslabFun V y p.2) p.1
        have hd_cont : ContinuousOn d_exp (closure Ω ×ˢ Ioo 0 t_m) := by
          have hm : closure Ω ×ˢ Ioo 0 t_m ⊆ univ ×ˢ Icc 0 T :=
            prod_mono (subset_univ _) hsub_cc
          have hc_phi : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              clampPhi Φ η B_v (unslabFun V p.1 p.2) := hPhi3.continuous.comp hV_cont
          have hc_dphi : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              deriv (clampPhi Φ η B_v) (unslabFun V p.1 p.2) :=
            (deriv_contDiff2_and_bound hPhi3 hK_Phi3).1.continuous.comp hV_cont
          exact (((hc_phi.continuousOn.mul ((hU_grad_c.mono hm).inner (hV_grad_c.mono hm))).add
            ((hU_cont.mul hc_dphi).continuousOn.mul ((hV_grad_c.mono hm).norm.pow 2))).add
            ((hU_cont.mul hc_phi).continuousOn.mul (hV_lap_c.mono hm)))
        refine hd_cont.congr fun z hz ↦ ?_
        exact (divVec_chemotaxis_flux_at ((hPhi3.of_le (by norm_num)).contDiffAt)
          (((hU_cd2 (hsub_cc z.2 hz.2)).of_le one_le_two).contDiffAt)
          ((hV_cd2 (hsub_cc z.2 hz.2)).contDiffAt)).2
      have hH_cont : Continuous (Function.uncurry H_fn) :=
        hF_cd.continuous.comp (hU_cont.prodMk hV_cont)
      have hraw := hDuh_u hd₁ le_rfl htm_pos hMu (by positivity : 0 ≤ S_U * K * M_grad) hK_pos.le
        (w := unslabFun U) (H := H_fn) (W := W_fn)
        (hU_cont.continuousOn)
        (fun s hs x _ ↦ (hU_cd2 ⟨hs.1.le, hs.2.le.trans ht_m.2⟩).contDiffAt)
        (hU_lap_c.mono (prod_mono (subset_univ _)
          fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_m.2⟩))
        (fun x hx s hs ν hν ↦ by
          have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht_m.2⟩
          have hf : (fun y ↦ unslabFun U y s) = fun y ↦ U (slabMk y ⟨s, hs_cc⟩) :=
            funext fun y ↦ hU_ev y hs_cc
          rw [hf]; exact (hsol.2.1 ⟨s, hs_cc⟩ x hx ν hν).1)
        hW_cont
        (fun s hs x _ ↦ (divVec_chemotaxis_flux_at ((hPhi3.of_le (by norm_num)).contDiffAt)
          (((hU_cd2 ⟨hs.1.le, hs.2.le.trans ht_m.2⟩).of_le one_le_two).contDiffAt)
          ((hV_cd2 ⟨hs.1.le, hs.2.le.trans ht_m.2⟩).contDiffAt)).1)
        hdivW_cont
        (fun x hx s hs ν hν ↦ by
          have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht_m.2⟩
          dsimp only [W_fn]
          have hf : (fun z ↦ unslabFun V z s) = fun z ↦ V (slabMk z ⟨s, hs_cc⟩) :=
            funext fun z ↦ hV_ev z hs_cc
          rw [hf, real_inner_smul_left, (hsol.2.1 ⟨s, hs_cc⟩ x hx ν hν).2, mul_zero])
        hH_cont.continuousOn
        (fun x hx s hs ↦ by
          have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht_m.2⟩
          have hs_cc := Ioo_subset_Icc_self hs_oo
          have hpde := hsol.2.2.1 (slabMk x ⟨s, hs_cc⟩)
            (by rw [space_slabMk]; exact subset_closure hx)
          simp only [space_slabMk, slabTime_slabMk] at hpde
          have hfU : (fun y ↦ unslabFun U y s) = fun y ↦ U (slabMk y ⟨s, hs_cc⟩) :=
            funext fun y ↦ hU_ev y hs_cc
          have hfV : (fun y ↦ unslabFun V y s) = fun y ↦ V (slabMk y ⟨s, hs_cc⟩) :=
            funext fun y ↦ hV_ev y hs_cc
          have hWf : (fun y ↦ W_fn y s) = fun y ↦
              (U (slabMk y ⟨s, hs_cc⟩) * clampPhi Φ η B_v (V (slabMk y ⟨s, hs_cc⟩))) •
                gradient (fun z ↦ V (slabMk z ⟨s, hs_cc⟩)) y :=
            funext fun y ↦ by dsimp only [W_fn]; rw [hfV, hU_ev y hs_cc, hV_ev y hs_cc]
          refine (hU_dt x hs_oo).congr_deriv ?_
          dsimp only [H_fn]
          rw [hfU, hWf, hU_ev x hs_cc, hV_ev x hs_cc, zero_mul, sub_zero]
          exact dt_eq_of_u_pde hpde)
        (fun x hx ↦ by
          rw [hU_ev x (left_mem_Icc.mpr hT.le),
            abs_of_nonneg (hsol.1 _ (by rw [space_slabMk]; exact hx))]
          exact (hinit_bd x hx).1)
        (fun s hs ↦ by
          have hs_oc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht_m.2⟩
          have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs_oc.2⟩
          have h1 := norm_continuousOnClosureVecToLp_pointwise_le hΩb hq1
            (mul_nonneg hSU_nn hK_pos.le)
            (hW_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩)
            (hV_grad_c.comp (continuousOn_id.prodMk continuousOn_const)
              fun x _ ↦ ⟨trivial, hs_cc⟩)
            (fun x hx ↦ by
              dsimp only [Function.comp_apply, Function.uncurry, id_eq, W_fn]
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hU_le_SU x hx s hs_cc) (hPhi_bd0 _) (abs_nonneg _) hSU_nn)
                (norm_nonneg _))
          exact h1.trans (mul_le_mul_of_nonneg_left (hV_grad_lq s hs_oc)
            (mul_nonneg hSU_nn hK_pos.le)))
        (fun x _ s _ ↦ hF_bd0 (_, _))
        x_m hx_m
      have htm_δ : t_m ≤ δ₀ := ht_m.2.trans hT_le
      have hδ_a1 : δ₀ ≤ 1 / (4 * A_flux) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hδ_a2 : δ₀ ≤ ((1 - β) / (4 * A_flux * (d₁ ^ (-β) + 1))) ^ ((1 - β)⁻¹) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hker1 : C_div * K * M_grad * t_m ≤ 1 / 4 := by
        calc C_div * K * M_grad * t_m ≤ A_flux * δ₀ :=
              mul_le_mul (by dsimp [A_flux]; linarith) htm_δ htm_pos.le hAflux_pos.le
          _ ≤ A_flux * (1 / (4 * A_flux)) := mul_le_mul_of_nonneg_left hδ_a1 hAflux_pos.le
          _ = 1 / 4 := by field_simp [hAflux_pos.ne']
      have hker2 : C_div * K * M_grad * (d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β))) ≤ 1 / 4 := by
        have hpow : t_m ^ (1 - β) ≤ (1 - β) / (4 * A_flux * (d₁ ^ (-β) + 1)) := by
          calc t_m ^ (1 - β) ≤ δ₀ ^ (1 - β) := Real.rpow_le_rpow htm_pos.le htm_δ h1mβ.le
            _ ≤ (((1 - β) / (4 * A_flux * (d₁ ^ (-β) + 1))) ^ ((1 - β)⁻¹)) ^ (1 - β) :=
                Real.rpow_le_rpow hδ₀_pos.le hδ_a2 h1mβ.le
            _ = (1 - β) / (4 * A_flux * (d₁ ^ (-β) + 1)) :=
                Real.rpow_inv_rpow (by positivity) h1mβ.ne'
        have hd_pos : 0 < d₁ ^ (-β) + 1 := by positivity
        calc C_div * K * M_grad * (d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β)))
            ≤ A_flux * (d₁ ^ (-β) + 1) * (t_m ^ (1 - β) / (1 - β)) := by
              have h1 : C_div * K * M_grad * d₁ ^ (-β) ≤ A_flux * (d₁ ^ (-β) + 1) :=
                mul_le_mul (by dsimp [A_flux]; linarith) (by linarith) (by positivity) hAflux_pos.le
              have h2 := mul_le_mul_of_nonneg_right h1
                (div_nonneg (Real.rpow_nonneg htm_pos.le (1 - β)) h1mβ.le)
              rw [← mul_assoc]; exact h2
          _ ≤ A_flux * (d₁ ^ (-β) + 1) *
              (((1 - β) / (4 * A_flux * (d₁ ^ (-β) + 1))) / (1 - β)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow h1mβ.le) (by positivity)
          _ = 1 / 4 := by field_simp [hAflux_pos.ne', hd_pos.ne', h1mβ.ne']
      have hmin_short : min (t_m + d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β)))
          (d₁⁻¹ * duhamelKernelIntegral β lam₁_u) ≤
          t_m + d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β)) := min_le_left _ _
      have hprod_half : C_div * (S_U * K * M_grad) *
          min (t_m + d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β)))
            (d₁⁻¹ * duhamelKernelIntegral β lam₁_u) ≤ (1 / 2) * S_U := by
        have hsum_half : C_div * K * M_grad *
            (t_m + d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β))) ≤ 1 / 2 := by
          linarith
        calc C_div * (S_U * K * M_grad) * min _ _
            ≤ C_div * (S_U * K * M_grad) * (t_m + d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β))) :=
              mul_le_mul_of_nonneg_left hmin_short (by positivity)
          _ = S_U * (C_div * K * M_grad * (t_m + d₁ ^ (-β) * (t_m ^ (1 - β) / (1 - β)))) := by
              ring
          _ ≤ S_U * (1 / 2) := mul_le_mul_of_nonneg_left hsum_half hSU_nn
          _ = (1 / 2) * S_U := by ring
      have hKt_m : K * t_m ≤ 1 := by
        have hδ_K : δ₀ ≤ 1 / (K + 1) :=
          (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        calc K * t_m ≤ (K + 1) * δ₀ := mul_le_mul (by linarith) htm_δ htm_pos.le (by positivity)
          _ ≤ (K + 1) * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hδ_K (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      dsimp only [S_U, B_u] at hraw ⊢
      linarith
  refine ⟨fun p hp ↦ ?_, hV_w1q_all, fun t ht ↦ ?_⟩
  · obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    have hUnn : 0 ≤ U (slabMk x t) := hsol.1 _ (by simpa [space_slabMk] using hp)
    have hU_hi : U (slabMk x t) ≤ B_u := by
      have h1 := (hU_le_SU x hp t.1 t.2).trans hSU_le_Bu
      rw [hU_ev x t.2, abs_of_nonneg hUnn] at h1
      exact h1
    obtain ⟨hV_lo, hV_hi⟩ := hV_box x hp t.1 t.2
    rw [hV_ev x t.2] at hV_lo hV_hi
    exact ⟨hUnn, hU_hi, hV_lo, hV_hi⟩
  · exact (hV_grad_lq t ht).trans
      ((by linarith [mul_nonneg hCvol_pos.le hBv_nn] : M_grad ≤ C_vol * B_v + M_grad + 1).trans
        (le_max_right _ _))

end UniformInvariantBox


end PaperLib.Analysis.PDE

end
