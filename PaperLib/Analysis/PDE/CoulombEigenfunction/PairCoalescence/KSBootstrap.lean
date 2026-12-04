/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSWeakPDE
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialGevrey

import Mathlib.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Leibniz

/-!
# Kustaanheimo–Stiefel Pullback PDE and $C^\infty$ Bootstrap

This module derives the weak elliptic PDE satisfied by the Kustaanheimo–Stiefel pullback family
from `PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSPullback` and bootstraps it
to a smooth $S^1$-invariant family with uniform tangential Gevrey-1 $H^1$ estimates.

## Main declarations

* `exists_ksLift_smooth_family`: smooth $S^1$-invariant KS-lifted tangential derivative family
  solving the regularized $z$-Laplacian PDE with uniform Gevrey-1 $H^1$ bounds.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace

section KSBootstrap

private lemma continuousOn_list_sum {α E : Type*} [TopologicalSpace E] (L : List α)
    {f : α → E → ℝ} {s : Set E} (hf : ∀ a ∈ L, ContinuousOn (f a) s) :
    ContinuousOn (fun x ↦ (L.map fun a ↦ f a x).sum) s := by
  induction L with
  | nil => simpa using continuousOn_const
  | cons a L ih =>
      exact ((hf a (List.mem_cons_self ..)).add
        (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))).congr
        fun x _ ↦ by simp [List.map_cons, List.sum_cons]

private lemma wkp_sum_list {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {p : ENNReal} [Fact (1 ≤ p)] (k : ℕ)
    (L : List ι) (f : ι → E → ℝ) (U : ι → Wkp μ Ω p k)
    (hU : ∀ a ∈ L, (Wkp.value k (U a) : E → ℝ) =ᵐ[μ.restrict Ω] f a) :
    ∃ S : Wkp μ Ω p k, (Wkp.value k S : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ (L.map fun a ↦ f a x).sum := by
  induction L with
  | nil =>
      refine ⟨0, ?_⟩
      have h0 : Wkp.value k (0 : Wkp μ Ω p k) = 0 := by simp only [← Wkp.valueL_apply, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ p (μ.restrict Ω)] with x hx
      simp only [h0, List.map_nil, List.sum_nil]
      exact hx
  | cons a L ih =>
      obtain ⟨S, hS⟩ := ih fun b hb ↦ hU b (List.mem_cons_of_mem a hb)
      refine ⟨U a + S, ?_⟩
      have hadd : Wkp.value k (U a + S) = Wkp.value k (U a) + Wkp.value k S := by
        simp only [← Wkp.valueL_apply, map_add]
      filter_upwards [hadd ▸ Lp.coeFn_add (Wkp.value k (U a)) (Wkp.value k S),
        hU a (List.mem_cons_self ..), hS] with x hx1 hx2 hx3
      simp only [List.map_cons, List.sum_cons, hx1, Pi.add_apply, hx2, hx3]

private lemma contDiffOn_ksLift_comp {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    {V : Set (EuclideanSpace ℝ (Fin (3 + d)))} {F : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hF : ContDiffOn ℝ ∞ F V) (hUV : ksLift '' U ⊆ V) :
    ContDiffOn ℝ ∞ (fun p ↦ F (ksLift p)) U :=
  hF.comp (contDiff_ksLift d).contDiffOn fun _ hp ↦ hUV (mem_image_of_mem _ hp)

private lemma hasWeakLineDerivOn_tangBasis4_of_contDiffOn {d : ℕ}
    {U₁ : Opens (EuclideanSpace ℝ (Fin (4 + d)))}
    {g gm : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg : ContDiffOn ℝ ∞ g U₁) (hgm : ContDiffOn ℝ ∞ gm U₁)
    {v vm : W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) U₁ 2}
    (hv : (W1p.value v : _ → ℝ) =ᵐ[volume.restrict U₁] g)
    (hvm : (W1p.value vm : _ → ℝ) =ᵐ[volume.restrict U₁] gm)
    (m : Fin d)
    (hwd : HasWeakLineDerivOn volume U₁ (W1p.value v) (W1p.value vm) (tangBasis4 m)) :
    ∀ p ∈ U₁, lineDeriv ℝ g p (tangBasis4 m) = gm p := by
  have hld_eq : (fun p ↦ lineDeriv ℝ g p (tangBasis4 m)) =ᵐ[volume.restrict U₁] gm := by
    have hdiff : ∀ p ∈ (U₁ : Set _), HasLineDerivAt ℝ g (lineDeriv ℝ g p (tangBasis4 m)) p
        (tangBasis4 m) := fun p hp ↦ by
      have hda := (hg.differentiableOn (by simp) p hp).differentiableAt (U₁.isOpen.mem_nhds hp)
      rw [hda.lineDeriv_eq_fderiv]
      exact hda.hasFDerivAt.hasLineDerivAt (tangBasis4 m)
    have hloc : LocallyIntegrableOn (fun p ↦ lineDeriv ℝ g p (tangBasis4 m)) U₁ volume := by
      have hc : ContinuousOn (fun p ↦ fderiv ℝ g p (tangBasis4 m)) U₁ :=
        (hg.continuousOn_fderiv_of_isOpen U₁.isOpen (by simp)).clm_apply continuousOn_const
      refine (hc.congr fun p hp ↦ ?_).locallyIntegrableOn U₁.isOpen.measurableSet
      exact ((hg.differentiableOn (by simp) p hp).differentiableAt
        (U₁.isOpen.mem_nhds hp)).lineDeriv_eq_fderiv
    have h1 : HasWeakLineDerivOn volume U₁ g (fun p ↦ lineDeriv ℝ g p (tangBasis4 m))
        (tangBasis4 m) :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        (hg.continuousOn.locallyIntegrableOn U₁.isOpen.measurableSet) hloc hdiff
    have h2 : HasWeakLineDerivOn volume U₁ g gm (tangBasis4 m) :=
      (hwd.congr_ae hv).congr_ae_deriv hvm
    exact h1.ae_eq h2
  have hc_ld : ContinuousOn (fun p ↦ lineDeriv ℝ g p (tangBasis4 m)) U₁ := by
    have hc : ContinuousOn (fun p ↦ fderiv ℝ g p (tangBasis4 m)) U₁ :=
      (hg.continuousOn_fderiv_of_isOpen U₁.isOpen (by simp)).clm_apply continuousOn_const
    refine hc.congr fun p hp ↦ ?_
    exact ((hg.differentiableOn (by simp) p hp).differentiableAt
      (U₁.isOpen.mem_nhds hp)).lineDeriv_eq_fderiv
  exact Measure.eqOn_open_of_ae_eq hld_eq U₁.isOpen hc_ld hgm.continuousOn

private lemma laplacian_split4d {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    (hU : IsOpen U) {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg : ∀ l, ContDiffOn ℝ ∞ (g l) U)
    (hld : ∀ l m, ∀ p ∈ U, lineDeriv ℝ (g l) p (tangBasis4 m) = g (m :: l) p)
    (l : List (Fin d)) {p : EuclideanSpace ℝ (Fin (4 + d))} (hp : p ∈ U) :
    Δ (g l) p =
      Δ (fun z ↦ g l (pair4d z (projY4 p))) (proj4 p) + ∑ m : Fin d, g (m :: m :: l) p := by
  let b : OrthonormalBasis (Fin (4 + d)) ℝ (EuclideanSpace ℝ (Fin (4 + d))) :=
    EuclideanSpace.basisFun (Fin (4 + d)) ℝ
  let b4 : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    EuclideanSpace.basisFun (Fin 4) ℝ
  have hgl_diff : DifferentiableAt ℝ (fderiv ℝ (g l)) p :=
    (((hg l).fderiv_of_isOpen hU (m := 1) (by simp)).differentiableOn (by simp) p
      hp).differentiableAt (hU.mem_nhds hp)
  have hslice_cd : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ g l (pair4d z (projY4 p)))
      {z | pair4d z (projY4 p) ∈ U} :=
    (hg l).comp ((pair4dCLM d).contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun _ hz ↦ hz
  have hslice_open : IsOpen {z : EuclideanSpace ℝ (Fin 4) | pair4d z (projY4 p) ∈ U} :=
    hU.preimage ((pair4dCLM d).continuous.comp (continuous_id.prodMk continuous_const))
  have hp4_mem : proj4 p ∈ {z : EuclideanSpace ℝ (Fin 4) | pair4d z (projY4 p) ∈ U} := by
    simpa [pair4d_proj4_projY4] using hp
  have hslice_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun z ↦ g l (pair4d z (projY4 p)))) (proj4 p) :=
    ((hslice_cd.fderiv_of_isOpen hslice_open (m := 1) (by simp)).differentiableOn (by simp) _
      hp4_mem).differentiableAt (hslice_open.mem_nhds hp4_mem)
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hgl_diff,
    laplacian_eq_sum_fderiv_fderiv_apply b4 hslice_diff, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hz_eq : (fun z : EuclideanSpace ℝ (Fin 4) ↦
        fderiv ℝ (fun w ↦ g l (pair4d w (projY4 p))) z (b4 a)) =ᶠ[𝓝 (proj4 p)]
        fun z ↦ fderiv ℝ (g l) (pair4d z (projY4 p)) (zBasis4 a) := by
      filter_upwards [hslice_open.mem_nhds hp4_mem] with z hz
      have hdg : DifferentiableAt ℝ (g l) (pair4d z (projY4 p)) :=
        ((hg l).differentiableOn (by simp) _ hz).differentiableAt (hU.mem_nhds hz)
      have ha_map : pair4d (b4 a) (0 : EuclideanSpace ℝ (Fin d)) = zBasis4 a := by
        rw [← pair4d_proj4_projY4 (zBasis4 (d := d) a), proj4_zBasis4, projY4_zBasis4]
      have hfd_p : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ pair4d w (projY4 p))
          ((pair4dCLM d).comp (ContinuousLinearMap.prod
            (ContinuousLinearMap.id ℝ _) (0 : _ →L[ℝ] _))) z := by
        have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ (w, projY4 p))
            (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _) (0 : _ →L[ℝ] _)) z :=
          (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)
        exact ((pair4dCLM d).hasFDerivAt).comp z h1
      have hcomp := hdg.hasFDerivAt.comp z hfd_p
      change fderiv ℝ (g l ∘ fun w ↦ pair4d w (projY4 p)) z (b4 a) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (g l) (pair4d z (projY4 p)) (pair4d (b4 a) 0) = _
      rw [ha_map]
    have hfd_comp : HasFDerivAt (fun z ↦ fderiv ℝ (g l) (pair4d z (projY4 p)) (zBasis4 a))
        ((fderiv ℝ (fun q ↦ fderiv ℝ (g l) q (zBasis4 a)) p).comp
          ((pair4dCLM d).comp (ContinuousLinearMap.prod
            (ContinuousLinearMap.id ℝ _) (0 : _ →L[ℝ] _)))) (proj4 p) := by
      have hfd1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (g l) q (zBasis4 a)) p :=
        (ContinuousLinearMap.apply ℝ ℝ (zBasis4 a)).differentiableAt.comp p hgl_diff
      have hfd1_eq : HasFDerivAt (fun q ↦ fderiv ℝ (g l) q (zBasis4 a))
          (fderiv ℝ (fun q ↦ fderiv ℝ (g l) q (zBasis4 a)) p) (pair4d (proj4 p) (projY4 p)) := by
        simpa only [pair4d_proj4_projY4] using hfd1.hasFDerivAt
      have hfd_p : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ pair4d w (projY4 p))
          ((pair4dCLM d).comp (ContinuousLinearMap.prod
            (ContinuousLinearMap.id ℝ _) (0 : _ →L[ℝ] _))) (proj4 p) := by
        have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ (w, projY4 p))
            (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _) (0 : _ →L[ℝ] _)) (proj4 p) :=
          (hasFDerivAt_id (proj4 p)).prodMk (hasFDerivAt_const _ (proj4 p))
        exact ((pair4dCLM d).hasFDerivAt).comp (proj4 p) h1
      exact hfd1_eq.comp (proj4 p) hfd_p
    rw [hz_eq.fderiv_eq, hfd_comp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have ha_map : pair4d (b4 a) (0 : EuclideanSpace ℝ (Fin d)) = zBasis4 a := by
      rw [← pair4d_proj4_projY4 (zBasis4 (d := d) a), proj4_zBasis4, projY4_zBasis4]
    change _ = fderiv ℝ (fun q ↦ fderiv ℝ (g l) q (zBasis4 a)) p (pair4d (b4 a) 0)
    rw [ha_map]
    rfl
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hev : (fun q ↦ fderiv ℝ (g l) q (b (Fin.natAdd 4 m))) =ᶠ[𝓝 p] g (m :: l) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      have hdq : DifferentiableAt ℝ (g l) q :=
        ((hg l).differentiableOn (by simp) q hq).differentiableAt (hU.mem_nhds hq)
      change fderiv ℝ (g l) q (tangBasis4 m) = _
      rw [← hdq.lineDeriv_eq_fderiv, hld l m q hq]
    have hdm : DifferentiableAt ℝ (g (m :: l)) p :=
      ((hg (m :: l)).differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)
    rw [hev.fderiv_eq]
    change fderiv ℝ (g (m :: l)) p (tangBasis4 m) = _
    rw [← hdm.lineDeriv_eq_fderiv, hld (m :: l) m p hp]

private lemma cutoff_w1p_family {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin (3 + d))}
    {r₀ r_loc : ℝ} (hr₀ : 0 < r₀) (hr_loc : 0 < r_loc) (hr_loc_r0 : r_loc ≤ r₀ / 3)
    {M A : ℝ}
    (D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d))))
      ⟨ball x₀ (2 * r₀), isOpen_ball⟩ 2)
    (hD_L2 : ∀ l : List (Fin d), ∫ x in ball x₀ (r₀ / 2), (W1p.value (D l) x) ^ 2 ≤
      (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2)
    (hD_grad : ∀ l : List (Fin d), ∫ x in ball x₀ (r₀ / 2), ‖W1p.gradient (D l) x‖ ^ 2 ≤
      (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) :
    ∃ C_χ > 0, ∃ w : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2,
      (∀ l, (W1p.value (w l) : _ → ℝ) =ᵐ[volume.restrict (ball x₀ r_loc)] W1p.value (D l)) ∧
      (∀ l, (W1p.gradient (w l) : _ → EuclideanSpace ℝ (Fin (3 + d))) =ᵐ[
        volume.restrict (ball x₀ r_loc)] W1p.gradient (D l)) ∧
      (∀ l : List (Fin d), ∫ x, (W1p.value (w l) x) ^ 2 ≤
        (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) ∧
      (∀ l : List (Fin d), ∫ x, ‖W1p.gradient (w l) x‖ ^ 2 ≤
        4 * C_χ ^ 2 * (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) := by
  let B2 : Opens (EuclideanSpace ℝ (Fin (3 + d))) := ⟨ball x₀ (2 * r₀), isOpen_ball⟩
  have hsub_B2 : ball x₀ r_loc ⊆ (B2 : Set _) := ball_subset_ball (by linarith)
  have hr3_lt_r12 : r₀ / 3 < 5 * r₀ / 12 := by linarith
  have hr12_lt_r2 : 5 * r₀ / 12 < r₀ / 2 := by linarith
  obtain ⟨c_cut, _, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin (3 + d)))
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, hχ_ts, hχ_grad, -⟩ :=
    hcut x₀ (by positivity : 0 ≤ r₀ / 3) hr3_lt_r12
  have hχ_ts_ball : tsupport χ ⊆ ball x₀ (r₀ / 2) :=
    hχ_ts.trans (closedBall_subset_ball hr12_lt_r2)
  have hχ_cs : HasCompactSupport χ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport χ) hχ_ts
  let C_χ : ℝ := max 1 (c_cut / (5 * r₀ / 12 - r₀ / 3))
  have hCχ_pos : 0 < C_χ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hχ_val_bdd : ∀ x ∈ B2, |χ x| ≤ C_χ := fun x _ ↦ by
    have h := hχ_rng (mem_range_self x)
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_max_left _ _)
  have hχ_grad_bdd : ∀ x ∈ B2, ‖∇ χ x‖ ≤ C_χ := fun x _ ↦
    (hχ_grad x).trans (le_max_right _ _)
  have hχ_ts_B2 : tsupport χ ⊆ (B2 : Set _) := hχ_ts_ball.trans (ball_subset_ball (by linarith))
  have hw0 : ∀ l : List (Fin d),
      W1p.contDiffSMul χ hχ_cd hCχ_pos.le hχ_val_bdd hχ_grad_bdd (D l) ∈
        w1p0Submodule volume B2 2 := fun l ↦
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hχ_cd hCχ_pos.le
      hχ_val_bdd hχ_grad_bdd hχ_cs hχ_ts_B2 (D l)
  let w : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2 :=
    fun l ↦ W1p0.extendByZeroL (le_top : B2 ≤ ⊤) ⟨_, hw0 l⟩
  have hw_val : ∀ l, (W1p.value (w l) : _ → ℝ) =ᵐ[volume]
      (B2 : Set _).indicator (fun x ↦ χ x * W1p.value (D l) x) := fun l ↦ by
    have h := W1p.value_extendByZeroL_contDiffSMul_ae (le_top : B2 ≤ ⊤) hχ_cd hCχ_pos.le
      hχ_val_bdd hχ_grad_bdd (D l) (hw0 l)
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    exact hx
  have hw_grad : ∀ l, (W1p.gradient (w l) : _ → EuclideanSpace ℝ (Fin (3 + d))) =ᵐ[volume]
      (B2 : Set _).indicator (fun x ↦ χ x • W1p.gradient (D l) x + W1p.value (D l) x • ∇ χ x) :=
    fun l ↦ by
      have h := W1p.gradient_extendByZeroL_contDiffSMul_ae (le_top : B2 ≤ ⊤) hχ_cd hCχ_pos.le
        hχ_val_bdd hχ_grad_bdd (D l) (hw0 l)
      simp only [Opens.coe_top, Measure.restrict_univ] at h
      filter_upwards [h] with x hx
      exact hx
  refine ⟨C_χ, hCχ_pos, w, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · filter_upwards [ae_restrict_of_ae (hw_val l), ae_restrict_mem isOpen_ball.measurableSet] with
      x hx hxb
    have hxb3 : x ∈ closedBall x₀ (r₀ / 3) :=
      ball_subset_closedBall (ball_subset_ball hr_loc_r0 hxb)
    rw [hx, indicator_of_mem (hsub_B2 hxb), hχ_one hxb3, Pi.one_apply, one_mul]
  · filter_upwards [ae_restrict_of_ae (hw_grad l), ae_restrict_mem isOpen_ball.measurableSet] with
      x hx hxb
    have hxb3 : x ∈ ball x₀ (r₀ / 3) := ball_subset_ball hr_loc_r0 hxb
    have hgrad0 : ∇ χ x = 0 := by
      have hev : χ =ᶠ[𝓝 x] 1 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hxb3) fun y hy ↦
          hχ_one (ball_subset_closedBall hy)
      rw [TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)]
    rw [hx, indicator_of_mem (hsub_B2 hxb), hχ_one (ball_subset_closedBall hxb3), Pi.one_apply,
      one_smul, hgrad0, smul_zero, add_zero]
  · have hle : (fun x ↦ (W1p.value (w l) x) ^ 2) ≤ᵐ[volume]
        (ball x₀ (r₀ / 2)).indicator (fun x ↦ (W1p.value (D l) x) ^ 2) := by
      filter_upwards [hw_val l] with x hx
      rw [hx]
      by_cases hx_B2 : x ∈ (B2 : Set _)
      · rw [indicator_of_mem hx_B2]
        by_cases hx_half : x ∈ ball x₀ (r₀ / 2)
        · rw [indicator_of_mem hx_half, mul_pow]
          have h1 : (χ x) ^ 2 ≤ 1 := by
            have hc := hχ_rng (mem_range_self x)
            have hsq : (χ x) ^ 2 ≤ χ x := by simpa [sq] using mul_le_of_le_one_right hc.1 hc.2
            exact hsq.trans hc.2
          exact mul_le_of_le_one_left (sq_nonneg _) h1
        · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx_half (hχ_ts_ball h))
          rw [indicator_of_notMem hx_half, hχ0, zero_mul]; simp
      · rw [indicator_of_notMem hx_B2]
        have hnot : x ∉ ball x₀ (r₀ / 2) := fun h ↦ hx_B2 (ball_subset_ball (by linarith) h)
        rw [indicator_of_notMem hnot]; simp
    have hint1 : Integrable ((ball x₀ (r₀ / 2)).indicator fun x ↦ (W1p.value (D l) x) ^ 2)
        volume := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet]
      exact ((Lp.memLp (W1p.value (D l))).mono_measure
        (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)).integrable_sq
    have hsq_int : Integrable (fun x ↦ (W1p.value (w l) x) ^ 2) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value (w l))).integrable_sq
    refine (integral_mono_ae hsq_int hint1 hle).trans ?_
    rw [integral_indicator isOpen_ball.measurableSet]
    exact hD_L2 l
  · have hle : (fun x ↦ ‖W1p.gradient (w l) x‖ ^ 2) ≤ᵐ[volume]
        (ball x₀ (r₀ / 2)).indicator (fun x ↦
          2 * C_χ ^ 2 * (‖W1p.gradient (D l) x‖ ^ 2 + (W1p.value (D l) x) ^ 2)) := by
      filter_upwards [hw_grad l] with x hx
      rw [hx]
      by_cases hx_B2 : x ∈ (B2 : Set _)
      · rw [indicator_of_mem hx_B2]
        by_cases hx_half : x ∈ ball x₀ (r₀ / 2)
        · rw [indicator_of_mem hx_half]
          have h1 : ‖χ x • W1p.gradient (D l) x + W1p.value (D l) x • ∇ χ x‖ ≤
              C_χ * ‖W1p.gradient (D l) x‖ + C_χ * |W1p.value (D l) x| := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hχ_val_bdd x hx_B2) (norm_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_right (hχ_grad_bdd x hx_B2) (abs_nonneg _)
          have hsq : ‖χ x • W1p.gradient (D l) x + W1p.value (D l) x • ∇ χ x‖ ^ 2 ≤
              (C_χ * ‖W1p.gradient (D l) x‖ + C_χ * |W1p.value (D l) x|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          refine hsq.trans ?_
          nlinarith [sq_nonneg (C_χ * (‖W1p.gradient (D l) x‖ - |W1p.value (D l) x|)),
            sq_abs (W1p.value (D l) x)]
        · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx_half (hχ_ts_ball h))
          have hgr0 : ∇ χ x = 0 := by
            have hev : χ =ᶠ[𝓝 x] 0 :=
              notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx_half (hχ_ts_ball h))
            exact TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
          rw [indicator_of_notMem hx_half, hχ0, hgr0, zero_smul, smul_zero, add_zero, norm_zero]
          simp
      · rw [indicator_of_notMem hx_B2]
        have hnot : x ∉ ball x₀ (r₀ / 2) := fun h ↦ hx_B2 (ball_subset_ball (by linarith) h)
        rw [indicator_of_notMem hnot]; simp
    have hm1 : Integrable (fun x ↦ ‖W1p.gradient (D l) x‖ ^ 2)
        (volume.restrict (ball x₀ (r₀ / 2))) :=
      ((Lp.memLp (W1p.gradient (D l))).mono_measure
        (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)).norm.integrable_sq
    have hm2 : Integrable (fun x ↦ (W1p.value (D l) x) ^ 2)
        (volume.restrict (ball x₀ (r₀ / 2))) :=
      ((Lp.memLp (W1p.value (D l))).mono_measure
        (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)).integrable_sq
    have hint1 : Integrable ((ball x₀ (r₀ / 2)).indicator fun x ↦
        2 * C_χ ^ 2 * (‖W1p.gradient (D l) x‖ ^ 2 + (W1p.value (D l) x) ^ 2)) volume := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet]
      exact (hm1.add hm2).const_mul _
    have hg_int : Integrable (fun x ↦ ‖W1p.gradient (w l) x‖ ^ 2) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.gradient (w l))).norm.integrable_sq
    refine (integral_mono_ae hg_int hint1 hle).trans ?_
    rw [integral_indicator isOpen_ball.measurableSet, integral_const_mul, integral_add hm1 hm2]
    nlinarith [hD_grad l, hD_L2 l, sq_nonneg C_χ]

private lemma ksLift_wkp_boot_elliptic {d : ℕ}
    {V4 V' Vr : Opens (EuclideanSpace ℝ (Fin (4 + d)))}
    (hV'V4 : V' ≤ V4)
    (hVr_cl_cpct : IsCompact (closure (Vr : Set (EuclideanSpace ℝ (Fin (4 + d))))))
    (hVr_cl_V' : closure (Vr : Set (EuclideanSpace ℝ (Fin (4 + d)))) ⊆
      (V' : Set (EuclideanSpace ℝ (Fin (4 + d)))))
    (hA1 : ∀ ξ : EuclideanSpace ℝ (Fin (4 + d)),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix _ _ ℝ) ξ))
    {m : ℕ} (F_wkp : Wkp volume V' 2 m) {f_rhs : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hF_ae : (Wkp.value m F_wkp : _ → ℝ) =ᵐ[volume.restrict V'] f_rhs)
    (hf_mem : MemLp f_rhs 2 (volume.restrict V'))
    {u_V4 : W1p volume V4 2}
    (hu_V4 : ∀ Ψ : 𝓓(V4, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)) 0 0 u_V4
        (W1p.ofTestFunctionₗ volume V4 2 Ψ) = ∫ p in V4, f_rhs p * Ψ p) :
    ∃ U : Wkp volume Vr 2 (m + 2),
      (Wkp.value (m + 2) U : _ → ℝ) =ᵐ[volume.restrict Vr] W1p.value u_V4 := by
  have ha_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin (4 + d)) ↦
      energyIntegrand (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ) 0 0) ⊤
      (volume.restrict V') :=
    memLp_top_const (energyIntegrand (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ) 0 0)
  have h_res_eq : ∀ u₀ : W1p0 volume V' 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)) 0 0
        (W1p.restrictL hV'V4 u_V4) (u₀ : W1p volume V' 2) =
        ∫ p in V', Wkp.value m F_wkp p * W1p.value (u₀ : W1p volume V' 2) p := by
    intro u₀
    refine (forall_energyFormH1_restrictL_eq_setIntegral
      (a := fun _ ↦ (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ))
      hV'V4 ha_mem hu_V4 hf_mem u₀).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hF_ae] with p hp
    rw [hp]
  obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL
    (A := (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)) zero_lt_one hA1
    (contDiffOn_const (c := 0)) (contDiffOn_const (c := 0)) m h_res_eq hVr_cl_cpct hVr_cl_V'
  refine ⟨U, ?_⟩
  rw [hU, W1p.restrictL_restrictL]
  exact W1p.value_restrictL_ae (SetLike.coe_subset_coe.mp (subset_closure.trans
    (hVr_cl_V'.trans (SetLike.coe_subset_coe.mpr hV'V4)))) u_V4

private lemma ksLift_wkp_boot {d : ℕ} {c : ℝ} {p₀ : EuclideanSpace ℝ (Fin (4 + d))}
    {δ : ℝ} {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hcoeff1_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2 - 1)
      (ball p₀ (4 * δ / 3)))
    (hcoeff2_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
      -(4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p))) (ball p₀ (4 * δ / 3)))
    (hcoeff3_U4 : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
      -(4 * ‖proj4 p‖ ^ 2 * tangDeriv W s (ksLift p))) (ball p₀ (4 * δ / 3)))
    (v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
      ⟨ball p₀ δ, isOpen_ball⟩ 2)
    (hv_weak : ∀ l (Ψ : 𝓓((⟨ball p₀ δ, isOpen_ball⟩ : Opens _), ℝ)),
      ∫ p in ball p₀ δ, ⟪W1p.gradient (v l) p, ∇ (Ψ : _ → ℝ) p⟫_ℝ =
        ∫ p in ball p₀ δ,
          ((4 * ‖proj4 p‖ ^ 2 - 1) * (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
            4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum -
            (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p) * Ψ p) :
    ∀ k : ℕ, ∀ r : ℝ, 0 < r → r < δ → ∀ l : List (Fin d),
      ∃ U : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) ⟨ball p₀ r, isOpen_ball⟩ 2 k,
        (Wkp.value k U : _ → ℝ) =ᵐ[volume.restrict (ball p₀ r)] W1p.value (v l) := by
  let V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ δ, isOpen_ball⟩
  let U4 : Set (EuclideanSpace ℝ (Fin (4 + d))) := ball p₀ (4 * δ / 3)
  have hU4_open : IsOpen U4 := isOpen_ball
  have hA1 : ∀ ξ : EuclideanSpace ℝ (Fin (4 + d)),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix _ _ ℝ) ξ) := fun ξ ↦ by
    rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro r hr hrδ l
      have hsub_r : (⟨ball p₀ r, isOpen_ball⟩ : Opens _) ≤ V4 := ball_subset_ball hrδ.le
      if hk0 : k = 0 then
        subst hk0
        refine ⟨W1p.value (W1p.restrictL hsub_r (v l)), ?_⟩
        rw [Wkp.value_zero]
        exact W1p.value_restrictL_ae hsub_r (v l)
      else if hk1 : k = 1 then
        subst hk1
        refine ⟨(W1p.restrictL hsub_r (v l) : Wkp _ _ 2 1), ?_⟩
        have h1 : Wkp.value 1 (W1p.restrictL hsub_r (v l) : Wkp _ _ 2 1) =
            W1p.value (W1p.restrictL hsub_r (v l)) := Wkp.value_one _
        rw [h1]
        exact W1p.value_restrictL_ae hsub_r (v l)
      else
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        let r' : ℝ := (r + δ) / 2
        have hr'_def : r' = (r + δ) / 2 := rfl
        have hr' : 0 < r' := by linarith [hr'_def]
        have hrr' : r < r' := by linarith [hr'_def]
        have hr'δ : r' < δ := by linarith [hr'_def]
        let V' : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ r', isOpen_ball⟩
        let Vr : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ r, isOpen_ball⟩
        have hV'V4 : V' ≤ V4 := ball_subset_ball hr'δ.le
        have hVr_cl_cpct : IsCompact (closure (↑Vr : Set (EuclideanSpace ℝ (Fin (4 + d))))) :=
          (isCompact_closedBall p₀ r).of_isClosed_subset isClosed_closure
            (by
              change closure (ball p₀ r) ⊆ closedBall p₀ r
              exact closure_minimal ball_subset_closedBall isClosed_closedBall)
        have hVr_cl_V' : closure (↑Vr : Set (EuclideanSpace ℝ (Fin (4 + d)))) ⊆ ↑V' := by
          change closure (ball p₀ r) ⊆ ball p₀ r'
          exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
            (closedBall_subset_ball hrr')
        have hV'_cl_cpct : IsCompact (closure (↑V' : Set (EuclideanSpace ℝ (Fin (4 + d))))) :=
          (isCompact_closedBall p₀ r').of_isClosed_subset isClosed_closure
            (by
              change closure (ball p₀ r') ⊆ closedBall p₀ r'
              exact closure_minimal ball_subset_closedBall isClosed_closedBall)
        have hV'_cl_U4 : closure (↑V' : Set (EuclideanSpace ℝ (Fin (4 + d)))) ⊆ U4 := by
          change closure (ball p₀ r') ⊆ ball p₀ (4 * δ / 3)
          exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
            (closedBall_subset_ball (by linarith [hr'_def]))
        have hUm : ∀ q : List (Fin d), ∃ U : Wkp volume V' 2 m,
            (Wkp.value m U : _ → ℝ) =ᵐ[volume.restrict V'] W1p.value (v q) :=
          fun q ↦ ih m (by omega) r' hr' hr'δ q
        choose Um hUm using hUm
        have hm1_list : ∀ a ∈ (Finset.univ : Finset (Fin d)).toList,
            ∃ U : Wkp volume V' 2 m, (Wkp.value m U : _ → ℝ) =ᵐ[volume.restrict V']
              fun p ↦ (4 * ‖proj4 p‖ ^ 2 - 1) * W1p.value (v (a :: a :: l)) p := fun a _ ↦ by
          obtain ⟨U, hU⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn hU4_open.uniqueDiffOn
            hV'_cl_cpct hV'_cl_U4 m hcoeff1_U4 (Um (a :: a :: l))
          refine ⟨U, hU.trans ?_⟩
          filter_upwards [hUm (a :: a :: l)] with p hp; rw [hp]
        choose Um1 hUm1 using
          fun a : Fin d ↦ hm1_list a (Finset.mem_toList.mpr (Finset.mem_univ a))
        obtain ⟨S1, hS1⟩ := wkp_sum_list m (Finset.univ : Finset (Fin d)).toList
          (fun a p ↦ (4 * ‖proj4 p‖ ^ 2 - 1) * W1p.value (v (a :: a :: l)) p)
          (fun a ↦ Um1 a) (fun a _ ↦ hUm1 a)
        obtain ⟨U_pot, hU_pot⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn hU4_open.uniqueDiffOn
          hV'_cl_cpct hV'_cl_U4 m hcoeff2_U4 (Um l)
        have hU_pot' : (Wkp.value m U_pot : _ → ℝ) =ᵐ[volume.restrict V']
            fun p ↦ -(4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p := by
          filter_upwards [hU_pot, hUm l] with p h1 h2; rw [h1, h2]
        have hs_exists : ∀ s : List (Fin d) × List (Fin d), ∃ U : Wkp volume V' 2 m,
            (Wkp.value m U : _ → ℝ) =ᵐ[volume.restrict V']
              fun p ↦ -(4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p)) *
                W1p.value (v s.2) p := fun s ↦ by
          obtain ⟨U, hU⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn hU4_open.uniqueDiffOn
            hV'_cl_cpct hV'_cl_U4 m (hcoeff3_U4 s.1) (Um s.2)
          refine ⟨U, hU.trans ?_⟩
          filter_upwards [hUm s.2] with p hp; rw [hp]
        choose Us hUs using hs_exists
        obtain ⟨S2, hS2⟩ := wkp_sum_list m (tangProperSplits l)
          (fun s p ↦ -(4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p)) * W1p.value (v s.2) p)
          Us (fun s _ ↦ hUs s)
        let F_wkp : Wkp volume V' 2 m := S1 + S2 + U_pot
        let f_rhs : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦
          (4 * ‖proj4 p‖ ^ 2 - 1) * (∑ a : Fin d, W1p.value (v (a :: a :: l)) p) -
            4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum -
            (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p
        have hF_ae : (Wkp.value m F_wkp : _ → ℝ) =ᵐ[volume.restrict V'] f_rhs := by
          have hadd1 : (Wkp.value m (S1 + S2 + U_pot) : _ → ℝ) =ᵐ[volume.restrict V']
              fun p ↦ Wkp.value m S1 p + Wkp.value m S2 p + Wkp.value m U_pot p := by
            filter_upwards [Lp.coeFn_add (Wkp.value m (S1 + S2)) (Wkp.value m U_pot),
              Lp.coeFn_add (Wkp.value m S1) (Wkp.value m S2)] with p h1 h2
            have h1' : (Wkp.value m (S1 + S2 + U_pot)) p =
                (Wkp.value m (S1 + S2)) p + (Wkp.value m U_pot) p := by
              simpa only [← Wkp.valueL_apply, map_add, Pi.add_apply] using h1
            have h2' : (Wkp.value m (S1 + S2)) p = (Wkp.value m S1) p + (Wkp.value m S2) p := by
              simpa only [← Wkp.valueL_apply, map_add, Pi.add_apply] using h2
            rw [h1', h2']
          filter_upwards [hadd1, hS1, hS2, hU_pot'] with p h1p hS1p hS2p hUp
          have hsum1 : ((Finset.univ : Finset (Fin d)).toList.map fun a ↦
              (4 * ‖proj4 p‖ ^ 2 - 1) * W1p.value (v (a :: a :: l)) p).sum =
              (4 * ‖proj4 p‖ ^ 2 - 1) * ∑ a : Fin d, W1p.value (v (a :: a :: l)) p := by
            rw [List.sum_map_mul_left]
            congr 1
            rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          have hsum2 : ((tangProperSplits l).map fun s ↦
              -(4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p)) * W1p.value (v s.2) p).sum =
              -(4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
                tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum) := by
            clear * -
            induction tangProperSplits l with
            | nil => simp
            | cons s L ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
          dsimp only [F_wkp, f_rhs]
          rw [h1p, hS1p, hS2p, hUp, hsum1, hsum2]; ring
        have hf_mem : MemLp f_rhs 2 (volume.restrict V') :=
          (Lp.memLp (Wkp.value m F_wkp)).ae_eq hF_ae
        have hu_V4 : ∀ Ψ : 𝓓(V4, ℝ),
            energyFormH1 (fun _ ↦ (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)) 0 0 (v l)
              (W1p.ofTestFunctionₗ volume V4 2 Ψ) =
              ∫ p in V4, f_rhs p * Ψ p := fun Ψ ↦ by
          rw [energyFormH1_zero_zero_eq_setIntegral]
          have h1 : ∫ p in V4, matrixBilinearForm (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)
              (W1p.gradient (W1p.ofTestFunctionₗ volume V4 2 Ψ) p) (W1p.gradient (v l) p) =
              ∫ p in V4, ⟪W1p.gradient (v l) p, ∇ (Ψ : _ → ℝ) p⟫_ℝ := by
            refine integral_congr_ae ?_
            filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 Ψ] with p hp
            rw [W1p.gradient_ofTestFunctionₗ, hp, matrixBilinearForm_one_apply, real_inner_comm]
            exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
          rw [h1]
          simpa only [V4, Opens.coe_mk] using hv_weak l Ψ
        obtain ⟨U, hU⟩ := ksLift_wkp_boot_elliptic hV'V4 hVr_cl_cpct hVr_cl_V' hA1
          F_wkp hF_ae hf_mem hu_V4
        exact ⟨U, hU⟩

private lemma ksLift_restrictL_value_ae {d : ℕ}
    {V4 V_half : Opens (EuclideanSpace ℝ (Fin (4 + d)))} (hle : V_half ≤ V4)
    {v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) V4 2}
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_v_ae : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (V_half : Set _)] g l)
    (l : List (Fin d)) :
    (W1p.value (W1p.restrictL hle (v l)) : _ → ℝ) =ᵐ[volume.restrict (V_half : Set _)] g l :=
  (W1p.value_restrictL_ae hle (v l)).trans (hg_v_ae l)

private lemma ksLift_smooth_family_pde {d : ℕ} {c : ℝ} {p₀ : EuclideanSpace ℝ (Fin (4 + d))}
    {δ : ℝ} (hδ : 0 < δ) {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (htW_U4 : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (fun p ↦ tangDeriv W s (ksLift p))
      (ball p₀ (4 * δ / 3)))
    (hnorm_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2)
      (ball p₀ (4 * δ / 3)))
    (hcoeff1_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2 - 1)
      (ball p₀ (4 * δ / 3)))
    (hcoeff2_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
      -(4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p))) (ball p₀ (4 * δ / 3)))
    (v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
      ⟨ball p₀ δ, isOpen_ball⟩ 2)
    (hv_weak : ∀ l (Ψ : 𝓓((⟨ball p₀ δ, isOpen_ball⟩ : Opens _), ℝ)),
      ∫ p in ball p₀ δ, ⟪W1p.gradient (v l) p, ∇ (Ψ : _ → ℝ) p⟫_ℝ =
        ∫ p in ball p₀ δ,
          ((4 * ‖proj4 p‖ ^ 2 - 1) * (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
            4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum -
            (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p) * Ψ p)
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball p₀ (δ / 2)))
    (hg_v_ae : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ (δ / 2))] g l)
    (hg_ld : ∀ l m, ∀ p ∈ ball p₀ (δ / 2), lineDeriv ℝ (g l) p (tangBasis4 m) = g (m :: l) p) :
    ∀ l, ∀ p ∈ ball p₀ (δ / 2),
      -Δ (fun z ↦ g l (pair4d z (projY4 p))) (proj4 p) +
        (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * g l p =
        4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, g (m :: m :: l) p) -
          ((tangProperSplits l).map fun s ↦
            tangDeriv W s.1 (ksLift p) * g s.2 p).sum) := by
  let V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ δ, isOpen_ball⟩
  let V_half : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ (δ / 2), isOpen_ball⟩
  have hV_half_V4 : V_half ≤ V4 := ball_subset_ball (by linarith)
  have hg_ae : ∀ l, (W1p.value (W1p.restrictL hV_half_V4 (v l)) : _ → ℝ) =ᵐ[
      volume.restrict (ball p₀ (δ / 2))] g l := ksLift_restrictL_value_ae hV_half_V4 hg_v_ae
  intro l p hp
  let f_g : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun q ↦
    (4 * ‖proj4 q‖ ^ 2 - 1) * (∑ m : Fin d, g (m :: m :: l) q) -
      4 * ‖proj4 q‖ ^ 2 * ((tangProperSplits l).map fun s ↦
        tangDeriv W s.1 (ksLift q) * g s.2 q).sum -
      (4 * c + 4 * ‖proj4 q‖ ^ 2 * W (ksLift q)) * g l q
  have hf_g_cont : ContinuousOn f_g (V_half : Set _) := by
    have hU_sub : (V_half : Set _) ⊆ ball p₀ (4 * δ / 3) := ball_subset_ball (by linarith)
    have h1 := ((hcoeff1_U4.mono hU_sub).continuousOn).mul
      (continuousOn_finsetSum (Finset.univ : Finset (Fin d)) fun m _ ↦
        (hg_cd (m :: m :: l)).continuousOn)
    have h2 := ((hnorm_U4.mono hU_sub).continuousOn).mul
      (continuousOn_list_sum (tangProperSplits l) fun s _ ↦
        (((htW_U4 s.1).mono hU_sub).continuousOn).mul (hg_cd s.2).continuousOn)
    have h3 := (((hcoeff2_U4.mono hU_sub).continuousOn).neg).mul (hg_cd l).continuousOn
    exact ((h1.sub h2).sub h3).congr fun q _ ↦ by
      dsimp only [f_g, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring
  have hgv : ∀ q_l, ∀ᵐ q ∂volume.restrict V_half, W1p.value (v q_l) q = g q_l q := fun q_l ↦ by
    change ∀ᵐ q ∂volume.restrict (ball p₀ (δ / 2)), W1p.value (v q_l) q = g q_l q
    exact hg_v_ae q_l
  have hu_V_half : ∀ Ψ : 𝓓(V_half, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)) 0 0
        (W1p.restrictL hV_half_V4 (v l)) (W1p.ofTestFunctionₗ volume V_half 2 Ψ) =
        ∫ q in V_half, f_g q * Ψ q := fun Ψ ↦ by
    let Ψ_V4 : 𝓓(V4, ℝ) := ⟨Ψ, Ψ.contDiff, Ψ.hasCompactSupport,
      Ψ.tsupport_subset.trans hV_half_V4⟩
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have hL1 : ∫ q in V_half, matrixBilinearForm (1 : Matrix (Fin (4 + d)) (Fin (4 + d)) ℝ)
        (W1p.gradient (W1p.ofTestFunctionₗ volume V_half 2 Ψ) q)
        (W1p.gradient (W1p.restrictL hV_half_V4 (v l)) q) =
        ∫ q in V_half, ⟪W1p.gradient (v l) q, ∇ (Ψ : _ → ℝ) q⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 Ψ,
        W1p.gradient_restrictL_ae hV_half_V4 (v l)] with q hq1 hq2
      rw [W1p.gradient_ofTestFunctionₗ, hq1, hq2, matrixBilinearForm_one_apply, real_inner_comm]
      exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
    have hL2 : ∫ q in V_half, ⟪W1p.gradient (v l) q, ∇ (Ψ : _ → ℝ) q⟫_ℝ =
        ∫ q in V4, ⟪W1p.gradient (v l) q, ∇ (Ψ_V4 : _ → ℝ) q⟫_ℝ := by
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero V4.isOpen.measurableSet hV_half_V4
        fun q hq ↦ ?_
      have hev : (Ψ : _ → ℝ) =ᶠ[𝓝 q] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hq.2 (Ψ.tsupport_subset h))
      change ⟪W1p.gradient (v l) q, ∇ (Ψ : _ → ℝ) q⟫_ℝ = 0
      have hgrad0 : ∇ (Ψ : _ → ℝ) q = 0 :=
        TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
      rw [hgrad0, inner_zero_right]
    let f_v : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun q ↦
      (4 * ‖proj4 q‖ ^ 2 - 1) * (∑ m : Fin d, W1p.value (v (m :: m :: l)) q) -
        4 * ‖proj4 q‖ ^ 2 * ((tangProperSplits l).map fun s ↦
          tangDeriv W s.1 (ksLift q) * W1p.value (v s.2) q).sum -
        (4 * c + 4 * ‖proj4 q‖ ^ 2 * W (ksLift q)) * W1p.value (v l) q
    have hR1 : ∫ q in V4, f_v q * Ψ_V4 q = ∫ q in V_half, f_v q * Ψ q := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero V4.isOpen.measurableSet hV_half_V4
        fun q hq ↦ ?_
      have h0 : (Ψ : _ → ℝ) q = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hq.2 (Ψ.tsupport_subset h))
      change f_v q * (Ψ : _ → ℝ) q = 0
      rw [h0, mul_zero]
    have hR2 : ∫ q in V_half, f_v q * Ψ q = ∫ q in V_half, f_g q * Ψ q := by
      have hm_ae : ∀ᵐ q ∂volume.restrict V_half, ∀ m : Fin d,
          W1p.value (v (m :: m :: l)) q = g (m :: m :: l) q :=
        ae_all_iff.mpr fun m ↦ hgv (m :: m :: l)
      have hs_ae : ∀ s ∈ tangProperSplits l, ∀ᵐ q ∂volume.restrict V_half,
          W1p.value (v s.2) q = g s.2 q := fun s _ ↦ hgv s.2
      have hs_all : ∀ᵐ q ∂volume.restrict V_half, ∀ s ∈ tangProperSplits l,
          W1p.value (v s.2) q = g s.2 q := by
        clear * - hs_ae
        generalize tangProperSplits l = L at hs_ae ⊢
        induction L with
        | nil => simp
        | cons s L ihL =>
            filter_upwards [hs_ae s (List.mem_cons_self ..),
              ihL fun t ht ↦ hs_ae t (List.mem_cons_of_mem s ht)] with q h1 h2 t ht
            rcases List.mem_cons.mp ht with rfl | htL
            · exact h1
            · exact h2 t htL
      refine integral_congr_ae ?_
      filter_upwards [hgv l, hm_ae, hs_all] with q hql hqm hqs
      dsimp only [f_v, f_g]
      rw [hql]
      have hsm : (∑ m : Fin d, W1p.value (v (m :: m :: l)) q) =
          ∑ m : Fin d, g (m :: m :: l) q := Finset.sum_congr rfl fun m _ ↦ hqm m
      have hss : ((tangProperSplits l).map fun s ↦
          tangDeriv W s.1 (ksLift q) * W1p.value (v s.2) q).sum =
          ((tangProperSplits l).map fun s ↦
            tangDeriv W s.1 (ksLift q) * g s.2 q).sum := by
        clear * - hqs
        generalize tangProperSplits l = L at hqs ⊢
        induction L with
        | nil => simp
        | cons s L ihL =>
            simp only [List.map_cons, List.sum_cons]
            rw [hqs s (List.mem_cons_self ..), ihL fun t ht ↦ hqs t (List.mem_cons_of_mem s ht)]
      rw [hsm, hss]
    have hvw : ∫ q in V4, ⟪W1p.gradient (v l) q, ∇ (Ψ_V4 : _ → ℝ) q⟫_ℝ =
        ∫ q in V4, f_v q * Ψ_V4 q := by
      simpa only [V4, Opens.coe_mk] using hv_weak l Ψ_V4
    rw [hL1, hL2, hvw, hR1, hR2]
  have hdiv := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq (A := 1)
    ((hg_cd l).of_le (by simp)) hf_g_cont (hg_ae l) hu_V_half p hp
  have hΔ : Δ (g l) p = divMatrixGradient (fun _ ↦ (1 : Matrix _ _ ℝ)) (g l) p := by
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply (Omega := V_half)
        ((hg_cd l).of_le (m := 2) (by simp)) hp,
      laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (4 + d)) ℝ)
        ((((hg_cd l).fderiv_of_isOpen isOpen_ball (m := 1) (by simp)).differentiableOn
          (by simp)).differentiableAt (isOpen_ball.mem_nhds hp))]
    simp [Matrix.one_apply]
  have hsplit := laplacian_split4d isOpen_ball hg_cd hg_ld l hp
  rw [hΔ, hdiv] at hsplit
  dsimp only [f_g] at hsplit
  linarith

private lemma ksLift_smooth_family_ld {d : ℕ} {p₀ : EuclideanSpace ℝ (Fin (4 + d))}
    {δ : ℝ} (hδ : 0 < δ)
    {w : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2}
    {v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
      ⟨ball p₀ δ, isOpen_ball⟩ 2}
    (hv_val : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)]
      fun p ↦ W1p.value (w l) (ksLift p))
    (hv_grad : ∀ l, (W1p.gradient (v l) : _ → EuclideanSpace ℝ (Fin (4 + d)))
      =ᵐ[volume.restrict (ball p₀ δ)] fun p ↦
        pair4d (ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))))
          (WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p)))
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball p₀ (δ / 2)))
    (hg_v_ae : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ (δ / 2))] g l) :
    ∀ l m, ∀ p ∈ ball p₀ (δ / 2), lineDeriv ℝ (g l) p (tangBasis4 m) = g (m :: l) p := by
  let V_half : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ (δ / 2), isOpen_ball⟩
  have hV_half_V4 : V_half ≤ ⟨ball p₀ δ, isOpen_ball⟩ := ball_subset_ball (by linarith)
  have hg_ae := ksLift_restrictL_value_ae hV_half_V4 hg_v_ae
  intro l m p hp
  have hwd : HasWeakLineDerivOn volume V_half (W1p.value (W1p.restrictL hV_half_V4 (v l)))
      (W1p.value (W1p.restrictL hV_half_V4 (v (m :: l)))) (tangBasis4 m) := by
    have h1 : HasWeakLineDerivOn volume ⟨ball p₀ δ, isOpen_ball⟩ (W1p.value (v l))
        (fun q ↦ innerSL ℝ (W1p.gradient (v l) q) (tangBasis4 m)) (tangBasis4 m) :=
      (W1p.hasWeakFDerivOn (v l)).hasWeakLineDerivOn (tangBasis4 m)
    have h2 : HasWeakLineDerivOn volume ⟨ball p₀ δ, isOpen_ball⟩ (W1p.value (v l))
        (W1p.value (v (m :: l))) (tangBasis4 m) := by
      refine h1.congr_ae_deriv ?_
      filter_upwards [hv_grad l, hv_val (m :: l)] with q hqg hqv
      rw [hqg, innerSL_apply_apply, inner_pair4d_left, proj4_tangBasis4, inner_zero_right,
        zero_add, projY4_tangBasis4, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right, hqv]
      simp
    exact ((h2.mono hV_half_V4).congr_ae
        (W1p.value_restrictL_ae hV_half_V4 (v l)).symm).congr_ae_deriv
      (W1p.value_restrictL_ae hV_half_V4 (v (m :: l))).symm
  exact hasWeakLineDerivOn_tangBasis4_of_contDiffOn (hg_cd l) (hg_cd (m :: l)) (hg_ae l)
    (hg_ae (m :: l)) m hwd p hp

private lemma ksLift_smooth_family_bounds {d : ℕ} {p₀ : EuclideanSpace ℝ (Fin (4 + d))}
    {δ : ℝ} (hδ : 0 < δ) {M A C_χ : ℝ}
    {w : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2}
    (hw_val_sq_le : ∀ l : List (Fin d), ∫ x, (W1p.value (w l) x) ^ 2 ≤
      (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2)
    (hw_grad_sq_le : ∀ l : List (Fin d), ∫ x, ‖W1p.gradient (w l) x‖ ^ 2 ≤
      4 * C_χ ^ 2 * (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2)
    {v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
      ⟨ball p₀ δ, isOpen_ball⟩ 2}
    (hv_val : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)]
      fun p ↦ W1p.value (w l) (ksLift p))
    (hv_grad : ∀ l, (W1p.gradient (v l) : _ → EuclideanSpace ℝ (Fin (4 + d)))
      =ᵐ[volume.restrict (ball p₀ δ)] fun p ↦
        pair4d (ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))))
          (WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p)))
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball p₀ (δ / 2)))
    (hg_v_ae : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ (δ / 2))] g l) :
    let K_loc : ℝ := Real.sqrt (max ((Real.pi / 4) * (1 + 16 * C_χ ^ 2)) (4 * Real.pi * C_χ ^ 2))
    (∀ l : List (Fin d),
      MemLp (g l) 2 (volume.restrict (ball p₀ (δ / 2))) ∧
      ∫ p in ball p₀ (δ / 2), (g l p) ^ 2 ≤
        (K_loc * M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) ∧
    (∀ l : List (Fin d),
      MemLp (fun p ↦ proj4 (∇ (g l) p)) 2 (volume.restrict (ball p₀ (δ / 2))) ∧
      ∫ p in ball p₀ (δ / 2), ‖proj4 (∇ (g l) p)‖ ^ 2 ≤
        (K_loc * M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) := by
  intro K_loc
  let V_half : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ (δ / 2), isOpen_ball⟩
  have hV_half_V4 : V_half ≤ ⟨ball p₀ δ, isOpen_ball⟩ := ball_subset_ball (by linarith)
  have hg_ae := ksLift_restrictL_value_ae hV_half_V4 hg_v_ae
  refine ⟨fun l ↦ ⟨?_, ?_⟩, fun l ↦ ?_⟩
  · have hm : MemLp (W1p.value (W1p.restrictL hV_half_V4 (v l))) 2 (volume.restrict V_half) :=
      Lp.memLp (W1p.value (W1p.restrictL hV_half_V4 (v l)))
    exact hm.ae_eq (hg_ae l)
  · have h1 : ∫ p in ball p₀ (δ / 2), (g l p) ^ 2 =
        ∫ p in ball p₀ (δ / 2), (W1p.value (w l) (ksLift p)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(hg_v_ae l).symm, ae_restrict_of_ae_restrict_of_subset hV_half_V4 (hv_val l)]
        with p hp1 hp2
      rw [hp1, hp2]
    have h2 : ∫ p in ball p₀ (δ / 2), (W1p.value (w l) (ksLift p)) ^ 2 ≤
        ∫ p, (W1p.value (w l) (ksLift p)) ^ 2 :=
      setIntegral_le_integral (ksLift_pullback_memLp_and_bound (w l)).1.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h3 := (ksLift_pullback_memLp_and_bound (w l)).2.2.1
    have h4 := hw_val_sq_le l
    have h5 := hw_grad_sq_le l
    have h45 : (∫ x, (W1p.value (w l) x) ^ 2) + 4 * ∫ x, ‖W1p.gradient (w l) x‖ ^ 2 ≤
        (1 + 16 * C_χ ^ 2) * (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
      linarith
    have hKsq : ((Real.pi / 4) * (1 + 16 * C_χ ^ 2)) ≤ K_loc ^ 2 := by
      rw [Real.sq_sqrt (le_max_of_le_left (by positivity))]
      exact le_max_left _ _
    calc ∫ p in ball p₀ (δ / 2), (g l p) ^ 2
        ≤ (Real.pi / 4) * ((∫ x, (W1p.value (w l) x) ^ 2) + 4 * ∫ x, ‖W1p.gradient (w l) x‖ ^ 2) :=
          h1.symm ▸ (h2.trans h3)
      _ ≤ (Real.pi / 4) * (1 + 16 * C_χ ^ 2) *
            (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 :=
          (mul_le_mul_of_nonneg_left h45 (by positivity)).trans_eq (by ring)
      _ ≤ K_loc ^ 2 * (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hKsq (sq_nonneg _)
      _ = (K_loc * M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by ring
  · have hgrad_ae : (fun p ↦ proj4 (∇ (g l) p)) =ᵐ[volume.restrict (ball p₀ (δ / 2))]
        fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))) := by
      have h1 : HasWeakFDerivOn volume V_half (W1p.value (W1p.restrictL hV_half_V4 (v l)))
          (fun p ↦ innerSL ℝ (W1p.gradient (W1p.restrictL hV_half_V4 (v l)) p)) :=
        W1p.hasWeakFDerivOn _
      have h2 : HasWeakFDerivOn volume V_half (g l) (fun p ↦ innerSL ℝ (∇ (g l) p)) :=
        hasWeakFDerivOn_gradient_of_contDiffOn ((hg_cd l).of_le (by simp))
      have hga : (W1p.value (W1p.restrictL hV_half_V4 (v l)) : _ → ℝ) =ᵐ[volume.restrict V_half]
          g l := hg_ae l
      have h3 := (h1.congr_ae hga).ae_eq h2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hV_half_V4 (hv_grad l),
        W1p.gradient_restrictL_ae hV_half_V4 (v l), h3] with p hp_vg hp_res hp_eq
      have hinj : W1p.gradient (W1p.restrictL hV_half_V4 (v l)) p = ∇ (g l) p :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (4 + d)))).injective hp_eq
      rw [← hinj, hp_res, hp_vg, proj4_pair4d]
    refine ⟨((ksLift_pullback_memLp_and_bound (w l)).2.1.restrict (ball p₀ (δ / 2))).ae_eq
      hgrad_ae.symm, ?_⟩
    have h1 : ∫ p in ball p₀ (δ / 2), ‖proj4 (∇ (g l) p)‖ ^ 2 =
        ∫ p in ball p₀ (δ / 2),
          ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p)))‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with p hp
      rw [hp]
    have h2 : ∫ p in ball p₀ (δ / 2),
          ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p)))‖ ^ 2 ≤
        ∫ p, ‖ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p)))‖ ^ 2 :=
      setIntegral_le_integral (ksLift_pullback_memLp_and_bound (w l)).2.1.norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h3 := (ksLift_pullback_memLp_and_bound (w l)).2.2.2
    have h4 := hw_grad_sq_le l
    have hKsq : 4 * Real.pi * C_χ ^ 2 ≤ K_loc ^ 2 := by
      rw [Real.sq_sqrt (le_max_of_le_left (by positivity))]
      exact le_max_right _ _
    calc ∫ p in ball p₀ (δ / 2), ‖proj4 (∇ (g l) p)‖ ^ 2
        ≤ Real.pi * ∫ x, ‖W1p.gradient (w l) x‖ ^ 2 := h1.symm ▸ (h2.trans h3)
      _ ≤ (4 * Real.pi * C_χ ^ 2) * (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by
          nlinarith [Real.pi_pos]
      _ ≤ K_loc ^ 2 * (M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hKsq (sq_nonneg _)
      _ = (K_loc * M * A ^ l.length * (l.length.factorial : ℝ)) ^ 2 := by ring

/-- **Smooth $S^1$-invariant KS-lifted tangential family**: given a weak $H^1$ solution `u` of
`-\Delta u + (c / ‖proj3 x‖ + W(x)) u = 0` on `Omega` with `W` real-analytic at `pair3d 0 y₀`,
there exist `r₀ > 0`, `δ ∈ (0, min (r₀ / 8) 1]`, and a family of smooth functions `g l` on
`ball (pair4d 0 y₀) (δ / 2)` solving the regularized $z$-Laplacian PDE with uniform tangential
Gevrey-1 bounds. -/
theorem exists_ksLift_smooth_family {d : ℕ} {c : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : pair3d 0 y₀ ∈ (Omega : Set _)) (hW_an : AnalyticAt ℝ W (pair3d 0 y₀))
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      (∫ x in Omega, ⟪W1p.gradient u x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in Omega, (c / ‖proj3 x‖ + W x) * W1p.value u x * φ x) = 0) :
    let p₀ : EuclideanSpace ℝ (Fin (4 + d)) := pair4d 0 y₀
    ∃ r₀ > 0, closedBall (pair3d 0 y₀) (2 * r₀) ⊆ Omega ∧
      ∃ δ > 0, δ ≤ 1 ∧ δ ≤ r₀ / 8 ∧
        ∃ M_loc ≥ 0, ∃ A ≥ 1,
          ∃ g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ,
            (∀ l, ContDiffOn ℝ ∞ (g l) (ball p₀ (δ / 2))) ∧
            (g [] =ᵐ[volume.restrict (ball p₀ (δ / 2))] fun p ↦ W1p.value u (ksLift p)) ∧
            (∀ p ∈ ball p₀ (δ / 2), ∀ θ : ℝ, g [] (ksLiftRot θ p) = g [] p) ∧
            (∀ l m, ∀ p ∈ ball p₀ (δ / 2), lineDeriv ℝ (g l) p (tangBasis4 m) = g (m :: l) p) ∧
            (∀ l, ∀ p ∈ ball p₀ (δ / 2),
              -Δ (fun z ↦ g l (pair4d z (projY4 p))) (proj4 p) +
                (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * g l p =
                4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, g (m :: m :: l) p) -
                  ((tangProperSplits l).map fun s ↦
                    tangDeriv W s.1 (ksLift p) * g s.2 p).sum)) ∧
            (∀ l : List (Fin d),
              MemLp (g l) 2 (volume.restrict (ball p₀ (δ / 2))) ∧
              ∫ p in ball p₀ (δ / 2), (g l p) ^ 2 ≤
                (M_loc * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) ∧
            (∀ l : List (Fin d),
              MemLp (fun p ↦ proj4 (∇ (g l) p)) 2 (volume.restrict (ball p₀ (δ / 2))) ∧
              ∫ p in ball p₀ (δ / 2), ‖proj4 (∇ (g l) p)‖ ^ 2 ≤
                (M_loc * A ^ l.length * (l.length.factorial : ℝ)) ^ 2) := by
  intro p₀
  have hp₀ : proj4 p₀ = 0 := proj4_pair4d 0 y₀
  have hy₀_p : projY4 p₀ = y₀ := projY4_pair4d 0 y₀
  let x₀ : EuclideanSpace ℝ (Fin (3 + d)) := pair3d 0 y₀
  obtain ⟨r₀, hr₀, hsub, M, hM_nn, A, hA_ge1, D, hD0, hD_wd, hD_pde, hD_L2, hD_grad⟩ :=
    exists_tangential_gevrey_bound hy₀ hW_an hu
  obtain ⟨r₂, hr₂, hW_an_ball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℝ W) x₀ hW_an
  let B2 : Opens (EuclideanSpace ℝ (Fin (3 + d))) := ⟨ball x₀ (2 * r₀), isOpen_ball⟩
  let r_loc : ℝ := min (r₀ / 3) (r₂ / 2)
  have hr_loc : 0 < r_loc := lt_min (by positivity) (by positivity)
  have hr_loc_r0 : r_loc ≤ r₀ / 3 := min_le_left _ _
  have hr_loc_r2 : r_loc ≤ r₂ / 2 := min_le_right _ _
  let δ : ℝ := min (r_loc / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le1 : δ ≤ 1 := hδ_le_half.trans (by norm_num)
  have hδ_r_loc : δ ≤ r_loc / 4 := min_le_left _ _
  have hδ_r0 : δ ≤ r₀ / 8 := hδ_r_loc.trans (by linarith)
  let V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ δ, isOpen_ball⟩
  have hlift_43 : ksLift '' closedBall p₀ (4 * δ / 3) ⊆ ball x₀ r_loc := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hp
    rw [mem_ball, dist_eq_norm]
    have hp4 : ‖proj4 p‖ ≤ 4 * δ / 3 := by
      have h1 : proj4 (p - p₀) = proj4 p := by
        rw [← proj4CLM_apply, map_sub, proj4CLM_apply, proj4CLM_apply, hp₀, sub_zero]
      rw [← h1]
      exact (norm_proj4_le (p - p₀)).trans hp
    have hpy : ‖projY4 p - y₀‖ ≤ 4 * δ / 3 := by
      have hsub_y : projY4 (p - p₀) = projY4 p - y₀ := by
        rw [← projY4CLM_apply, map_sub, projY4CLM_apply, projY4CLM_apply, hy₀_p]
      rw [← hsub_y]
      exact (norm_projY4_le (p - p₀)).trans hp
    have hdiff_sq : ‖ksLift p - x₀‖ ^ 2 = ‖proj4 p‖ ^ 4 + ‖projY4 p - y₀‖ ^ 2 := by
      have hsub_x : ksLift p - x₀ = pair3d (ksMap (proj4 p)) (projY4 p - y₀) := by
        rw [← pair3d_proj (ksLift p - x₀)]
        congr 1
        · rw [← proj3CLM_apply, map_sub, proj3CLM_apply, proj3CLM_apply, proj3_ksLift,
            proj3_pair3d, sub_zero]
        · rw [← projYCLM_apply, map_sub, projYCLM_apply, projYCLM_apply, projY_ksLift,
            projY_pair3d]
      rw [hsub_x, norm_pair3d_sq, norm_ksMap]; ring
    have hp4_le1 : ‖proj4 p‖ ≤ 1 := hp4.trans (by linarith)
    have h4 : ‖proj4 p‖ ^ 4 ≤ (4 * δ / 3) ^ 2 := by
      have hsq1 : ‖proj4 p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (proj4 p)]
      have h1 : ‖proj4 p‖ ^ 4 ≤ ‖proj4 p‖ ^ 2 := by nlinarith [sq_nonneg ‖proj4 p‖]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hp4 2)
    have hy_sq : ‖projY4 p - y₀‖ ^ 2 ≤ (4 * δ / 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpy 2
    have hsq : ‖ksLift p - x₀‖ ^ 2 < r_loc ^ 2 := by
      have h2 : 2 * (4 * δ / 3) ^ 2 < r_loc ^ 2 := by nlinarith [hr_loc, hδ_r_loc]
      linarith
    nlinarith [norm_nonneg (ksLift p - x₀), hr_loc]
  have hlift_cl : ksLift '' closedBall p₀ δ ⊆ ball x₀ r_loc :=
    (image_mono (closedBall_subset_closedBall (by linarith))).trans hlift_43
  have hlift_ball : ksLift '' ball p₀ δ ⊆ ball x₀ r_loc :=
    (image_mono ball_subset_closedBall).trans hlift_cl
  have hsub_B2 : ball x₀ r_loc ⊆ (B2 : Set _) := ball_subset_ball (by linarith)
  obtain ⟨C_χ, hCχ_pos, w, hw_eq, hw_grad_eq, hw_val_sq_le, hw_grad_sq_le⟩ :=
    cutoff_w1p_family hr₀ hr_loc hr_loc_r0 D hD_L2 hD_grad
  obtain ⟨v, hv⟩ := exists_ksLift_w1p_family hp₀ (by simpa [hy₀_p] using hlift_ball)
    (by simpa only [hy₀_p, B2] using hsub_B2) w D (by simpa [hy₀_p] using hw_eq) hD_wd
  have hv_val : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)]
      fun p ↦ W1p.value (w l) (ksLift p) := fun l ↦ (hv l).1
  have hv_grad : ∀ l, (W1p.gradient (v l) : _ → EuclideanSpace ℝ (Fin (4 + d)))
      =ᵐ[volume.restrict (ball p₀ δ)] fun p ↦
        pair4d (ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))))
          (WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p)) := fun l ↦ (hv l).2
  have hW_cd_r2 : ContDiffOn ℝ ∞ W (ball x₀ r₂) := fun x hx ↦
    ((hW_an_ball hx).contDiffAt (n := ∞)).contDiffWithinAt
  have hW_cd_loc : ContDiffOn ℝ ∞ W (ball x₀ r_loc) :=
    hW_cd_r2.mono (ball_subset_ball (by linarith))
  have htW_cd_loc : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (tangDeriv W s) (ball x₀ r_loc) :=
    fun s ↦ tangDeriv_contDiffOn isOpen_ball hW_cd_loc s
  have hv_weak : ∀ l (Ψ : 𝓓((⟨ball p₀ δ, isOpen_ball⟩ : Opens _), ℝ)),
      ∫ p in ball p₀ δ, ⟪W1p.gradient (v l) p, ∇ (Ψ : _ → ℝ) p⟫_ℝ =
        ∫ p in ball p₀ δ, ((4 * ‖proj4 p‖ ^ 2 - 1) * (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
          4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
            tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum -
          (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p) * Ψ p := fun l Ψ ↦ by
    simpa only [hy₀_p, B2] using ksLift_weakPDE_on_ball hp₀
      (by simpa [hy₀_p] using hlift_cl) (by simpa only [hy₀_p, B2] using hsub_B2)
      (by simpa [hy₀_p] using hW_cd_loc.continuousOn)
      (fun s ↦ by simpa [hy₀_p] using (htW_cd_loc s).continuousOn)
      w D (by simpa [hy₀_p] using hw_eq) (by simpa [hy₀_p] using hw_grad_eq) hD_wd hD_pde v
      hv_val hv_grad l Ψ
  -- Regularity bootstrap on `ball p₀ r` (`r < δ`).
  let U4 : Set (EuclideanSpace ℝ (Fin (4 + d))) := ball p₀ (4 * δ / 3)
  have hW_U4 : ContDiffOn ℝ ∞ (fun p ↦ W (ksLift p)) U4 :=
    contDiffOn_ksLift_comp hW_cd_loc
      ((image_mono ball_subset_closedBall).trans hlift_43)
  have htW_U4 : ∀ s : List (Fin d), ContDiffOn ℝ ∞ (fun p ↦ tangDeriv W s (ksLift p)) U4 :=
    fun s ↦ contDiffOn_ksLift_comp (htW_cd_loc s)
      ((image_mono ball_subset_closedBall).trans hlift_43)
  have hnorm_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2) U4 :=
    (contDiff_const.mul ((proj4CLM d).contDiff.inner ℝ
      (proj4CLM d).contDiff)).contDiffOn.congr (fun p _ ↦ by
        dsimp only [proj4CLM_apply]; rw [real_inner_self_eq_norm_sq])
  have hcoeff1_U4 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2 - 1)
      U4 := hnorm_U4.sub contDiffOn_const
  have hcoeff2_U4 : ContDiffOn ℝ ∞ (fun p ↦ -(4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p))) U4 :=
    (contDiffOn_const.add (hnorm_U4.mul hW_U4)).neg
  have hcoeff3_U4 : ∀ s : List (Fin d),
      ContDiffOn ℝ ∞ (fun p ↦ -(4 * ‖proj4 p‖ ^ 2 * tangDeriv W s (ksLift p))) U4 :=
    fun s ↦ (hnorm_U4.mul (htW_U4 s)).neg
  have hwkp_boot := ksLift_wkp_boot hcoeff1_U4 hcoeff2_U4 hcoeff3_U4 v hv_weak
  let V_half : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ (δ / 2), isOpen_ball⟩
  have hV_half_V4 : V_half ≤ V4 := ball_subset_ball (by linarith)
  have hg_smooth : ∀ l : List (Fin d), ∃ gl : EuclideanSpace ℝ (Fin (4 + d)) → ℝ,
      ContDiffOn ℝ ∞ gl (ball p₀ (δ / 2)) ∧
        (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ (δ / 2))] gl := fun l ↦
    exists_contDiffOn_ae_eq_of_forall_wkp (Omega := V_half) fun k ↦
      hwkp_boot k (δ / 2) (by positivity) (by linarith) l
  choose g hg_cd hg_v_ae using hg_smooth
  have hg_0_ae : g [] =ᵐ[volume.restrict (ball p₀ (δ / 2))] fun p ↦ W1p.value u (ksLift p) := by
    have hD0_val : (W1p.value (D []) : _ → ℝ) =ᵐ[volume.restrict B2] W1p.value u := by
      rw [hD0]
      exact W1p.value_restrictL_ae (fun _ hx ↦ hsub (ball_subset_closedBall hx)) u
    have hD0_loc : (W1p.value (D []) : _ → ℝ) =ᵐ[volume.restrict (ball x₀ r_loc)]
        W1p.value u := ae_restrict_of_ae_restrict_of_subset hsub_B2 hD0_val
    have hw0_loc : (W1p.value (w []) : _ → ℝ) =ᵐ[volume.restrict (ball x₀ r_loc)]
        W1p.value u := (hw_eq []).trans hD0_loc
    have h_pre : (ksLift ⁻¹' ball x₀ r_loc) ⊇ ball p₀ (δ / 2) := fun p hp ↦
      hlift_ball (mem_image_of_mem _ (ball_subset_ball (by linarith) hp))
    have hw0_lift : (fun p ↦ W1p.value (w []) (ksLift p)) =ᵐ[volume.restrict (ball p₀ (δ / 2))]
        fun p ↦ W1p.value u (ksLift p) := by
      have h_all := (quasiMeasurePreserving_ksLift d).ae
        ((ae_restrict_iff' isOpen_ball.measurableSet).mp hw0_loc)
      filter_upwards [ae_restrict_of_ae h_all, ae_restrict_mem measurableSet_ball] with p hp hpb
      exact hp (h_pre hpb)
    exact (hg_v_ae []).symm.trans
      (EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hV_half_V4 (hv_val [])) hw0_lift)
  have hg_rot : ∀ p ∈ ball p₀ (δ / 2), ∀ θ : ℝ, g [] (ksLiftRot θ p) = g [] p := by
    intro p hp θ
    have hfix : ksLiftRot θ p₀ = p₀ := by
      rw [← pair4d_proj4_projY4 (ksLiftRot θ p₀), proj4_ksLiftRot, projY4_ksLiftRot, hp₀, map_zero,
        ← hp₀, pair4d_proj4_projY4]
    have hpre : ksLiftRot θ ⁻¹' ball p₀ (δ / 2) = ball p₀ (δ / 2) := by
      ext q; simp only [mem_preimage, mem_ball, dist_eq_norm]
      have hsub_norm : ‖ksLiftRot θ q - p₀‖ = ‖q - p₀‖ := by
        calc ‖ksLiftRot θ q - p₀‖ = ‖ksLiftRot θ q - ksLiftRot θ p₀‖ := by rw [hfix]
          _ = ‖ksLiftRot θ (q - p₀)‖ := by rw [map_sub]
          _ = ‖q - p₀‖ := (ksLiftRot θ).norm_map _
      rw [hsub_norm]
    have hmp : MeasurePreserving (ksLiftRot θ) (volume.restrict (ball p₀ (δ / 2)))
        (volume.restrict (ball p₀ (δ / 2))) := by
      nth_rw 1 [← hpre]
      exact (ksLiftRot θ).measurePreserving.restrict_preimage measurableSet_ball
    have h_ae : (fun q ↦ g [] (ksLiftRot θ q)) =ᵐ[volume.restrict (ball p₀ (δ / 2))] g [] := by
      have h1 := hmp.quasiMeasurePreserving.ae hg_0_ae
      filter_upwards [h1, hg_0_ae] with q hq1 hq2
      rw [hq1, ksLift_ksLiftRot, ← hq2]
    have hc_rot : ContinuousOn (fun q ↦ g [] (ksLiftRot θ q)) (ball p₀ (δ / 2)) :=
      (hg_cd []).continuousOn.comp (ksLiftRot θ).continuous.continuousOn fun q hq ↦ by
        rw [← hpre] at hq; exact hq
    exact Measure.eqOn_open_of_ae_eq h_ae isOpen_ball hc_rot (hg_cd []).continuousOn hp
  have hg_ld := ksLift_smooth_family_ld hδ hv_val hv_grad hg_cd hg_v_ae
  have hg_pde := ksLift_smooth_family_pde hδ htW_U4 hnorm_U4 hcoeff1_U4 hcoeff2_U4
    v hv_weak hg_cd hg_v_ae hg_ld
  obtain ⟨h_val_bds, h_grad_bds⟩ := ksLift_smooth_family_bounds hδ hw_val_sq_le hw_grad_sq_le
    hv_val hv_grad hg_cd hg_v_ae
  let K_loc : ℝ := Real.sqrt (max ((Real.pi / 4) * (1 + 16 * C_χ ^ 2)) (4 * Real.pi * C_χ ^ 2))
  have hK_loc0 : 0 ≤ K_loc := Real.sqrt_nonneg _
  exact ⟨r₀, hr₀, hsub, δ, hδ, hδ_le1, hδ_r0, K_loc * M, mul_nonneg hK_loc0 hM_nn, A, hA_ge1,
    g, hg_cd, hg_0_ae, hg_rot, hg_ld, hg_pde, h_val_bds, h_grad_bds⟩

end KSBootstrap

end CoulombEigenfunction

