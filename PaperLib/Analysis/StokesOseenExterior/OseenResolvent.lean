/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.HelmholtzLaplacian
public import PaperLib.Analysis.StokesOseenExterior.StokesGlobal

import PaperLib.Analysis.StokesOseenExterior.OseenWeak
import PaperLib.Analysis.StokesOseenExterior.SobolevBridge
import PaperLib.Analysis.StokesOseenExterior.StokesComplex

/-!
# Bounded-Domain Rotating Oseen Resolvent, Regularity, and Helmholtz Projection

This module constructs the full $H^2(D) \cap H_{0,\sigma}^1(D)$ rotating Oseen resolvent solution
$(v, p)$ and its $L^2(D)$-Helmholtz-projected Laplacian $P_\Delta v = \mathcal{P}_D \Delta v$ on
any bounded connected $C^{3,0}$ Lipschitz domain $D \subset \mathbb{R}^3$.

## Main declarations

* `TauCeti.PDE.exists_oseen_resolvent_solution_of_hasCkHolderBoundary`: full rotating Oseen
  resolvent existence, $H^2 \times H^1$ regularity, Helmholtz projection
  $(P_\Delta v, \pi_{\mathrm{st}})$, and both energy identities on bounded connected $C^{3,0}$
  Lipschitz domains.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section BoundedOseenResolvent

private def crossE1Lp {D : Opens Euclid3}
    (w : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (j : Fin 3) :
    Lp ℝ 2 (volume.restrict (D : Set Euclid3)) :=
  match j with
  | 0 => 0
  | 1 => -w 2
  | 2 => w 1

private lemma inner_sum_crossE1Lp {D : Opens Euclid3}
    (w φ : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :
    ∑ j : Fin 3, ⟪crossE1Lp w j, φ j⟫_ℝ = -⟪w 2, φ 1⟫_ℝ + ⟪w 1, φ 2⟫_ℝ := by
  rw [Fin.sum_univ_three]
  simp only [crossE1Lp, inner_zero_left, inner_neg_left, zero_add]

private lemma crossE1Lp_apply_ae {D : Opens Euclid3}
    (w : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) (j : Fin 3) :
    (crossE1Lp w j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ crossE1Euclid3 (WithLp.toLp 2 fun i : Fin 3 ↦ (w i : Euclid3 → ℝ) x) j := by
  fin_cases j
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set Euclid3))] with x hx
    change ((0 : Lp ℝ 2 _) : Euclid3 → ℝ) x = crossE1Euclid3 _ 0
    rw [hx, Pi.zero_apply, crossE1Euclid3_zero]
  · filter_upwards [Lp.coeFn_neg (w 2)] with x hx
    change ((-w 2 : Lp ℝ 2 _) : Euclid3 → ℝ) x = crossE1Euclid3 _ 1
    rw [hx, Pi.neg_apply, crossE1Euclid3_one]
  · exact Eventually.of_forall fun x ↦ by
      change (w 1 : Euclid3 → ℝ) x = crossE1Euclid3 _ 2
      rw [crossE1Euclid3_two]

private def convectSumLp {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (u : SobolevH10Vec D) (j : Fin 3) :
    Lp ℝ 2 (volume.restrict (D : Set Euclid3)) :=
  ∑ k : Fin 3, mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u j : W1p volume D 2))

private lemma convectSumLp_apply_ae {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (u : SobolevH10Vec D) (j : Fin 3) :
    (convectSumLp hD_bdd u j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ ∑ k : Fin 3, crossE1Euclid3 x k * W1p.gradient (u j : W1p volume D 2) x k := by
  dsimp only [convectSumLp]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun k : Fin 3 ↦ mulCrossE1L hD_bdd k
        (w1pPartialDerivL (Ω := D) k (u j : W1p volume D 2))),
    ae_all_iff.mpr fun k : Fin 3 ↦ mulCrossE1L_apply_ae hD_bdd k
      (w1pPartialDerivL (Ω := D) k (u j : W1p volume D 2)),
    ae_all_iff.mpr fun k : Fin 3 ↦
      w1pPartialDerivL_apply_ae (Ω := D) k (u j : W1p volume D 2)] with x hsum hmul hpd
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hmul k, hpd k, EuclideanSpace.inner_single_right, one_mul, conj_trivial]

private def oseenEffForcing {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm : SobolevH10Vec D) :
    (Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) ×
      (Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :=
  (fun j ↦
      gRe j + s • W1p.value (uIm j : W1p volume D 2) -
        om • crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j +
        om • convectSumLp hD_bdd uRe j +
        lam • w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2),
    fun j ↦
      gIm j + (-s) • W1p.value (uRe j : W1p volume D 2) -
        om • crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j +
        om • convectSumLp hD_bdd uIm j +
        lam • w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2))

private lemma sum_inner_convectSumLp {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (u φ : SobolevH10Vec D) :
    ∑ j : Fin 3, ⟪convectSumLp hD_bdd u j, W1p.value (φ j : W1p volume D 2)⟫_ℝ =
      ∑ j : Fin 3, ∑ k : Fin 3,
        ⟪mulCrossE1L hD_bdd k (w1pPartialDerivL (Ω := D) k (u j : W1p volume D 2)),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ :=
  Finset.sum_congr rfl fun _ _ ↦ sum_inner _ _ _

private lemma oseenEffForcing_fst_inner_eq {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm φ : SobolevH10Vec D) :
    (∑ j : Fin 3, ⟪W1p.gradient (uRe j : W1p volume D 2), W1p.gradient (φ j : W1p volume D 2)⟫_ℝ) -
        ∑ j : Fin 3, ⟪(oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).1 j,
          W1p.value (φ j : W1p volume D 2)⟫_ℝ =
      oseenPairReal hD_bdd lam om uRe φ -
        s * (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) -
        ∑ j : Fin 3, ⟪gRe j, W1p.value (φ j : W1p volume D 2)⟫_ℝ := by
  have hlin : ∑ j : Fin 3, ⟪(oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).1 j,
        W1p.value (φ j : W1p volume D 2)⟫_ℝ =
      (∑ j : Fin 3, ⟪gRe j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) +
        s * (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) -
        om * (∑ j : Fin 3, ⟪crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j,
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) +
        om * (∑ j : Fin 3, ⟪convectSumLp hD_bdd uRe j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) +
        lam * (∑ j : Fin 3, ⟪w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) :=
    sum_inner_lincomb5 gRe (fun j ↦ W1p.value (uIm j : W1p volume D 2))
      (crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2))) (convectSumLp hD_bdd uRe)
      (fun j ↦ w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2))
      (fun j ↦ W1p.value (φ j : W1p volume D 2)) s om lam
  have hcr := congrArg (om * ·) (inner_sum_crossE1Lp
    (fun i ↦ W1p.value (uRe i : W1p volume D 2)) (fun i ↦ W1p.value (φ i : W1p volume D 2)))
  have hcv := congrArg (om * ·) (sum_inner_convectSumLp hD_bdd uRe φ)
  have hp := oseenPairReal_eq hD_bdd lam om uRe φ
  linarith

private lemma oseenEffForcing_snd_inner_eq {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm φ : SobolevH10Vec D) :
    (∑ j : Fin 3, ⟪W1p.gradient (uIm j : W1p volume D 2), W1p.gradient (φ j : W1p volume D 2)⟫_ℝ) -
        ∑ j : Fin 3, ⟪(oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).2 j,
          W1p.value (φ j : W1p volume D 2)⟫_ℝ =
      oseenPairReal hD_bdd lam om uIm φ +
        s * (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) -
        ∑ j : Fin 3, ⟪gIm j, W1p.value (φ j : W1p volume D 2)⟫_ℝ := by
  have hlin : ∑ j : Fin 3, ⟪(oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).2 j,
        W1p.value (φ j : W1p volume D 2)⟫_ℝ =
      (∑ j : Fin 3, ⟪gIm j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) +
        (-s) * (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) -
        om * (∑ j : Fin 3, ⟪crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j,
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) +
        om * (∑ j : Fin 3, ⟪convectSumLp hD_bdd uIm j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) +
        lam * (∑ j : Fin 3, ⟪w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) :=
    sum_inner_lincomb5 gIm (fun j ↦ W1p.value (uRe j : W1p volume D 2))
      (crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2))) (convectSumLp hD_bdd uIm)
      (fun j ↦ w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2))
      (fun j ↦ W1p.value (φ j : W1p volume D 2)) (-s) om lam
  have hcr := congrArg (om * ·) (inner_sum_crossE1Lp
    (fun i ↦ W1p.value (uIm i : W1p volume D 2)) (fun i ↦ W1p.value (φ i : W1p volume D 2)))
  have hcv := congrArg (om * ·) (sum_inner_convectSumLp hD_bdd uIm φ)
  have hp := oseenPairReal_eq hD_bdd lam om uIm φ
  linarith

private lemma crossE1Vec3C_re_im_of_pair (a b : Fin 3 → ℝ) (j : Fin 3) :
    let v : Vec3C := WithLp.toLp 2 fun i : Fin 3 ↦ (a i : ℂ) + Complex.I * (b i : ℂ)
    (crossE1Vec3C v j).re = crossE1Euclid3 (WithLp.toLp 2 a) j ∧
      (crossE1Vec3C v j).im = crossE1Euclid3 (WithLp.toLp 2 b) j := by
  intro v
  fin_cases j <;> simp [v, crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two,
    crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two]

private lemma directionalConvect_re_im_of_pair (x : Euclid3) (A B : Fin 3 → Euclid3) (j : Fin 3) :
    let Dmat : Mat3C := WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (A ik.1 ik.2 : ℂ) + Complex.I * (B ik.1 ik.2 : ℂ)
    (directionalConvect (crossE1Euclid3 x) Dmat j).re =
        (∑ k : Fin 3, crossE1Euclid3 x k * A j k) ∧
      (directionalConvect (crossE1Euclid3 x) Dmat j).im =
        (∑ k : Fin 3, crossE1Euclid3 x k * B j k) := by
  intro Dmat
  refine ⟨?_, ?_⟩
  · simp only [directionalConvect_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Dmat]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.add_re, Complex.mul_re]
  · simp only [directionalConvect_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Dmat]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.add_im, Complex.mul_im]

private lemma oseenEff_pointwise_re_im (gr gi vr vi cr ci cvr cvi p0r p0i lam om s : ℝ) :
    let gc : ℂ := (gr : ℂ) + Complex.I * (gi : ℂ)
    let vc : ℂ := (vr : ℂ) + Complex.I * (vi : ℂ)
    let crc : ℂ := (cr : ℂ) + Complex.I * (ci : ℂ)
    let cvc : ℂ := (cvr : ℂ) + Complex.I * (cvi : ℂ)
    let p0c : ℂ := (p0r : ℂ) + Complex.I * (p0i : ℂ)
    let res : ℂ := gc - (Complex.I * (s : ℂ)) * vc - (om : ℂ) * (crc - cvc) + (lam : ℂ) * p0c
    gr + s * vi - om * cr + om * cvr + lam * p0r = res.re ∧
      gi + (-s) * vr - om * ci + om * cvi + lam * p0i = res.im := by
  intro gc vc crc cvc p0c res
  constructor <;>
    (simp only [res, gc, vc, crc, cvc, p0c, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring)

private lemma oseenEffForcing_ae_pointwise (lam om s : ℝ) (x : Euclid3)
    (gx : Vec3C) (uReX uImX : Fin 3 → ℝ) (gReX gImX : Fin 3 → Euclid3) (j : Fin 3) :
    let vx : Vec3C := WithLp.toLp 2 fun i : Fin 3 ↦ (uReX i : ℂ) + Complex.I * (uImX i : ℂ)
    let Dvx : Mat3C := WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (gReX ik.1 ik.2 : ℂ) + Complex.I * (gImX ik.1 ik.2 : ℂ)
    let fEffx : Vec3C :=
      gx - (Complex.I * (s : ℂ)) • vx - (om : ℂ) • rotationalDriftVal x vx Dvx +
        (lam : ℂ) • gradCol Dvx 0
    ((gx j).re + s * uImX j - om * crossE1Euclid3 (WithLp.toLp 2 uReX) j +
        om * (∑ k : Fin 3, crossE1Euclid3 x k * gReX j k) + lam * gReX j 0 = (fEffx j).re) ∧
    ((gx j).im + (-s) * uReX j - om * crossE1Euclid3 (WithLp.toLp 2 uImX) j +
        om * (∑ k : Fin 3, crossE1Euclid3 x k * gImX j k) + lam * gImX j 0 = (fEffx j).im) := by
  intro vx Dvx fEffx
  have hcr_eq := crossE1Vec3C_re_im_of_pair uReX uImX j
  have hdir_eq := directionalConvect_re_im_of_pair x gReX gImX j
  have hg_eq : gx j = ((gx j).re : ℂ) + Complex.I * ((gx j).im : ℂ) := by
    apply Complex.ext <;> simp
  have hcr_c : crossE1Vec3C vx j = (crossE1Euclid3 (WithLp.toLp 2 uReX) j : ℂ) +
      Complex.I * (crossE1Euclid3 (WithLp.toLp 2 uImX) j : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero] using hcr_eq.1
    · simpa only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add] using hcr_eq.2
  have hdir_c : directionalConvect (crossE1Euclid3 x) Dvx j =
      ((∑ k : Fin 3, crossE1Euclid3 x k * gReX j k : ℝ) : ℂ) +
      Complex.I * ((∑ k : Fin 3, crossE1Euclid3 x k * gImX j k : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero] using hdir_eq.1
    · simpa only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add] using hdir_eq.2
  have hfeq : fEffx j =
      ((gx j).re : ℂ) + Complex.I * ((gx j).im : ℂ) -
        Complex.I * (s : ℂ) * ((uReX j : ℂ) + Complex.I * (uImX j : ℂ)) -
        (om : ℂ) * (((crossE1Euclid3 (WithLp.toLp 2 uReX) j : ℂ) +
          Complex.I * (crossE1Euclid3 (WithLp.toLp 2 uImX) j : ℂ)) -
          (((∑ k : Fin 3, crossE1Euclid3 x k * gReX j k : ℝ) : ℂ) +
            Complex.I * ((∑ k : Fin 3, crossE1Euclid3 x k * gImX j k : ℝ) : ℂ))) +
        (lam : ℂ) * ((gReX j 0 : ℂ) + Complex.I * (gImX j 0 : ℂ)) := by
    simp only [fEffx, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      rotationalDriftVal_apply, gradCol_apply, hcr_c, hdir_c, vx, Dvx]
    rw [← hg_eq]
  have hpt := oseenEff_pointwise_re_im (gx j).re (gx j).im (uReX j) (uImX j)
    (crossE1Euclid3 (WithLp.toLp 2 uReX) j) (crossE1Euclid3 (WithLp.toLp 2 uImX) j)
    (∑ k : Fin 3, crossE1Euclid3 x k * gReX j k) (∑ k : Fin 3, crossE1Euclid3 x k * gImX j k)
    (gReX j 0) (gImX j 0) lam om s
  exact ⟨hpt.1.trans (congrArg Complex.re hfeq.symm), hpt.2.trans (congrArg Complex.im hfeq.symm)⟩

private lemma w1pPartialDerivL_zero_ae {D : Opens Euclid3} (w : W1p volume D 2) :
    (w1pPartialDerivL (Ω := D) 0 w : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ W1p.gradient w x 0 :=
  (w1pPartialDerivL_apply_ae (Ω := D) 0 w).mono fun x hx ↦ by
    rw [hx, EuclideanSpace.inner_single_right, one_mul, conj_trivial]

private lemma oseenEffForcing_ae {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    {g : Euclid3 → Vec3C}
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (hgRe : ∀ j : Fin 3, (gRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (g x j).re)
    (hgIm : ∀ j : Fin 3, (gIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (g x j).im)
    (uRe uIm : SobolevH10Vec D) (j : Fin 3) :
    let v : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      (W1p.value (uRe i : W1p volume D 2) x : ℂ) +
        Complex.I * (W1p.value (uIm i : W1p volume D 2) x : ℂ)
    let Dv : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
        Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ)
    let fEff : Euclid3 → Vec3C := fun x ↦
      g x - (Complex.I * (s : ℂ)) • v x - (om : ℂ) • rotationalDriftVal x (v x) (Dv x) +
        (lam : ℂ) • gradCol (Dv x) 0
    ((oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).1 j : Euclid3 → ℝ)
        =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (fEff x j).re) ∧
      ((oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).2 j : Euclid3 → ℝ)
        =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (fEff x j).im) := by
  intro v Dv fEff
  refine ⟨?_, ?_⟩
  · exact (lp_lincomb5_ae (gRe j) (W1p.value (uIm j : W1p volume D 2))
      (crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j) (convectSumLp hD_bdd uRe j)
      (w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2)) s om lam
      (hgRe j) EventuallyEq.rfl
      (crossE1Lp_apply_ae (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j)
      (convectSumLp_apply_ae hD_bdd uRe j)
      (w1pPartialDerivL_zero_ae (uRe j : W1p volume D 2))).trans
      (Eventually.of_forall fun x ↦ (oseenEffForcing_ae_pointwise lam om s x (g x)
        (fun i ↦ W1p.value (uRe i : W1p volume D 2) x)
        (fun i ↦ W1p.value (uIm i : W1p volume D 2) x)
        (fun i ↦ W1p.gradient (uRe i : W1p volume D 2) x)
        (fun i ↦ W1p.gradient (uIm i : W1p volume D 2) x) j).1)
  · exact (lp_lincomb5_ae (gIm j) (W1p.value (uRe j : W1p volume D 2))
      (crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j) (convectSumLp hD_bdd uIm j)
      (w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2)) (-s) om lam
      (hgIm j) EventuallyEq.rfl
      (crossE1Lp_apply_ae (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j)
      (convectSumLp_apply_ae hD_bdd uIm j)
      (w1pPartialDerivL_zero_ae (uIm j : W1p volume D 2))).trans
      (Eventually.of_forall fun x ↦ (oseenEffForcing_ae_pointwise lam om s x (g x)
        (fun i ↦ W1p.value (uRe i : W1p volume D 2) x)
        (fun i ↦ W1p.value (uIm i : W1p volume D 2) x)
        (fun i ↦ W1p.gradient (uRe i : W1p volume D 2) x)
        (fun i ↦ W1p.gradient (uIm i : W1p volume D 2) x) j).2)

private def sobolevH10CoordL {D : Opens Euclid3} (j : Fin 3) :
    SobolevH10Vec D →L[ℝ] W1p volume D 2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (φ j : W1p volume D 2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun φ ↦ by rw [one_mul]; exact PiLp.norm_apply_le φ j)

private def weakStokesResidualL {D : Opens Euclid3}
    (u : SobolevH10Vec D) (f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))) :
    SobolevH10Vec D →L[ℝ] ℝ :=
  ∑ j : Fin 3,
    ((innerSL ℝ (W1p.gradient (u j : W1p volume D 2))).comp
        ((W1p.gradientL (mu := volume) (Omega := D) (p := 2)).comp (sobolevH10CoordL j)) -
      (innerSL ℝ (f j)).comp
        ((W1p.valueL (mu := volume) (Omega := D) (p := 2)).comp (sobolevH10CoordL j)))

private lemma weakStokesResidualL_apply {D : Opens Euclid3}
    (u : SobolevH10Vec D) (f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (φ : SobolevH10Vec D) :
    weakStokesResidualL u f φ =
      (∑ j : Fin 3, ⟪W1p.gradient (u j : W1p volume D 2),
          W1p.gradient (φ j : W1p volume D 2)⟫_ℝ) -
        ∑ j : Fin 3, ⟪f j, W1p.value (φ j : W1p volume D 2)⟫_ℝ := by
  simp only [weakStokesResidualL, FunLike.coe_sum, Finset.sum_apply,
    sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    W1p.gradientL_apply, W1p.valueL_apply, sobolevH10CoordL, LinearMap.mkContinuous_apply,
    Finset.sum_sub_distrib]
  rfl

private lemma weakStokesResidualL_single {D : Opens Euclid3}
    (u : SobolevH10Vec D) (f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (j : Fin 3) (ψ0 : W1p0 volume D 2) :
    weakStokesResidualL u f (WithLp.toLp 2 fun i : Fin 3 ↦ if i = j then ψ0 else 0) =
      ⟪W1p.gradient (u j : W1p volume D 2), W1p.gradient (ψ0 : W1p volume D 2)⟫_ℝ -
        ⟪f j, W1p.value (ψ0 : W1p volume D 2)⟫_ℝ := by
  let vφ : SobolevH10Vec D := WithLp.toLp 2 fun i : Fin 3 ↦ if i = j then ψ0 else 0
  have hv_zero : ∀ {i : Fin 3}, i ≠ j → (vφ i : W1p volume D 2) = 0 := fun hij ↦ by simp [vφ, hij]
  have hval0 : W1p.value (0 : W1p volume D 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have hgrad0 : W1p.gradient (0 : W1p volume D 2) = 0 := by rw [← W1p.gradientL_apply, map_zero]
  rw [weakStokesResidualL_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hv_zero hij, hgrad0, inner_zero_right])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Finset.sum_eq_single j (fun i _ hij ↦ by rw [hv_zero hij, hval0, inner_zero_right])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

private lemma sobolevDivH10L_single {D : Opens Euclid3} (j : Fin 3) (ψ0 : W1p0 volume D 2) :
    sobolevDivH10L (Ω := D) (WithLp.toLp 2 fun i : Fin 3 ↦ if i = j then ψ0 else 0) =
      w1pPartialDerivL (Ω := D) j (ψ0 : W1p volume D 2) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  simp_rw [sobolevH10VecInclL_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
  · intro i _ hij; simp only [hij, ↓reduceIte, ZeroMemClass.coe_zero, map_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma inner_re_im_of_deRham_single {D : Opens Euclid3}
    (uRe uIm : SobolevH10Vec D)
    (fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    {p : Euclid3 → ℂ} (hp_mem : MemLp p 2 (volume.restrict (D : Set Euclid3)))
    (hp_eq : ∀ v : SobolevH10Vec D,
      ∫ x in (D : Set Euclid3), p x * ((sobolevDivH10L (Ω := D) v : Euclid3 → ℝ) x : ℂ) =
        (weakStokesResidualL uRe fRe v : ℂ) + Complex.I * (weakStokesResidualL uIm fIm v : ℂ))
    (j : Fin 3) (ψ0 : W1p0 volume D 2) :
    let hpRe : MemLp (fun x ↦ (p x).re) 2 (volume.restrict (D : Set Euclid3)) :=
      Complex.reCLM.comp_memLp' hp_mem
    let hpIm : MemLp (fun x ↦ (p x).im) 2 (volume.restrict (D : Set Euclid3)) :=
      Complex.imCLM.comp_memLp' hp_mem
    ⟪hpRe.toLp _, w1pPartialDerivL (Ω := D) j (ψ0 : W1p volume D 2)⟫_ℝ =
      ⟪W1p.gradient (uRe j : W1p volume D 2), W1p.gradient (ψ0 : W1p volume D 2)⟫_ℝ -
        ⟪fRe j, W1p.value (ψ0 : W1p volume D 2)⟫_ℝ ∧
    ⟪hpIm.toLp _, w1pPartialDerivL (Ω := D) j (ψ0 : W1p volume D 2)⟫_ℝ =
      ⟪W1p.gradient (uIm j : W1p volume D 2), W1p.gradient (ψ0 : W1p volume D 2)⟫_ℝ -
        ⟪fIm j, W1p.value (ψ0 : W1p volume D 2)⟫_ℝ := by
  intro hpRe hpIm
  let vφ : SobolevH10Vec D := WithLp.toLp 2 fun i : Fin 3 ↦ if i = j then ψ0 else 0
  have hdiv : sobolevDivH10L (Ω := D) vφ = w1pPartialDerivL (Ω := D) j (ψ0 : W1p volume D 2) :=
    sobolevDivH10L_single j ψ0
  have heq : ∫ x in (D : Set Euclid3),
      p x * ((w1pPartialDerivL (Ω := D) j (ψ0 : W1p volume D 2) : Euclid3 → ℝ) x : ℂ) =
      (weakStokesResidualL uRe fRe vφ : ℂ) + Complex.I * (weakStokesResidualL uIm fIm vφ : ℂ) :=
    (congrArg (fun q : Lp ℝ 2 (volume.restrict (D : Set Euclid3)) ↦
      ∫ x in (D : Set Euclid3), p x * ((q : Euclid3 → ℝ) x : ℂ)) hdiv).symm.trans (hp_eq vφ)
  obtain ⟨hre_eq, him_eq⟩ := setIntegral_complex_mul_lp_re_im hp_mem
    (w1pPartialDerivL (Ω := D) j (ψ0 : W1p volume D 2))
  have hre_rhs : ((weakStokesResidualL uRe fRe vφ : ℂ) +
      Complex.I * (weakStokesResidualL uIm fIm vφ : ℂ)).re = weakStokesResidualL uRe fRe vφ := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  have him_rhs : ((weakStokesResidualL uRe fRe vφ : ℂ) +
      Complex.I * (weakStokesResidualL uIm fIm vφ : ℂ)).im = weakStokesResidualL uIm fIm vφ := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
  exact ⟨hre_eq.symm.trans ((congrArg Complex.re heq).trans
      (hre_rhs.trans (weakStokesResidualL_single uRe fRe j ψ0))),
    him_eq.symm.trans ((congrArg Complex.im heq).trans
      (him_rhs.trans (weakStokesResidualL_single uIm fIm j ψ0)))⟩

private lemma exists_weak_stokes_pair_of_residual_ker {D : Opens Euclid3}
    (hD_lip : IsBoundedLipschitzDomain (D : Set Euclid3)) (hconn : IsConnected (D : Set Euclid3))
    (fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm : SobolevH10Vec D)
    (hdivRe : sobolevDivH10L (Ω := D) uRe = 0) (hdivIm : sobolevDivH10L (Ω := D) uIm = 0)
    (hkerRe : ∀ φ : SobolevH10Vec D, sobolevDivH10L (Ω := D) φ = 0 →
      weakStokesResidualL uRe fRe φ = 0)
    (hkerIm : ∀ φ : SobolevH10Vec D, sobolevDivH10L (Ω := D) φ = 0 →
      weakStokesResidualL uIm fIm φ = 0) :
    ∃ (p : Euclid3 → ℂ) (pRe pIm : Lp ℝ 2 (volume.restrict (D : Set Euclid3))),
      MemLp p 2 (volume.restrict (D : Set Euclid3)) ∧
      IsZeroMeanOn (D : Set Euclid3) p ∧
      (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).re) ∧
      (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).im) ∧
      IsWeakStokesOn D fRe 0 (fun j ↦ (uRe j : W1p volume D 2)) pRe ∧
      IsWeakStokesOn D fIm 0 (fun j ↦ (uIm j : W1p volume D 2)) pIm := by
  rcases D with ⟨Dset, hDopen⟩
  let F : SobolevH10Vec ⟨Dset, hDopen⟩ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (weakStokesResidualL uRe fRe) +
      (Complex.I • Complex.ofRealCLM).comp (weakStokesResidualL uIm fIm)
  have hF_apply : ∀ v : SobolevH10Vec ⟨Dset, hDopen⟩,
      F v = (weakStokesResidualL uRe fRe v : ℂ) +
        Complex.I * (weakStokesResidualL uIm fIm v : ℂ) := fun v ↦ by
    simp only [F, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
  have hF_ker : ∀ φ : SobolevH10Vec ⟨Dset, hDopen⟩,
      sobolevDivH10L (Ω := ⟨Dset, hDopen⟩) φ = 0 → F φ = 0 := fun φ hφ ↦ by
    rw [hF_apply, hkerRe φ hφ, hkerIm φ hφ, Complex.ofReal_zero, mul_zero, add_zero]
  obtain ⟨B, hB⟩ := exists_bogovskii_isBoundedLipschitzDomain hD_lip hconn
  obtain ⟨p, hp_mem, hp_zero, hp_eq, -⟩ :=
    deRham_pressure_complex_of_bogovskii (Ω := ⟨Dset, hDopen⟩)
      (isBoundedLipschitzDomain_iff.mp hD_lip).1 hB F hF_ker
  have hp_eq' : ∀ v : SobolevH10Vec ⟨Dset, hDopen⟩,
      ∫ x in Dset, p x * ((sobolevDivH10L (Ω := ⟨Dset, hDopen⟩) v : Euclid3 → ℝ) x : ℂ) =
        (weakStokesResidualL uRe fRe v : ℂ) + Complex.I * (weakStokesResidualL uIm fIm v : ℂ) :=
    fun v ↦ (hp_eq v).trans (hF_apply v)
  have hpRe_mem : MemLp (fun x ↦ (p x).re) 2 (volume.restrict Dset) :=
    Complex.reCLM.comp_memLp' hp_mem
  have hpIm_mem : MemLp (fun x ↦ (p x).im) 2 (volume.restrict Dset) :=
    Complex.imCLM.comp_memLp' hp_mem
  have hsingle := inner_re_im_of_deRham_single uRe uIm fRe fIm hp_mem hp_eq'
  refine ⟨p, hpRe_mem.toLp _, hpIm_mem.toLp _, hp_mem, hp_zero, hpRe_mem.coeFn_toLp,
    hpIm_mem.coeFn_toLp, ?_, ?_⟩
  · refine isWeakStokesOn_iff.mpr ⟨?_, fun j φ ↦ by
      linarith [(hsingle j ⟨W1p.ofTestFunctionₗ volume ⟨Dset, hDopen⟩ 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).1]⟩
    simpa only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply] using hdivRe
  · refine isWeakStokesOn_iff.mpr ⟨?_, fun j φ ↦ by
      linarith [(hsingle j ⟨W1p.ofTestFunctionₗ volume ⟨Dset, hDopen⟩ 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).2]⟩
    simpa only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply] using hdivIm

private lemma exists_oseen_pressure_and_weak_stokes {D : Opens Euclid3}
    (hD_lip : IsBoundedLipschitzDomain (D : Set Euclid3)) (hconn : IsConnected (D : Set Euclid3))
    (lam om s : ℝ)
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm : SobolevH10Vec D)
    (hdivRe : sobolevDivH10L (Ω := D) uRe = 0) (hdivIm : sobolevDivH10L (Ω := D) uIm = 0)
    (hvarRe : ∀ φ : SobolevH10Vec D, sobolevDivH10L (Ω := D) φ = 0 →
      oseenPairReal (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om uRe φ -
        s * (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) =
        ∑ j : Fin 3, ⟪gRe j, W1p.value (φ j : W1p volume D 2)⟫_ℝ)
    (hvarIm : ∀ φ : SobolevH10Vec D, sobolevDivH10L (Ω := D) φ = 0 →
      oseenPairReal (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om uIm φ +
        s * (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2),
          W1p.value (φ j : W1p volume D 2)⟫_ℝ) =
        ∑ j : Fin 3, ⟪gIm j, W1p.value (φ j : W1p volume D 2)⟫_ℝ) :
    let fEff := oseenEffForcing (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om s gRe gIm uRe uIm
    ∃ (p : Euclid3 → ℂ) (pRe pIm : Lp ℝ 2 (volume.restrict (D : Set Euclid3))),
      MemLp p 2 (volume.restrict (D : Set Euclid3)) ∧
      IsZeroMeanOn (D : Set Euclid3) p ∧
      (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).re) ∧
      (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (p x).im) ∧
      IsWeakStokesOn D fEff.1 0 (fun j ↦ (uRe j : W1p volume D 2)) pRe ∧
      IsWeakStokesOn D fEff.2 0 (fun j ↦ (uIm j : W1p volume D 2)) pIm := by
  intro fEff
  refine exists_weak_stokes_pair_of_residual_ker hD_lip hconn fEff.1 fEff.2 uRe uIm hdivRe hdivIm
    (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · have h1 := weakStokesResidualL_apply uRe fEff.1 φ
    have h2 := oseenEffForcing_fst_inner_eq (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om s
      gRe gIm uRe uIm φ
    have h3 := hvarRe φ hφ
    linarith
  · have h1 := weakStokesResidualL_apply uIm fEff.2 φ
    have h2 := oseenEffForcing_snd_inner_eq (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om s
      gRe gIm uRe uIm φ
    have h3 := hvarIm φ hφ
    linarith

private lemma contDiff_crossE1Euclid3_coord (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ crossE1Euclid3 x k) := by
  fin_cases k
  · exact contDiff_const
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff

private lemma isSmoothCompactSupportedOn_mul_crossE1 {D : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) (k : Fin 3) :
    IsSmoothCompactSupportedOn D (fun x ↦ crossE1Euclid3 x k * φ x) :=
  ⟨hφ.1.mul_left, (contDiff_crossE1Euclid3_coord k).mul hφ.2.1,
    tsupport_mul_subset_right.trans hφ.2.2⟩

private lemma memLp_ofReal_of_isSmoothCompactSupportedOn {D : Set Euclid3}
    (hD_bdd : Bornology.IsBounded D) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) :
    MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict D) := by
  obtain ⟨M, hM⟩ := hφ.2.1.continuous.bounded_above_of_compact_support hφ.1
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_bdd.measure_lt_top⟩
  exact MemLp.of_bound (Complex.continuous_ofReal.comp hφ.2.1.continuous).aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa only [Complex.norm_real] using hM x)

private lemma memLp_rotationalDriftVal_of_bdd {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3))
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v 2 (volume.restrict (D : Set Euclid3)))
    (hDv : MemLp Dv 2 (volume.restrict (D : Set Euclid3))) :
    MemLp (fun x ↦ rotationalDriftVal x (v x) (Dv x)) 2 (volume.restrict (D : Set Euclid3)) := by
  obtain ⟨R_D, hR_D⟩ := hD_bdd.subset_ball (0 : Euclid3)
  exact (hv.norm.add (hDv.norm.const_mul R_D)).mono'
    (aestronglyMeasurable_rotationalDriftVal hv.aestronglyMeasurable hDv.aestronglyMeasurable)
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx ↦
      (norm_rotationalDriftVal_le x (v x) (Dv x)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mem_ball_zero_iff.mp (hR_D hx)).le (norm_nonneg _))))

private lemma setIntegral_w1p_crossE1_ibp {D : Opens Euclid3} (w : W1p volume D 2)
    (k : Fin 3) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ) :
    ∫ x in (D : Set Euclid3), crossE1Euclid3 x k * W1p.gradient w x k * φ x =
      -∫ x in (D : Set Euclid3),
        W1p.value w x * (crossE1Euclid3 x k * partialDerivReal k φ x) := by
  have hcd_c := contDiff_crossE1Euclid3_coord k
  have hc0 : ∀ x : Euclid3, partialDerivReal k (fun y : Euclid3 ↦ crossE1Euclid3 y k) x = 0 := by
    intro x; fin_cases k
    · change partialDerivReal 0 (fun y : Euclid3 ↦ crossE1Euclid3 y 0) x = 0
      simp [partialDerivReal_apply, crossE1Euclid3_zero]
    · change partialDerivReal 1 (fun y : Euclid3 ↦ crossE1Euclid3 y 1) x = 0
      have h1 : (fun y : Euclid3 ↦ crossE1Euclid3 y 1) =
          fun y : Euclid3 ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) y) := by
        ext y; simp [crossE1Euclid3_one]
      rw [h1, partialDerivReal_apply, fderiv_fun_neg, neg_apply,
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).fderiv, PiLp.proj_apply]
      simp [EuclideanSpace.single]
    · change partialDerivReal 2 (fun y : Euclid3 ↦ crossE1Euclid3 y 2) x = 0
      have h2 : (fun y : Euclid3 ↦ crossE1Euclid3 y 2) =
          fun y : Euclid3 ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) y := by
        ext y; simp [crossE1Euclid3_two]
      rw [h2, partialDerivReal_apply, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).fderiv,
        PiLp.proj_apply]
      simp [EuclideanSpace.single]
  let ψ : Euclid3 → ℝ := fun x ↦ crossE1Euclid3 x k * φ x
  have hψ := isSmoothCompactSupportedOn_mul_crossE1 hφ k
  have hψ_deriv : ∀ x : Euclid3,
      partialDerivReal k ψ x = crossE1Euclid3 x k * partialDerivReal k φ x := fun x ↦ by
    have hd1 := hcd_c.differentiable (by simp) x
    have hd2 := hφ.2.1.differentiable (by simp) x
    have h0 := hc0 x
    rw [partialDerivReal_apply] at h0
    rw [partialDerivReal_apply, partialDerivReal_apply, fderiv_fun_mul hd1 hd2]
    simp only [add_apply, smul_apply, smul_eq_mul, h0, mul_zero, add_zero]
  have hw := (hasMultiIndexWeakDeriv_of_w1p w k).2.2 ψ hψ
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hw
  have hlhs : ∫ x in (D : Set Euclid3), crossE1Euclid3 x k * W1p.gradient w x k * φ x =
      ∫ x in (D : Set Euclid3), W1p.gradient w x k * ψ x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [ψ]; ring)
  have hrhs : ∫ x in (D : Set Euclid3), W1p.value w x * partialDerivReal k ψ x =
      ∫ x in (D : Set Euclid3), W1p.value w x * (crossE1Euclid3 x k * partialDerivReal k φ x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hψ_deriv x])
  linarith [hlhs, hrhs, hw]

private lemma setIntegral_w1p_partial0_ibp {D : Opens Euclid3} (w : W1p volume D 2)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ) :
    ∫ x in (D : Set Euclid3), W1p.gradient w x 0 * φ x =
      -∫ x in (D : Set Euclid3), W1p.value w x * partialDerivReal 0 φ x := by
  have hw := (hasMultiIndexWeakDeriv_of_w1p w 0).2.2 φ hφ
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hw
  linarith [hw]

private lemma oseen_eff_test_pointwise_split (lam om s : ℝ) (x : Euclid3)
    (gx vx : Vec3C) (Dvx : Mat3C) (Φx : Fin 3 → ℝ) :
    let fEffx : Vec3C :=
      gx - (Complex.I * (s : ℂ)) • vx - (om : ℂ) • rotationalDriftVal x vx Dvx +
        (lam : ℂ) • gradCol Dvx 0
    ∑ j : Fin 3, fEffx j * (Φx j : ℂ) =
      (∑ j : Fin 3, gx j * (Φx j : ℂ)) -
      (∑ j : Fin 3, vx j * ((Complex.I * (s : ℂ)) * (Φx j : ℂ))) +
      (∑ j : Fin 3, vx j * ((om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 Φx) j : ℝ) : ℂ))) +
      (∑ j : Fin 3, (om : ℂ) * (directionalConvect (crossE1Euclid3 x) Dvx j) * (Φx j : ℂ)) +
      (∑ j : Fin 3, (lam : ℂ) * Dvx (j, 0) * (Φx j : ℂ)) := by
  intro fEffx
  simp only [Fin.sum_univ_three, fEffx, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, rotationalDriftVal_apply, gradCol_apply, crossE1Vec3C_zero, crossE1Vec3C_one,
    crossE1Vec3C_two, crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two,
    Complex.ofReal_zero, Complex.ofReal_neg]
  ring

private lemma oseen_lhs_test_pointwise_split (lam om s : ℝ) (x : Euclid3)
    (vx : Vec3C) (px : ℂ) (Φx : Fin 3 → ℝ) (dΦx : Fin 3 → Fin 3 → ℝ) (lapΦx : Fin 3 → ℂ) :
    ((∑ j : Fin 3, vx j *
        ((Complex.I * (s : ℂ)) * (Φx j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 Φx) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) * (dΦx j k : ℂ)) -
          lapΦx j + (lam : ℂ) * (dΦx j 0 : ℂ))) -
      px * ∑ k : Fin 3, (dΦx k k : ℂ)) =
      ((∑ j : Fin 3, vx j * -lapΦx j) - px * ∑ k : Fin 3, (dΦx k k : ℂ)) +
      (∑ j : Fin 3, vx j * ((Complex.I * (s : ℂ)) * (Φx j : ℂ))) -
      (∑ j : Fin 3, vx j * ((om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 Φx) j : ℝ) : ℂ))) +
      (∑ j : Fin 3, vx j * ((om : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
        (dΦx j k : ℂ))) +
      (∑ j : Fin 3, vx j * ((lam : ℂ) * (dΦx j 0 : ℂ))) := by
  simp only [Fin.sum_univ_three]; ring

private lemma setIntegral_rotational_convect_ibp {D : Opens Euclid3} (om : ℝ)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {Φ : Euclid3 → Fin 3 → ℝ}
    (hint_crD : ∀ j k : Fin 3, Integrable
      (fun x ↦ ((crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * (Φ x j : ℂ))
      (volume.restrict (D : Set Euclid3)))
    (hint_crV : ∀ j k : Fin 3, Integrable (fun x ↦ v x j *
      (((crossE1Euclid3 x k : ℝ) : ℂ) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)))
      (volume.restrict (D : Set Euclid3)))
    (hcr_ibp : ∀ j k : Fin 3,
      ∫ x in (D : Set Euclid3), ((crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * (Φ x j : ℂ) =
        -∫ x in (D : Set Euclid3), v x j * (((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) :
    Integrable (fun x ↦ ∑ j : Fin 3,
      (om : ℂ) * (directionalConvect (crossE1Euclid3 x) (Dv x) j) * (Φ x j : ℂ))
      (volume.restrict (D : Set Euclid3)) ∧
    Integrable (fun x ↦ ∑ j : Fin 3, v x j * ((om : ℂ) *
      ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
        (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)))
      (volume.restrict (D : Set Euclid3)) ∧
    (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
      (om : ℂ) * (directionalConvect (crossE1Euclid3 x) (Dv x) j) * (Φ x j : ℂ)) =
      -∫ x in (D : Set Euclid3), ∑ j : Fin 3, v x j * ((om : ℂ) *
        ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) := by
  let μD := volume.restrict (D : Set Euclid3)
  have hR_j : ∀ j : Fin 3, Integrable (fun x ↦ (om : ℂ) *
      (directionalConvect (crossE1Euclid3 x) (Dv x) j) * (Φ x j : ℂ)) μD := fun j ↦ by
    simp only [directionalConvect_apply, Finset.mul_sum, Finset.sum_mul]
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    simpa only [mul_assoc] using (hint_crD j k).const_mul (om : ℂ)
  have hL_j : ∀ j : Fin 3, Integrable (fun x ↦ v x j * ((om : ℂ) *
      ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
        (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) μD := fun j ↦ by
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    simpa only [mul_assoc, mul_left_comm] using (hint_crV j k).const_mul (om : ℂ)
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ hR_j j,
    integrable_finsetSum Finset.univ fun j _ ↦ hL_j j, ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ ↦ hR_j j,
    integral_finsetSum Finset.univ fun j _ ↦ hL_j j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∫ x in (D : Set Euclid3), (om : ℂ) *
      (directionalConvect (crossE1Euclid3 x) (Dv x) j) * (Φ x j : ℂ) =
      ∑ k : Fin 3, (om : ℂ) * ∫ x in (D : Set Euclid3),
        ((crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * (Φ x j : ℂ) := by
    have hpt : (fun x ↦ (om : ℂ) * (directionalConvect (crossE1Euclid3 x) (Dv x) j) * (Φ x j : ℂ)) =
        fun x ↦ ∑ k : Fin 3, (om : ℂ) *
          (((crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * (Φ x j : ℂ)) := by
      ext x; simp only [directionalConvect_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [hpt, integral_finsetSum Finset.univ fun k _ ↦ (hint_crD j k).const_mul (om : ℂ)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h2 : ∫ x in (D : Set Euclid3), v x j * ((om : ℂ) *
      ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
        (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) =
      ∑ k : Fin 3, (om : ℂ) * ∫ x in (D : Set Euclid3),
        v x j * (((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) := by
    have hpt : (fun x ↦ v x j * ((om : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
        (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) =
        fun x ↦ ∑ k : Fin 3, (om : ℂ) * (v x j * (((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) := by
      ext x; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ fun k _ ↦ (hint_crV j k).const_mul (om : ℂ)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [h1, h2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcr_ibp j k, mul_neg]

private lemma setIntegral_partial0_vec_ibp {D : Opens Euclid3} (lam : ℝ)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {Φ : Euclid3 → Fin 3 → ℝ}
    (hint_R : ∀ j : Fin 3, Integrable (fun x ↦ Dv x (j, 0) * (Φ x j : ℂ))
      (volume.restrict (D : Set Euclid3)))
    (hint_L : ∀ j : Fin 3, Integrable
      (fun x ↦ v x j * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))
      (volume.restrict (D : Set Euclid3)))
    (hp0_ibp : ∀ j : Fin 3,
      ∫ x in (D : Set Euclid3), Dv x (j, 0) * (Φ x j : ℂ) =
        -∫ x in (D : Set Euclid3), v x j * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)) :
    Integrable (fun x ↦ ∑ j : Fin 3, (lam : ℂ) * Dv x (j, 0) * (Φ x j : ℂ))
      (volume.restrict (D : Set Euclid3)) ∧
    Integrable (fun x ↦ ∑ j : Fin 3,
      v x j * ((lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)))
      (volume.restrict (D : Set Euclid3)) ∧
    (∫ x in (D : Set Euclid3), (∑ j : Fin 3, (lam : ℂ) * Dv x (j, 0) * (Φ x j : ℂ)) =
      -∫ x in (D : Set Euclid3), ∑ j : Fin 3,
        v x j * ((lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) := by
  let μD := volume.restrict (D : Set Euclid3)
  have hR_j : ∀ j : Fin 3, Integrable (fun x ↦ (lam : ℂ) * Dv x (j, 0) * (Φ x j : ℂ)) μD :=
    fun j ↦ by simpa only [mul_assoc] using (hint_R j).const_mul (lam : ℂ)
  have hL_j : ∀ j : Fin 3, Integrable
      (fun x ↦ v x j * ((lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) μD :=
    fun j ↦ by simpa only [mul_assoc, mul_left_comm] using (hint_L j).const_mul (lam : ℂ)
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ hR_j j,
    integrable_finsetSum Finset.univ fun j _ ↦ hL_j j, ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ ↦ hR_j j,
    integral_finsetSum Finset.univ fun j _ ↦ hL_j j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun x ↦ (lam : ℂ) * Dv x (j, 0) * (Φ x j : ℂ)) =
      fun x ↦ (lam : ℂ) * (Dv x (j, 0) * (Φ x j : ℂ)) by ext x; ring,
    show (fun x ↦ v x j * ((lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) =
      fun x ↦ (lam : ℂ) * (v x j * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)) by ext x; ring,
    integral_const_mul, integral_const_mul, hp0_ibp j, mul_neg]

private lemma re_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

private lemma im_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]

private lemma integral_add5_sub1 {μ : Measure Euclid3} {a b c d e : Euclid3 → ℂ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) (he : Integrable e μ) :
    ∫ x, (a x - b x + c x + d x + e x) ∂μ =
      (∫ x, a x ∂μ) - (∫ x, b x ∂μ) + (∫ x, c x ∂μ) + (∫ x, d x ∂μ) + (∫ x, e x ∂μ) := by
  have h1 : Integrable (fun x ↦ a x - b x) μ := ha.sub hb
  have h2 : Integrable (fun x ↦ a x - b x + c x) μ := h1.add hc
  have h3 : Integrable (fun x ↦ a x - b x + c x + d x) μ := h2.add hd
  rw [integral_add h3 he, integral_add h2 hd, integral_add h1 hc, integral_sub ha hb]

private lemma integral_add5_sub2 {μ : Measure Euclid3} {a b c d e : Euclid3 → ℂ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) (he : Integrable e μ) :
    ∫ x, (a x + b x - c x + d x + e x) ∂μ =
      (∫ x, a x ∂μ) + (∫ x, b x ∂μ) - (∫ x, c x ∂μ) + (∫ x, d x ∂μ) + (∫ x, e x ∂μ) := by
  have h1 : Integrable (fun x ↦ a x + b x) μ := ha.add hb
  have h2 : Integrable (fun x ↦ a x + b x - c x) μ := h1.sub hc
  have h3 : Integrable (fun x ↦ a x + b x - c x + d x) μ := h2.add hd
  rw [integral_add h3 he, integral_add h2 hd, integral_sub h1 hc, integral_add ha hb]

private lemma isDistributionalOseenResolventOn_of_zero_and_ibp {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    {g v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {p : Euclid3 → ℂ}
    (hg : MemLp g 2 (volume.restrict (D : Set Euclid3)))
    (hv_mem : MemLp v 2 (volume.restrict (D : Set Euclid3)))
    (hDv_mem : MemLp Dv 2 (volume.restrict (D : Set Euclid3)))
    (hp_mem : MemLp p 2 (volume.restrict (D : Set Euclid3)))
    (hst0 : IsDistributionalOseenResolventOn (D : Set Euclid3) 0 0 0
      (fun x ↦ g x - (Complex.I * (s : ℂ)) • v x - (om : ℂ) • rotationalDriftVal x (v x) (Dv x) +
        (lam : ℂ) • gradCol (Dv x) 0) v p)
    (hcr_ibp : ∀ {Φ : Euclid3 → Fin 3 → ℝ},
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (D : Set Euclid3) (fun x ↦ Φ x j)) → ∀ j k : Fin 3,
      ∫ x in (D : Set Euclid3), ((crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * (Φ x j : ℂ) =
        -∫ x in (D : Set Euclid3), v x j * (((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)))
    (hp0_ibp : ∀ {Φ : Euclid3 → Fin 3 → ℝ},
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (D : Set Euclid3) (fun x ↦ Φ x j)) → ∀ j : Fin 3,
      ∫ x in (D : Set Euclid3), Dv x (j, 0) * (Φ x j : ℂ) =
        -∫ x in (D : Set Euclid3), v x j * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ)) :
    IsDistributionalOseenResolventOn (D : Set Euclid3) lam om s g v p := by
  let μD := volume.restrict (D : Set Euclid3)
  let fEff : Euclid3 → Vec3C := fun x ↦
    g x - (Complex.I * (s : ℂ)) • v x - (om : ℂ) • rotationalDriftVal x (v x) (Dv x) +
      (lam : ℂ) • gradCol (Dv x) 0
  refine ⟨hst0.1, hst0.2.1,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable one_le_two),
    hst0.2.2.2.1, fun Φ hΦ ↦ ?_⟩
  have hmom0 := hst0.2.2.2.2 Φ hΦ
  have hmem_c := @memLp_ofReal_of_isSmoothCompactSupportedOn (D : Set Euclid3) hD_bdd
  have hv_comp_mem : ∀ j : Fin 3, MemLp (fun x ↦ v x j) 2 μD := fun j ↦
    (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hv_mem
  have hDv_comp_mem : ∀ j k : Fin 3, MemLp (fun x ↦ Dv x (j, k)) 2 μD := fun j k ↦
    (EuclideanSpace.proj (j, k) : Mat3C →L[ℂ] ℂ).comp_memLp' hDv_mem
  have hint_crD : ∀ j k : Fin 3, Integrable
      (fun x ↦ ((crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * (Φ x j : ℂ)) μD := fun j k ↦
    ((hDv_comp_mem j k).integrable_mul
      (hmem_c (isSmoothCompactSupportedOn_mul_crossE1 (hΦ j) k))).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; rw [Complex.ofReal_mul]; ring)
  have hint_crV : ∀ j k : Fin 3, Integrable (fun x ↦ v x j *
      (((crossE1Euclid3 x k : ℝ) : ℂ) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) μD :=
    fun j k ↦ ((hv_comp_mem j).integrable_mul
        (hmem_c (isSmoothCompactSupportedOn_mul_crossE1 ((hΦ j).partialDerivReal k) k))).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; rw [Complex.ofReal_mul])
  obtain ⟨hint_rotR, hint_rotL, hrot_eq⟩ :=
    setIntegral_rotational_convect_ibp om hint_crD hint_crV (hcr_ibp hΦ)
  obtain ⟨hint_lamR, hint_lamL, hlam_eq⟩ := setIntegral_partial0_vec_ibp lam
    (fun j ↦ (hDv_comp_mem j 0).integrable_mul (hmem_c (hΦ j)))
    (fun j ↦ (hv_comp_mem j).integrable_mul (hmem_c ((hΦ j).partialDerivReal 0))) (hp0_ibp hΦ)
  have hint_g : Integrable (fun x ↦ ∑ j : Fin 3, g x j * (Φ x j : ℂ)) μD :=
    integrable_finsetSum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hg).integrable_mul (hmem_c (hΦ j))
  have hint_s : Integrable (fun x ↦ ∑ j : Fin 3,
      v x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ))) μD :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (((hv_comp_mem j).integrable_mul (hmem_c (hΦ j))).const_mul (Complex.I * (s : ℂ))).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint_crv : Integrable (fun x ↦ ∑ j : Fin 3,
      v x j * ((om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ))) μD :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      have hcr_supp : IsSmoothCompactSupportedOn (D : Set Euclid3)
          (fun x ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j) := by
        fin_cases j
        · have h0 : (fun x ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ x)) ⟨0, by decide⟩) = 0 :=
            funext fun x ↦ crossE1Euclid3_zero _
          rw [h0]; exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩
        · have h1 : (fun x ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ x)) ⟨1, by decide⟩) =
              fun x ↦ -(Φ x 2) := funext fun x ↦ crossE1Euclid3_one _
          rw [h1]
          refine ⟨(hΦ 2).1.neg, (hΦ 2).2.1.neg, ?_⟩
          change tsupport (-(fun x ↦ Φ x 2)) ⊆ (D : Set Euclid3)
          rw [tsupport_neg]; exact (hΦ 2).2.2
        · have h2 : (fun x ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ x)) ⟨2, by decide⟩) =
              fun x ↦ Φ x 1 := funext fun x ↦ crossE1Euclid3_two _
          rw [h2]; exact hΦ 1
      exact (((hv_comp_mem j).integrable_mul (hmem_c hcr_supp)).const_mul (om : ℂ)).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint_lap_p : Integrable (fun x ↦
      (∑ j : Fin 3, v x j * -(∑ k : Fin 3, (multiIndexPartialDeriv
        (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ))) -
      p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) μD := by
    refine Integrable.sub ?_ ?_
    · refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
      simp_rw [mul_neg, Finset.mul_sum]
      exact (integrable_finsetSum Finset.univ fun k _ ↦
        (hv_comp_mem j).integrable_mul
          (hmem_c (isSmoothCompactSupportedOn_second_deriv (hΦ j) k))).neg
    · simp_rw [Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun k _ ↦
        hp_mem.integrable_mul (hmem_c ((hΦ k).partialDerivReal k))
  have hfEff_split : ∫ x in (D : Set Euclid3), ∑ j : Fin 3, fEff x j * (Φ x j : ℂ) =
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3, g x j * (Φ x j : ℂ)) -
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3, v x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ))) +
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3,
        v x j * ((om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ))) +
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3,
        (om : ℂ) * (directionalConvect (crossE1Euclid3 x) (Dv x) j) * (Φ x j : ℂ)) +
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3, (lam : ℂ) * Dv x (j, 0) * (Φ x j : ℂ)) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦
      oseen_eff_test_pointwise_split lam om s x (g x) (v x) (Dv x) (Φ x))).trans
      (integral_add5_sub1 hint_g hint_s hint_crv hint_rotR hint_lamR)
  have hlhs_split : ∫ x in (D : Set Euclid3), ((∑ j : Fin 3, v x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (multiIndexPartialDeriv
            (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
          (lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
      (∫ x in (D : Set Euclid3), ((∑ j : Fin 3, v x j * -(∑ k : Fin 3, (multiIndexPartialDeriv
          (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ))) -
        p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ))) +
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3, v x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ))) -
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3,
        v x j * ((om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ))) +
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3,
        v x j * ((om : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
          (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) +
      (∫ x in (D : Set Euclid3), ∑ j : Fin 3,
        v x j * ((lam : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) :=
    (integral_congr_ae (Eventually.of_forall fun x ↦
      oseen_lhs_test_pointwise_split lam om s x (v x) (p x) (Φ x)
        (fun j k ↦ partialDerivReal k (fun y ↦ Φ y j) x)
        (fun j ↦ ∑ k : Fin 3, (multiIndexPartialDeriv
          (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)))).trans
      (integral_add5_sub2 hint_lap_p hint_s hint_crv hint_rotL hint_lamL)
  have hmom0' : ∫ x in (D : Set Euclid3),
      ((∑ j : Fin 3, v x j * -(∑ k : Fin 3, (multiIndexPartialDeriv
        (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ))) -
      p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
      ∫ x in (D : Set Euclid3), ∑ j : Fin 3, fEff x j * (Φ x j : ℂ) := by
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_add, zero_sub,
      add_zero] using hmom0
  rw [hlhs_split, hmom0', hfEff_split, hrot_eq, hlam_eq]
  have halg : ∀ A B C D E : ℂ, A - B + C + -D + -E + B - C + D + E = A := fun _ _ _ _ _ ↦ by ring
  exact halg _ _ _ _ _

private lemma setIntegral_complex_w1p_crossE1_ibp {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (uRe uIm : W1p volume D 2)
    (k : Fin 3) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ) :
    ∫ x in (D : Set Euclid3), ((crossE1Euclid3 x k : ℝ) : ℂ) *
        ((W1p.gradient uRe x k : ℂ) + Complex.I * (W1p.gradient uIm x k : ℂ)) * (φ x : ℂ) =
      -∫ x in (D : Set Euclid3), ((W1p.value uRe x : ℂ) + Complex.I * (W1p.value uIm x : ℂ)) *
        (((crossE1Euclid3 x k : ℝ) : ℂ) * (partialDerivReal k φ x : ℂ)) := by
  have hmem_c := @memLp_ofReal_of_isSmoothCompactSupportedOn (D : Set Euclid3) hD_bdd
  have hval := memLp_complex_of_real_pair (Lp.memLp (W1p.value uRe)) (Lp.memLp (W1p.value uIm))
  have hgrad := memLp_complex_of_real_pair
    ((Lp.memLp (W1p.gradient uRe)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k))
    ((Lp.memLp (W1p.gradient uIm)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k))
  exact complex_integral_eq_neg_of_re_im
    ((hgrad.integrable_mul (hmem_c (isSmoothCompactSupportedOn_mul_crossE1 hφ k))).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [PiLp.proj_apply, PiLp.proj_apply, Complex.ofReal_mul]
        ring))
    ((hval.integrable_mul
      (hmem_c (isSmoothCompactSupportedOn_mul_crossE1 (hφ.partialDerivReal k) k))).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; rw [Complex.ofReal_mul]))
    ((integral_congr_ae (Eventually.of_forall fun x ↦ re_ofReal_mul_pair_mul_ofReal _ _ _ _)).trans
      ((setIntegral_w1p_crossE1_ibp uRe k hφ).trans
        (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [← Complex.ofReal_mul, re_pair_mul_ofReal])))))
    ((integral_congr_ae (Eventually.of_forall fun x ↦ im_ofReal_mul_pair_mul_ofReal _ _ _ _)).trans
      ((setIntegral_w1p_crossE1_ibp uIm k hφ).trans
        (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [← Complex.ofReal_mul, im_pair_mul_ofReal])))))

private lemma setIntegral_complex_w1p_partial0_ibp {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (uRe uIm : W1p volume D 2)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn (D : Set Euclid3) φ) :
    ∫ x in (D : Set Euclid3), ((W1p.gradient uRe x 0 : ℂ) +
        Complex.I * (W1p.gradient uIm x 0 : ℂ)) * (φ x : ℂ) =
      -∫ x in (D : Set Euclid3), ((W1p.value uRe x : ℂ) + Complex.I * (W1p.value uIm x : ℂ)) *
        (partialDerivReal 0 φ x : ℂ) := by
  have hmem_c := @memLp_ofReal_of_isSmoothCompactSupportedOn (D : Set Euclid3) hD_bdd
  have hval := memLp_complex_of_real_pair (Lp.memLp (W1p.value uRe)) (Lp.memLp (W1p.value uIm))
  have hgrad := memLp_complex_of_real_pair
    ((Lp.memLp (W1p.gradient uRe)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) 0))
    ((Lp.memLp (W1p.gradient uIm)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) 0))
  exact complex_integral_eq_neg_of_re_im
    (hgrad.integrable_mul (hmem_c hφ)) (hval.integrable_mul (hmem_c (hφ.partialDerivReal 0)))
    ((integral_congr_ae (Eventually.of_forall fun x ↦ re_pair_mul_ofReal _ _ _)).trans
      ((setIntegral_w1p_partial0_ibp uRe hφ).trans
        (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦
          (re_pair_mul_ofReal _ _ _).symm)))))
    ((integral_congr_ae (Eventually.of_forall fun x ↦ im_pair_mul_ofReal _ _ _)).trans
      ((setIntegral_w1p_partial0_ibp uIm hφ).trans
        (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦
          (im_pair_mul_ofReal _ _ _).symm)))))

private lemma isDistributionalOseenResolventOn_of_eff_aux {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    {g v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {p : Euclid3 → ℂ}
    (hg : MemLp g 2 (volume.restrict (D : Set Euclid3)))
    (hv_mem : MemLp v 2 (volume.restrict (D : Set Euclid3)))
    (hDv_mem : MemLp Dv 2 (volume.restrict (D : Set Euclid3)))
    (hp_mem : MemLp p 2 (volume.restrict (D : Set Euclid3)))
    (fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (uRe uIm : SobolevH10Vec D) {pRe pIm : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    (hpRe : (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] fun x ↦ (p x).re)
    (hpIm : (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] fun x ↦ (p x).im)
    (hsRe : IsWeakStokesOn D fRe 0 (fun j ↦ (uRe j : W1p volume D 2)) pRe)
    (hsIm : IsWeakStokesOn D fIm 0 (fun j ↦ (uIm j : W1p volume D 2)) pIm)
    (hv_eq : ∀ j x, v x j = (W1p.value (uRe j : W1p volume D 2) x : ℂ) +
      Complex.I * (W1p.value (uIm j : W1p volume D 2) x : ℂ))
    (hDv_eq : ∀ j k x, Dv x (j, k) = (W1p.gradient (uRe j : W1p volume D 2) x k : ℂ) +
      Complex.I * (W1p.gradient (uIm j : W1p volume D 2) x k : ℂ))
    (hf_ae : ∀ j : Fin 3,
      let fEff : Euclid3 → Vec3C := fun x ↦
        g x - (Complex.I * (s : ℂ)) • v x - (om : ℂ) • rotationalDriftVal x (v x) (Dv x) +
          (lam : ℂ) • gradCol (Dv x) 0
      (fRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (fEff x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (fEff x j).im)) :
    IsDistributionalOseenResolventOn (D : Set Euclid3) lam om s g v p := by
  have hgc_mem : MemLp (fun x ↦ gradCol (Dv x) 0) 2 (volume.restrict (D : Set Euclid3)) :=
    hDv_mem.norm.mono'
      ((continuous_gradCol 0).comp_aestronglyMeasurable hDv_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ norm_gradCol_le (Dv x) 0)
  have hfEff_mem : MemLp (fun x ↦ g x - (Complex.I * (s : ℂ)) • v x -
      (om : ℂ) • rotationalDriftVal x (v x) (Dv x) + (lam : ℂ) • gradCol (Dv x) 0) 2
      (volume.restrict (D : Set Euclid3)) :=
    (((hg.sub (hv_mem.const_smul (Complex.I * (s : ℂ)))).sub
      ((memLp_rotationalDriftVal_of_bdd hD_bdd hv_mem hDv_mem).const_smul (om : ℂ))).add
      (hgc_mem.const_smul (lam : ℂ))).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  have hst0 := isDistributionalOseenResolventOn_zero_of_isWeakStokesOn hsRe hsIm hfEff_mem hv_mem
    hp_mem hf_ae
    (fun j ↦
      ⟨Eventually.of_forall fun x ↦ by dsimp only; rw [hv_eq j x, re_ofReal_add_I_mul_ofReal],
       Eventually.of_forall fun x ↦ by dsimp only; rw [hv_eq j x, im_ofReal_add_I_mul_ofReal]⟩)
    ⟨hpRe, hpIm⟩
  exact isDistributionalOseenResolventOn_of_zero_and_ibp hD_bdd lam om s hg hv_mem hDv_mem
    hp_mem hst0
    (fun hΦ j k ↦ by
      simp_rw [hDv_eq j k, hv_eq j]
      exact setIntegral_complex_w1p_crossE1_ibp hD_bdd (uRe j : W1p volume D 2)
        (uIm j : W1p volume D 2) k (hΦ j))
    (fun hΦ j ↦ by
      simp_rw [hDv_eq j 0, hv_eq j]
      exact setIntegral_complex_w1p_partial0_ibp hD_bdd (uRe j : W1p volume D 2)
        (uIm j : W1p volume D 2) (hΦ j))

private lemma sum_inner_sub_left {μ : Measure Euclid3} (a b c : Fin 3 → Lp ℝ 2 μ) :
    ∑ j : Fin 3, ⟪a j - b j, c j⟫_ℝ =
      (∑ j : Fin 3, ⟪a j, c j⟫_ℝ) - ∑ j : Fin 3, ⟪b j, c j⟫_ℝ := by
  simp only [inner_sub_left, Finset.sum_sub_distrib]

private lemma rotationalDriftVal_re_im_of_pair (x : Euclid3) (uRe uIm : Fin 3 → ℝ)
    (gRe gIm : Fin 3 → Euclid3) (j : Fin 3) :
    let v : Vec3C := WithLp.toLp 2 fun i : Fin 3 ↦ (uRe i : ℂ) + Complex.I * (uIm i : ℂ)
    let Dv : Mat3C := WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (gRe ik.1 ik.2 : ℂ) + Complex.I * (gIm ik.1 ik.2 : ℂ)
    (rotationalDriftVal x v Dv j).re =
      crossE1Euclid3 (WithLp.toLp 2 uRe) j - ∑ k : Fin 3, crossE1Euclid3 x k * gRe j k ∧
    (rotationalDriftVal x v Dv j).im =
      crossE1Euclid3 (WithLp.toLp 2 uIm) j - ∑ k : Fin 3, crossE1Euclid3 x k * gIm j k := by
  intro v Dv
  refine ⟨?_, ?_⟩
  · rw [rotationalDriftVal_apply, Complex.sub_re,
      (crossE1Vec3C_re_im_of_pair uRe uIm j).1,
      (directionalConvect_re_im_of_pair x gRe gIm j).1]
  · rw [rotationalDriftVal_apply, Complex.sub_im,
      (crossE1Vec3C_re_im_of_pair uRe uIm j).2,
      (directionalConvect_re_im_of_pair x gRe gIm j).2]

private lemma rotLp_apply_ae {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (uRe uIm : SobolevH10Vec D)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv_def : v = fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      (W1p.value (uRe i : W1p volume D 2) x : ℂ) +
        Complex.I * (W1p.value (uIm i : W1p volume D 2) x : ℂ))
    (hDv_def : Dv = fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
        Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ)) (j : Fin 3) :
    ((crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j -
      convectSumLp hD_bdd uRe j : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (D : Set Euclid3)] (fun x ↦ (rotationalDriftVal x (v x) (Dv x) j).re) ∧
    ((crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j -
      convectSumLp hD_bdd uIm j : Lp ℝ 2 (volume.restrict (D : Set Euclid3))) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (D : Set Euclid3)] (fun x ↦ (rotationalDriftVal x (v x) (Dv x) j).im) := by
  refine ⟨?_, ?_⟩
  · refine (lp_sub_ae _ _
      (crossE1Lp_apply_ae (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j)
      (convectSumLp_apply_ae hD_bdd uRe j)).trans (Eventually.of_forall fun x ↦ ?_)
    rw [hv_def, hDv_def]
    exact (rotationalDriftVal_re_im_of_pair x (fun i ↦ W1p.value (uRe i : W1p volume D 2) x)
      (fun i ↦ W1p.value (uIm i : W1p volume D 2) x)
      (fun i ↦ W1p.gradient (uRe i : W1p volume D 2) x)
      (fun i ↦ W1p.gradient (uIm i : W1p volume D 2) x) j).1.symm
  · refine (lp_sub_ae _ _
      (crossE1Lp_apply_ae (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j)
      (convectSumLp_apply_ae hD_bdd uIm j)).trans (Eventually.of_forall fun x ↦ ?_)
    rw [hv_def, hDv_def]
    exact (rotationalDriftVal_re_im_of_pair x (fun i ↦ W1p.value (uRe i : W1p volume D 2) x)
      (fun i ↦ W1p.value (uIm i : W1p volume D 2) x)
      (fun i ↦ W1p.gradient (uRe i : W1p volume D 2) x)
      (fun i ↦ W1p.gradient (uIm i : W1p volume D 2) x) j).2.symm

private lemma gradCol0_re_im_ae {D : Opens Euclid3} (uRe uIm : SobolevH10Vec D)
    {Dv : Euclid3 → Mat3C}
    (hDv_def : Dv = fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
        Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ)) (j : Fin 3) :
    (w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (D : Set Euclid3)] (fun x ↦ (gradCol (Dv x) 0 j).re) ∧
    (w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (D : Set Euclid3)] (fun x ↦ (gradCol (Dv x) 0 j).im) := by
  refine ⟨?_, ?_⟩
  · refine (w1pPartialDerivL_zero_ae (uRe j : W1p volume D 2)).mono fun x hx ↦ ?_
    dsimp only
    rw [hx, hDv_def, gradCol_apply]
    exact (re_ofReal_add_I_mul_ofReal _ _).symm
  · refine (w1pPartialDerivL_zero_ae (uIm j : W1p volume D 2)).mono fun x hx ↦ ?_
    dsimp only
    rw [hx, hDv_def, gradCol_apply]
    exact (im_ofReal_add_I_mul_ofReal _ _).symm

private lemma helmholtz_energy2_identity {D : Opens Euclid3}
    (hD_bdd : Bornology.IsBounded (D : Set Euclid3)) (lam om s : ℝ)
    {g : Euclid3 → Vec3C}
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (hgRe : ∀ j : Fin 3, (gRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (g x j).re)
    (hgIm : ∀ j : Fin 3, (gIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (g x j).im)
    (uRe uIm : SobolevH10Vec D)
    (hdivRe : sobolevDivH10L (Ω := D) uRe = 0) (hdivIm : sobolevDivH10L (Ω := D) uIm = 0)
    {v P_Δv : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv_def : v = fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      (W1p.value (uRe i : W1p volume D 2) x : ℂ) +
        Complex.I * (W1p.value (uIm i : W1p volume D 2) x : ℂ))
    (hDv_def : Dv = fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
        Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ))
    (hPΔ_mem : MemLp P_Δv 2 (volume.restrict (D : Set Euclid3)))
    (WRe WIm : Fin 3 → Wkp volume D 2 2)
    (hWRe : ∀ j : Fin 3, Wkp.lowerOrder 1 (WRe j) = (uRe j : W1p volume D 2))
    (hWIm : ∀ j : Fin 3, Wkp.lowerOrder 1 (WIm j) = (uIm j : W1p volume D 2))
    (PRe PIm πRe πIm : W1p volume D 2)
    (pLapRe pLapIm : Lp Euclid3 2 (volume.restrict (D : Set Euclid3)))
    (hpLapRe_orth : ∀ Q : W1p volume D 2, ⟪pLapRe, W1p.gradient Q⟫_ℝ = 0)
    (hpLapIm_orth : ∀ Q : W1p volume D 2, ⟪pLapIm, W1p.gradient Q⟫_ℝ = 0)
    (hPRe_eq : ∀ j : Fin 3, w1pPartialDerivL (Ω := D) j PRe =
      (oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).1 j + realLaplacianL (WRe j))
    (hPIm_eq : ∀ j : Fin 3, w1pPartialDerivL (Ω := D) j PIm =
      (oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).2 j + realLaplacianL (WIm j))
    (hcomp_splitRe : ∀ j : Fin 3, realLaplacianL (WRe j) =
      (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapRe + w1pPartialDerivL (Ω := D) j πRe)
    (hcomp_splitIm : ∀ j : Fin 3, realLaplacianL (WIm j) =
      (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapIm + w1pPartialDerivL (Ω := D) j πIm)
    (hPΔ_re : ∀ j : Fin 3, ((EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapRe : Euclid3 → ℝ) =ᵐ[
      volume.restrict (D : Set Euclid3)] fun x ↦ (P_Δv x j).re)
    (hPΔ_im : ∀ j : Fin 3, ((EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapIm : Euclid3 → ℝ) =ᵐ[
      volume.restrict (D : Set Euclid3)] fun x ↦ (P_Δv x j).im) :
    lpNorm P_Δv 2 (volume.restrict (D : Set Euclid3)) ^ 2 -
      (∫ x in (D : Set Euclid3), ∑ k : Fin 3, (∑ j : Fin 3,
        ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
          starRingEnd ℂ (gradCol (Dv x) k j)).re) =
      om * (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
        rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re) -
      lam * (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
        gradCol (Dv x) 0 j * starRingEnd ℂ (P_Δv x j)).re) -
      (∫ x in (D : Set Euclid3), (∑ j : Fin 3, g x j * starRingEnd ℂ (P_Δv x j)).re) := by
  let μD := volume.restrict (D : Set Euclid3)
  let pLapReC : Fin 3 → Lp ℝ 2 μD := fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapRe
  let pLapImC : Fin 3 → Lp ℝ 2 μD := fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapIm
  have hs_zero : ∫ x in (D : Set Euclid3), ∑ k : Fin 3, (∑ j : Fin 3,
      ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
        starRingEnd ℂ (gradCol (Dv x) k j)).re = 0 := by
    have hpt : ∀ x : Euclid3, ∑ k : Fin 3, (∑ j : Fin 3,
        ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
          starRingEnd ℂ (gradCol (Dv x) k j)).re = 0 :=
      fun x ↦ Finset.sum_eq_zero fun k _ ↦ re_dot_imag_resolvent_self s (gradCol (Dv x) k)
    simp only [hpt, integral_zero]
  have hnormRe := helmholtz_orth_norm_eq pLapRe PRe πRe
    (oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).1 WRe hpLapRe_orth hPRe_eq hcomp_splitRe
  have hnormIm := helmholtz_orth_norm_eq pLapIm PIm πIm
    (oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).2 WIm hpLapIm_orth hPIm_eq hcomp_splitIm
  have hs_cancel :
      (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2), pLapReC j⟫_ℝ) -
        (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2), pLapImC j⟫_ℝ) = 0 := by
    have h1 := sum_inner_value_pLapC uRe uIm hdivIm WRe hWRe pLapReC πRe hcomp_splitRe
    have h2 := sum_inner_value_pLapC uIm uRe hdivRe WIm hWIm pLapImC πIm hcomp_splitIm
    have hsymm : ∑ j : Fin 3, ⟪W1p.gradient (uIm j : W1p volume D 2),
        W1p.gradient (uRe j : W1p volume D 2)⟫_ℝ =
        ∑ j : Fin 3, ⟪W1p.gradient (uRe j : W1p volume D 2),
          W1p.gradient (uIm j : W1p volume D 2)⟫_ℝ :=
      Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
    linarith
  have hrot_ae := rotLp_apply_ae hD_bdd uRe uIm hv_def hDv_def
  have hgc_ae := gradCol0_re_im_ae uRe uIm hDv_def
  have hrot_int := setIntegral_re_dot_eq_sum_inner (a := fun x ↦ rotationalDriftVal x (v x) (Dv x))
    (b := P_Δv)
    (fun j ↦ crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j - convectSumLp hD_bdd uRe j)
    (fun j ↦ crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j - convectSumLp hD_bdd uIm j)
    pLapReC pLapImC (fun j ↦ (hrot_ae j).1) (fun j ↦ (hrot_ae j).2) hPΔ_re hPΔ_im
  have hgc_int := setIntegral_re_dot_eq_sum_inner (a := fun x ↦ gradCol (Dv x) 0) (b := P_Δv)
    (fun j ↦ w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2))
    (fun j ↦ w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2))
    pLapReC pLapImC (fun j ↦ (hgc_ae j).1) (fun j ↦ (hgc_ae j).2) hPΔ_re hPΔ_im
  have hg_int := setIntegral_re_dot_eq_sum_inner (a := g) (b := P_Δv) gRe gIm pLapReC pLapImC
    hgRe hgIm hPΔ_re hPΔ_im
  have hlinRe : ∑ j : Fin 3, ⟪(oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).1 j,
        pLapReC j⟫_ℝ =
      (∑ j : Fin 3, ⟪gRe j, pLapReC j⟫_ℝ) +
        s * (∑ j : Fin 3, ⟪W1p.value (uIm j : W1p volume D 2), pLapReC j⟫_ℝ) -
        om * (∑ j : Fin 3, ⟪crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2)) j,
          pLapReC j⟫_ℝ) +
        om * (∑ j : Fin 3, ⟪convectSumLp hD_bdd uRe j, pLapReC j⟫_ℝ) +
        lam * (∑ j : Fin 3, ⟪w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2), pLapReC j⟫_ℝ) :=
    sum_inner_lincomb5 gRe (fun j ↦ W1p.value (uIm j : W1p volume D 2))
      (crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2))) (convectSumLp hD_bdd uRe)
      (fun j ↦ w1pPartialDerivL (Ω := D) 0 (uRe j : W1p volume D 2)) pLapReC s om lam
  have hlinIm : ∑ j : Fin 3, ⟪(oseenEffForcing hD_bdd lam om s gRe gIm uRe uIm).2 j,
        pLapImC j⟫_ℝ =
      (∑ j : Fin 3, ⟪gIm j, pLapImC j⟫_ℝ) +
        (-s) * (∑ j : Fin 3, ⟪W1p.value (uRe j : W1p volume D 2), pLapImC j⟫_ℝ) -
        om * (∑ j : Fin 3, ⟪crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2)) j,
          pLapImC j⟫_ℝ) +
        om * (∑ j : Fin 3, ⟪convectSumLp hD_bdd uIm j, pLapImC j⟫_ℝ) +
        lam * (∑ j : Fin 3, ⟪w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2), pLapImC j⟫_ℝ) :=
    sum_inner_lincomb5 gIm (fun j ↦ W1p.value (uRe j : W1p volume D 2))
      (crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2))) (convectSumLp hD_bdd uIm)
      (fun j ↦ w1pPartialDerivL (Ω := D) 0 (uIm j : W1p volume D 2)) pLapImC (-s) om lam
  have hsubRe := sum_inner_sub_left
    (crossE1Lp (fun i ↦ W1p.value (uRe i : W1p volume D 2))) (convectSumLp hD_bdd uRe) pLapReC
  have hsubIm := sum_inner_sub_left
    (crossE1Lp (fun i ↦ W1p.value (uIm i : W1p volume D 2))) (convectSumLp hD_bdd uIm) pLapImC
  have hsq := lpNorm_sq_eq_sum_re_im_vec3C hPΔ_mem pLapReC pLapImC hPΔ_re hPΔ_im
  have hom_eq := congrArg (om * ·) hrot_int
  have hom_sub := congrArg (om * ·) (congrArg₂ HAdd.hAdd hsubRe hsubIm)
  have hlam_eq := congrArg (lam * ·) hgc_int
  have hs_eq := congrArg (s * ·) hs_cancel
  linarith

private lemma exists_helmholtz_laplacian_and_energy2 {D : Opens Euclid3}
    (hD_lip : IsBoundedLipschitzDomain (D : Set Euclid3)) (hconn : IsConnected (D : Set Euclid3))
    (lam om s : ℝ)
    {g : Euclid3 → Vec3C}
    (gRe gIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3)))
    (hgRe : ∀ j : Fin 3, (gRe j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (g x j).re)
    (hgIm : ∀ j : Fin 3, (gIm j : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
      fun x ↦ (g x j).im)
    (uRe uIm : SobolevH10Vec D)
    (hdivRe : sobolevDivH10L (Ω := D) uRe = 0) (hdivIm : sobolevDivH10L (Ω := D) uIm = 0)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    (hv_def : v = fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      (W1p.value (uRe i : W1p volume D 2) x : ℂ) +
        Complex.I * (W1p.value (uIm i : W1p volume D 2) x : ℂ))
    (hDv_def : Dv = fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
      (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
        Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ))
    (hv_mem : MemLp v 2 (volume.restrict (D : Set Euclid3)))
    (hD2v_mem : MemLp D2v 2 (volume.restrict (D : Set Euclid3)))
    (htrace : HasZeroDirichletTraceOn (D : Set Euclid3) 2 v Dv)
    (hhess : HasWeakSpatialHessVec (D : Set Euclid3) v Dv D2v)
    (WRe WIm : Fin 3 → Wkp volume D 2 2)
    (hWRe : ∀ j : Fin 3, Wkp.lowerOrder 1 (WRe j) = (uRe j : W1p volume D 2))
    (hWIm : ∀ j : Fin 3, Wkp.lowerOrder 1 (WIm j) = (uIm j : W1p volume D 2))
    (PRe PIm : W1p volume D 2)
    (hPRe_eq : ∀ j : Fin 3, w1pPartialDerivL (Ω := D) j PRe =
      (oseenEffForcing (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om s gRe gIm uRe uIm).1 j +
        realLaplacianL (WRe j))
    (hPIm_eq : ∀ j : Fin 3, w1pPartialDerivL (Ω := D) j PIm =
      (oseenEffForcing (isBoundedLipschitzDomain_iff.mp hD_lip).1 lam om s gRe gIm uRe uIm).2 j +
        realLaplacianL (WIm j)) :
    ∃ (P_Δv : Euclid3 → Vec3C) (π_st : Euclid3 → ℂ) (Dπ_st : Euclid3 → Vec3C),
      IsDirichletStokesResolventOn (D : Set Euclid3) 2 0 (-P_Δv) v Dv D2v π_st Dπ_st ∧
      MemLp P_Δv 2 (volume.restrict (D : Set Euclid3)) ∧
      MemLp Dπ_st 2 (volume.restrict (D : Set Euclid3)) ∧
      (∀ᵐ x ∂volume.restrict (D : Set Euclid3), laplacianOfHess (D2v x) = P_Δv x + Dπ_st x) ∧
      lpNorm P_Δv 2 (volume.restrict (D : Set Euclid3)) ≤
        Real.sqrt 3 * lpNorm D2v 2 (volume.restrict (D : Set Euclid3)) ∧
      (lpNorm P_Δv 2 (volume.restrict (D : Set Euclid3)) ^ 2 -
        (∫ x in (D : Set Euclid3), ∑ k : Fin 3, (∑ j : Fin 3,
          ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
            starRingEnd ℂ (gradCol (Dv x) k j)).re) =
        om * (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
          rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re) -
        lam * (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
          gradCol (Dv x) 0 j * starRingEnd ℂ (P_Δv x j)).re) -
        (∫ x in (D : Set Euclid3), (∑ j : Fin 3, g x j * starRingEnd ℂ (P_Δv x j)).re)) := by
  let μD := volume.restrict (D : Set Euclid3)
  have hD_bdd : Bornology.IsBounded (D : Set Euclid3) := (isBoundedLipschitzDomain_iff.mp hD_lip).1
  have hmkRe : MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
      (realLaplacianL (WRe j) : Euclid3 → ℝ) x) 2 μD :=
    memLp_piLp_of_coords fun j ↦ Lp.memLp (realLaplacianL (WRe j))
  have hmkIm : MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
      (realLaplacianL (WIm j) : Euclid3 → ℝ) x) 2 μD :=
    memLp_piLp_of_coords fun j ↦ Lp.memLp (realLaplacianL (WIm j))
  let lapReLp : Lp Euclid3 2 μD := hmkRe.toLp _
  let lapImLp : Lp Euclid3 2 μD := hmkIm.toLp _
  let G := (W1p.gradientL (mu := volume) (Omega := D) (p := 2)).range
  have hG_cl : IsClosed (G : Set (Lp Euclid3 2 μD)) := isClosed_range_w1p_gradientL hD_lip hconn
  obtain ⟨dPiRe, pLapRe, hdPiRe_mem, hlapRe_eq, hpLapRe_orth, hpLapRe_norm⟩ :=
    exists_orthogonal_decomp_of_isClosed G hG_cl lapReLp
  obtain ⟨dPiIm, pLapIm, hdPiIm_mem, hlapIm_eq, hpLapIm_orth, hpLapIm_norm⟩ :=
    exists_orthogonal_decomp_of_isClosed G hG_cl lapImLp
  obtain ⟨πRe, hπRe⟩ := hdPiRe_mem
  obtain ⟨πIm, hπIm⟩ := hdPiIm_mem
  have hdPiRe_eq : dPiRe = W1p.gradient πRe := by rw [← hπRe]; exact W1p.gradientL_apply πRe
  have hdPiIm_eq : dPiIm = W1p.gradient πIm := by rw [← hπIm]; exact W1p.gradientL_apply πIm
  let P_Δv : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (pLapRe x j : ℂ) + Complex.I * (pLapIm x j : ℂ)
  let π_st : Euclid3 → ℂ := fun x ↦
    (W1p.value πRe x : ℂ) + Complex.I * (W1p.value πIm x : ℂ)
  let Dπ_st : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (W1p.gradient πRe x j : ℂ) + Complex.I * (W1p.gradient πIm x j : ℂ)
  let pLapReC : Fin 3 → Lp ℝ 2 μD := fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapRe
  let pLapImC : Fin 3 → Lp ℝ 2 μD := fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).compLp pLapIm
  have hPΔ_mem : MemLp P_Δv 2 μD := memLp_vec3C_of_euclid3_lp pLapRe pLapIm
  have hπ_mem : MemLp π_st 2 μD :=
    memLp_complex_of_real_pair (Lp.memLp (W1p.value πRe)) (Lp.memLp (W1p.value πIm))
  have hDπ_mem : MemLp Dπ_st 2 μD :=
    memLp_vec3C_of_euclid3_lp (W1p.gradient πRe) (W1p.gradient πIm)
  have hcomp_splitRe : ∀ j : Fin 3,
      realLaplacianL (WRe j) = pLapReC j + w1pPartialDerivL (Ω := D) j πRe :=
    helmholtz_real_component_split WRe hmkRe pLapRe πRe (hdPiRe_eq ▸ hlapRe_eq)
  have hcomp_splitIm : ∀ j : Fin 3,
      realLaplacianL (WIm j) = pLapImC j + w1pPartialDerivL (Ω := D) j πIm :=
    helmholtz_real_component_split WIm hmkIm pLapIm πIm (hdPiIm_eq ▸ hlapIm_eq)
  have hwsRe_st := isWeakStokesOn_helmholtz_real uRe hdivRe WRe hWRe pLapReC πRe hcomp_splitRe
  have hwsIm_st := isWeakStokesOn_helmholtz_real uIm hdivIm WIm hWIm pLapImC πIm hcomp_splitIm
  have hPΔ_re : ∀ j : Fin 3, (pLapReC j : Euclid3 → ℝ) =ᵐ[μD] fun x ↦ (P_Δv x j).re := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp pLapRe).mono fun x hx ↦ by
      dsimp only [pLapReC, P_Δv]; rw [hx, PiLp.proj_apply]
      exact (re_ofReal_add_I_mul_ofReal _ _).symm
  have hPΔ_im : ∀ j : Fin 3, (pLapImC j : Euclid3 → ℝ) =ᵐ[μD] fun x ↦ (P_Δv x j).im := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp pLapIm).mono fun x hx ↦ by
      dsimp only [pLapImC, P_Δv]; rw [hx, PiLp.proj_apply]
      exact (im_ofReal_add_I_mul_ofReal _ _).symm
  have hdist_st : IsDistributionalOseenResolventOn (D : Set Euclid3) 0 0 0 (-P_Δv) v π_st :=
    isDistributionalOseenResolventOn_zero_of_isWeakStokesOn hwsRe_st hwsIm_st hPΔ_mem.neg
      hv_mem hπ_mem
      (fun j ↦ ⟨by
          filter_upwards [Lp.coeFn_neg (pLapReC j), hPΔ_re j] with x h1 h2
          rw [h1, Pi.neg_apply, h2]; simp only [Pi.neg_apply, PiLp.neg_apply, Complex.neg_re],
        by
          filter_upwards [Lp.coeFn_neg (pLapImC j), hPΔ_im j] with x h1 h2
          rw [h1, Pi.neg_apply, h2]; simp only [Pi.neg_apply, PiLp.neg_apply, Complex.neg_im]⟩)
      (fun j ↦ ⟨Eventually.of_forall fun x ↦ by simp [hv_def],
        Eventually.of_forall fun x ↦ by simp [hv_def]⟩)
      ⟨Eventually.of_forall fun x ↦ by simp [π_st], Eventually.of_forall fun x ↦ by simp [π_st]⟩
  have hgrad_π : HasWeakGradScalarOn (D : Set Euclid3) π_st Dπ_st := fun k ↦
    ⟨(hasMultiIndexWeakDeriv_of_w1p πRe k).congr_ae (Eventually.of_forall fun x ↦ by simp [π_st])
        (Eventually.of_forall fun x ↦ by simp [Dπ_st]),
      (hasMultiIndexWeakDeriv_of_w1p πIm k).congr_ae (Eventually.of_forall fun x ↦ by simp [π_st])
        (Eventually.of_forall fun x ↦ by simp [Dπ_st])⟩
  have hDv_match : ∀ j : Fin 3,
      (W1p.gradient (Wkp.lowerOrder 1 (WRe j)) : Euclid3 → Euclid3) =ᵐ[μD]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
      (W1p.gradient (Wkp.lowerOrder 1 (WIm j)) : Euclid3 → Euclid3) =ᵐ[μD]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) := fun j ↦
    ⟨Eventually.of_forall fun x ↦ by rw [hWRe j, hDv_def]; ext k; simp,
      Eventually.of_forall fun x ↦ by rw [hWIm j, hDv_def]; ext k; simp⟩
  have hlap := laplacianOfHess_ae_eq_realLaplacianL hhess WRe WIm hDv_match
  have hlap_id : ∀ᵐ x ∂μD, laplacianOfHess (D2v x) = P_Δv x + Dπ_st x := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hlap j).1, ae_all_iff.mpr fun j ↦ (hlap j).2,
      hmkRe.coeFn_toLp, hmkIm.coeFn_toLp,
      Lp.coeFn_add pLapRe dPiRe, Lp.coeFn_add pLapIm dPiIm] with x hre him hlr hli ha1 ha2
    ext j
    have hjRe : (realLaplacianL (WRe j) : Euclid3 → ℝ) x = pLapRe x j + W1p.gradient πRe x j := by
      simpa only [Pi.add_apply, PiLp.add_apply, hdPiRe_eq] using congrArg (fun y : Euclid3 ↦ y j)
        (hlr.symm.trans ((congrArg (fun f : Lp Euclid3 2 μD ↦ (f : Euclid3 → Euclid3) x)
          hlapRe_eq).trans ha1))
    have hjIm : (realLaplacianL (WIm j) : Euclid3 → ℝ) x = pLapIm x j + W1p.gradient πIm x j := by
      simpa only [Pi.add_apply, PiLp.add_apply, hdPiIm_eq] using congrArg (fun y : Euclid3 ↦ y j)
        (hli.symm.trans ((congrArg (fun f : Lp Euclid3 2 μD ↦ (f : Euclid3 → Euclid3) x)
          hlapIm_eq).trans ha2))
    apply Complex.ext
    · rw [hre j, hjRe]; simp [P_Δv, Dπ_st]
    · rw [him j, hjIm]; simp [P_Δv, Dπ_st]
  have hPΔ_bound : lpNorm P_Δv 2 μD ≤ Real.sqrt 3 * lpNorm D2v 2 μD := by
    have hlap_mem : MemLp (fun x ↦ laplacianOfHess (D2v x)) 2 μD :=
      (hD2v_mem.norm.const_mul (Real.sqrt 3)).mono'
        (continuous_laplacianOfHess.comp_aestronglyMeasurable hD2v_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ norm_laplacianOfHess_le (D2v x))
    have h1 : lpNorm P_Δv 2 μD ^ 2 ≤ lpNorm (fun x ↦ laplacianOfHess (D2v x)) 2 μD ^ 2 := by
      rw [lpNorm_sq_eq_sum_re_im_vec3C hPΔ_mem pLapReC pLapImC hPΔ_re hPΔ_im,
        lpNorm_sq_eq_sum_re_im_vec3C hlap_mem (fun j ↦ realLaplacianL (WRe j))
          (fun j ↦ realLaplacianL (WIm j)) (fun j ↦ (hlap j).1.symm) (fun j ↦ (hlap j).2.symm)]
      dsimp only [pLapReC, pLapImC]
      rw [← norm_sq_euclid3_lp_eq_sum_proj pLapRe, ← norm_sq_euclid3_lp_eq_sum_proj pLapIm,
        ← norm_sq_toLp_coords _ hmkRe, ← norm_sq_toLp_coords _ hmkIm]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hpLapRe_norm 2)
        (pow_le_pow_left₀ (norm_nonneg _) hpLapIm_norm 2)
    have h2 : lpNorm (fun x ↦ laplacianOfHess (D2v x)) 2 μD ≤ Real.sqrt 3 * lpNorm D2v 2 μD := by
      have h3 := ENNReal.toReal_mono (hD2v_mem.norm.const_mul (Real.sqrt 3)).eLpNorm_ne_top
        (eLpNorm_mono_ae_real hlap_mem.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ norm_laplacianOfHess_le (D2v x)))
      change lpNorm (fun x ↦ laplacianOfHess (D2v x)) 2 μD ≤
        lpNorm (Real.sqrt 3 • fun x ↦ ‖D2v x‖) 2 μD at h3
      rwa [lpNorm_const_smul, Real.nnNorm_of_nonneg (Real.sqrt_nonneg 3), NNReal.coe_mk,
        lpNorm_norm hD2v_mem.aestronglyMeasurable] at h3
    exact (le_of_sq_le_sq h1 lpNorm_nonneg).trans h2
  have henergy2 := helmholtz_energy2_identity hD_bdd lam om s gRe gIm hgRe hgIm uRe uIm hdivRe
    hdivIm hv_def hDv_def hPΔ_mem WRe WIm hWRe hWIm PRe PIm πRe πIm pLapRe pLapIm
    (fun Q ↦ hpLapRe_orth _ ⟨Q, W1p.gradientL_apply Q⟩)
    (fun Q ↦ hpLapIm_orth _ ⟨Q, W1p.gradientL_apply Q⟩)
    hPRe_eq hPIm_eq hcomp_splitRe hcomp_splitIm hPΔ_re hPΔ_im
  exact ⟨P_Δv, π_st, Dπ_st, ⟨hdist_st, htrace, hhess, hgrad_π⟩, hPΔ_mem, hDπ_mem, hlap_id,
    hPΔ_bound, henergy2⟩

/-- **Bounded-Domain Rotating Oseen Resolvent Solution, Regularity, and Helmholtz Projection**:
on any bounded connected $C^{3,0}$ Lipschitz domain $D \subset \mathbb{R}^3$, for all
$\lambda, \omega, s \in \mathbb{R}$ and $g \in L^2(D; \mathbb{C}^3)$, there exists an $H^2(D) \cap
H_{0,\sigma}^1(D)$ rotating Oseen resolvent solution $(v, p)$ (with zero-mean $p \in H^1(D)$)
together with its Helmholtz-projected Laplacian $(P_\Delta v, \pi_{\mathrm{st}})$ satisfying both
energy identities and the $L^2$ Laplacian splitting
$\Delta v = P_\Delta v + \nabla \pi_{\mathrm{st}}$. -/
theorem exists_oseen_resolvent_solution_of_hasCkHolderBoundary {D : Opens Euclid3}
    (hD_lip : IsBoundedLipschitzDomain (D : Set Euclid3)) (hconn : IsConnected (D : Set Euclid3))
    {r₀ M : ℝ} (hD_ck : HasCkHolderBoundary 3 0 r₀ M (D : Set Euclid3))
    (lam om s : ℝ) {g : Euclid3 → Vec3C} (hg : MemLp g 2 (volume.restrict (D : Set Euclid3))) :
    let μD := volume.restrict (D : Set Euclid3)
    ∃ (v P_Δv : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C)
      (p π_st : Euclid3 → ℂ) (Dp Dπ_st : Euclid3 → Vec3C),
      IsDistributionalOseenResolventOn (D : Set Euclid3) lam om s g v p ∧
      HasZeroDirichletTraceOn (D : Set Euclid3) 2 v Dv ∧
      HasWeakSpatialHessVec (D : Set Euclid3) v Dv D2v ∧
      HasWeakGradScalarOn (D : Set Euclid3) p Dp ∧
      IsZeroMeanOn (D : Set Euclid3) p ∧
      IsDirichletStokesResolventOn (D : Set Euclid3) 2 0 (-P_Δv) v Dv D2v π_st Dπ_st ∧
      MemLp v 2 μD ∧ MemLp Dv 2 μD ∧ MemLp D2v 2 μD ∧
      MemLp p 2 μD ∧ MemLp Dp 2 μD ∧ MemLp P_Δv 2 μD ∧ MemLp Dπ_st 2 μD ∧
      (∀ᵐ x ∂μD, laplacianOfHess (D2v x) = P_Δv x + Dπ_st x) ∧
      lpNorm P_Δv 2 μD ≤ Real.sqrt 3 * lpNorm D2v 2 μD ∧
      (lpNorm Dv 2 μD ^ 2 +
        ∫ x in (D : Set Euclid3), (∑ j : Fin 3,
          (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
            (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re =
        ∫ x in (D : Set Euclid3), (∑ j : Fin 3, g x j * starRingEnd ℂ (v x j)).re) ∧
      (lpNorm P_Δv 2 μD ^ 2 -
        (∫ x in (D : Set Euclid3), ∑ k : Fin 3, (∑ j : Fin 3,
          ((Complex.I * (s : ℂ)) * gradCol (Dv x) k j) *
            starRingEnd ℂ (gradCol (Dv x) k j)).re) =
        om * (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
          rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (P_Δv x j)).re) -
        lam * (∫ x in (D : Set Euclid3), (∑ j : Fin 3,
          gradCol (Dv x) 0 j * starRingEnd ℂ (P_Δv x j)).re) -
        (∫ x in (D : Set Euclid3), (∑ j : Fin 3, g x j * starRingEnd ℂ (P_Δv x j)).re)) := by
  intro μD
  have hD_bdd : Bornology.IsBounded (D : Set Euclid3) := (isBoundedLipschitzDomain_iff.mp hD_lip).1
  have hgRe_mem : ∀ j : Fin 3, MemLp (fun x ↦ (g x j).re) 2 μD := fun j ↦
    Complex.reCLM.comp_memLp' ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hg)
  have hgIm_mem : ∀ j : Fin 3, MemLp (fun x ↦ (g x j).im) 2 μD := fun j ↦
    Complex.imCLM.comp_memLp' ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hg)
  let gRe : Fin 3 → Lp ℝ 2 μD := fun j ↦ (hgRe_mem j).toLp (fun x ↦ (g x j).re)
  let gIm : Fin 3 → Lp ℝ 2 μD := fun j ↦ (hgIm_mem j).toLp (fun x ↦ (g x j).im)
  have hgRe_ae : ∀ j : Fin 3, (gRe j : Euclid3 → ℝ) =ᵐ[μD] fun x ↦ (g x j).re :=
    fun j ↦ (hgRe_mem j).coeFn_toLp
  have hgIm_ae : ∀ j : Fin 3, (gIm j : Euclid3 → ℝ) =ᵐ[μD] fun x ↦ (g x j).im :=
    fun j ↦ (hgIm_mem j).coeFn_toLp
  obtain ⟨uRe, uIm, hdivRe, hdivIm, hvarRe, hvarIm, henergy⟩ :=
    exists_weak_oseen_solenoidal hD_bdd lam om s gRe gIm
  let v : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦
    (W1p.value (uRe i : W1p volume D 2) x : ℂ) +
      Complex.I * (W1p.value (uIm i : W1p volume D 2) x : ℂ)
  let Dv : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun ik : Fin 3 × Fin 3 ↦
    (W1p.gradient (uRe ik.1 : W1p volume D 2) x ik.2 : ℂ) +
      Complex.I * (W1p.gradient (uIm ik.1 : W1p volume D 2) x ik.2 : ℂ)
  have htrace : HasZeroDirichletTraceOn (D : Set Euclid3) 2 v Dv :=
    hasZeroDirichletTraceOn_of_w1p0 D.isOpen (fun j ↦ uRe j) (fun j ↦ uIm j)
      (fun j ↦ ⟨Eventually.of_forall fun x ↦ by simp [v],
        Eventually.of_forall fun x ↦ by simp [v]⟩)
      (fun j ↦ ⟨Eventually.of_forall fun x ↦ by ext k; simp [Dv],
        Eventually.of_forall fun x ↦ by ext k; simp [Dv]⟩)
  have hv_mem : MemLp v 2 μD := memLp_piLp_of_coords fun i ↦
    memLp_complex_of_real_pair (Lp.memLp (W1p.value (uRe i : W1p volume D 2)))
      (Lp.memLp (W1p.value (uIm i : W1p volume D 2)))
  obtain ⟨hDv_mem, hDv_sq⟩ := lpNorm_grad_sq_eq_sum_w1p uRe uIm
  obtain ⟨p, pRe, pIm, hp_mem, hp_zero, hpRe_ae, hpIm_ae, hsRe, hsIm⟩ :=
    exists_oseen_pressure_and_weak_stokes hD_lip hconn lam om s gRe gIm uRe uIm
      hdivRe hdivIm hvarRe hvarIm
  have hdist : IsDistributionalOseenResolventOn (D : Set Euclid3) lam om s g v p :=
    isDistributionalOseenResolventOn_of_eff_aux hD_bdd lam om s hg hv_mem hDv_mem hp_mem _ _ uRe
      uIm hpRe_ae hpIm_ae hsRe hsIm (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (oseenEffForcing_ae hD_bdd lam om s gRe gIm hgRe_ae hgIm_ae uRe uIm)
  obtain ⟨_, _, hglob⟩ := exists_global_stokes_h2_of_hasCkHolderBoundary hD_bdd hD_ck
  obtain ⟨hWRe_ex, PRe, hPRe_val, -⟩ := hglob (h := (0 : W1p volume D 2))
    (by simpa [← W1p.valueL_apply] using hsRe) fun j ↦ (uRe j).2
  obtain ⟨hWIm_ex, PIm, hPIm_val, -⟩ := hglob (h := (0 : W1p volume D 2))
    (by simpa [← W1p.valueL_apply] using hsIm) fun j ↦ (uIm j).2
  choose WRe hWRe_lo _ using hWRe_ex
  choose WIm hWIm_lo _ using hWIm_ex
  obtain ⟨D2v, Dp, hhess, hD2v_mem, -, hgrad_p, hDp_mem, -⟩ :=
    exists_complex_hess_and_grad_of_real_wkp2 (v := v) (Dv := Dv) (p := p) WRe WIm PRe PIm
      (fun j ↦ ⟨by rw [Wkp.value_succ, Wkp.value_one, hWRe_lo j]
                   exact Eventually.of_forall fun x ↦ by simp [v],
                 by rw [Wkp.value_succ, Wkp.value_one, hWIm_lo j]
                    exact Eventually.of_forall fun x ↦ by simp [v]⟩)
      (fun j ↦ ⟨by rw [hWRe_lo j]; exact Eventually.of_forall fun x ↦ by ext k; simp [Dv],
                 by rw [hWIm_lo j]; exact Eventually.of_forall fun x ↦ by ext k; simp [Dv]⟩)
      ⟨hPRe_val ▸ hpRe_ae, hPIm_val ▸ hpIm_ae⟩
  obtain ⟨P_Δv, π_st, Dπ_st, hst_proj, hPΔ_mem, hDπ_mem, hlap_id, hPΔ_bd, henergy2⟩ :=
    exists_helmholtz_laplacian_and_energy2 hD_lip hconn lam om s gRe gIm hgRe_ae hgIm_ae
      uRe uIm hdivRe hdivIm rfl rfl hv_mem hD2v_mem htrace hhess WRe WIm hWRe_lo hWIm_lo
      PRe PIm
      (w1pPartialDerivL_eq_add_realLaplacianL_of_isWeakStokesOn hsRe WRe hWRe_lo PRe hPRe_val)
      (w1pPartialDerivL_eq_add_realLaplacianL_of_isWeakStokesOn hsIm WIm hWIm_lo PIm hPIm_val)
  have henergy1 : lpNorm Dv 2 μD ^ 2 +
      ∫ x in (D : Set Euclid3), (∑ j : Fin 3,
        (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
          (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re =
      ∫ x in (D : Set Euclid3), (∑ j : Fin 3, g x j * starRingEnd ℂ (v x j)).re := by
    have hzero : ∫ x in (D : Set Euclid3), (∑ j : Fin 3,
        (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
          (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re = 0 := by
      have hpt : ∀ x : Euclid3, (∑ j : Fin 3,
          (((Complex.I * (s : ℂ)) * v x j) * starRingEnd ℂ (v x j) +
            (om : ℂ) * (crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)))).re = 0 := fun x ↦ by
        rw [Finset.sum_add_distrib, Complex.add_re, ← Finset.mul_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          re_dot_imag_resolvent_self s (v x), re_dot_crossE1Vec3C_self (v x), mul_zero, add_zero]
      simp only [hpt, integral_zero]
    have hrhs := setIntegral_re_dot_eq_sum_inner (a := g) (b := v) gRe gIm
      (fun j ↦ W1p.value (uRe j : W1p volume D 2)) (fun j ↦ W1p.value (uIm j : W1p volume D 2))
      hgRe_ae hgIm_ae
      (fun j ↦ Eventually.of_forall fun x ↦ by simp [v])
      (fun j ↦ Eventually.of_forall fun x ↦ by simp [v])
    rw [hzero, add_zero, hDv_sq, hrhs, henergy]
  exact ⟨v, P_Δv, Dv, D2v, p, π_st, Dp, Dπ_st, hdist, htrace, hhess, hgrad_p, hp_zero,
    hst_proj, hv_mem, hDv_mem, hD2v_mem, hp_mem, hDp_mem, hPΔ_mem, hDπ_mem, hlap_id, hPΔ_bd,
    henergy1, henergy2⟩

end BoundedOseenResolvent

end TauCeti.PDE
