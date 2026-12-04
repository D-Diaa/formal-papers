/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConformalSymGrad.Decomposition

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Higher Smoothness, Partial-Derivative Commutation, and Derivative Trading

This module establishes higher $C^m$ smoothness, coordinate partial-derivative commutation, and
derivative-trading Hölder estimates under `D x 1 1 = 0` for the two-dimensional conformal
symmetric-gradient decomposition
`D = conformalSymGradScalar D • 1 + symmGrad (conformalSymGradPsi D)`.

## Main declarations

* `TauCeti.PDE.contDiff_conformalSymGradPsi_and_scalar`: higher regularity `ContDiff ℝ (m + 1)`
  for `conformalSymGradPsi D` and `ContDiff ℝ m` for `conformalSymGradScalar D` when `D` is `C^m`
  with compactly supported traceless part having globally `γ`-Hölder `m`-th Fréchet derivative.
* `TauCeti.PDE.partialDeriv_conformalSymGradPsi`, `TauCeti.PDE.partialDeriv_conformalSymGradScalar`,
  `TauCeti.PDE.iterate_partialDeriv_conformalSymGradPsi`,
  `TauCeti.PDE.iterate_partialDeriv_conformalSymGradScalar`: first-order and iterated coordinate
  partial-derivative commutation with `conformalSymGradPsi` and `conformalSymGradScalar`.
* `TauCeti.PDE.conformalSymGradScalar_eq_of_apply_one_one_eq_zero`: representation of
  `conformalSymGradScalar D x` in terms of `conformalPotentialP D` and `conformalPotentialQ D`
  when `D x 1 1 = 0`.
* `TauCeti.PDE.exists_conformalSymGradScalar_deriv_trade_bounds`: uniform fixed-disc Schauder
  estimates trading `x₀`-derivatives of `conformalSymGradScalar D` for `x₁`-derivatives of `D`
  when `D x 1 1 = 0` on `closedBall 0 R`.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Convolution ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace
  Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

/-! ### Higher Regularity and Partial-Derivative Commutation -/

section DerivativeTrade

private lemma support_partialDeriv_subset_closed {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsClosed s) (hf : Function.support f ⊆ s) (k : Fin 2) :
    Function.support (partialDeriv k f) ⊆ s := fun x hx ↦ by
  by_contra hxnot
  have hzero : f =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (hs.isOpen_compl.mem_nhds hxnot) fun y hy ↦
      Function.notMem_support.mp fun h ↦ hy (hf h)
  exact hx (by rw [partialDeriv_congr_nhds k hzero, partialDeriv_zero])

private lemma holderWith_iteratedFDeriv_partialDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {γ H : ℝ≥0} {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f)
    (hH : HolderWith H γ (iteratedFDeriv ℝ (m + 1) f)) (k : Fin 2) :
    HolderWith H γ (iteratedFDeriv ℝ m (partialDeriv k f)) :=
  holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [dist_eq_norm]
    have hnorm : ‖iteratedFDeriv ℝ m (partialDeriv k f) x -
        iteratedFDeriv ℝ m (partialDeriv k f) y‖ ≤
        ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun u ↦ ?_
      have hval (z : EuclideanSpace ℝ (Fin 2)) : iteratedFDeriv ℝ m (partialDeriv k f) z u =
          iteratedFDeriv ℝ (m + 1) f z (Fin.snoc u (EuclideanSpace.single k (1 : ℝ))) := by
        rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
        exact congrArg (fun M ↦ M u)
          ((ContinuousLinearMap.apply ℝ F
              (EuclideanSpace.single k (1 : ℝ))).iteratedFDeriv_comp_left
            ((hf.fderiv_right (m := m) (by norm_cast)).contDiffAt (x := z)) le_rfl)
      simp only [sub_apply, hval]
      have hle := (iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y).le_opNorm
        (Fin.snoc u (EuclideanSpace.single k (1 : ℝ)))
      simp only [sub_apply] at hle
      have hs1 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
        rw [show EuclideanSpace.single k (1 : ℝ) = PiLp.single 2 k (1 : ℝ) from rfl,
          PiLp.norm_single, norm_one]
      exact hle.trans_eq (by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hs1, mul_one])
    exact hnorm.trans (by rw [← dist_eq_norm]; exact hH.dist_le x y)

private lemma conformalPotential_entry_partialDeriv
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hD : ContDiff ℝ 1 D)
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x))) (k i j : Fin 2) :
    partialDeriv k (fun x ↦ (-(planarNewtonianKernel ⋆
        fun z ↦ traceless2D (D (e2C.symm z)) i j)) (e2C x)) =
      fun x ↦ (-(planarNewtonianKernel ⋆
        fun z ↦ traceless2D (partialDeriv k D (e2C.symm z)) i j)) (e2C x) := by
  let L := (matrixEntryCLM i j).comp traceless2DCLM
  have hg : ContDiff ℝ 1 (fun x ↦ L (D x)) := L.contDiff.comp hD
  have hgc : HasCompactSupport (fun x ↦ L (D x)) :=
    HasCompactSupport.of_support_subset_isCompact hs.isCompact fun x hx ↦ subset_tsupport _
      (fun h0 ↦ hx (by
        simp only [L, ContinuousLinearMap.comp_apply, traceless2DCLM_apply, matrixEntryCLM_apply]
        rw [h0]; rfl))
  have hpart : partialDeriv k (fun x ↦ L (D x)) = fun x ↦ L (partialDeriv k D x) :=
    funext fun x ↦ partialDeriv_comp_clm L k (hD.differentiable one_ne_zero x)
  funext x
  simp only [Pi.neg_apply, partialDeriv_neg]
  congr 1
  have hcomm := congrFun (partialDeriv_planarNewtonianKernel_convolution_comp_e2C hg hgc k) x
  rw [hpart] at hcomm
  exact hcomm

private lemma conformalPotentials_contDiff_add_two {m : ℕ} {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ (m : WithTop ℕ∞) D) (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ m (fun x ↦ traceless2D (D x)))) :
    ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (conformalPotentialP D) ∧
    ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (conformalPotentialQ D) := by
  have hsingle (i j : Fin 2) :
      ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞)
        (-(planarNewtonianKernel ⋆ fun z ↦ traceless2D (D (e2C.symm z)) i j)) := by
    let f : ℂ → ℝ := fun z ↦ traceless2D (D (e2C.symm z)) i j
    have htr : ContDiff ℝ (m : WithTop ℕ∞) (fun x ↦ traceless2D (D x)) :=
      traceless2DCLM.contDiff.comp hD
    have hf : ContDiff ℝ (m : WithTop ℕ∞) f :=
      ((matrixEntryCLM i j).contDiff.comp htr).comp e2C.symm.toContinuousLinearMap.contDiff
    have hfc : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact
        (hs.comp_homeomorph e2C.symm.toHomeomorph).isCompact fun z hz ↦ subset_tsupport _
          (fun h0 ↦ hz (by
            have h0' : traceless2D (D (e2C.symm z)) = 0 := h0
            change traceless2D (D (e2C.symm z)) i j = 0; rw [h0']; rfl))
    have hfH : HolderWith H γ (iteratedFDeriv ℝ m f) :=
      holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
        rw [dist_eq_norm]
        have hnorm : ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤
            ‖iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm x) -
              iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm y)‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun u ↦ ?_
          have hval (z : ℂ) : iteratedFDeriv ℝ m f z u =
              (iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm z)
                (e2C.symm ∘ u)) i j := by
            have h1 := (matrixEntryCLM i j).iteratedFDeriv_comp_left
              ((htr.comp e2C.symm.toContinuousLinearMap.contDiff).contDiffAt (x := z)) le_rfl
            have h2 := e2C.symm.toContinuousLinearMap.iteratedFDeriv_comp_right htr z (i := m)
              le_rfl
            exact ((congrArg (fun M ↦ M u) h1).trans
              (congrArg (matrixEntryCLM i j) (congrArg (fun M ↦ M u) h2))).trans
              (matrixEntryCLM_apply i j _)
          simp only [sub_apply, hval]
          have hle := Matrix.norm_apply_le_frobenius_norm
            ((iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm x) -
              iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm y)) (e2C.symm ∘ u)) i j
          have hop := (iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm x) -
            iteratedFDeriv ℝ m (fun p ↦ traceless2D (D p)) (e2C.symm y)).le_opNorm (e2C.symm ∘ u)
          exact hle.trans (hop.trans_eq (by simp [e2C.symm.norm_map]))
        have hdist := hH.dist_le (e2C.symm x) (e2C.symm y)
        rw [dist_eq_norm, e2C.symm.isometry.dist_eq] at hdist
        exact hnorm.trans hdist
    have hcd := (contDiff_add_two_planarNewtonianKernel_convolution hγ hγ1 hf hfc hfH).neg
    exact_mod_cast hcd
  rw [conformalPotentialP_eq_neg_conv, conformalPotentialQ_eq_neg_conv]
  exact ⟨hsingle 0 0, hsingle 0 1⟩

private lemma contDiff_add_one_conformalSymGradPsi {m : ℕ}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (conformalPotentialP D))
    (hQ : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (conformalPotentialQ D)) :
    ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (conformalSymGradPsi D) := by
  have hfd1 (u : ℂ → ℝ) (hu : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) u) (v : ℂ) :
      ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) fun x ↦ fderiv ℝ u (e2C x) v :=
    ((hu.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)).clm_apply contDiff_const).comp
      e2C.toContinuousLinearMap.contDiff
  have heq : conformalSymGradPsi D = fun x ↦
      conformalSymGradPsi D x 0 • EuclideanSpace.single 0 (1 : ℝ) +
        conformalSymGradPsi D x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    funext x; ext i; fin_cases i <;> simp
  rw [heq]
  exact ((contDiff_const.mul ((hfd1 _ hP 1).add (hfd1 _ hQ Complex.I))).smul contDiff_const).add
    ((contDiff_const.mul ((hfd1 _ hQ 1).sub (hfd1 _ hP Complex.I))).smul contDiff_const)

/-- Higher smoothness of the conformal symmetric-gradient decomposition: if `D` is `C^m` and its
traceless part has compact support and globally `γ`-Hölder `m`-th Fréchet derivative
(`0 < γ < 1`), then `conformalSymGradPsi D` is `C^{m+1}` and `conformalSymGradScalar D` is
`C^m`. -/
theorem contDiff_conformalSymGradPsi_and_scalar {m : ℕ} {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ (m : WithTop ℕ∞) D) (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ m (fun x ↦ traceless2D (D x)))) :
    ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (conformalSymGradPsi D) ∧
    ContDiff ℝ (m : WithTop ℕ∞) (conformalSymGradScalar D) := by
  obtain ⟨hP, hQ⟩ := conformalPotentials_contDiff_add_two hγ hγ1 hD hs hH
  have hfd2 (u : ℂ → ℝ) (hu : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) u) (v w : ℂ) :
      ContDiff ℝ (m : WithTop ℕ∞) fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z v) (e2C x) w :=
    ((((hu.fderiv_right (m := (m + 1 : ℕ)) (by norm_cast)).clm_apply
      contDiff_const).fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const).comp
      e2C.toContinuousLinearMap.contDiff
  refine ⟨contDiff_add_one_conformalSymGradPsi hP hQ, ?_⟩
  have heq : conformalSymGradScalar D = fun x ↦
      (1 / 2 : ℝ) * (matrixEntryCLM 0 0 (D x) + matrixEntryCLM 1 1 (D x)) -
        (fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z 1) (e2C x) 1 -
          fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x) Complex.I) -
        2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x) 1 :=
    funext fun x ↦ by simp only [conformalSymGradScalar_def, matrixEntryCLM_apply]
  rw [heq]
  exact ((contDiff_const.mul (((matrixEntryCLM 0 0).contDiff.comp hD).add
      ((matrixEntryCLM 1 1).contDiff.comp hD))).sub
      ((hfd2 _ hP 1 1).sub (hfd2 _ hP Complex.I Complex.I))).sub
      (contDiff_const.mul (hfd2 _ hQ Complex.I 1))

private lemma partialDeriv_conformalSymGradPsi_of_contDiff
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ 1 D) (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hP : ContDiff ℝ 2 (conformalPotentialP D)) (hQ : ContDiff ℝ 2 (conformalPotentialQ D))
    (k : Fin 2) :
    partialDeriv k (conformalSymGradPsi D) = conformalSymGradPsi (partialDeriv k D) := by
  have hP2 : ContDiff ℝ 2 (fun x ↦ conformalPotentialP D (e2C x)) :=
    hP.comp e2C.toContinuousLinearMap.contDiff
  have hQ2 : ContDiff ℝ 2 (fun x ↦ conformalPotentialQ D (e2C x)) :=
    hQ.comp e2C.toContinuousLinearMap.contDiff
  have hPpart : partialDeriv k (fun x ↦ conformalPotentialP D (e2C x)) =
      fun x ↦ conformalPotentialP (partialDeriv k D) (e2C x) := by
    simpa only [conformalPotentialP_eq_neg_conv] using
      conformalPotential_entry_partialDeriv hD hs k 0 0
  have hQpart : partialDeriv k (fun x ↦ conformalPotentialQ D (e2C x)) =
      fun x ↦ conformalPotentialQ (partialDeriv k D) (e2C x) := by
    simpa only [conformalPotentialQ_eq_neg_conv] using
      conformalPotential_entry_partialDeriv hD hs k 0 1
  have hpsi1 : ContDiff ℝ 1 (conformalSymGradPsi D) :=
    contDiff_add_one_conformalSymGradPsi (m := 0) hP hQ
  funext x; ext j
  rw [← partialDeriv_proj k j (hpsi1.differentiable one_ne_zero x)]
  fin_cases j
  · change partialDeriv k (fun y ↦ conformalSymGradPsi D y 0) x =
      conformalSymGradPsi (partialDeriv k D) x 0
    have h1 := (ContDiff.partialDeriv hP2 (m := 1) (by norm_num) 0).differentiable one_ne_zero x
    have h2 := (ContDiff.partialDeriv hQ2 (m := 1) (by norm_num) 1).differentiable one_ne_zero x
    have hfun : (fun y ↦ conformalSymGradPsi D y 0) = fun y ↦
        2 * (partialDeriv 0 (fun w ↦ conformalPotentialP D (e2C w)) y +
          partialDeriv 1 (fun w ↦ conformalPotentialQ D (e2C w)) y) := funext fun y ↦ by
      simp only [conformalSymGradPsi_apply_zero, partialDeriv_zero_comp_e2C,
        partialDeriv_one_comp_e2C]
    rw [hfun, partialDeriv_const_mul k 2 (h1.fun_add h2), partialDeriv_add k h1 h2,
      partialDeriv_comm hP2.contDiffAt k 0, partialDeriv_comm hQ2.contDiffAt k 1, hPpart, hQpart]
    simp only [conformalSymGradPsi_apply_zero, partialDeriv_zero_comp_e2C,
      partialDeriv_one_comp_e2C]
  · change partialDeriv k (fun y ↦ conformalSymGradPsi D y 1) x =
      conformalSymGradPsi (partialDeriv k D) x 1
    have h1 := (ContDiff.partialDeriv hQ2 (m := 1) (by norm_num) 0).differentiable one_ne_zero x
    have h2 := (ContDiff.partialDeriv hP2 (m := 1) (by norm_num) 1).differentiable one_ne_zero x
    have hfun : (fun y ↦ conformalSymGradPsi D y 1) = fun y ↦
        2 * (partialDeriv 0 (fun w ↦ conformalPotentialQ D (e2C w)) y -
          partialDeriv 1 (fun w ↦ conformalPotentialP D (e2C w)) y) := funext fun y ↦ by
      simp only [conformalSymGradPsi_apply_one, partialDeriv_zero_comp_e2C,
        partialDeriv_one_comp_e2C]
    rw [hfun, partialDeriv_const_mul k 2 (h1.fun_sub h2), partialDeriv_sub k h1 h2,
      partialDeriv_comm hQ2.contDiffAt k 0, partialDeriv_comm hP2.contDiffAt k 1, hPpart, hQpart]
    simp only [conformalSymGradPsi_apply_one, partialDeriv_zero_comp_e2C,
      partialDeriv_one_comp_e2C]

private lemma partialDeriv_conformalSymGradScalar_of_contDiff
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ 1 D) (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hP : ContDiff ℝ 3 (conformalPotentialP D)) (hQ : ContDiff ℝ 3 (conformalPotentialQ D))
    (k : Fin 2) :
    partialDeriv k (conformalSymGradScalar D) = conformalSymGradScalar (partialDeriv k D) := by
  have hP3 : ContDiff ℝ 3 (fun x ↦ conformalPotentialP D (e2C x)) :=
    hP.comp e2C.toContinuousLinearMap.contDiff
  have hQ3 : ContDiff ℝ 3 (fun x ↦ conformalPotentialQ D (e2C x)) :=
    hQ.comp e2C.toContinuousLinearMap.contDiff
  have hPpart : partialDeriv k (fun x ↦ conformalPotentialP D (e2C x)) =
      fun x ↦ conformalPotentialP (partialDeriv k D) (e2C x) := by
    simpa only [conformalPotentialP_eq_neg_conv] using
      conformalPotential_entry_partialDeriv hD hs k 0 0
  have hQpart : partialDeriv k (fun x ↦ conformalPotentialQ D (e2C x)) =
      fun x ↦ conformalPotentialQ (partialDeriv k D) (e2C x) := by
    simpa only [conformalPotentialQ_eq_neg_conv] using
      conformalPotential_entry_partialDeriv hD hs k 0 1
  have hswap (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ 3 u) (a b : Fin 2)
      (x : EuclideanSpace ℝ (Fin 2)) :
      partialDeriv k (partialDeriv a (partialDeriv b u)) x =
        partialDeriv a (partialDeriv b (partialDeriv k u)) x := by
    rw [partialDeriv_comm (ContDiff.partialDeriv hu (m := 2) (by norm_num) b).contDiffAt k a,
      show partialDeriv k (partialDeriv b u) = partialDeriv b (partialDeriv k u) from
        funext fun _ ↦ partialDeriv_comm (hu.of_le (by norm_num)).contDiffAt k b]
  have hD00 : Differentiable ℝ (fun y ↦ D y 0 0) :=
    ((matrixEntryCLM 0 0).contDiff.comp hD).differentiable one_ne_zero
  have hD11 : Differentiable ℝ (fun y ↦ D y 1 1) :=
    ((matrixEntryCLM 1 1).contDiff.comp hD).differentiable one_ne_zero
  have hP00 := (ContDiff.partialDeriv (ContDiff.partialDeriv hP3 (m := 2) (by norm_num) 0) (m := 1)
    (by norm_num) 0).differentiable one_ne_zero
  have hP11 := (ContDiff.partialDeriv (ContDiff.partialDeriv hP3 (m := 2) (by norm_num) 1) (m := 1)
    (by norm_num) 1).differentiable one_ne_zero
  have hQ01 := (ContDiff.partialDeriv (ContDiff.partialDeriv hQ3 (m := 2) (by norm_num) 1) (m := 1)
    (by norm_num) 0).differentiable one_ne_zero
  have hrew (D' : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
      conformalSymGradScalar D' = fun x ↦ (1 / 2 : ℝ) * (D' x 0 0 + D' x 1 1) -
        (partialDeriv 0 (partialDeriv 0 (fun y ↦ conformalPotentialP D' (e2C y))) x -
          partialDeriv 1 (partialDeriv 1 (fun y ↦ conformalPotentialP D' (e2C y))) x) -
        2 * partialDeriv 0 (partialDeriv 1 (fun y ↦ conformalPotentialQ D' (e2C y))) x :=
    funext fun x ↦ by
      have hp0 : partialDeriv 0 (fun y ↦ conformalPotentialP D' (e2C y)) =
          fun y ↦ fderiv ℝ (conformalPotentialP D') (e2C y) 1 :=
        funext (partialDeriv_zero_comp_e2C _)
      have hp1 : partialDeriv 1 (fun y ↦ conformalPotentialP D' (e2C y)) =
          fun y ↦ fderiv ℝ (conformalPotentialP D') (e2C y) Complex.I :=
        funext (partialDeriv_one_comp_e2C _)
      have hq1 : partialDeriv 1 (fun y ↦ conformalPotentialQ D' (e2C y)) =
          fun y ↦ fderiv ℝ (conformalPotentialQ D') (e2C y) Complex.I :=
        funext (partialDeriv_one_comp_e2C _)
      rw [conformalSymGradScalar_def, hp0, hp1, hq1,
        partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D') z 1),
        partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D') z Complex.I),
        partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ D') z Complex.I)]
  funext x
  have hdiffA : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * (D y 0 0 + D y 1 1)) x :=
    ((hD00 x).fun_add (hD11 x)).const_mul _
  have hdiffB : DifferentiableAt ℝ (fun y ↦
      partialDeriv 0 (partialDeriv 0 (fun w ↦ conformalPotentialP D (e2C w))) y -
        partialDeriv 1 (partialDeriv 1 (fun w ↦ conformalPotentialP D (e2C w))) y) x :=
    (hP00 x).fun_sub (hP11 x)
  have hdiffC : DifferentiableAt ℝ (fun y ↦
      2 * partialDeriv 0 (partialDeriv 1 (fun w ↦ conformalPotentialQ D (e2C w))) y) x :=
    (hQ01 x).const_mul _
  rw [hrew D, hrew (partialDeriv k D),
    partialDeriv_sub k (hdiffA.fun_sub hdiffB) hdiffC,
    partialDeriv_sub k hdiffA hdiffB,
    partialDeriv_const_mul k (1 / 2 : ℝ) ((hD00 x).fun_add (hD11 x)),
    partialDeriv_add k (hD00 x) (hD11 x), partialDeriv_sub k (hP00 x) (hP11 x),
    partialDeriv_const_mul k (2 : ℝ) (hQ01 x),
    show partialDeriv k (fun y ↦ D y 0 0) x = partialDeriv k D x 0 0 from
      partialDeriv_comp_clm (matrixEntryCLM 0 0) k (hD.differentiable one_ne_zero x),
    show partialDeriv k (fun y ↦ D y 1 1) x = partialDeriv k D x 1 1 from
      partialDeriv_comp_clm (matrixEntryCLM 1 1) k (hD.differentiable one_ne_zero x),
    hswap _ hP3 0 0 x, hswap _ hP3 1 1 x, hswap _ hQ3 0 1 x, hPpart, hQpart]

/-- First-order coordinate partial-derivative commutation with `conformalSymGradPsi` for `C^1`
matrix fields whose traceless part has compact support and globally `γ`-Hölder first Fréchet
derivative (`0 < γ < 1`). -/
theorem partialDeriv_conformalSymGradPsi {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ 1 D) (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ 1 (fun x ↦ traceless2D (D x)))) (k : Fin 2) :
    partialDeriv k (conformalSymGradPsi D) = conformalSymGradPsi (partialDeriv k D) := by
  obtain ⟨hP, hQ⟩ := conformalPotentials_contDiff_add_two (m := 1) hγ hγ1 hD hs hH
  exact partialDeriv_conformalSymGradPsi_of_contDiff hD hs (hP.of_le (by norm_num))
    (hQ.of_le (by norm_num)) k

/-- First-order coordinate partial-derivative commutation with `conformalSymGradScalar` for `C^1`
matrix fields whose traceless part has compact support and globally `γ`-Hölder first Fréchet
derivative (`0 < γ < 1`). -/
theorem partialDeriv_conformalSymGradScalar {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ 1 D) (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ 1 (fun x ↦ traceless2D (D x)))) (k : Fin 2) :
    partialDeriv k (conformalSymGradScalar D) = conformalSymGradScalar (partialDeriv k D) := by
  obtain ⟨hP, hQ⟩ := conformalPotentials_contDiff_add_two (m := 1) hγ hγ1 hD hs hH
  exact partialDeriv_conformalSymGradScalar_of_contDiff hD hs hP hQ k

private lemma iterate_partialDeriv_step {m : ℕ} {γ H : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) D)
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ (m + 1) (fun x ↦ traceless2D (D x)))) (k : Fin 2) :
    ContDiff ℝ (m : WithTop ℕ∞) (partialDeriv k D) ∧
    HasCompactSupport (fun x ↦ traceless2D (partialDeriv k D x)) ∧
    HolderWith H γ (iteratedFDeriv ℝ m (fun x ↦ traceless2D (partialDeriv k D x))) := by
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have htr_eq : (fun x ↦ traceless2D (partialDeriv k D x)) =
      partialDeriv k (fun y ↦ traceless2D (D y)) := funext fun x ↦
    (partialDeriv_comp_clm traceless2DCLM k (hD1.differentiable one_ne_zero x)).symm
  refine ⟨ContDiff.partialDeriv hD (by norm_cast) k, ?_, ?_⟩
  · rw [htr_eq]
    exact HasCompactSupport.of_support_subset_isCompact hs.isCompact
      (support_partialDeriv_subset_closed (isClosed_tsupport _) (subset_tsupport _) k)
  · rw [htr_eq]
    exact holderWith_iteratedFDeriv_partialDeriv (traceless2DCLM.contDiff.comp hD) hH k

private lemma iterate_partialDeriv_step_add {m n : ℕ} {γ H : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ ((m + (n + 1) : ℕ) : WithTop ℕ∞) D)
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ (m + (n + 1)) (fun x ↦ traceless2D (D x))))
    (k : Fin 2) :
    ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) (partialDeriv k D) ∧
    HasCompactSupport (fun x ↦ traceless2D (partialDeriv k D x)) ∧
    HolderWith H γ (iteratedFDeriv ℝ (m + n) (fun x ↦ traceless2D (partialDeriv k D x))) := by
  have hD' : ContDiff ℝ (((m + n) + 1 : ℕ) : WithTop ℕ∞) D := by
    rwa [show (m + n) + 1 = m + (n + 1) by omega]
  have hH' : HolderWith H γ (iteratedFDeriv ℝ ((m + n) + 1) (fun x ↦ traceless2D (D x))) := by
    rwa [show (m + n) + 1 = m + (n + 1) by omega]
  exact iterate_partialDeriv_step hD' hs hH' k

/-- Iterated coordinate partial-derivative commutation with `conformalSymGradPsi` for `C^{m+n}`
matrix fields whose traceless part has compact support and globally `γ`-Hölder `(m + n)`-th
Fréchet derivative (`0 < γ < 1`). -/
theorem iterate_partialDeriv_conformalSymGradPsi {m n : ℕ} {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) D)
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ (m + n) (fun x ↦ traceless2D (D x)))) (k : Fin 2) :
    (partialDeriv k)^[n] (conformalSymGradPsi D) =
      conformalSymGradPsi ((partialDeriv k)^[n] D) := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hDs, hss, hHs⟩ := iterate_partialDeriv_step_add hD hs hH k
    obtain ⟨hP, hQ⟩ := conformalPotentials_contDiff_add_two hγ hγ1 hD hs hH
    have hD1 : ContDiff ℝ 1 D := hD.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    have h2 : (2 : WithTop ℕ∞) ≤ (((m + (n + 1) + 2 : ℕ) : WithTop ℕ∞)) := by
      exact_mod_cast show 2 ≤ m + (n + 1) + 2 by omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      partialDeriv_conformalSymGradPsi_of_contDiff hD1 hs (hP.of_le h2) (hQ.of_le h2) k,
      ih hDs hss hHs]

/-- Iterated coordinate partial-derivative commutation with `conformalSymGradScalar` for `C^{m+n}`
matrix fields whose traceless part has compact support and globally `γ`-Hölder `(m + n)`-th
Fréchet derivative (`0 < γ < 1`). -/
theorem iterate_partialDeriv_conformalSymGradScalar {m n : ℕ} {γ H : ℝ≥0} (hγ : 0 < γ)
    (hγ1 : γ < 1) {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) D)
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (iteratedFDeriv ℝ (m + n) (fun x ↦ traceless2D (D x)))) (k : Fin 2) :
    (partialDeriv k)^[n] (conformalSymGradScalar D) =
      conformalSymGradScalar ((partialDeriv k)^[n] D) := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hDs, hss, hHs⟩ := iterate_partialDeriv_step_add hD hs hH k
    obtain ⟨hP, hQ⟩ := conformalPotentials_contDiff_add_two hγ hγ1 hD hs hH
    have hD1 : ContDiff ℝ 1 D := hD.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    have h3 : (3 : WithTop ℕ∞) ≤ (((m + (n + 1) + 2 : ℕ) : WithTop ℕ∞)) := by
      exact_mod_cast show 3 ≤ m + (n + 1) + 2 by omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      partialDeriv_conformalSymGradScalar_of_contDiff hD1 hs (hP.of_le h3) (hQ.of_le h3) k,
      ih hDs hss hHs]

/-! ### Derivative Trading under `D x 1 1 = 0` -/

/-- When `traceless2D ∘ D` has compact support and is globally `γ`-Hölder (`0 < γ < 1`), at any
point `x` satisfying `D x 1 1 = 0` the Poisson equation simplifies `conformalSymGradScalar D x`
to `2 * ∂₁² (conformalPotentialP D ∘ e2C.symm) - 2 * ∂₀∂₁ (conformalPotentialQ D ∘ e2C.symm)`. -/
theorem conformalSymGradScalar_eq_of_apply_one_one_eq_zero {γ H : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hs : HasCompactSupport (fun x ↦ traceless2D (D x)))
    (hH : HolderWith H γ (fun x ↦ traceless2D (D x)))
    {x : EuclideanSpace ℝ (Fin 2)} (h11 : D x 1 1 = 0) :
    conformalSymGradScalar D x =
      2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D) z Complex.I) (e2C x) Complex.I -
        2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D) z Complex.I) (e2C x) 1 := by
  obtain ⟨hP, hΔP, -⟩ := conformalPotentials_c2_laplacian hγ hγ1 hs hH
  have hΔ := hΔP (e2C x)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
    ((hP.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _),
    e2C.symm_apply_apply, traceless2D_apply_zero_zero, h11] at hΔ
  rw [conformalSymGradScalar_def, h11]; linarith

private lemma iterate_partialDeriv_traceless_props {m n : ℕ} {γ H : ℝ≥0} {R : ℝ}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) D)
    (hs : Function.support (fun x ↦ traceless2D (D x)) ⊆ closedBall 0 R)
    (hH : HolderWith H γ (iteratedFDeriv ℝ (m + n) (fun x ↦ traceless2D (D x)))) (k : Fin 2) :
    ContDiff ℝ (m : WithTop ℕ∞) ((partialDeriv k)^[n] D) ∧
    Function.support (fun x ↦ traceless2D (((partialDeriv k)^[n] D) x)) ⊆ closedBall 0 R ∧
    HolderWith H γ (iteratedFDeriv ℝ m (fun x ↦ traceless2D (((partialDeriv k)^[n] D) x))) := by
  induction n generalizing D with
  | zero => exact ⟨hD, hs, hH⟩
  | succ n ih =>
    have hD1 : ContDiff ℝ 1 D := hD.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    have htr_eq : (fun x ↦ traceless2D (partialDeriv k D x)) =
        partialDeriv k (fun y ↦ traceless2D (D y)) := funext fun x ↦
      (partialDeriv_comp_clm traceless2DCLM k (hD1.differentiable one_ne_zero x)).symm
    have hcs : HasCompactSupport (fun x ↦ traceless2D (D x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hs
    obtain ⟨hDs, _, hHs⟩ := iterate_partialDeriv_step_add hD hcs hH k
    have hss : Function.support (fun x ↦ traceless2D (partialDeriv k D x)) ⊆ closedBall 0 R := by
      rw [htr_eq]; exact support_partialDeriv_subset_closed isClosed_closedBall hs k
    rw [Function.iterate_succ_apply]
    exact ih hDs hss hHs

private lemma iterate_partialDeriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℕ} {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ContDiff ℝ ((t + 1 : ℕ) : WithTop ℕ∞) f) (i j : Fin 2) :
    partialDeriv j ((partialDeriv i)^[t] f) = (partialDeriv i)^[t] (partialDeriv j f) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hft : ContDiff ℝ 2 ((partialDeriv i)^[t] f) := by
      have h : ContDiff ℝ ((2 + t : ℕ) : WithTop ℕ∞) f := by
        rwa [show 2 + t = (t + 1) + 1 by omega]
      clear ih hf
      induction t generalizing f with
      | zero => exact h
      | succ k ihk =>
        rw [Function.iterate_succ_apply]
        have h' : ContDiff ℝ (((2 + k) + 1 : ℕ) : WithTop ℕ∞) f := by
          rwa [show (2 + k) + 1 = 2 + (k + 1) by omega]
        exact ihk (ContDiff.partialDeriv h' (m := ((2 + k : ℕ) : WithTop ℕ∞)) (by norm_cast) i)
    rw [show partialDeriv j (partialDeriv i ((partialDeriv i)^[t] f)) =
        partialDeriv i (partialDeriv j ((partialDeriv i)^[t] f)) from
        funext fun _ ↦ partialDeriv_comm hft.contDiffAt j i,
      ih (hf.of_le (by exact_mod_cast Nat.le_succ (t + 1)))]

private lemma iterate_partialDeriv_apply_one_one_zero {k : ℕ} {R : ℝ}
    {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ContDiff ℝ (k : WithTop ℕ∞) D)
    (h11 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, D x 1 1 = 0) (i : Fin 2) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, ((partialDeriv i)^[k] D) x 1 1 = 0 := by
  induction k generalizing D with
  | zero => exact h11
  | succ k ih =>
    have hD1 : ContDiff ℝ 1 D := hD.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have h11' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, partialDeriv i D x 1 1 = 0 := by
      intro x hx
      rw [show partialDeriv i D x 1 1 = partialDeriv i (fun y ↦ D y 1 1) x from
        (partialDeriv_comp_clm (matrixEntryCLM 1 1) i (hD1.differentiable one_ne_zero x)).symm]
      exact (partialDeriv_congr_nhds i (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
        fun y hy ↦ h11 y hy)).trans (partialDeriv_zero i x)
    rw [Function.iterate_succ_apply]
    exact ih (ContDiff.partialDeriv hD (by norm_cast) i) h11'

private lemma exists_holderWith_of_contDiff_one_compact {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {γ : ℝ≥0} (hγ1 : γ < 1) {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : ∃ H : ℝ≥0, HolderWith H γ f := by
  obtain ⟨M, hM⟩ :=
    (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc.fderiv ℝ)
  have hlip : LipschitzWith M.toNNReal f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM x).trans (Real.le_coe_toNNReal M)
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  exact ⟨M.toNNReal + 2 * B.toNNReal, holderOnWith_univ.mp <|
    LipschitzOnWith.holderOnWith_of_norm_le (hlip.lipschitzOnWith (s := univ))
      (fun x _ ↦ (hB x).trans (Real.le_coe_toNNReal B)) hγ1.le⟩

private lemma partialDeriv_zero_conformalSymGradScalar_eq_of_ball_one_one_zero
    {γ H_top : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {R : ℝ} (hR : 0 < R)
    {D' Dst : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hD'_cd : ContDiff ℝ 1 D') (hD'_cs : HasCompactSupport (fun x ↦ traceless2D (D' x)))
    (hD'_Htop : HolderWith H_top γ (iteratedFDeriv ℝ 1 (fun x ↦ traceless2D (D' x))))
    (hpart1_D' : partialDeriv 1 D' = Dst)
    (hD'_11 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, D' x 1 1 = 0)
    (hPst1 : ContDiff ℝ 2 (conformalPotentialP Dst))
    (hQst1 : ContDiff ℝ 2 (conformalPotentialQ Dst)) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      partialDeriv 0 (conformalSymGradScalar D') x =
        2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP Dst) z Complex.I) (e2C x) 1 -
          2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ Dst) z 1) (e2C x) 1 := by
  let rhs : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP Dst) z Complex.I) (e2C x) 1 -
      2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ Dst) z 1) (e2C x) 1
  have hrhs_cont : Continuous rhs :=
    (continuous_const.mul ((((hPst1.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).comp
      e2C.continuous)).sub (continuous_const.mul ((((hQst1.fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).comp e2C.continuous))
  have hlhs_cont : Continuous (partialDeriv 0 (conformalSymGradScalar D')) :=
    (ContDiff.partialDeriv
      (contDiff_conformalSymGradPsi_and_scalar (m := 1) hγ hγ1 hD'_cd hD'_cs hD'_Htop).2
      (m := 0) (by norm_num) 0).continuous
  obtain ⟨H', hD'_H'⟩ := exists_holderWith_of_contDiff_one_compact hγ1
    (traceless2DCLM.contDiff.comp hD'_cd) hD'_cs
  refine fun x hx ↦ (isClosed_eq hlhs_cont hrhs_cont).closure_subset_iff.mpr (fun y hy ↦ ?_)
    ((closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne').symm ▸ hx)
  change partialDeriv 0 (conformalSymGradScalar D') y = rhs y
  have hPp : partialDeriv 1 (fun u ↦ conformalPotentialP D' (e2C u)) =
      fun u ↦ conformalPotentialP Dst (e2C u) := by
    have h := conformalPotential_entry_partialDeriv hD'_cd hD'_cs 1 0 0
    rw [hpart1_D'] at h
    simpa only [conformalPotentialP_eq_neg_conv] using h
  have hQp : partialDeriv 1 (fun u ↦ conformalPotentialQ D' (e2C u)) =
      fun u ↦ conformalPotentialQ Dst (e2C u) := by
    have h := conformalPotential_entry_partialDeriv hD'_cd hD'_cs 1 0 1
    rw [hpart1_D'] at h
    simpa only [conformalPotentialQ_eq_neg_conv] using h
  have hball_eq : conformalSymGradScalar D' =ᶠ[𝓝 y] fun w ↦
      2 * partialDeriv 1 (fun u ↦ conformalPotentialP Dst (e2C u)) w -
        2 * partialDeriv 0 (fun u ↦ conformalPotentialQ Dst (e2C u)) w := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ ?_
    rw [conformalSymGradScalar_eq_of_apply_one_one_eq_zero hγ hγ1 hD'_cs hD'_H' (hD'_11 w hw)]
    have h1 : fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP D') z Complex.I) (e2C w) Complex.I =
        partialDeriv 1 (partialDeriv 1 (fun u ↦ conformalPotentialP D' (e2C u))) w := by
      rw [show partialDeriv 1 (fun u ↦ conformalPotentialP D' (e2C u)) =
          fun u ↦ fderiv ℝ (conformalPotentialP D') (e2C u) Complex.I from
          funext (partialDeriv_one_comp_e2C _),
        partialDeriv_one_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP D') z Complex.I)]
    have h2 : fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ D') z Complex.I) (e2C w) 1 =
        partialDeriv 0 (partialDeriv 1 (fun u ↦ conformalPotentialQ D' (e2C u))) w := by
      rw [show partialDeriv 1 (fun u ↦ conformalPotentialQ D' (e2C u)) =
          fun u ↦ fderiv ℝ (conformalPotentialQ D') (e2C u) Complex.I from
          funext (partialDeriv_one_comp_e2C _),
        partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ D') z Complex.I)]
    rw [h1, h2, hPp, hQp]
  rw [partialDeriv_congr_nhds 0 hball_eq]
  have hP1d : DifferentiableAt ℝ (partialDeriv 1 (fun u ↦ conformalPotentialP Dst (e2C u))) y :=
    (ContDiff.partialDeriv (hPst1.comp e2C.toContinuousLinearMap.contDiff) (m := 1)
      (by norm_num) 1).differentiable one_ne_zero y
  have hQ0d : DifferentiableAt ℝ (partialDeriv 0 (fun u ↦ conformalPotentialQ Dst (e2C u))) y :=
    (ContDiff.partialDeriv (hQst1.comp e2C.toContinuousLinearMap.contDiff) (m := 1)
      (by norm_num) 0).differentiable one_ne_zero y
  rw [partialDeriv_sub 0 (hP1d.const_mul 2) (hQ0d.const_mul 2),
    partialDeriv_const_mul 0 2 hP1d, partialDeriv_const_mul 0 2 hQ0d,
    show partialDeriv 1 (fun u ↦ conformalPotentialP Dst (e2C u)) =
      fun u ↦ fderiv ℝ (conformalPotentialP Dst) (e2C u) Complex.I from
      funext (partialDeriv_one_comp_e2C _),
    show partialDeriv 0 (fun u ↦ conformalPotentialQ Dst (e2C u)) =
      fun u ↦ fderiv ℝ (conformalPotentialQ Dst) (e2C u) 1 from
      funext (partialDeriv_zero_comp_e2C _),
    partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialP Dst) z Complex.I),
    partialDeriv_zero_comp_e2C (fun z ↦ fderiv ℝ (conformalPotentialQ Dst) z 1)]

/-- Derivative-trading Hölder estimates on `closedBall 0 R` (`0 < R`, `0 < γ < 1`): when
`D` is `C^{t+s+1}` with `traceless2D ∘ D` supported in `closedBall 0 R`, globally `γ`-Hölder
`(t + s + 1)`-th derivative of `traceless2D ∘ D`, and `D x 1 1 = 0` on `closedBall 0 R`, the
`C^{0,γ}` norms of `∂₁^s (conformalSymGradScalar D)` and `∂₀^{t+1} ∂₁^s (conformalSymGradScalar D)`
on `closedBall 0 R` are controlled uniformly by `∂₁^s D` and `∂₀^t ∂₁^{s+1} D` respectively, with a
constant depending only on `γ` and `R`. -/
theorem exists_conformalSymGradScalar_deriv_trade_bounds {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ {s t : ℕ} {D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
      {H_top H₀ M₀ H₁ M₁ : ℝ≥0},
      ContDiff ℝ ((t + s + 1 : ℕ) : WithTop ℕ∞) D →
      Function.support (fun x ↦ traceless2D (D x)) ⊆ closedBall 0 R →
      HolderWith H_top γ (iteratedFDeriv ℝ (t + s + 1) (fun x ↦ traceless2D (D x))) →
      (∀ x ∈ closedBall 0 R, D x 1 1 = 0) →
      HolderWith H₀ γ ((partialDeriv 1)^[s] D) →
      (∀ x, ‖((partialDeriv 1)^[s] D) x‖ ≤ M₀) →
      HolderWith H₁ γ ((partialDeriv 0)^[t] ((partialDeriv 1)^[s + 1] D)) →
      (∀ x, ‖((partialDeriv 0)^[t] ((partialDeriv 1)^[s + 1] D)) x‖ ≤ M₁) →
      (∀ x ∈ closedBall 0 R, |(partialDeriv 1)^[s] (conformalSymGradScalar D) x| ≤ C * (H₀ + M₀)) ∧
      HolderOnWith (C * (H₀ + M₀)) γ ((partialDeriv 1)^[s] (conformalSymGradScalar D))
        (closedBall 0 R) ∧
      (∀ x ∈ closedBall 0 R,
        |(partialDeriv 0)^[t + 1] ((partialDeriv 1)^[s] (conformalSymGradScalar D)) x| ≤
          C * (H₁ + M₁)) ∧
      HolderOnWith (C * (H₁ + M₁)) γ
        ((partialDeriv 0)^[t + 1] ((partialDeriv 1)^[s] (conformalSymGradScalar D)))
        (closedBall 0 R) := by
  obtain ⟨Cb, hCb⟩ := exists_conformalSymGrad_bounds hγ hγ1 hR.le
  obtain ⟨Cs, hCs⟩ :=
    exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
      hγ hγ1 0 hR.le hR.le
  refine ⟨max Cb (4 * Cs), fun {s t D H_top H₀ M₀ H₁ M₁} hD hs hHtop h11 hH₀ hM₀ hH₁ hM₁ ↦ ?_⟩
  let Ds := (partialDeriv 1)^[s] D
  let D' := (partialDeriv 0)^[t] Ds
  let Dst := (partialDeriv 0)^[t] ((partialDeriv 1)^[s + 1] D)
  have hD_cs : HasCompactSupport (fun x ↦ traceless2D (D x)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hs
  have hD_re : ContDiff ℝ (((t + 1) + s : ℕ) : WithTop ℕ∞) D := by
    rwa [show (t + 1) + s = t + s + 1 by omega]
  have hH_re : HolderWith H_top γ (iteratedFDeriv ℝ ((t + 1) + s) (fun x ↦ traceless2D (D x))) := by
    rwa [show (t + 1) + s = t + s + 1 by omega]
  obtain ⟨hDs_cd, hDs_supp, hDs_Htop⟩ := iterate_partialDeriv_traceless_props hD_re hs hH_re 1
  have hDs_cs : HasCompactSupport (fun x ↦ traceless2D (Ds x)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hDs_supp
  have hDs_re : ContDiff ℝ ((1 + t : ℕ) : WithTop ℕ∞) Ds := by rwa [show 1 + t = t + 1 by omega]
  have hDs_Hre : HolderWith H_top γ (iteratedFDeriv ℝ (1 + t) (fun x ↦ traceless2D (Ds x))) := by
    rwa [show 1 + t = t + 1 by omega]
  obtain ⟨hD'_cd, hD'_supp, hD'_Htop⟩ :=
    iterate_partialDeriv_traceless_props hDs_re hDs_supp hDs_Hre 0
  have hD'_cs : HasCompactSupport (fun x ↦ traceless2D (D' x)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hD'_supp
  have hcomm_s : (partialDeriv 1)^[s] (conformalSymGradScalar D) = conformalSymGradScalar Ds :=
    iterate_partialDeriv_conformalSymGradScalar hγ hγ1 hD_re hD_cs hH_re 1
  have hcomm_t : (partialDeriv 0)^[t] (conformalSymGradScalar Ds) = conformalSymGradScalar D' :=
    iterate_partialDeriv_conformalSymGradScalar hγ hγ1 hDs_re hDs_cs hDs_Hre 0
  have hH₀_tr : HolderWith H₀ γ (fun x ↦ traceless2D (Ds x)) :=
    holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
      rw [dist_eq_norm, ← traceless2D_sub]
      exact (norm_traceless2D_le _).trans (by rw [← dist_eq_norm]; exact hH₀.dist_le x y)
  have hB1 := hCb hDs_supp hH₀_tr (fun x ↦ (norm_traceless2D_le _).trans (hM₀ x)) hH₀ hM₀
  have hpart1_D' : partialDeriv 1 D' = Dst := by
    simpa [D', Dst, Ds, Function.iterate_succ_apply'] using iterate_partialDeriv_comm hDs_cd 0 1
  have hDst_supp : Function.support (fun x ↦ traceless2D (Dst x)) ⊆ closedBall 0 R := by
    rw [← hpart1_D']
    have heq : (fun x ↦ traceless2D (partialDeriv 1 D' x)) =
        partialDeriv 1 (fun y ↦ traceless2D (D' y)) := funext fun x ↦
      (partialDeriv_comp_clm traceless2DCLM 1 (hD'_cd.differentiable one_ne_zero x)).symm
    rw [heq]; exact support_partialDeriv_subset_closed isClosed_closedBall hD'_supp 1
  have hD'_11 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, D' x 1 1 = 0 :=
    iterate_partialDeriv_apply_one_one_zero (hDs_cd.of_le (by exact_mod_cast Nat.le_succ t))
      (iterate_partialDeriv_apply_one_one_zero
        (hD.of_le (by exact_mod_cast show s ≤ t + s + 1 by omega))
        (fun x hx ↦ h11 x (ball_subset_closedBall hx)) 1) 0
  have hH₁_tr : HolderWith H₁ γ (fun x ↦ traceless2D (Dst x)) :=
    holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
      rw [dist_eq_norm, ← traceless2D_sub]
      exact (norm_traceless2D_le _).trans (by rw [← dist_eq_norm]; exact hH₁.dist_le x y)
  have hPst := conformalPotential_schauder 0 0 hCs hDst_supp hH₁_tr
    fun x ↦ (norm_traceless2D_le _).trans (hM₁ x)
  have hQst := conformalPotential_schauder 0 1 hCs hDst_supp hH₁_tr
    fun x ↦ (norm_traceless2D_le _).trans (hM₁ x)
  rw [← conformalPotentialP_eq_neg_conv] at hPst; rw [← conformalPotentialQ_eq_neg_conv] at hQst
  let rhs : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP Dst) z Complex.I) (e2C x) 1 -
      2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ Dst) z 1) (e2C x) 1
  have heq_closed : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      (partialDeriv 0)^[t + 1] ((partialDeriv 1)^[s] (conformalSymGradScalar D)) x = rhs x := by
    rw [hcomm_s, Function.iterate_succ_apply', hcomm_t]
    exact partialDeriv_zero_conformalSymGradScalar_eq_of_ball_one_one_zero hγ hγ1 hR hD'_cd hD'_cs
      hD'_Htop hpart1_D' hD'_11 hPst.1 hQst.1
  have hPbd := norm_and_holderOnWith_fderiv_fderiv_apply hPst.1 Complex.norm_I norm_one
    hPst.2.1 hPst.2.2.1
  have hQbd := norm_and_holderOnWith_fderiv_fderiv_apply hQst.1 norm_one norm_one
    hQst.2.1 hQst.2.2.1
  have hCb_le : Cb ≤ max Cb (4 * Cs) := le_max_left _ _
  refine ⟨fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [hcomm_s]; exact (hB1.2.2.2.2.2.1 x hx).trans (by gcongr)
  · rw [hcomm_s]; exact hB1.2.2.2.2.2.2.mono_const (by gcongr)
  · rw [heq_closed x hx]
    have h1 := hPbd.1 x hx; have h2 := hQbd.1 x hx
    push_cast at h1 h2
    have hle : |rhs x| ≤ 4 * (Cs : ℝ) * (H₁ + M₁) := by
      simp only [rhs]
      have ha : |2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP Dst) z Complex.I) (e2C x) 1| ≤
          2 * ((Cs : ℝ) * (H₁ + M₁)) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; linarith
      have hb : |2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ Dst) z 1) (e2C x) 1| ≤
          2 * ((Cs : ℝ) * (H₁ + M₁)) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; linarith
      linarith [abs_sub
        (2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialP Dst) z Complex.I) (e2C x) 1)
        (2 * fderiv ℝ (fun z ↦ fderiv ℝ (conformalPotentialQ Dst) z 1) (e2C x) 1)]
    exact hle.trans (by
      have h4 : (4 * Cs : ℝ) ≤ max (Cb : ℝ) (4 * Cs) := le_max_right _ _
      push_cast; nlinarith [H₁.coe_nonneg, M₁.coe_nonneg])
  · have hrhs_H : HolderOnWith (max Cb (4 * Cs) * (H₁ + M₁)) γ rhs (closedBall 0 R) :=
      ((holderOnWith_const_mul 2 hPbd.2).sub (holderOnWith_const_mul 2 hQbd.2)).mono_const (by
        rw [← NNReal.coe_le_coe]; push_cast; norm_num
        have h4 : (4 * Cs : ℝ) ≤ max (Cb : ℝ) (4 * Cs) := le_max_right _ _
        nlinarith [Cs.coe_nonneg, H₁.coe_nonneg, M₁.coe_nonneg])
    exact HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [heq_closed x hx, heq_closed y hy]; exact hrhs_H.dist_le hx hy

end DerivativeTrade

end TauCeti.PDE
