/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesWeak
public import PaperLib.Analysis.StokesOseenExterior.SobolevBridge

import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Interior Quantitative $H^2 \times H^1$ Regularity for the Inhomogeneous Stokes System

This module proves quantitative interior $H^2 \times H^1$ regularity on concentric balls for weak
solutions of the inhomogeneous-divergence Stokes system $-\Delta u + \nabla p = f$,
$\mathrm{div}\, u = h$:

1. **Smooth cutoff localization**: localizes a weak Stokes solution on $B(x_0, 2r)$ to the whole
   space $\mathbb{R}^3$ via a smooth radial bump $\eta \equiv 1$ on $B(x_0, r)$.
2. **Difference quotients with Bogovskii divergence correction**: applies coordinate difference
   quotients corrected by a Bogovskii operator on $B(x_0, 7r/4)$ to cancel the pressure and yield
   the quantitative interior ball regularity theorem `exists_interior_stokes_h2_ball`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 3: Cutoff Localization of Weak Stokes Solutions to `ℝ³` -/

section CutoffLocalization

private lemma integral_restrict_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))), g x =
      ∫ x, g x := by rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_restrict_top_iff {P : EuclideanSpace ℝ (Fin 3) → Prop} :
    (∀ᵐ x ∂volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))), P x) ↔
      ∀ᵐ x ∂volume, P x := by rw [Opens.coe_top, Measure.restrict_univ]

private lemma basisFun_eq_single (j : Fin 3) :
    EuclideanSpace.basisFun (Fin 3) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, eq_comm]

private def laplacianSmooth (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ ⟪∇ η y, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ) x
    (EuclideanSpace.basisFun (Fin 3) ℝ i)

private lemma contDiff_laplacianSmooth {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (laplacianSmooth η) := by
  have hg : ContDiff ℝ ∞ (∇ η) := (InnerProductSpace.toDual ℝ _).symm.contDiff.comp
    (hη.fderiv_right (m := ∞) (by simp))
  exact ContDiff.sum fun i _ ↦
    ((ContDiff.inner ℝ hg contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma hasCompactSupport_laplacianSmooth {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hηc : HasCompactSupport η) : HasCompactSupport (laplacianSmooth η) :=
  hηc.mono' fun x hx ↦ by_contra fun hnx ↦ hx <| Finset.sum_eq_zero fun i _ ↦ by
    have h0 : (fun y ↦ ⟪∇ η y, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnx] with y hy
      simp [gradient_of_notMem_tsupport hy]
    rw [h0.fderiv_eq]; change fderiv ℝ (fun _ ↦ (0 : ℝ)) x _ = 0; simp

private lemma setIntegral_value_inner_grad_cutoff_eq {U : Opens (EuclideanSpace ℝ (Fin 3))}
    (w : W1p volume U 2) {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ x in (U : Set _), W1p.value w x * ⟪∇ η x, ∇ (φ : _ → ℝ) x⟫_ℝ =
      (-∫ x in (U : Set _), (φ : _ → ℝ) x * ⟪W1p.gradient w x, ∇ η x⟫_ℝ) -
      ∫ x in (U : Set _), W1p.value w x * laplacianSmooth η x * (φ : _ → ℝ) x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hgradη : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hη.fderiv_right (m := ∞) (by simp))
  have hηi_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) := fun i ↦
    ContDiff.inner ℝ hgradη contDiff_const
  have hψ : ∀ i : Fin 3, ∃ ψ : 𝓓(U, ℝ),
      (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦ (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ := fun i ↦ by
    have hcs : HasCompactSupport (fun x ↦ (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ) :=
      hηc.mono' fun x hx ↦ by_contra fun hnx ↦ hx (by simp [gradient_of_notMem_tsupport hnx])
    have hts : tsupport (fun x ↦ (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ) ⊆ U :=
      (closure_minimal (s := Function.support (fun x ↦ (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ))
        (fun _ hx ↦ by_contra fun hnx ↦ hx (by simp [gradient_of_notMem_tsupport hnx]))
        (isClosed_tsupport η)).trans hηs
    exact ⟨⟨_, φ.contDiff.mul (hηi_cd i), hcs, hts⟩, rfl⟩
  choose ψ hψ using hψ
  have hibp : ∀ i : Fin 3,
      ∫ x in (U : Set _), W1p.value w x *
          (⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ +
           (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) =
      -∫ x in (U : Set _), (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ * ⟪W1p.gradient w x, b i⟫_ℝ := fun i ↦ by
    have hweak := ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
      (b i)).integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)
    have hφd : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      φ.contDiff.differentiable (by simp)
    have hηid : Differentiable ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) := (hηi_cd i).differentiable (by simp)
    have hL : ∫ x, lineDeriv ℝ ((ψ i : _ → ℝ)) x (b i) • W1p.value w x =
        ∫ x in (U : Set _), W1p.value w x *
          (⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ +
           (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set _)) fun x hxU ↦ by
        rw [lineDeriv_of_notMem_tsupport (fun hx ↦ hxU ((ψ i).tsupport_subset hx)), zero_smul]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hψ i, ((hφd x).fun_mul (hηid x)).lineDeriv_eq_fderiv, fderiv_fun_mul (hφd x) (hηid x)]
      simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left]; ring
    have hR : ∫ x, (ψ i : _ → ℝ) x • innerSL ℝ (W1p.gradient w x) (b i) =
        ∫ x in (U : Set _), (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ * ⟪W1p.gradient w x, b i⟫_ℝ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set _)) fun x hxU ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxU ((ψ i).tsupport_subset hx)), zero_smul]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hψ i]; simp only [smul_eq_mul, innerSL_apply_apply])
    rw [← hL, ← hR]; exact hweak
  have hintA : ∀ i : Fin 3, Integrable (fun x ↦ W1p.value w x *
      (⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ)) (volume.restrict (U : Set _)) := fun i ↦ by
    have hbd : MemLp (fun x ↦ ⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ) 2
        (volume.restrict (U : Set _)) := by
      have hcd : Continuous (fun x ↦ ⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ) :=
        ((ContDiff.continuous_gradient φ.contDiff (by simp)).inner continuous_const).mul
          ((hηi_cd i).continuous)
      have hcs : HasCompactSupport (fun x ↦ ⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ) :=
        hηc.mono' fun x hx ↦ by_contra fun hnx ↦ hx (by simp [gradient_of_notMem_tsupport hnx])
      exact (hcd.memLp_of_hasCompactSupport hcs).restrict _
    exact (Lp.memLp (W1p.value w)).integrable_mul hbd
  have hintB : ∀ i : Fin 3, Integrable (fun x ↦ W1p.value w x *
      ((φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)))
      (volume.restrict (U : Set _)) := fun i ↦ by
    have hbd : MemLp (fun x ↦ (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) 2
        (volume.restrict (U : Set _)) := by
      have hcd : Continuous (fun x ↦ (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) :=
        φ.continuous.mul
          (((hηi_cd i).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
      have hcs : HasCompactSupport (fun x ↦ (φ : _ → ℝ) x *
          fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) :=
        φ.hasCompactSupport.mul_right
      exact (hcd.memLp_of_hasCompactSupport hcs).restrict _
    exact (Lp.memLp (W1p.value w)).integrable_mul hbd
  have hintC : ∀ i : Fin 3, Integrable (fun x ↦ (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ *
      ⟪W1p.gradient w x, b i⟫_ℝ) (volume.restrict (U : Set _)) := fun i ↦ by
    have hbd : MemLp (fun x ↦ (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ) 2
        (volume.restrict (U : Set _)) :=
      ((φ.continuous.mul (hηi_cd i).continuous).memLp_of_hasCompactSupport
        φ.hasCompactSupport.mul_right).restrict _
    exact hbd.integrable_mul ((Lp.memLp (W1p.gradient w)).inner_const (b i))
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hibp i
  have hLsum : ∑ i : Fin 3, ∫ x in (U : Set _), W1p.value w x *
        (⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ +
         (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) =
      (∫ x in (U : Set _), W1p.value w x * ⟪∇ η x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
      ∫ x in (U : Set _), W1p.value w x * laplacianSmooth η x * (φ : _ → ℝ) x := by
    have h1 : ∀ i : Fin 3, ∫ x in (U : Set _), W1p.value w x *
          (⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ +
           (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) =
        (∫ x in (U : Set _), W1p.value w x * (⟪∇ (φ : _ → ℝ) x, b i⟫_ℝ * ⟪∇ η x, b i⟫_ℝ)) +
        ∫ x in (U : Set _), W1p.value w x *
          ((φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪∇ η y, b i⟫_ℝ) x (b i)) := fun i ↦ by
      rw [← integral_add (hintA i) (hintB i)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_add ..)
    simp_rw [h1, Finset.sum_add_distrib]
    rw [← integral_finsetSum _ (fun i _ ↦ hintA i), ← integral_finsetSum _ (fun i _ ↦ hintB i)]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, ← b.sum_inner_mul_inner (∇ η x) (∇ (φ : _ → ℝ) x)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i), mul_comm]
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [laplacianSmooth]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hRsum : ∑ i : Fin 3, -∫ x in (U : Set _), (φ : _ → ℝ) x * ⟪∇ η x, b i⟫_ℝ *
        ⟪W1p.gradient w x, b i⟫_ℝ =
      -∫ x in (U : Set _), (φ : _ → ℝ) x * ⟪W1p.gradient w x, ∇ η x⟫_ℝ := by
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hintC i)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← b.sum_inner_mul_inner (W1p.gradient w x) (∇ η x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i)]; ring
  rw [hLsum, hRsum] at hsum
  linarith

/-- Rewrite the `⊤`-side inner products of a localized Stokes test identity as `U`-integrals. -/
private lemma localize_momentum_top_integrals {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (j : Fin 3)
    {fj p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    {uj : W1p volume U 2}
    {uTopj : W1p volume ⊤ 2}
    {pTop fTopj : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))}
    (hu_grad : (W1p.gradient uTopj : _ → _) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (U : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (fun x ↦ η x • W1p.gradient uj x + W1p.value uj x • ∇ η x))
    (hp_ae : (pTop : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦ η x * (p : _ → ℝ) x))
    (hf_ae : (fTopj : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦
        η x * (fj : _ → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ -
        W1p.value uj x * laplacianSmooth η x +
        ⟪∇ η x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ * (p : _ → ℝ) x))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ⟪W1p.gradient uTopj, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ =
      ∫ x in (U : Set _), (η x * ⟪W1p.gradient uj x, ∇ (φ : _ → ℝ) x⟫_ℝ +
        W1p.value uj x * ⟪∇ η x, ∇ (φ : _ → ℝ) x⟫_ℝ) ∧
    ⟪pTop, w1pPartialDerivL (Ω := ⊤) j (W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ =
      ∫ x in (U : Set _), η x * (p : _ → ℝ) x *
        ⟪∇ (φ : _ → ℝ) x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ ∧
    ⟪fTopj, W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ =
      ∫ x in (U : Set _), (η x * (fj : _ → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ -
        W1p.value uj x * laplacianSmooth η x +
        ⟪∇ η x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ * (p : _ → ℝ) x) *
        (φ : _ → ℝ) x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hU_m := U.isOpen.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · rw [L2.inner_def, integral_restrict_top]
    have h1 : (fun x ↦ ⟪W1p.gradient uTopj x,
        W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x⟫_ℝ) =ᵐ[volume]
        (U : Set _).indicator (fun x ↦ η x * ⟪W1p.gradient uj x, ∇ (φ : _ → ℝ) x⟫_ℝ +
          W1p.value uj x * ⟪∇ η x, ∇ (φ : _ → ℝ) x⟫_ℝ) := by
      have hg1 := ae_restrict_top_iff.mp hu_grad
      have hg2 := ae_restrict_top_iff.mp (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
      filter_upwards [hg1, hg2] with x h1 h2
      rw [W1p.gradient_ofTestFunctionₗ, h1, h2]
      by_cases hxU : x ∈ (U : Set _)
      · rw [indicator_of_mem hxU, indicator_of_mem hxU, inner_add_left, inner_smul_left,
          inner_smul_left]; simp
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_left]
    rw [integral_congr_ae h1, integral_indicator hU_m]
  · rw [inner_lp_eq_setIntegral_real, integral_restrict_top]
    have h1 : (fun x ↦ (pTop : _ → ℝ) x *
        (w1pPartialDerivL (Ω := ⊤) j (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : _ → ℝ) x) =ᵐ[volume]
        (U : Set _).indicator (fun x ↦ η x * (p : _ → ℝ) x * ⟪∇ (φ : _ → ℝ) x, b j⟫_ℝ) := by
      have he := ae_restrict_top_iff.mp hp_ae
      have hd := ae_restrict_top_iff.mp
        (w1pPartialDerivL_apply_ae (Ω := ⊤) j (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
      have hg := ae_restrict_top_iff.mp (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
      filter_upwards [he, hd, hg] with x h1 h2 h3
      rw [h1, h2, ← basisFun_eq_single j, W1p.gradient_ofTestFunctionₗ, h3]
      by_cases hxU : x ∈ (U : Set _)
      · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, zero_mul]
    rw [integral_congr_ae h1, integral_indicator hU_m]
  · rw [inner_lp_eq_setIntegral_real, integral_restrict_top]
    have h1 : (fun x ↦ (fTopj : _ → ℝ) x *
        (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : _ → ℝ) x) =ᵐ[volume]
        (U : Set _).indicator (fun x ↦ (η x * (fj : _ → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ -
          W1p.value uj x * laplacianSmooth η x + ⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x) *
          (φ : _ → ℝ) x) := by
      have he := ae_restrict_top_iff.mp hf_ae
      have hv := ae_restrict_top_iff.mp (testFunctionLp_apply_ae (mu := volume) 2 φ)
      filter_upwards [he, hv] with x h1 h2
      rw [h1, W1p.value_ofTestFunctionₗ, h2]
      by_cases hxU : x ∈ (U : Set _)
      · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, zero_mul]
    rw [integral_congr_ae h1, integral_indicator hU_m]

/-- Pointwise-localized weak momentum equation for a single component `j` on `⊤ = ℝ³`. -/
private lemma localize_weakStokes_momentum_eq {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    (j : Fin 3)
    {fj p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    {uj : W1p volume U 2}
    {uTopj : W1p volume ⊤ 2}
    {pTop fTopj : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))}
    (hu_grad : (W1p.gradient uTopj : _ → _) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (U : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (fun x ↦ η x • W1p.gradient uj x + W1p.value uj x • ∇ η x))
    (hp_ae : (pTop : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦ η x * (p : _ → ℝ) x))
    (hf_ae : (fTopj : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦
        η x * (fj : _ → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ -
        W1p.value uj x * laplacianSmooth η x +
        ⟪∇ η x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ * (p : _ → ℝ) x))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (htest : ⟪W1p.gradient uj, W1p.gradient (W1p.ofTestFunctionₗ volume U 2
        ⟨fun x ↦ η x * (φ : _ → ℝ) x, hη.mul φ.contDiff, hηc.mul_right,
          (tsupport_mul_subset_left (f := η) (g := φ)).trans hηs⟩)⟫_ℝ -
      ⟪p, w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2
        ⟨fun x ↦ η x * (φ : _ → ℝ) x, hη.mul φ.contDiff, hηc.mul_right,
          (tsupport_mul_subset_left (f := η) (g := φ)).trans hηs⟩)⟫_ℝ =
      ⟪fj, W1p.value (W1p.ofTestFunctionₗ volume U 2
        ⟨fun x ↦ η x * (φ : _ → ℝ) x, hη.mul φ.contDiff, hηc.mul_right,
          (tsupport_mul_subset_left (f := η) (g := φ)).trans hηs⟩)⟫_ℝ) :
    ⟪W1p.gradient uTopj, W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ -
      ⟪pTop, w1pPartialDerivL (Ω := ⊤) j (W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ =
      ⟪fTopj, W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨hLgrad, hLp, hRf⟩ := localize_momentum_top_integrals j hu_grad hp_ae hf_ae φ
  have hgradη : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hη.fderiv_right (m := ∞) (by simp))
  have hηj_cd : ContDiff ℝ ∞ (fun x ↦ ⟪∇ η x, b j⟫_ℝ) := ContDiff.inner ℝ hgradη contDiff_const
  let ηφ : 𝓓(U, ℝ) := ⟨fun x ↦ η x * (φ : _ → ℝ) x, hη.mul φ.contDiff, hηc.mul_right,
    (tsupport_mul_subset_left (f := η) (g := φ)).trans hηs⟩
  have hgrad_ηφ : ∀ x, ∇ (ηφ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
      η x • ∇ (φ : _ → ℝ) x + (φ : _ → ℝ) x • ∇ η x := fun x ↦ by
    have h1 : (ηφ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun y ↦ η y * (φ : _ → ℝ) y := rfl
    rw [h1]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    ext v
    have hηd := (hη.differentiable (by simp)) x
    have hφd := (φ.contDiff.differentiable (by simp)) x
    simp only [InnerProductSpace.toDual_apply_apply, map_add, map_smul,
      add_apply, smul_apply, inner_gradient_left, fderiv_fun_mul hηd hφd, smul_eq_mul]
  have h1_t : ⟪W1p.gradient uj, W1p.gradient (W1p.ofTestFunctionₗ volume U 2 ηφ)⟫_ℝ =
      ∫ x in (U : Set _), (η x * ⟪W1p.gradient uj x, ∇ (φ : _ → ℝ) x⟫_ℝ +
        (φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ηφ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, hgrad_ηφ x, inner_add_right, inner_smul_right,
      inner_smul_right]
  have h2_t : ⟪p, w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 ηφ)⟫_ℝ =
      ∫ x in (U : Set _), (η x * (p : _ → ℝ) x * ⟪∇ (φ : _ → ℝ) x, b j⟫_ℝ +
        (φ : _ → ℝ) x * (p : _ → ℝ) x * ⟪∇ η x, b j⟫_ℝ) := by
    rw [inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 ηφ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 ηφ] with x hx1 hx2
    rw [hx1, ← basisFun_eq_single j, W1p.gradient_ofTestFunctionₗ, hx2, hgrad_ηφ x,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; ring
  have h3_t : ⟪fj, W1p.value (W1p.ofTestFunctionₗ volume U 2 ηφ)⟫_ℝ =
      ∫ x in (U : Set _), η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x := by
    rw [inner_lp_eq_setIntegral_real]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 ηφ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
    change (fj : _ → ℝ) x * (η x * (φ : _ → ℝ) x) = _; ring
  have htest_exp :
      (∫ x in (U : Set _), (η x * ⟪W1p.gradient uj x, ∇ (φ : _ → ℝ) x⟫_ℝ +
        (φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ)) -
      (∫ x in (U : Set _), (η x * (p : _ → ℝ) x * ⟪∇ (φ : _ → ℝ) x, b j⟫_ℝ +
        (φ : _ → ℝ) x * (p : _ → ℝ) x * ⟪∇ η x, b j⟫_ℝ)) =
      ∫ x in (U : Set _), η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x := by
    rw [← h1_t, ← h2_t, ← h3_t]; exact htest
  have hibp := setIntegral_value_inner_grad_cutoff_eq uj hη hηc hηs φ
  have hI1 : Integrable (fun x ↦ η x * ⟪W1p.gradient uj x, ∇ (φ : _ → ℝ) x⟫_ℝ)
      (volume.restrict (U : Set _)) := by
    have hm : MemLp (fun x ↦ η x • ∇ (φ : _ → ℝ) x) 2 (volume.restrict (U : Set _)) :=
      ((hη.continuous.smul
        (ContDiff.continuous_gradient φ.contDiff (by simp))).memLp_of_hasCompactSupport
          hηc.smul_right).restrict _
    exact ((Lp.memLp (W1p.gradient uj)).integrable_inner hm).congr
      (Eventually.of_forall fun x ↦ by simp [inner_smul_right])
  have hI2 : Integrable (fun x ↦ W1p.value uj x * ⟪∇ η x, ∇ (φ : _ → ℝ) x⟫_ℝ)
      (volume.restrict (U : Set _)) :=
    (Lp.memLp (W1p.value uj)).integrable_mul
      (((hgradη.continuous.inner
        (ContDiff.continuous_gradient φ.contDiff (by simp))).memLp_of_hasCompactSupport (p := 2)
          (hηc.mono' fun x hx ↦ by_contra fun hnx ↦
          hx (by simp [gradient_of_notMem_tsupport hnx]))).restrict _)
  have hI3 : Integrable (fun x ↦ (φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ)
      (volume.restrict (U : Set _)) := by
    have hm : MemLp (fun x ↦ (φ : _ → ℝ) x • ∇ η x) 2 (volume.restrict (U : Set _)) :=
      ((φ.continuous.smul hgradη.continuous).memLp_of_hasCompactSupport
        φ.hasCompactSupport.smul_right).restrict _
    exact ((Lp.memLp (W1p.gradient uj)).integrable_inner hm).congr
      (Eventually.of_forall fun x ↦ by simp [inner_smul_right])
  have hI4 : Integrable (fun x ↦ W1p.value uj x * laplacianSmooth η x * (φ : _ → ℝ) x)
      (volume.restrict (U : Set _)) :=
    ((Lp.memLp (W1p.value uj)).integrable_mul
      ((((contDiff_laplacianSmooth hη).continuous.mul φ.continuous).memLp_of_hasCompactSupport
        (p := 2) (hasCompactSupport_laplacianSmooth hηc).mul_right).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hI5 : Integrable (fun x ↦ η x * (p : _ → ℝ) x * ⟪∇ (φ : _ → ℝ) x, b j⟫_ℝ)
      (volume.restrict (U : Set _)) := by
    have hcont : Continuous (fun x ↦ η x * ⟪∇ (φ : _ → ℝ) x, b j⟫_ℝ) :=
      hη.continuous.mul ((ContDiff.continuous_gradient φ.contDiff (by simp)).inner continuous_const)
    exact ((Lp.memLp p).integrable_mul
      ((hcont.memLp_of_hasCompactSupport (p := 2) hηc.mul_right).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hI6 : Integrable (fun x ↦ (φ : _ → ℝ) x * (p : _ → ℝ) x * ⟪∇ η x, b j⟫_ℝ)
      (volume.restrict (U : Set _)) :=
    ((Lp.memLp p).integrable_mul
      (((φ.continuous.mul hηj_cd.continuous).memLp_of_hasCompactSupport (p := 2)
        φ.hasCompactSupport.mul_right).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hI7 : Integrable (fun x ↦ η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x)
      (volume.restrict (U : Set _)) :=
    ((Lp.memLp fj).integrable_mul
      (((hη.continuous.mul φ.continuous).memLp_of_hasCompactSupport (p := 2)
        hηc.mul_right).restrict _)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  rw [hLgrad, hLp, hRf, integral_add hI1 hI2, hibp]
  rw [integral_add hI1 hI3, integral_add hI5 hI6] at htest_exp
  have hRf_exp : ∫ x in (U : Set _), (η x * (fj : _ → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ -
        W1p.value uj x * laplacianSmooth η x + ⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x) *
        (φ : _ → ℝ) x =
      (∫ x in (U : Set _), η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x) -
      2 * (∫ x in (U : Set _), (φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ) -
      (∫ x in (U : Set _), W1p.value uj x * laplacianSmooth η x * (φ : _ → ℝ) x) +
      (∫ x in (U : Set _), (φ : _ → ℝ) x * (p : _ → ℝ) x * ⟪∇ η x, b j⟫_ℝ) := by
    have hsplit : ∫ x in (U : Set _), (η x * (fj : _ → ℝ) x - 2 * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ -
          W1p.value uj x * laplacianSmooth η x + ⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x) *
          (φ : _ → ℝ) x =
        ∫ x in (U : Set _), (((η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x -
          2 * ((φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ)) -
          W1p.value uj x * laplacianSmooth η x * (φ : _ → ℝ) x) +
          (φ : _ → ℝ) x * (p : _ → ℝ) x * ⟪∇ η x, b j⟫_ℝ) :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hI73 : Integrable (fun x ↦ η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x -
        2 * ((φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ)) (volume.restrict (U : Set _)) :=
      hI7.sub (hI3.const_mul 2)
    have hI734 : Integrable (fun x ↦ (η x * (fj : _ → ℝ) x * (φ : _ → ℝ) x -
        2 * ((φ : _ → ℝ) x * ⟪W1p.gradient uj x, ∇ η x⟫_ℝ)) -
        W1p.value uj x * laplacianSmooth η x * (φ : _ → ℝ) x) (volume.restrict (U : Set _)) :=
      hI73.sub hI4
    rw [hsplit, integral_add hI734 hI6, integral_sub hI73 hI4, integral_sub hI7 (hI3.const_mul 2),
      integral_const_mul]
  rw [hRf_exp]; linarith

/-- Divergence identity for localized `W1p` vector fields on `⊤`. -/
private lemma localize_weakStokes_div_eq {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {uTop : Fin 3 → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    {h₁ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    {h₂ : Fin 3 → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    (hs1 : ∑ j : Fin 3, w1pPartialDerivL (Ω := U) j (u j) = W1p.value h)
    (hLgrad_ae : ∀ j : Fin 3, (W1p.gradient (uTop j) : _ → _) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator
          (fun x ↦ η x • W1p.gradient (u j) x + W1p.value (u j) x • ∇ η x))
    (hRh_ae : (W1p.value h₁ : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦ η x • W1p.value h x))
    (hRu_ae : ∀ j : Fin 3, (W1p.value (h₂ j) : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator
          (fun x ↦ ⟪∇ η x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ • W1p.value (u j) x)) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := ⊤) j (uTop j) =
      W1p.value (h₁ + ∑ j : Fin 3, h₂ j) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hval_eq : W1p.value (h₁ + ∑ j : Fin 3, h₂ j) =
      W1p.value h₁ + ∑ j : Fin 3, W1p.value (h₂ j) := by
    simp only [← W1p.valueL_apply, map_add, map_sum]
  rw [hval_eq]
  apply Lp.ext
  let μU := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))
  have hU_div : ((∑ j : Fin 3, w1pPartialDerivL (Ω := U) j (u j) :
        Lp ℝ 2 μU) : _ → ℝ) =ᵐ[μU] W1p.value h := by rw [hs1]
  have hU_div_sum : (fun x ↦ ∑ j : Fin 3, ⟪W1p.gradient (u j) x, b j⟫_ℝ) =ᵐ[μU]
      W1p.value h := by
    filter_upwards [hU_div,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := U) j (u j)),
      ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := U) j (u j)] with x h1 h2 h3
    rw [← h1, h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h3 j, ← basisFun_eq_single j]
  have hU_div_top : ∀ᵐ x ∂volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
      x ∈ (U : Set (EuclideanSpace ℝ (Fin 3))) →
        ∑ j : Fin 3, ⟪W1p.gradient (u j) x, b j⟫_ℝ = W1p.value h x :=
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hU_div_sum)
  filter_upwards [
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := ⊤) j (uTop j)),
    ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := ⊤) j (uTop j),
    ae_all_iff.mpr hLgrad_ae,
    Lp.coeFn_add (W1p.value h₁) (∑ j : Fin 3, W1p.value (h₂ j)),
    hRh_ae,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ W1p.value (h₂ j)),
    ae_all_iff.mpr hRu_ae,
    hU_div_top] with x hLsum hLpart hLgrad hRadd hRh hRsum hRu hdivU
  rw [hLsum, hRadd, Pi.add_apply, hRh, hRsum]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin 3)))
  · have hL : ∑ j : Fin 3, (w1pPartialDerivL (Ω := ⊤) j (uTop j) : _ → ℝ) x =
        η x * (∑ j : Fin 3, ⟪W1p.gradient (u j) x, b j⟫_ℝ) +
        ∑ j : Fin 3, ⟪∇ η x, b j⟫_ℝ * W1p.value (u j) x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hLpart j, ← basisFun_eq_single j, hLgrad j, indicator_of_mem hxU, inner_add_left,
        inner_smul_left, inner_smul_left]
      simp only [conj_trivial, mul_comm]; rfl
    rw [hL, hdivU hxU, indicator_of_mem hxU, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hRu j, indicator_of_mem hxU, smul_eq_mul]
  · have hL0 : ∑ j : Fin 3, (w1pPartialDerivL (Ω := ⊤) j (uTop j) : _ → ℝ) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hLpart j, hLgrad j, indicator_of_notMem hxU, inner_zero_left]
    have hR0 : ∑ j : Fin 3, (W1p.value (h₂ j) : _ → ℝ) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hRu j, indicator_of_notMem hxU]
    rw [hL0, indicator_of_notMem hxU, hR0, add_zero]

/-- Support vanishing outside `tsupport η` for the localized divergence `hTop`. -/
private lemma localize_weakStokes_supp {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {h₁ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    {h₂ : Fin 3 → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    (hRh_ae : (W1p.value h₁ : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦ η x • W1p.value h x))
    (hRu_ae : ∀ j : Fin 3, (W1p.value (h₂ j) : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator
          (fun x ↦ ⟪∇ η x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ • W1p.value (u j) x)) :
    ∀ᵐ x ∂volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
      x ∉ tsupport η → W1p.value (h₁ + ∑ j : Fin 3, h₂ j) x = 0 := by
  have hval_eq : W1p.value (h₁ + ∑ j : Fin 3, h₂ j) =
      W1p.value h₁ + ∑ j : Fin 3, W1p.value (h₂ j) := by
    simp only [← W1p.valueL_apply, map_add, map_sum]
  rw [hval_eq]
  filter_upwards [Lp.coeFn_add (W1p.value h₁) (∑ j : Fin 3, W1p.value (h₂ j)),
    hRh_ae, Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ W1p.value (h₂ j)),
    ae_all_iff.mpr hRu_ae] with x hadd hh hsum hu hnx
  rw [hadd, Pi.add_apply, hh, hsum]
  have h0 : (U : Set _).indicator (fun y ↦ η y • W1p.value h y) x = 0 := by
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, image_eq_zero_of_notMem_tsupport hnx, zero_smul]
    · rw [indicator_of_notMem hxU]
  have h1 : ∑ j : Fin 3, (W1p.value (h₂ j) : _ → ℝ) x = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [hu j]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, gradient_of_notMem_tsupport hnx, inner_zero_left, zero_smul]
    · rw [indicator_of_notMem hxU]
  rw [h0, h1, add_zero]

/-- Smooth cutoff localization of a weak Stokes solution on `U` to the whole space `⊤ = ℝ³`. -/
private theorem exists_localize_weakStokes_top {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (U : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
        {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
        {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))},
        IsWeakStokesOn U f (W1p.value h) u p →
        ∃ (fTop : Fin 3 → Lp ℝ 2
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
              Set (EuclideanSpace ℝ (Fin 3)))))
          (hTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2)
          (uTop : Fin 3 → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2)
          (pTop : Lp ℝ 2
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
              Set (EuclideanSpace ℝ (Fin 3))))),
          IsWeakStokesOn (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) fTop (W1p.value hTop) uTop pTop ∧
          (∀ j : Fin 3,
            W1p.value (uTop j) =ᵐ[volume.restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
              (U : Set (EuclideanSpace ℝ (Fin 3))).indicator
                (fun x ↦ η x * W1p.value (u j) x)) ∧
          (∀ᵐ x ∂volume.restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
            x ∉ tsupport η → W1p.value hTop x = 0) ∧
          ‖W1p.gradient hTop‖ ≤ M * (‖h‖ + ∑ j : Fin 3, ‖u j‖) ∧
          ∀ j : Fin 3, ‖fTop j‖ ≤ M * (‖f j‖ + ‖u j‖ + ‖p‖) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨N₀, hN₀, hηN₀, hgηN₀⟩ := (hη.of_le (by simp)).exists_abs_le_and_norm_gradient_le hηc
  have hgradη : ContDiff ℝ ∞ (∇ η) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hη.fderiv_right (m := ∞) (by simp))
  have hηj_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ ⟪∇ η x, b j⟫_ℝ) := fun j ↦
    ContDiff.inner ℝ hgradη contDiff_const
  have hηj_cs : ∀ j : Fin 3, HasCompactSupport (fun x ↦ ⟪∇ η x, b j⟫_ℝ) := fun j ↦
    hηc.mono' fun x hx ↦ by_contra fun hnx ↦ hx (by simp [gradient_of_notMem_tsupport hnx])
  choose N₁ hN₁ hηjN₁ hgηjN₁ using fun j : Fin 3 ↦
    ((hηj_cd j).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hηj_cs j)
  obtain ⟨N₂, hN₂⟩ := (contDiff_laplacianSmooth hη).continuous.bounded_above_of_compact_support
    (hasCompactSupport_laplacianSmooth hηc)
  have hN₂_nn : 0 ≤ N₂ := (norm_nonneg _).trans (hN₂ 0)
  let Nmax : ℝ := max N₀ (max (∑ j : Fin 3, N₁ j) N₂)
  have hNmax_nn : 0 ≤ Nmax := le_trans hN₀ (le_max_left _ _)
  have hN₀_le : N₀ ≤ Nmax := le_max_left _ _
  have hN₁_le : ∀ j : Fin 3, N₁ j ≤ Nmax := fun j ↦
    (Finset.single_le_sum (fun k _ ↦ hN₁ k) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hN₂_le : N₂ ≤ Nmax := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨4 * Nmax + 1, by positivity, fun {f h u p} hs ↦ ?_⟩
  have hts_top :
      (((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) ∩
        tsupport η) ⊆ U :=
    inter_subset_right.trans hηs
  have hts_j : ∀ j : Fin 3,
      (((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) ∩
        tsupport (fun x ↦ ⟪∇ η x, b j⟫_ℝ)) ⊆ U := fun j ↦ by
    refine inter_subset_right.trans
      ((closure_minimal (s := Function.support (fun x ↦ ⟪∇ η x, b j⟫_ℝ))
        (fun x hx ↦ by_contra fun hnx ↦
          hx (by simp [gradient_of_notMem_tsupport hnx])) (isClosed_tsupport η)).trans hηs)
  let uTop : Fin 3 → W1p volume ⊤ 2 := fun j ↦
    W1p.localizeL le_top η hη hN₀ (fun x _ ↦ hηN₀ x) (fun x _ ↦ hgηN₀ x) hts_top (u j)
  let h₁ : W1p volume ⊤ 2 :=
    W1p.localizeL le_top η hη hN₀ (fun x _ ↦ hηN₀ x) (fun x _ ↦ hgηN₀ x) hts_top h
  let h₂ : Fin 3 → W1p volume ⊤ 2 := fun j ↦
    W1p.localizeL le_top (fun x ↦ ⟪∇ η x, b j⟫_ℝ) (hηj_cd j) (hN₁ j)
      (fun x _ ↦ hηjN₁ j x) (fun x _ ↦ hgηjN₁ j x) (hts_j j) (u j)
  let hTop : W1p volume ⊤ 2 := h₁ + ∑ j : Fin 3, h₂ j
  have hp_mem : MemLp (fun x ↦ η x * (p : EuclideanSpace ℝ (Fin 3) → ℝ) x) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (Lp.memLp p).of_le_mul (c := N₀)
      (hη.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p))
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hηN₀ x) (norm_nonneg _))
  let pTop : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) :=
    extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
      (subset_univ _) (hp_mem.toLp _)
  let fLoc : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun j x ↦
    η x * (f j : _ → ℝ) x - 2 * ⟪W1p.gradient (u j) x, ∇ η x⟫_ℝ -
    W1p.value (u j) x * laplacianSmooth η x + ⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x
  have hfLoc_mem : ∀ j : Fin 3,
      MemLp (fLoc j) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) := fun j ↦ by
    have h1 : MemLp (fun x ↦ η x * (f j : _ → ℝ) x) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Lp.memLp (f j)).of_le_mul (c := N₀)
        (hη.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f j)))
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hηN₀ x) (norm_nonneg _))
    have h2 : MemLp (fun x ↦ 2 * ⟪W1p.gradient (u j) x, ∇ η x⟫_ℝ) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Lp.memLp (W1p.gradient (u j))).of_le_mul (c := 2 * N₀)
        (aestronglyMeasurable_const.mul
          ((Lp.aestronglyMeasurable _).inner hgradη.continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.norm_eq_abs, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hgηN₀ x) (norm_nonneg _))
    have h3 : MemLp (fun x ↦ W1p.value (u j) x * laplacianSmooth η x) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Lp.memLp (W1p.value (u j))).of_le_mul (c := N₂)
        ((Lp.aestronglyMeasurable _).mul
          (contDiff_laplacianSmooth hη).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hN₂ x) (norm_nonneg _))
    have h4 : MemLp (fun x ↦ ⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Lp.memLp p).of_le_mul (c := N₀)
        ((hηj_cd j).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p))
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          have hbj : |⟪∇ η x, b j⟫_ℝ| ≤ N₀ := by
            simpa [b.orthonormal.1 j] using (abs_real_inner_le_norm (∇ η x) (b j)).trans
              (by simpa [b.orthonormal.1 j] using hgηN₀ x)
          exact mul_le_mul_of_nonneg_right hbj (norm_nonneg _))
    exact ((h1.sub h2).sub h3).add h4
  let fTop : Fin 3 → Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) :=
    fun j ↦ extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
      ((hfLoc_mem j).toLp (fLoc j))
  obtain ⟨hs1, hs2⟩ := isWeakStokesOn_iff.mp hs
  refine ⟨fTop, hTop, uTop, pTop, isWeakStokesOn_iff.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact localize_weakStokes_div_eq hs1
      (fun j ↦ W1p.gradient_localizeL_ae le_top hη hN₀ (fun x _ ↦ hηN₀ x) (fun x _ ↦ hgηN₀ x)
        hts_top (u j))
      (W1p.value_localizeL_ae le_top hη hN₀ (fun x _ ↦ hηN₀ x) (fun x _ ↦ hgηN₀ x) hts_top h)
      (fun j ↦ W1p.value_localizeL_ae le_top (hηj_cd j) (hN₁ j) (fun x _ ↦ hηjN₁ j x)
        (fun x _ ↦ hgηjN₁ j x) (hts_j j) (u j))
  · intro j φ
    have hp_ae : (pTop : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun x ↦ η x * (p : _ → ℝ) x) := by
      refine ae_restrict_top_iff.mpr ?_
      filter_upwards [ae_restrict_top_iff.mp (coeFn_extendByZeroLpₗᵢ ℝ
          U.isOpen.measurableSet.nullMeasurableSet (subset_univ _) (hp_mem.toLp _)),
        (ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).mp hp_mem.coeFn_toLp]
        with x h1 h2; rw [h1, h2]
    have hf_ae : (fTop j : _ → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (U : Set (EuclideanSpace ℝ (Fin 3))).indicator (fLoc j) := by
      refine ae_restrict_top_iff.mpr ?_
      filter_upwards [ae_restrict_top_iff.mp (coeFn_extendByZeroLpₗᵢ ℝ
          U.isOpen.measurableSet.nullMeasurableSet (subset_univ _) ((hfLoc_mem j).toLp (fLoc j))),
        (ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).mp (hfLoc_mem j).coeFn_toLp]
        with x h1 h2; rw [h1, h2]
    exact localize_weakStokes_momentum_eq hη hηc hηs j
      (W1p.gradient_localizeL_ae le_top hη hN₀ (fun x _ ↦ hηN₀ x) (fun x _ ↦ hgηN₀ x)
        hts_top (u j)) hp_ae hf_ae φ (hs2 j _)
  · intro j; filter_upwards [W1p.value_localizeL_ae le_top hη hN₀ (fun x _ ↦ hηN₀ x)
      (fun x _ ↦ hgηN₀ x) hts_top (u j)] with x hx; rw [hx]; rfl
  · exact localize_weakStokes_supp
      (W1p.value_localizeL_ae le_top hη hN₀ (fun x _ ↦ hηN₀ x) (fun x _ ↦ hgηN₀ x) hts_top h)
      (fun j ↦ W1p.value_localizeL_ae le_top (hηj_cd j) (hN₁ j) (fun x _ ↦ hηjN₁ j x)
        (fun x _ ↦ hgηjN₁ j x) (hts_j j) (u j))
  · -- Norm bound on `∇hTop`
    refine (W1p.norm_gradient_le hTop).trans ?_
    calc ‖hTop‖ ≤ ‖h₁‖ + ∑ j : Fin 3, ‖h₂ j‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ 2 * N₀ * ‖h‖ + ∑ j : Fin 3, 2 * N₁ j * ‖u j‖ :=
          add_le_add (W1p.norm_localizeL_le ..)
            (Finset.sum_le_sum fun j _ ↦ W1p.norm_localizeL_le ..)
      _ ≤ (4 * Nmax + 1) * (‖h‖ + ∑ j : Fin 3, ‖u j‖) := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (by linarith [hN₁_le j]) (norm_nonneg _))
  · -- Norm bound on `fTop j`
    intro j
    rw [LinearIsometry.norm_map]
    have hle_ae : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))),
        ‖fLoc j x‖ ≤ N₀ * ‖(f j : _ → ℝ) x‖ + 2 * N₀ * ‖W1p.gradient (u j) x‖ +
          N₂ * ‖W1p.value (u j) x‖ + N₀ * ‖(p : _ → ℝ) x‖ := Eventually.of_forall fun x ↦ by
      have ha : ‖η x * (f j : _ → ℝ) x‖ ≤ N₀ * ‖(f j : _ → ℝ) x‖ := by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hηN₀ x) (norm_nonneg _)
      have hb : ‖2 * ⟪W1p.gradient (u j) x, ∇ η x⟫_ℝ‖ ≤ 2 * N₀ * ‖W1p.gradient (u j) x‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hgηN₀ x) (norm_nonneg _)
      have hc : ‖W1p.value (u j) x * laplacianSmooth η x‖ ≤ N₂ * ‖W1p.value (u j) x‖ := by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hN₂ x) (norm_nonneg _)
      have hd : ‖⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x‖ ≤ N₀ * ‖(p : _ → ℝ) x‖ := by
        rw [norm_mul, Real.norm_eq_abs]
        have hbj : |⟪∇ η x, b j⟫_ℝ| ≤ N₀ := by
          simpa [b.orthonormal.1 j] using (abs_real_inner_le_norm (∇ η x) (b j)).trans
            (by simpa [b.orthonormal.1 j] using hgηN₀ x)
        exact mul_le_mul_of_nonneg_right hbj (norm_nonneg _)
      have htri : ‖fLoc j x‖ ≤ ‖η x * (f j : _ → ℝ) x‖ + ‖2 * ⟪W1p.gradient (u j) x, ∇ η x⟫_ℝ‖ +
          ‖W1p.value (u j) x * laplacianSmooth η x‖ + ‖⟪∇ η x, b j⟫_ℝ * (p : _ → ℝ) x‖ := by
        dsimp only [fLoc]
        exact (norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      linarith
    let mf : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
      N₀ • (Lp.memLp (f j)).norm.toLp _ + (2 * N₀) • (Lp.memLp (W1p.gradient (u j))).norm.toLp _ +
      N₂ • (Lp.memLp (W1p.value (u j))).norm.toLp _ + N₀ • (Lp.memLp p).norm.toLp _
    have hnorm_le : ‖(hfLoc_mem j).toLp (fLoc j)‖ ≤ ‖mf‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(hfLoc_mem j).coeFn_toLp,
        Lp.coeFn_add (N₀ • (Lp.memLp (f j)).norm.toLp _ +
          (2 * N₀) • (Lp.memLp (W1p.gradient (u j))).norm.toLp _ +
          N₂ • (Lp.memLp (W1p.value (u j))).norm.toLp _) (N₀ • (Lp.memLp p).norm.toLp _),
        Lp.coeFn_add (N₀ • (Lp.memLp (f j)).norm.toLp _ +
          (2 * N₀) • (Lp.memLp (W1p.gradient (u j))).norm.toLp _)
          (N₂ • (Lp.memLp (W1p.value (u j))).norm.toLp _),
        Lp.coeFn_add (N₀ • (Lp.memLp (f j)).norm.toLp _)
          ((2 * N₀) • (Lp.memLp (W1p.gradient (u j))).norm.toLp _),
        Lp.coeFn_smul N₀ ((Lp.memLp (f j)).norm.toLp _),
        Lp.coeFn_smul (2 * N₀) ((Lp.memLp (W1p.gradient (u j))).norm.toLp _),
        Lp.coeFn_smul N₂ ((Lp.memLp (W1p.value (u j))).norm.toLp _),
        Lp.coeFn_smul N₀ ((Lp.memLp p).norm.toLp _),
        (Lp.memLp (f j)).norm.coeFn_toLp, (Lp.memLp (W1p.gradient (u j))).norm.coeFn_toLp,
        (Lp.memLp (W1p.value (u j))).norm.coeFn_toLp, (Lp.memLp p).norm.coeFn_toLp, hle_ae]
        with x hfl ha1 ha2 ha3 hs1 hs2 hs3 hs4 hn1 hn2 hn3 hn4 hle
      have hmf : (mf : _ → ℝ) x = N₀ * ‖(f j : _ → ℝ) x‖ + 2 * N₀ * ‖W1p.gradient (u j) x‖ +
          N₂ * ‖W1p.value (u j) x‖ + N₀ * ‖(p : _ → ℝ) x‖ := by
        rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
          hs1, hs2, hs3, hs4]
        simp only [Pi.smul_apply, smul_eq_mul, hn1, hn2, hn3, hn4]
      rw [hfl, hmf]
      exact hle.trans_eq (Real.norm_of_nonneg (by positivity)).symm
    have hnorm_toLp_norm : ∀ {F : Type} [NormedAddCommGroup F]
        (q : Lp F 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))),
        ‖(Lp.memLp q).norm.toLp (fun x ↦ ‖q x‖)‖ = ‖q‖ := fun q ↦ by
      rw [Lp.norm_toLp (fun x ↦ ‖q x‖) (Lp.memLp q).norm, eLpNorm_norm, ← Lp.norm_def]
      exact Lp.aestronglyMeasurable q
    have hmf_bound : ‖mf‖ ≤ N₀ * ‖f j‖ + 2 * N₀ * ‖W1p.gradient (u j)‖ +
        N₂ * ‖W1p.value (u j)‖ + N₀ * ‖p‖ := by
      dsimp only [mf]
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans_eq ?_
      rw [norm_smul, norm_smul, norm_smul, norm_smul,
        hnorm_toLp_norm (f j), hnorm_toLp_norm (W1p.gradient (u j)),
        hnorm_toLp_norm (W1p.value (u j)), hnorm_toLp_norm p]
      simp only [Real.norm_eq_abs, abs_of_nonneg hN₀,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N₀), abs_of_nonneg hN₂_nn]
    refine hnorm_le.trans (hmf_bound.trans ?_)
    have h1 : N₀ * ‖f j‖ ≤ (4 * Nmax + 1) * ‖f j‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : 2 * N₀ * ‖W1p.gradient (u j)‖ + N₂ * ‖W1p.value (u j)‖ ≤
        (4 * Nmax + 1) * ‖u j‖ :=
      calc 2 * N₀ * ‖W1p.gradient (u j)‖ + N₂ * ‖W1p.value (u j)‖
          ≤ 2 * N₀ * ‖u j‖ + N₂ * ‖u j‖ := add_le_add
            (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le (u j)) (by positivity))
            (mul_le_mul_of_nonneg_left (W1p.norm_value_le (u j)) hN₂_nn)
        _ = (2 * N₀ + N₂) * ‖u j‖ := by ring
        _ ≤ (4 * Nmax + 1) * ‖u j‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3 : N₀ * ‖p‖ ≤ (4 * Nmax + 1) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith

end CutoffLocalization

/-! ### Section 4: Whole-Space Difference Quotients + Bogovskii Correction -/

section DifferenceQuotients

private lemma inner_gradient_differenceQuotient_eq_neg
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (u g : W1p volume ⊤ 2) :
    ⟪W1p.gradient (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) u), W1p.gradient g⟫_ℝ =
      -⟪W1p.gradient u,
        W1p.gradient (W1p.differenceQuotient le_rfl v (-t) (mapsTo_univ ..) g)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, integral_restrict_top, integral_restrict_top]
  have h1 : (fun x ↦ ⟪W1p.gradient (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) u) x,
      W1p.gradient g x⟫_ℝ) =ᵐ[volume]
      fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • v), W1p.gradient g x⟫_ℝ -
        ⟪W1p.gradient u x, W1p.gradient g x⟫_ℝ) := by
    have h := ae_restrict_top_iff.mp
      (W1p.gradient_differenceQuotient_ae (mu := volume) le_rfl v t (mapsTo_univ ..) u)
    filter_upwards [h] with x hx
    rw [hx, inner_smul_left, inner_sub_left]; simp
  have h2 : (fun x ↦ ⟪W1p.gradient u x,
      W1p.gradient (W1p.differenceQuotient le_rfl v (-t) (mapsTo_univ ..) g) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ (-t)⁻¹ * (⟪W1p.gradient u x, W1p.gradient g (x + (-t) • v)⟫_ℝ -
        ⟪W1p.gradient u x, W1p.gradient g x⟫_ℝ) := by
    have h := ae_restrict_top_iff.mp
      (W1p.gradient_differenceQuotient_ae (mu := volume) le_rfl v (-t) (mapsTo_univ ..) g)
    filter_upwards [h] with x hx
    rw [hx, inner_smul_right, inner_sub_right]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_const_mul, integral_const_mul]
  have hmp := measurePreserving_add_right volume (t • v)
  have hu_m : MemLp (W1p.gradient u : _ → _) 2 volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
  have hg_m : MemLp (W1p.gradient g : _ → _) 2 volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient g)
  have hu_shift : MemLp (fun x ↦ W1p.gradient u (x + t • v)) 2 volume :=
    hu_m.comp_measurePreserving hmp
  have hg_shift : MemLp (fun x ↦ W1p.gradient g (x + (-t) • v)) 2 volume :=
    hg_m.comp_measurePreserving (measurePreserving_add_right volume ((-t) • v))
  rw [integral_sub (hu_shift.integrable_inner hg_m) (hu_m.integrable_inner hg_m),
    integral_sub (hu_m.integrable_inner hg_shift) (hu_m.integrable_inner hg_m)]
  have hshift : ∫ x, ⟪W1p.gradient u (x + t • v), W1p.gradient g x⟫_ℝ =
      ∫ x, ⟪W1p.gradient u x, W1p.gradient g (x + (-t) • v)⟫_ℝ := by
    rw [← integral_add_right_eq_self
      (fun y ↦ ⟪W1p.gradient u (y + t • v), W1p.gradient g y⟫_ℝ) ((-t) • v)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp [neg_smul, add_assoc]
  rw [hshift, inv_neg]; ring

private lemma sum_w1pPartialDerivL_differenceQuotient {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {u : Fin 3 → W1p volume ⊤ 2} {h : W1p volume ⊤ 2}
    (hdiv : ∑ j : Fin 3, w1pPartialDerivL (Ω := ⊤) j (u j) = W1p.value h) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := ⊤) j
        (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) (u j)) =
      W1p.value (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) h) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  apply Lp.ext
  have hdiv_ae : (fun x ↦ ∑ j : Fin 3, ⟪W1p.gradient (u j) x, b j⟫_ℝ) =ᵐ[volume] W1p.value h := by
    have h0 : ((∑ j : Fin 3, w1pPartialDerivL (Ω := ⊤) j (u j) :
          Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))))) : _ → ℝ)
          =ᵐ[volume] W1p.value h := by
      rw [hdiv]
    have hsum := ae_restrict_top_iff.mp (Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := ⊤) j (u j)))
    have hpart := ae_restrict_top_iff.mp
      (ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := ⊤) j (u j))
    filter_upwards [h0, hsum, hpart] with x h1 h2 h3
    rw [← h1, h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h3 j, ← basisFun_eq_single j]
  have hdiv_shift : (fun x ↦ ∑ j : Fin 3, ⟪W1p.gradient (u j) (x + t • v), b j⟫_ℝ) =ᵐ[volume]
      fun x ↦ W1p.value h (x + t • v) :=
    (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae_eq_comp hdiv_ae
  refine ae_restrict_top_iff.mpr ?_
  have hLsum := ae_restrict_top_iff.mp (Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := ⊤) j
      (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) (u j))))
  have hLpart := ae_restrict_top_iff.mp (ae_all_iff.mpr fun j : Fin 3 ↦
    w1pPartialDerivL_apply_ae (Ω := ⊤) j
      (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) (u j)))
  have hLgrad := ae_restrict_top_iff.mp (ae_all_iff.mpr fun j : Fin 3 ↦
    W1p.gradient_differenceQuotient_ae (mu := volume) le_rfl v t (mapsTo_univ ..) (u j))
  have hRh := ae_restrict_top_iff.mp
    (W1p.value_differenceQuotient_ae (mu := volume) le_rfl v t (mapsTo_univ ..) h)
  filter_upwards [hLsum, hLpart, hLgrad, hRh, hdiv_ae, hdiv_shift] with x h1 h2 h3 h4 h5 h6
  rw [h1, h4, ← h5, ← h6]
  have hstep : ∀ j : Fin 3,
      (w1pPartialDerivL (Ω := ⊤) j (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) (u j)) :
        _ → ℝ) x = t⁻¹ * (⟪W1p.gradient (u j) (x + t • v), b j⟫_ℝ -
        ⟪W1p.gradient (u j) x, b j⟫_ℝ) := fun j ↦ by
    rw [h2 j, ← basisFun_eq_single j, h3 j, inner_smul_left, inner_sub_left, conj_trivial]
  simp_rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib]

private lemma sum_w1pPartialDerivL_differenceQuotient_zero {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {g : Fin 3 → W1p volume ⊤ 2}
    (hdiv : ∑ j : Fin 3, w1pPartialDerivL (Ω := ⊤) j (g j) = 0) :
    ∑ j : Fin 3, w1pPartialDerivL (Ω := ⊤) j
        (W1p.differenceQuotient le_rfl v t (mapsTo_univ ..) (g j)) = 0 := by
  have hval0 : W1p.value (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) = 0 :=
    (W1p.valueL_apply (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2)).symm.trans
      (map_zero (W1p.valueL (mu := volume)
        (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))) (p := 2)))
  have h0 := sum_w1pPartialDerivL_differenceQuotient (v := v) (t := t) (u := g) (h := 0)
    (hdiv.trans hval0.symm)
  have h0v : (W1p.value (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) :
      _ → ℝ) =ᵐ[volume] 0 := by
    rw [hval0]
    exact ae_restrict_top_iff.mp
      (Lp.coeFn_zero ℝ 2 (volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))))
  have hzero : W1p.differenceQuotient le_rfl v t (mapsTo_univ ..)
      (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) = 0 := by
    rw [W1p.differenceQuotient_def, W1p.restrictL_self]
    have ht0 : W1p.translate
        (mapsTo_univ (· + t • v)
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))
        (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) = 0 := by
      apply W1p.ext_value; apply Lp.ext
      refine ae_restrict_top_iff.mpr ?_
      have htr := ae_restrict_top_iff.mp (W1p.value_translate_ae (mu := volume)
        (mapsTo_univ (· + t • v) ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set _))
        (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2))
      filter_upwards [htr, (measurePreserving_add_right volume
        (t • v)).quasiMeasurePreserving.ae_eq_comp h0v, h0v] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    rw [ht0, sub_self, smul_zero]
  rw [h0, hzero, hval0]

/-- Bogovskii pressure-normalization bound on an open ball. -/
private theorem exists_pressure_shift_bound_ball (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) :
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball x₀ R, isOpen_ball⟩
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3))))}
        {h : W1p volume B 2} {u : Fin 3 → W1p volume B 2}
        {p : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3))))},
        IsWeakStokesOn B f (W1p.value h) u p →
        ∃ p₀ : Lp ℝ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))),
          IsWeakStokesOn B f (W1p.value h) u p₀ ∧
          ‖p₀‖ ≤ C_p * (∑ j : Fin 3, ‖W1p.gradient (u j)‖ + ∑ j : Fin 3, ‖f j‖) := by
  obtain ⟨Bop, hBop⟩ := exists_bogovskii_starShaped (isStarShapedBall_ball (c := x₀) hR)
  refine ⟨‖Bop‖, norm_nonneg Bop, fun hs ↦ ?_⟩
  obtain ⟨p₀, -, hs₀, hp₀⟩ := hs.exists_sub_avg_pressure_bound isBounded_ball hBop
  exact ⟨p₀, hs₀, hp₀⟩

/-- Pure `W1p`/`Lp` support, zero-mean, and norm properties for the coordinate difference quotient
of a compactly supported `h ∈ H¹(ℝ³)`. -/
private lemma differenceQuotient_zero_mean_and_extend
    {B_big : Opens (EuclideanSpace ℝ (Fin 3))} (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    (hB_eq : (B_big : Set (EuclideanSpace ℝ (Fin 3))) = ball x₀ (7 * r / 4))
    {h : W1p volume ⊤ 2}
    (hsupp : ∀ᵐ x ∂volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
      x ∉ ball x₀ (3 * r / 2) → W1p.value h x = 0)
    (k : Fin 3) {t : ℝ} (ht : |t| < r / 4) :
    ∃ rt : l2ZeroMeanSubmodule B_big,
      ‖rt.1‖ ≤ ‖W1p.gradient h‖ ∧
      extendByZeroLpₗᵢ ℝ volume B_big.isOpen.measurableSet.nullMeasurableSet
          (subset_univ _) rt.1 =
        W1p.value (W1p.differenceQuotient le_rfl
          (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) h) := by
  have hB_fin : volume (B_big : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := by
    rw [hB_eq]; exact isBounded_ball.measure_lt_top
  let ek : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ k
  have hek : ‖ek‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 k
  let qt : W1p volume ⊤ 2 := W1p.differenceQuotient le_rfl ek t (mapsTo_univ ..) h
  have hqt_supp : ∀ᵐ x ∂volume, x ∉ (B_big : Set (EuclideanSpace ℝ (Fin 3))) →
      W1p.value qt x = 0 := by
    have hs1 : ∀ᵐ x ∂volume, x ∉ ball x₀ (3 * r / 2) → W1p.value h x = 0 :=
      ae_restrict_top_iff.mp hsupp
    have hs2 : ∀ᵐ x ∂volume, x + t • ek ∉ ball x₀ (3 * r / 2) →
        W1p.value h (x + t • ek) = 0 :=
      (measurePreserving_add_right volume (t • ek)).quasiMeasurePreserving.tendsto_ae.eventually hs1
    filter_upwards [ae_restrict_top_iff.mp
      (W1p.value_differenceQuotient_ae (mu := volume) le_rfl ek t (mapsTo_univ ..) h),
      hs1, hs2] with x hq h1 h2 hxB
    have hxB' : 7 * r / 4 ≤ dist x x₀ := by rw [hB_eq, mem_ball, not_lt] at hxB; exact hxB
    have hx1 : x ∉ ball x₀ (3 * r / 2) := by rw [mem_ball, not_lt]; linarith
    have hx2 : x + t • ek ∉ ball x₀ (3 * r / 2) := by
      rw [mem_ball, not_lt]
      have htri := dist_triangle x (x + t • ek) x₀
      have hstep : dist x (x + t • ek) = |t| := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hek, mul_one]
      linarith
    rw [hq, h1 hx1, h2 hx2, sub_self, mul_zero]
  let rt_lp : Lp ℝ 2 (volume.restrict (B_big : Set (EuclideanSpace ℝ (Fin 3)))) :=
    Wkp.restrictL le_top 0 (W1p.value qt)
  have hzero : rt_lp ∈ l2ZeroMeanSubmodule B_big := by
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hB_fin]
    have h1 : ∫ x in (B_big : Set (EuclideanSpace ℝ (Fin 3))), (rt_lp : _ → ℝ) x =
        ∫ x, W1p.value qt x := by
      have hres := Wkp.value_restrictL_ae (U := B_big) le_top 0 (W1p.value qt)
      rw [Wkp.value_zero, Wkp.value_zero] at hres
      rw [integral_congr_ae hres, ← integral_indicator B_big.isOpen.measurableSet]
      exact integral_congr_ae (hqt_supp.mono fun x hx ↦ by
        by_cases hxB : x ∈ (B_big : Set _) <;> simp [hxB, hx])
    rw [h1]
    have hh_int : Integrable (W1p.value h : _ → ℝ) volume := by
      have : IsFiniteMeasure (volume.restrict (ball x₀ (3 * r / 2))) :=
        ⟨by simpa using (isBounded_ball.measure_lt_top : volume (ball x₀ (3 * r / 2)) < ⊤)⟩
      have hmem : MemLp (W1p.value h : _ → ℝ) 2 (volume.restrict (ball x₀ (3 * r / 2))) :=
        (Lp.memLp (W1p.value h)).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
      refine ((integrable_indicator_iff measurableSet_ball).mpr
        (hmem.integrable one_le_two)).congr ?_
      filter_upwards [ae_restrict_top_iff.mp hsupp] with x hx
      by_cases hxb : x ∈ ball x₀ (3 * r / 2) <;> simp [hxb, hx]
    have hqae := ae_restrict_top_iff.mp
      (W1p.value_differenceQuotient_ae (mu := volume) le_rfl ek t (mapsTo_univ ..) h)
    rw [integral_congr_ae hqae, integral_const_mul,
      integral_sub (hh_int.comp_add_right (t • ek)) hh_int,
      integral_add_right_eq_self (W1p.value h : _ → ℝ) (t • ek), sub_self, mul_zero]
  refine ⟨⟨rt_lp, hzero⟩, ?_, ?_⟩
  · refine (Wkp.norm_restrictL_le le_top 0 (W1p.value qt)).trans ?_
    simpa [hek] using W1p.norm_value_differenceQuotient_le (mu := volume) (by norm_num) ek t h
  · apply Lp.ext; refine ae_restrict_top_iff.mpr ?_
    have hres := Wkp.value_restrictL_ae (U := B_big) le_top 0 (W1p.value qt)
    rw [Wkp.value_zero, Wkp.value_zero] at hres
    filter_upwards [ae_restrict_top_iff.mp (coeFn_extendByZeroLpₗᵢ ℝ
        B_big.isOpen.measurableSet.nullMeasurableSet (subset_univ _) rt_lp),
      (ae_eq_restrict_iff_indicator_ae_eq B_big.isOpen.measurableSet).mp hres,
      hqt_supp] with x h1 h2 h3
    rw [h1, h2]; by_cases hxB : x ∈ (B_big : Set _)
    · rw [indicator_of_mem hxB]
    · rw [indicator_of_notMem hxB, h3 hxB]

private lemma norm_gradient_le_sobolevH10Vec {U : Opens (EuclideanSpace ℝ (Fin 3))}
    (v : SobolevH10Vec U) (l : Fin 3) :
    ‖W1p.gradient (v l : W1p volume U 2)‖ ≤ ‖v‖ :=
  (W1p.norm_gradient_le (v l : W1p volume U 2)).trans (PiLp.norm_apply_le v l)

/-- Polymorphic helper extending a Bogovskii preimage from `Ω` by zero to `⊤`. -/
private lemma bogovskii_extend_div_bound {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {Bop : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω}
    (hBop : ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (Ω := Ω) (Bop f) = f.1)
    (rt : l2ZeroMeanSubmodule Ω) :
    ∃ wt : Fin 3 → W1p volume ⊤ 2,
      ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (wt l) =
        extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
          (subset_univ _) rt.1 ∧
      ∀ l : Fin 3, ‖W1p.gradient (wt l)‖ ≤ ‖Bop‖ * ‖rt.1‖ := by
  let wt0 : SobolevH10Vec ⊤ := sobolevH10VecExtendByZeroL le_top (Bop rt)
  refine ⟨fun l ↦ (wt0 l : W1p volume ⊤ 2), ?_, fun l ↦ ?_⟩
  · simp only [← sobolevH10VecInclL_apply, ← sobolevDivL_apply, ← sobolevDivH10L_apply]
    exact (sobolevDivH10L_extendByZeroL le_top (Bop rt)).trans (congrArg _ (hBop rt))
  · exact (norm_gradient_le_sobolevH10Vec wt0 l).trans
      ((norm_sobolevH10VecExtendByZeroL le_top (Bop rt)).trans_le (Bop.le_opNorm rt))

private lemma div_correction_of_bogovskii {B_big : Opens (EuclideanSpace ℝ (Fin 3))}
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    (hB_eq : (B_big : Set (EuclideanSpace ℝ (Fin 3))) = ball x₀ (7 * r / 4))
    (Bop : l2ZeroMeanSubmodule B_big →L[ℝ] SobolevH10Vec B_big)
    (hBop : ∀ f : l2ZeroMeanSubmodule B_big, sobolevDivH10L (Ω := B_big) (Bop f) = f.1) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ {h : W1p volume ⊤ 2},
        (∀ᵐ x ∂volume.restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
          x ∉ ball x₀ (3 * r / 2) → W1p.value h x = 0) →
        ∀ (k : Fin 3) {t : ℝ}, |t| < r / 4 →
          ∃ wt : Fin 3 → W1p volume ⊤ 2,
            ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (wt l) =
              W1p.value (W1p.differenceQuotient le_rfl
                (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) h) ∧
            ∀ l : Fin 3, ‖W1p.gradient (wt l)‖ ≤ C_B * ‖W1p.gradient h‖ := by
  refine ⟨‖Bop‖, norm_nonneg Bop, fun {h} hsupp k {t} ht ↦ ?_⟩
  obtain ⟨rt, hrt_norm, hrt_ext⟩ := differenceQuotient_zero_mean_and_extend x₀ hr hB_eq hsupp k ht
  obtain ⟨wt, hwt_div, hwt_bd⟩ := bogovskii_extend_div_bound hBop rt
  exact ⟨wt, hwt_div.trans hrt_ext, fun l ↦
    (hwt_bd l).trans (mul_le_mul_of_nonneg_left hrt_norm (norm_nonneg Bop))⟩

/-- Bogovskii divergence correction on `⊤` for the coordinate difference quotient of a compactly
supported `h ∈ H¹(ℝ³)`, encapsulating the Bogovskii operator on `B(x₀, 7r/4)`. -/
private theorem exists_div_correction_differenceQuotient_ball
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ {h : W1p volume ⊤ 2},
        (∀ᵐ x ∂volume.restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
          x ∉ ball x₀ (3 * r / 2) → W1p.value h x = 0) →
        ∀ (k : Fin 3) {t : ℝ}, |t| < r / 4 →
          ∃ wt : Fin 3 → W1p volume ⊤ 2,
            ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (wt l) =
              W1p.value (W1p.differenceQuotient le_rfl
                (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) h) ∧
            ∀ l : Fin 3, ‖W1p.gradient (wt l)‖ ≤ C_B * ‖W1p.gradient h‖ := by
  have hstar := isStarShapedBall_ball (c := x₀) (by linarith : 0 < 7 * r / 4)
  obtain ⟨Bop, hBop⟩ := exists_bogovskii_starShaped hstar
  exact div_correction_of_bogovskii x₀ hr rfl Bop hBop

/-- Energy estimate for the coordinate difference quotient of a whole-space weak Stokes solution
given a divergence-correcting vector field `wt`. -/
private theorem norm_gradient_differenceQuotient_le_of_div_correction
    {f : Fin 3 → Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))}
    {h : W1p volume ⊤ 2} {u : Fin 3 → W1p volume ⊤ 2}
    {p : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))}
    (hs : IsWeakStokesOn ⊤ f (W1p.value h) u p)
    (k : Fin 3) (t : ℝ) {M_w : ℝ} (hMw : 0 ≤ M_w)
    {wt : Fin 3 → W1p volume ⊤ 2}
    (hwt_div : ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (wt l) =
      W1p.value (W1p.differenceQuotient le_rfl
        (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) h))
    (hwt_norm : ∀ l : Fin 3, ‖W1p.gradient (wt l)‖ ≤ M_w) (j : Fin 3) :
    ‖W1p.gradient (W1p.differenceQuotient le_rfl
        (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) (u j))‖ ≤
      4 * M_w + ∑ l : Fin 3, ‖f l‖ := by
  let ek : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ k
  have hek : ‖ek‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 k
  obtain ⟨hs1, -⟩ := isWeakStokesOn_iff.mp hs
  let Dtu : Fin 3 → W1p volume ⊤ 2 := fun l ↦
    W1p.differenceQuotient le_rfl ek t (mapsTo_univ ..) (u l)
  let gt : Fin 3 → W1p volume ⊤ 2 := fun l ↦ Dtu l - wt l
  have hgt_div : ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (gt l) = 0 := by
    have hsub : ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (gt l) =
        (∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (Dtu l)) -
        ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (wt l) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ map_sub (w1pPartialDerivL (Ω := ⊤) l) _ _
    rw [hsub, sum_w1pPartialDerivL_differenceQuotient hs1, hwt_div, sub_self]
  let vt : Fin 3 → W1p volume ⊤ 2 := fun l ↦
    W1p.differenceQuotient le_rfl ek (-t) (mapsTo_univ ..) (gt l)
  have hvt_div : ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (vt l) = 0 :=
    sum_w1pPartialDerivL_differenceQuotient_zero hgt_div
  have htest_sum : ∑ l : Fin 3, ⟪W1p.gradient (u l), W1p.gradient (vt l)⟫_ℝ =
      ∑ l : Fin 3, ⟪f l, W1p.value (vt l)⟫_ℝ := by
    have h0 := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦ hs.test_top l (vt l)
    rw [Finset.sum_sub_distrib, ← inner_sum, hvt_div, inner_zero_right, sub_zero] at h0
    exact h0
  have hIBP_sum : ∑ l : Fin 3, ⟪W1p.gradient (Dtu l), W1p.gradient (gt l)⟫_ℝ =
      -∑ l : Fin 3, ⟪f l, W1p.value (vt l)⟫_ℝ := by
    rw [← htest_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ inner_gradient_differenceQuotient_eq_neg ek t (u l) (gt l)
  have hnorm_sq_eq : ∑ l : Fin 3, ‖W1p.gradient (gt l)‖ ^ 2 =
      -(∑ l : Fin 3, ⟪W1p.gradient (wt l), W1p.gradient (gt l)⟫_ℝ) -
      ∑ l : Fin 3, ⟪f l, W1p.value (vt l)⟫_ℝ := by
    have hsplit : ∑ l : Fin 3, ⟪W1p.gradient (Dtu l), W1p.gradient (gt l)⟫_ℝ =
        (∑ l : Fin 3, ‖W1p.gradient (gt l)‖ ^ 2) +
        ∑ l : Fin 3, ⟪W1p.gradient (wt l), W1p.gradient (gt l)⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hD : W1p.gradient (Dtu l) = W1p.gradient (gt l) + W1p.gradient (wt l) := by
        have hEq : Dtu l = gt l + wt l := by dsimp [gt]; abel
        rw [hEq, ← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
      rw [hD, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  let S : ℝ := Real.sqrt (∑ l : Fin 3, ‖W1p.gradient (gt l)‖ ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ l : Fin 3, ‖W1p.gradient (gt l)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hgl_le_S : ∀ l : Fin 3, ‖W1p.gradient (gt l)‖ ≤ S := fun l ↦ by
    refine le_of_sq_le_sq ?_ hS_nn
    rw [hS_sq]
    exact Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖W1p.gradient (gt m)‖) (Finset.mem_univ l)
  have hS_bound : S ^ 2 ≤ (3 * M_w + ∑ l : Fin 3, ‖f l‖) * S := by
    rw [hS_sq, hnorm_sq_eq]
    have h1 : |∑ l : Fin 3, ⟪W1p.gradient (wt l), W1p.gradient (gt l)⟫_ℝ| ≤ (3 * M_w) * S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l : Fin 3, |⟪W1p.gradient (wt l), W1p.gradient (gt l)⟫_ℝ|
          ≤ ∑ l : Fin 3, ‖W1p.gradient (wt l)‖ * ‖W1p.gradient (gt l)‖ :=
            Finset.sum_le_sum fun l _ ↦ abs_real_inner_le_norm _ _
        _ ≤ ∑ _l : Fin 3, M_w * S :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul (hwt_norm l) (hgl_le_S l) (norm_nonneg _) hMw
        _ = (3 * M_w) * S := by simp; ring
    have h2 : |∑ l : Fin 3, ⟪f l, W1p.value (vt l)⟫_ℝ| ≤ (∑ l : Fin 3, ‖f l‖) * S := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have hvt_n : ‖W1p.value (vt l)‖ ≤ S := by
        have h0 := W1p.norm_value_differenceQuotient_le (mu := volume) (by norm_num) ek (-t) (gt l)
        rw [hek, one_mul] at h0
        exact h0.trans (hgl_le_S l)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hvt_n (norm_nonneg _))
    rw [add_mul]
    have ha1 := neg_le_abs (∑ l : Fin 3, ⟪W1p.gradient (wt l), W1p.gradient (gt l)⟫_ℝ)
    have ha2 := neg_le_abs (∑ l : Fin 3, ⟪f l, W1p.value (vt l)⟫_ℝ)
    linarith
  have hS_le : S ≤ 3 * M_w + ∑ l : Fin 3, ‖f l‖ := by
    rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
    · rw [← hS0]; positivity
    · exact le_of_mul_le_mul_right (by linarith [sq S]) hSpos
  have hDtu_eq : W1p.gradient (Dtu j) = W1p.gradient (gt j) + W1p.gradient (wt j) := by
    have hEq : Dtu j = gt j + wt j := by dsimp [gt]; abel
    rw [hEq, ← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  rw [show W1p.differenceQuotient le_rfl (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..)
      (u j) = Dtu j from rfl, hDtu_eq]
  have hfinal := (norm_add_le _ _).trans (add_le_add ((hgl_le_S j).trans hS_le) (hwt_norm j))
  linarith

/-- Extract `W^{2,2}(ℝ³)` regularity from a uniform small-step coordinate difference-quotient
gradient bound on `⊤`. -/
private theorem exists_wkp2_of_top_dq_bound {δ B_val : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B_val)
    (w : W1p volume ⊤ 2)
    (hdq : ∀ (k : Fin 3) {t : ℝ}, |t| < δ →
      ‖W1p.gradient (W1p.differenceQuotient le_rfl
        (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) w)‖ ≤ B_val) :
    ∃ W : Wkp volume ⊤ 2 2,
      Wkp.lowerOrder 1 W = w ∧ ‖Wkp.iteratedGradient 1 W‖ ≤ 9 * B_val := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hweak : ∀ k i : Fin 3,
      ∃ g : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3)))),
        ‖g‖ ≤ B_val ∧
        HasWeakLineDerivOn volume ⊤ (fun x ↦ ⟪W1p.gradient w x, b i⟫_ℝ) g (b k) := fun k i ↦ by
    have hmem_i : MemLp (fun x ↦ ⟪W1p.gradient w x, b i⟫_ℝ) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3)))) :=
      (Lp.memLp (W1p.gradient w)).of_le_mul (c := 1)
        ((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const)
        (Eventually.of_forall fun x ↦ by
          rw [one_mul, Real.norm_eq_abs]
          simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (W1p.gradient w x) (b i))
    have hloc_int : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient w x, b i⟫_ℝ)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume :=
      ((hmem_i.mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])).locallyIntegrable
        one_le_two).locallyIntegrableOn _
    refine exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le hloc_int
      (b k) hB fun K _ _ ↦ ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < δ := by
      refine nhdsWithin_le_nhds ?_
      have hopen : IsOpen {t : ℝ | |t| < δ} := isOpen_lt continuous_abs continuous_const
      exact hopen.mem_nhds (by change |(0 : ℝ)| < δ; rw [abs_zero]; exact hδ)
    refine hev.frequently.mono fun t ht ↦ ?_
    have hbd := hdq k ht
    have hdq_ae : (fun x ↦ t⁻¹ * (⟪W1p.gradient w (x + t • b k), b i⟫_ℝ -
        ⟪W1p.gradient w x, b i⟫_ℝ)) =ᵐ[volume.restrict K]
        fun x ↦ ⟪W1p.gradient (W1p.differenceQuotient le_rfl (b k) t (mapsTo_univ ..) w) x,
          b i⟫_ℝ := by
      have h0 := ae_restrict_top_iff.mp
        (W1p.gradient_differenceQuotient_ae (mu := volume) le_rfl (b k) t (mapsTo_univ ..) w)
      filter_upwards [ae_restrict_of_ae h0] with x hx
      rw [hx, inner_smul_left, inner_sub_left]; simp
    rw [eLpNorm_congr_ae hdq_ae]
    have hmono : eLpNorm (fun x ↦ ⟪W1p.gradient (W1p.differenceQuotient le_rfl (b k) t
          (mapsTo_univ ..) w) x, b i⟫_ℝ) 2 (volume.restrict K) ≤
        eLpNorm (W1p.gradient (W1p.differenceQuotient le_rfl (b k) t (mapsTo_univ ..) w) :
          _ → _) 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3)))) := by
      have hle_m : volume.restrict K ≤
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self
      refine (eLpNorm_mono_ae ?_ (Eventually.of_forall fun x ↦ ?_)).trans
        (eLpNorm_mono_measure _ hle_m)
      · exact ((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const).mono_measure hle_m
      · rw [Real.norm_eq_abs]
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm
          (W1p.gradient (W1p.differenceQuotient le_rfl (b k) t (mapsTo_univ ..) w) x) (b i)
    refine hmono.trans ?_
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hbd
  obtain ⟨W, hW_lo, hW_norm⟩ := exists_wkp2_norm_le_of_forall_hasWeakLineDerivOn w hweak
  refine ⟨W, hW_lo, hW_norm.trans_eq ?_⟩
  simp; ring

private lemma real_stokes_dq_bound_aux {C_B C_p M nh hp₀ hTop_g : ℝ} {nf nu nfTop : Fin 3 → ℝ}
    (hC_B : 0 ≤ C_B) (hM : 0 < M) (hnh : 0 ≤ nh) (hnf : ∀ l, 0 ≤ nf l) (hnu : ∀ l, 0 ≤ nu l)
    (hhp₀ : hp₀ ≤ C_p * (∑ l : Fin 3, nf l + nh + ∑ l : Fin 3, nu l))
    (hhTop : hTop_g ≤ M * (nh + ∑ l : Fin 3, nu l))
    (hfTop : ∀ l : Fin 3, nfTop l ≤ M * (nf l + nu l + hp₀)) :
    4 * (C_B * hTop_g) + ∑ l : Fin 3, nfTop l ≤
      (4 * C_B * M + 3 * M * (1 + C_p)) * (∑ l : Fin 3, nf l + nh + ∑ l : Fin 3, nu l) := by
  set E : ℝ := ∑ l : Fin 3, nf l + nh + ∑ l : Fin 3, nu l
  have hsf : 0 ≤ ∑ l : Fin 3, nf l := Finset.sum_nonneg fun l _ ↦ hnf l
  have h1 : hTop_g ≤ M * E := hhTop.trans (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  have h2 : ∑ l : Fin 3, nfTop l ≤ 3 * M * (1 + C_p) * E := by
    have hsum1 : ∑ l : Fin 3, nfTop l ≤ ∑ l : Fin 3, M * (nf l + nu l + C_p * E) :=
      Finset.sum_le_sum fun l _ ↦ (hfTop l).trans (mul_le_mul_of_nonneg_left (by linarith) hM.le)
    have hsum2 : ∑ l : Fin 3, M * (nf l + nu l + C_p * E) =
        M * ((∑ l : Fin 3, nf l) + (∑ l : Fin 3, nu l) + 3 * (C_p * E)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
    nlinarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ hnu l]
  nlinarith

private lemma norm_iteratedGradient_restrictL_le {U V : Opens (EuclideanSpace ℝ (Fin 3))}
    (hUV : U ≤ V) (W : Wkp volume V 2 2) :
    ‖Wkp.iteratedGradient 1 (Wkp.restrictL hUV 2 W)‖ ≤ ‖Wkp.iteratedGradient 1 W‖ := by
  rw [Wkp.iteratedGradient_restrictL hUV 1 W]
  have hle : volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))) ≤
      (1 : ℝ≥0∞) • volume.restrict (V : Set (EuclideanSpace ℝ (Fin 3))) := by
    simpa only [one_smul] using Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hUV)
  have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (E := IteratedGradient (EuclideanSpace ℝ (Fin 3)) 1)
    (p := 2) (c := 1) (by simp) hle
  rw [ENNReal.toReal_one, Real.one_rpow] at hop
  simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _ hop _

private lemma restrictL_wkp2_eq_of_ae_mul_one
    {B₁ B₂ U : Opens (EuclideanSpace ℝ (Fin 3))} (hB₁B₂ : B₁ ≤ B₂) (hB₂U : B₂ ≤ U)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη_one : ∀ x ∈ (B₁ : Set _), η x = 1)
    {W : Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2 2}
    {wTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    {u : W1p volume U 2} (hW : Wkp.lowerOrder 1 W = wTop)
    (hwTop_val : W1p.value wTop =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
      (B₂ : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (fun x ↦ η x * W1p.value (W1p.restrictL hB₂U u) x)) :
    Wkp.lowerOrder 1 (Wkp.restrictL le_top 2 W) = W1p.restrictL (hB₁B₂.trans hB₂U) u := by
  have hlo : Wkp.lowerOrder 1 (Wkp.restrictL (U := B₁) le_top 2 W) = W1p.restrictL le_top wTop := by
    rw [Wkp.lowerOrder_restrictL le_top 1 W, hW]
    exact congrFun (congrArg DFunLike.coe (Wkp.restrictL_one (mu := volume) (p := 2) le_top)) wTop
  refine hlo.trans ?_
  apply W1p.ext_value
  apply Lp.ext
  have h1 := hwTop_val.filter_mono
    (ae_mono (Measure.restrict_mono_set volume (subset_univ (B₁ : Set _))))
  filter_upwards [W1p.value_restrictL_ae le_top wTop,
    W1p.value_restrictL_ae (hB₁B₂.trans hB₂U) u,
    (W1p.value_restrictL_ae hB₂U u).filter_mono (ae_mono (Measure.restrict_mono_set volume hB₁B₂)),
    h1, ae_restrict_mem B₁.isOpen.measurableSet] with x hres1 hres2 hres3 hwTopx hxB₁
  rw [hres1, hres2, hwTopx, indicator_of_mem (hB₁B₂ hxB₁), hη_one x hxB₁, one_mul, hres3]

private lemma real_stokes_final_bound_aux {C_dq E sum_f : ℝ} (hC : 0 ≤ C_dq) (hE : 0 ≤ E)
    (hf : sum_f ≤ E) :
    9 * (C_dq * E) ≤ (81 * C_dq + 1) * E ∧ sum_f + 81 * C_dq * E ≤ (81 * C_dq + 1) * E :=
  ⟨by nlinarith, by nlinarith⟩

private lemma interior_stokes_h2_ball_get_wkp
    {B₂ U : Opens (EuclideanSpace ℝ (Fin 3))} (hB₂U : B₂ ≤ U)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r C_p C_B M : ℝ} (hr : 0 < r)
    (hC_p : 0 ≤ C_p) (hC_B : 0 ≤ C_B) (hM_pos : 0 < M)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη_ts_ball : tsupport η ⊆ ball x₀ (3 * r / 2))
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p₀ : Lp ℝ 2 (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin 3))))}
    (hp₀_bound : ‖p₀‖ ≤ C_p * (∑ l : Fin 3, ‖W1p.gradient (W1p.restrictL hB₂U (u l))‖ +
      ∑ l : Fin 3, ‖Wkp.restrictL hB₂U 0 (f l)‖))
    {fTop : Fin 3 → Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))}
    {hTop : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    {uTop : Fin 3 → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    {pTop : Lp ℝ 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))}
    (hs_top : IsWeakStokesOn ⊤ fTop (W1p.value hTop) uTop pTop)
    (hhTop_supp : ∀ᵐ x ∂volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
      x ∉ tsupport η → W1p.value hTop x = 0)
    (hhTop_norm : ‖W1p.gradient hTop‖ ≤
      M * (‖W1p.restrictL hB₂U h‖ + ∑ l : Fin 3, ‖W1p.restrictL hB₂U (u l)‖))
    (hfTop_norm : ∀ l : Fin 3, ‖fTop l‖ ≤
      M * (‖Wkp.restrictL hB₂U 0 (f l)‖ + ‖W1p.restrictL hB₂U (u l)‖ + ‖p₀‖))
    (hcorr : ∀ {g : W1p volume ⊤ 2},
      (∀ᵐ x ∂volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))),
        x ∉ ball x₀ (3 * r / 2) → W1p.value g x = 0) →
      ∀ (k : Fin 3) {t : ℝ}, |t| < r / 4 →
        ∃ wt : Fin 3 → W1p volume ⊤ 2,
          ∑ l : Fin 3, w1pPartialDerivL (Ω := ⊤) l (wt l) =
            W1p.value (W1p.differenceQuotient le_rfl
              (EuclideanSpace.basisFun (Fin 3) ℝ k) t (mapsTo_univ ..) g) ∧
          ∀ l : Fin 3, ‖W1p.gradient (wt l)‖ ≤ C_B * ‖W1p.gradient g‖) :
    ∀ j : Fin 3, ∃ W : Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2 2,
      Wkp.lowerOrder 1 W = uTop j ∧
      ‖Wkp.iteratedGradient 1 W‖ ≤ 9 * ((4 * C_B * M + 3 * M * (1 + C_p)) *
        (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  have hC_dq_nn : 0 ≤ 4 * C_B * M + 3 * M * (1 + C_p) := by positivity
  have hE_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖ := by positivity
  have hp₀_E : ‖p₀‖ ≤ C_p * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
    refine hp₀_bound.trans (mul_le_mul_of_nonneg_left ?_ hC_p)
    have h1 : ∑ l : Fin 3, ‖W1p.gradient (W1p.restrictL hB₂U (u l))‖ ≤ ∑ l : Fin 3, ‖u l‖ :=
      Finset.sum_le_sum fun l _ ↦ (W1p.norm_gradient_le _).trans (W1p.norm_restrictL_le hB₂U (u l))
    have h2 : ∑ l : Fin 3, ‖Wkp.restrictL hB₂U 0 (f l)‖ ≤ ∑ l : Fin 3, ‖f l‖ :=
      Finset.sum_le_sum fun l _ ↦ Wkp.norm_restrictL_le hB₂U 0 (f l)
    linarith [norm_nonneg h]
  have hhTop_E : ‖W1p.gradient hTop‖ ≤ M * (‖h‖ + ∑ l : Fin 3, ‖u l‖) :=
    hhTop_norm.trans (mul_le_mul_of_nonneg_left
      (add_le_add (W1p.norm_restrictL_le hB₂U h)
        (Finset.sum_le_sum fun l _ ↦ W1p.norm_restrictL_le hB₂U (u l))) hM_pos.le)
  have hfTop_E : ∀ l : Fin 3, ‖fTop l‖ ≤ M * (‖f l‖ + ‖u l‖ + ‖p₀‖) := fun l ↦
    (hfTop_norm l).trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (Wkp.norm_restrictL_le hB₂U 0 (f l)) (W1p.norm_restrictL_le hB₂U (u l)))
      le_rfl) hM_pos.le)
  have hM_total := real_stokes_dq_bound_aux hC_B hM_pos (norm_nonneg h)
    (fun l ↦ norm_nonneg (f l)) (fun l ↦ norm_nonneg (u l)) hp₀_E hhTop_E hfTop_E
  exact fun j ↦ exists_wkp2_of_top_dq_bound (by linarith : 0 < r / 4) (mul_nonneg hC_dq_nn hE_nn)
    (uTop j) fun k {t} ht ↦ by
      obtain ⟨wt, hwt_div, hwt_norm⟩ := hcorr
        (hhTop_supp.mono fun x hx hxball ↦ hx (fun hxt ↦ hxball (hη_ts_ball hxt))) k ht
      exact (norm_gradient_differenceQuotient_le_of_div_correction hs_top k t
        (mul_nonneg hC_B (norm_nonneg _)) hwt_div hwt_norm j).trans hM_total

private lemma interior_stokes_h2_ball_finish
    {B₁ B₂ U : Opens (EuclideanSpace ℝ (Fin 3))}
    (hB₁B₂ : B₁ ≤ B₂) (hB₂U : B₂ ≤ U) (hB₁U : B₁ ≤ U)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη_one : ∀ x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin 3))), η x = 1)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    (hs : IsWeakStokesOn U f (W1p.value h) u p)
    {uTop : Fin 3 → W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2}
    (huTop_val : ∀ j : Fin 3,
      W1p.value (uTop j) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))]
        (B₂ : Set (EuclideanSpace ℝ (Fin 3))).indicator
          (fun x ↦ η x * W1p.value (W1p.restrictL hB₂U (u j)) x))
    {C_dq : ℝ} (hC_dq_nn : 0 ≤ C_dq)
    (UTop : Fin 3 → Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2 2)
    (hUTop_lo : ∀ j : Fin 3, Wkp.lowerOrder 1 (UTop j) = uTop j)
    (hUTop_norm : ∀ j : Fin 3,
      ‖Wkp.iteratedGradient 1 (UTop j)‖ ≤
        9 * (C_dq * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖))) :
    (∀ j : Fin 3, ∃ W : Wkp volume B₁ 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL hB₁U (u j) ∧
      ‖Wkp.iteratedGradient 1 W‖ ≤
        (81 * C_dq + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
    (∃ P : W1p volume B₁ 2,
      W1p.value P = Wkp.restrictL hB₁U 0 p ∧
      ‖W1p.gradient P‖ ≤
        (81 * C_dq + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  have hE_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖ := by positivity
  have hU₁_lo : ∀ j : Fin 3,
      Wkp.lowerOrder 1 (Wkp.restrictL (U := B₁) le_top 2 (UTop j)) =
        W1p.restrictL hB₁U (u j) := fun j ↦
    restrictL_wkp2_eq_of_ae_mul_one hB₁B₂ hB₂U hη_one (hUTop_lo j) (huTop_val j)
  have hU₁_norm : ∀ j : Fin 3,
      ‖Wkp.iteratedGradient 1 (Wkp.restrictL (U := B₁) le_top 2 (UTop j))‖ ≤
        9 * (C_dq * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := fun j ↦
    (norm_iteratedGradient_restrictL_le le_top (UTop j)).trans (hUTop_norm j)
  obtain ⟨P₁, hP₁_val, hP₁_grad⟩ :=
    exists_w1p_pressure_of_wkp2 (hs.restrict hB₁U)
      (fun j ↦ Wkp.restrictL le_top 2 (UTop j)) hU₁_lo
  simp only [Nat.cast_ofNat] at hP₁_grad
  have hsum_f : ∑ j : Fin 3, ‖f j‖ ≤ ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖ := by
    linarith [norm_nonneg h, Finset.sum_nonneg (s := Finset.univ)
      fun l (_ : l ∈ Finset.univ) ↦ norm_nonneg (u l)]
  have hfin := real_stokes_final_bound_aux hC_dq_nn hE_nn hsum_f
  refine ⟨fun j ↦ ⟨Wkp.restrictL le_top 2 (UTop j), hU₁_lo j, (hU₁_norm j).trans hfin.1⟩,
    P₁, hP₁_val, hP₁_grad.trans ?_⟩
  have hsum_le :
      ∑ j : Fin 3, (‖Wkp.restrictL hB₁U 0 (f j)‖ +
          3 * ‖Wkp.iteratedGradient 1 (Wkp.restrictL (U := B₁) le_top 2 (UTop j))‖) ≤
        (∑ j : Fin 3, ‖f j‖) + 81 * C_dq * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
    calc ∑ j : Fin 3, (‖Wkp.restrictL hB₁U 0 (f j)‖ +
            3 * ‖Wkp.iteratedGradient 1 (Wkp.restrictL (U := B₁) le_top 2 (UTop j))‖)
        ≤ ∑ j : Fin 3, (‖f j‖ +
            3 * (9 * (C_dq * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)))) :=
          Finset.sum_le_sum fun j _ ↦ add_le_add (Wkp.norm_restrictL_le hB₁U 0 (f j))
            (mul_le_mul_of_nonneg_left (hU₁_norm j) (by norm_num))
      _ = (∑ j : Fin 3, ‖f j‖) +
            81 * C_dq * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
          rw [Finset.sum_add_distrib]; simp; ring
  exact hsum_le.trans hfin.2

private lemma wkp_restrictL_zero_w1p_value {V U : Opens (EuclideanSpace ℝ (Fin 3))} (hVU : V ≤ U)
    (h : W1p volume U 2) : Wkp.restrictL hVU 0 (W1p.value h) = W1p.value (W1p.restrictL hVU h) :=
  Lp.ext <| (Wkp.value_restrictL_ae hVU 0 (W1p.value h)).mp <| (W1p.value_restrictL_ae hVU h).mono
    fun _ h2 h1 ↦ by rw [Wkp.value_zero, Wkp.value_zero] at h1; exact h1.trans h2.symm

/-- **Quantitative Interior Stokes $H^2 \times H^1$ Regularity on Concentric Balls**:
every weak Stokes solution $(u, p)$ on $U \supseteq B(x_0, 2r)$ belongs to
$H^2(B(x_0, r))^3 \times H^1(B(x_0, r))$ with estimate independent of $\|p\|_{L^2(U)}$. -/
theorem exists_interior_stokes_h2_ball (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U : Opens (EuclideanSpace ℝ (Fin 3))}
        (hB₂ : Metric.ball x₀ (2 * r) ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
        {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
        {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
        {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))},
        IsWeakStokesOn U f (W1p.value h) u p →
        let B₁ : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
        let hB₁U : B₁ ≤ U := (Metric.ball_subset_ball (by linarith)).trans hB₂
        (∀ j : Fin 3, ∃ W : Wkp volume B₁ 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL hB₁U (u j) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
        (∃ P : W1p volume B₁ 2,
          W1p.value P = Wkp.restrictL hB₁U 0 p ∧
          ‖W1p.gradient P‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  have hB₁B₂ : (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) ≤
      ⟨ball x₀ (2 * r), isOpen_ball⟩ := ball_subset_ball (by linarith)
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, -, hχ_one, -, -⟩ :=
    exists_radial_smooth_cutoff (r₁ := r) (r₂ := 3 * r / 2) hr (by linarith)
  let η : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ χ (x - x₀)
  have hη_ts_ball : tsupport η ⊆ ball x₀ (3 * r / 2) := fun x hx ↦ by
    have h1 : tsupport η = (fun x ↦ x - x₀) ⁻¹' tsupport χ :=
      tsupport_comp_eq_preimage χ (Homeomorph.subRight x₀)
    rw [h1, mem_preimage] at hx
    have hx' := hχ_ts hx; rwa [mem_ball_zero_iff, ← dist_eq_norm] at hx'
  have hη_one : ∀ x ∈ ((⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))), η x = 1 := fun x hx ↦
    hχ_one _ (by rw [← dist_eq_norm]; exact le_of_lt hx)
  obtain ⟨C_p, hC_p, hpress⟩ := exists_pressure_shift_bound_ball x₀ (by linarith : 0 < 2 * r)
  obtain ⟨C_B, hC_B, hcorr⟩ := exists_div_correction_differenceQuotient_ball x₀ hr
  obtain ⟨M, hM_pos, hloc⟩ := exists_localize_weakStokes_top
    (U := ⟨ball x₀ (2 * r), isOpen_ball⟩) (hχ_cd.comp (contDiff_id.sub contDiff_const))
    (hχ_cs.comp_homeomorph (Homeomorph.subRight x₀))
    (hη_ts_ball.trans (ball_subset_ball (by linarith)))
  refine ⟨81 * (4 * C_B * M + 3 * M * (1 + C_p)) + 1, by positivity, fun {U} hB₂ {f h u p} hs ↦ ?_⟩
  dsimp only
  have hB₂U : (⟨ball x₀ (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) ≤ U := hB₂
  have hs_res := hs.restrict hB₂U; rw [wkp_restrictL_zero_w1p_value hB₂U h] at hs_res
  obtain ⟨p₀, hs₀, hp₀_bound⟩ := hpress hs_res
  obtain ⟨fTop, hTop, uTop, pTop, hs_top, huTop_val, hhTop_supp, hhTop_norm, hfTop_norm⟩ := hloc hs₀
  choose UTop hUTop_lo hUTop_norm using interior_stokes_h2_ball_get_wkp hB₂U hr hC_p hC_B hM_pos
    hη_ts_ball hp₀_bound hs_top hhTop_supp hhTop_norm hfTop_norm hcorr
  exact interior_stokes_h2_ball_finish hB₁B₂ hB₂U _ hη_one hs huTop_val (by positivity)
    UTop hUTop_lo hUTop_norm

end DifferenceQuotients

end TauCeti.PDE
