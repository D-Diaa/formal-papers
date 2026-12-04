/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.SpacetimeProduct

import PaperLib.Analysis.Wave.WkpSmoothMul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Cubic Spacetime Sobolev Product Algebra with Smooth Coefficient

This module combines the spatial smooth-coefficient multiplication `HyperbolicWave.wkpKerSmoothMul`
and the bilinear spacetime Sobolev product `HyperbolicWave.spacetimeMulSub` to construct the
symmetric continuous trilinear multiplication operator
`(u₀, u₁, u₂) ↦ h · u₀ · u₁ · u₂` on `TauCeti.obsSourceSubmodule R s T` (`3 ≤ s`, `0 ≤ T`):

1. **Temporal Derivative Slices of Smooth Coefficients (`timeSliceDeriv`)**:
   iterates Fréchet differentiation along `PaperLib.spacetimeBasisTime` and bounds
   `‖D^a_x (∂_t^j h(t, ·))(x)‖ ≤ ‖D^{a+j} h(t, x)‖` together with the exact time-derivative
   `HasDerivAt (fun σ ↦ D^a_x (timeSliceDeriv h j σ) x) (D^a_x (timeSliceDeriv h (j + 1) σ) x) σ`.
2. **Smooth-Coefficient Multiplication on Active Sources (`obsSourceSmoothMul`)**:
   packages `u ↦ h · u` on `obsSourceSubmodule R s T` via Leibniz's rule across time slices,
   with operator norm bounded by `((s : ℝ) + 1) * 2 ^ (s + 1) * M_h` whenever
   `HasCompactCkBound s (spacetimeCylinderCompact T R) M_h h`.
3. **Symmetric Trilinear Cubic Operator (`cubicProdOp`)**:
   composes `obsSourceSmoothMul` with two applications of `spacetimeMulSub`, proves full
   `S₃`-permutation symmetry (`cubicProdOp_perm`) when `0 < T`, pointwise continuous representative
   agreement (`continuousRep_cubicProdOp`), and the sharp `cubicProdBound s * M_h` operator norm
   bound (`norm_cubicProdOp_le`).

## Main declarations

* `HyperbolicWave.timeSliceDeriv`
* `HyperbolicWave.contDiff_timeSliceDeriv`
* `HyperbolicWave.norm_iteratedFDeriv_timeSliceDeriv_le`
* `HyperbolicWave.obsSourceSmoothMul`
* `HyperbolicWave.norm_obsSourceSmoothMul_le`
* `HyperbolicWave.norm_slice_obsSourceSmoothMul_le`
* `HyperbolicWave.continuousRep_obsSourceSmoothMul`
* `HyperbolicWave.cubicProdBound`
* `HyperbolicWave.cubicProdBound_pos`
* `HyperbolicWave.cubicProdOp`
* `HyperbolicWave.cubicProdOp_perm`
* `HyperbolicWave.norm_cubicProdOp_le`
* `HyperbolicWave.continuousRep_cubicProdOp`

## Source correspondence

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), §6.3.
* M. E. Taylor, *Partial Differential Equations III* (Springer, 2011), Ch. 13, Prop. 3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Temporal derivatives of smooth spacetime coefficients -/

private def spatialInclL : E3 →L[ℝ] TauCeti.Spacetime3 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E3 ℝ)

private lemma spatialInclL_apply (x : E3) : spatialInclL x = TauCeti.mkSpacetime 0 x :=
  (TauCeti.mkSpacetime_def 0 x).symm

private lemma norm_spatialInclL_le : ‖spatialInclL‖ ≤ 1 :=
  WithLp.norm_prodContinuousLinearEquiv_symm_comp_inl_le_one 2 ℝ E3 ℝ

private lemma norm_spacetimeBasisTime_eq_one : ‖(PaperLib.spacetimeBasisTime (n := 3))‖ = 1 := by
  have hsq : ‖(PaperLib.spacetimeBasisTime (n := 3))‖ ^ 2 =
      ‖(PaperLib.spacetimeBasisTime (n := 3)).fst‖ ^ 2 +
        ‖(PaperLib.spacetimeBasisTime (n := 3)).snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (PaperLib.spacetimeBasisTime (n := 3))
  rw [PaperLib.spacetimeBasisTime_fst, PaperLib.spacetimeBasisTime_snd 3,
    norm_zero, norm_one] at hsq
  nlinarith [norm_nonneg (PaperLib.spacetimeBasisTime (n := 3))]

private lemma mkSpacetime_eq_add_spatialInclL (t : ℝ) (x : E3) :
    TauCeti.mkSpacetime t x = TauCeti.mkSpacetime t 0 + spatialInclL x := by
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext (by simp [spatialInclL_apply]) (by simp [spatialInclL_apply])

private lemma mkSpacetime_eq_add_smul_time (t : ℝ) (x : E3) :
    TauCeti.mkSpacetime t x = TauCeti.mkSpacetime 0 x + t • PaperLib.spacetimeBasisTime := by
  apply (WithLp.ext_iff 2).mpr
  exact Prod.ext (by simp) (by simp)

private def timeDerivSpacetime (h : TauCeti.Spacetime3 → ℝ) : ℕ → TauCeti.Spacetime3 → ℝ
  | 0 => h
  | j + 1 => fun p ↦ fderiv ℝ (timeDerivSpacetime h j) p PaperLib.spacetimeBasisTime

private lemma contDiff_timeDerivSpacetime {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (j : ℕ) : ContDiff ℝ ∞ (timeDerivSpacetime h j) := by
  induction j with
  | zero => exact hh
  | succ j ih =>
    change ContDiff ℝ ∞ (fun p ↦ fderiv ℝ (timeDerivSpacetime h j) p PaperLib.spacetimeBasisTime)
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma norm_iteratedFDeriv_timeDerivSpacetime_le {h : TauCeti.Spacetime3 → ℝ}
    (hh : ContDiff ℝ ∞ h) (a j : ℕ) (p : TauCeti.Spacetime3) :
    ‖iteratedFDeriv ℝ a (timeDerivSpacetime h j) p‖ ≤ ‖iteratedFDeriv ℝ (a + j) h p‖ := by
  induction j generalizing a with
  | zero => simp [timeDerivSpacetime]
  | succ j ih =>
    have hstep := (contDiff_timeDerivSpacetime hh j).norm_iteratedFDeriv_fderiv_apply_le
      (i := a) (by simp) PaperLib.spacetimeBasisTime p
    rw [norm_spacetimeBasisTime_eq_one, mul_one] at hstep
    exact hstep.trans ((ih (a + 1)).trans_eq (by rw [Nat.add_assoc, Nat.add_comm 1 j]))

/-- Smooth spatial slice `x ↦ ∂_t^j h(t, x)` of a smooth spacetime function `h`. -/
def timeSliceDeriv (h : TauCeti.Spacetime3 → ℝ) (j : ℕ) (t : ℝ) (x : E3) : ℝ :=
  timeDerivSpacetime h j (TauCeti.mkSpacetime t x)

/-- Order-zero time slice evaluation of `timeSliceDeriv`. -/
@[simp]
theorem timeSliceDeriv_zero (h : TauCeti.Spacetime3 → ℝ) (t : ℝ) (x : E3) :
    timeSliceDeriv h 0 t x = h (TauCeti.mkSpacetime t x) := (rfl)

/-- Every spatial slice `timeSliceDeriv h j t` is `C^∞` on `ℝ³`. -/
theorem contDiff_timeSliceDeriv {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (j : ℕ) (t : ℝ) : ContDiff ℝ ∞ (timeSliceDeriv h j t) := by
  have hfn : timeSliceDeriv h j t =
      fun x : E3 ↦ timeDerivSpacetime h j (TauCeti.mkSpacetime t 0 + spatialInclL x) := by
    ext x
    dsimp only [timeSliceDeriv]
    rw [mkSpacetime_eq_add_spatialInclL]
  rw [hfn]
  exact (contDiff_timeDerivSpacetime hh j).comp (contDiff_const.add spatialInclL.contDiff)

private lemma iteratedFDeriv_timeSliceDeriv_eq {h : TauCeti.Spacetime3 → ℝ}
    (hh : ContDiff ℝ ∞ h) (a j : ℕ) (t : ℝ) (x : E3) :
    iteratedFDeriv ℝ a (timeSliceDeriv h j t) x =
      (iteratedFDeriv ℝ a (timeDerivSpacetime h j)
        (TauCeti.mkSpacetime t x)).compContinuousLinearMap fun _ ↦ spatialInclL := by
  let fshift : TauCeti.Spacetime3 → ℝ :=
    fun p ↦ timeDerivSpacetime h j (TauCeti.mkSpacetime t 0 + p)
  have hfshift_cd : ContDiff ℝ ∞ fshift :=
    (contDiff_timeDerivSpacetime hh j).comp (contDiff_const.add contDiff_id)
  have hcomp : timeSliceDeriv h j t = fshift ∘ spatialInclL := by
    ext y
    dsimp only [timeSliceDeriv, Function.comp_apply, fshift]
    rw [mkSpacetime_eq_add_spatialInclL t y]
  rw [hcomp, spatialInclL.iteratedFDeriv_comp_right hfshift_cd x (mod_cast le_top)]
  dsimp only [fshift]
  rw [iteratedFDeriv_comp_add_left a (TauCeti.mkSpacetime t 0) (spatialInclL x),
    ← mkSpacetime_eq_add_spatialInclL]

/-- Spatial derivative bound `‖D^a_x (∂_t^j h(t, ·))(x)‖ ≤ ‖D^{a+j} h(t, x)‖`. -/
theorem norm_iteratedFDeriv_timeSliceDeriv_le {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (a j : ℕ) (t : ℝ) (x : E3) :
    ‖iteratedFDeriv ℝ a (timeSliceDeriv h j t) x‖ ≤
      ‖iteratedFDeriv ℝ (a + j) h (TauCeti.mkSpacetime t x)‖ := by
  rw [iteratedFDeriv_timeSliceDeriv_eq hh]
  have h1 := (iteratedFDeriv ℝ a (timeDerivSpacetime h j)
    (TauCeti.mkSpacetime t x)).norm_compContinuousLinearMap_le (fun _ : Fin a ↦ spatialInclL)
  have hprod : ∏ _ : Fin a, ‖spatialInclL‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) norm_spatialInclL_le
  have h2 := h1.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
  exact h2.trans (norm_iteratedFDeriv_timeDerivSpacetime_le hh a j (TauCeti.mkSpacetime t x))

private lemma hasDerivAt_iteratedFDeriv_timeSliceDeriv {h : TauCeti.Spacetime3 → ℝ}
    (hh : ContDiff ℝ ∞ h) (a j : ℕ) (x : E3) (σ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h j τ) x)
      (iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) σ) x) σ := by
  let L : (TauCeti.Spacetime3 [×a]→L[ℝ] ℝ) →L[ℝ] (E3 [×a]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin a ↦ spatialInclL)
  let G := iteratedFDeriv ℝ a (timeDerivSpacetime h j)
  have hG_cd : ContDiff ℝ ∞ G :=
    (contDiff_timeDerivSpacetime hh j).iteratedFDeriv_right (by simp)
  have hcurve : HasDerivAt (fun τ : ℝ ↦ TauCeti.mkSpacetime τ x) PaperLib.spacetimeBasisTime σ := by
    have heq : (fun τ : ℝ ↦ TauCeti.mkSpacetime τ x) =
        fun τ : ℝ ↦ TauCeti.mkSpacetime 0 x + τ • PaperLib.spacetimeBasisTime :=
      funext fun τ ↦ mkSpacetime_eq_add_smul_time τ x
    rw [heq]
    have hsm : HasDerivAt (fun τ : ℝ ↦ τ • (PaperLib.spacetimeBasisTime (n := 3)))
        ((1 : ℝ) • (PaperLib.spacetimeBasisTime (n := 3))) σ :=
      (hasDerivAt_id σ).smul_const (PaperLib.spacetimeBasisTime (n := 3))
    rw [one_smul] at hsm
    exact hsm.const_add (TauCeti.mkSpacetime 0 x)
  have hG_deriv : HasDerivAt (fun τ : ℝ ↦ G (TauCeti.mkSpacetime τ x))
      (fderiv ℝ G (TauCeti.mkSpacetime σ x) PaperLib.spacetimeBasisTime) σ :=
    ((hG_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt σ hcurve
  have hL_deriv := L.hasFDerivAt.comp_hasDerivAt σ hG_deriv
  have hfun : (fun τ : ℝ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h j τ) x) =
      (L ∘ fun τ : ℝ ↦ G (TauCeti.mkSpacetime τ x)) := by
    funext τ
    exact iteratedFDeriv_timeSliceDeriv_eq hh a j τ x
  have hder_eq : L (fderiv ℝ G (TauCeti.mkSpacetime σ x) PaperLib.spacetimeBasisTime) =
      iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) σ) x := by
    dsimp only [G, L]
    rw [← (contDiff_timeDerivSpacetime hh j).iteratedFDeriv_fderiv_apply (i := a) (by simp)
      PaperLib.spacetimeBasisTime (TauCeti.mkSpacetime σ x)]
    change ((iteratedFDeriv ℝ a (timeDerivSpacetime h (j + 1))
        (TauCeti.mkSpacetime σ x)).compContinuousLinearMap fun _ ↦ spatialInclL) =
      iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) σ) x
    exact (iteratedFDeriv_timeSliceDeriv_eq hh a (j + 1) σ x).symm
  rw [hfun, ← hder_eq]
  exact hL_deriv

private lemma continuous_mkSpacetime_prod :
    Continuous (fun p : ℝ × E3 ↦ TauCeti.mkSpacetime p.1 p.2) := by
  have heq : (fun p : ℝ × E3 ↦ TauCeti.mkSpacetime p.1 p.2) =
      fun p : ℝ × E3 ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm (p.2, p.1) :=
    funext fun p ↦ TauCeti.mkSpacetime_def p.1 p.2
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
    (continuous_snd.prodMk continuous_fst)

private lemma norm_iteratedFDeriv_timeSliceDeriv_diff_le {h : TauCeti.Spacetime3 → ℝ}
    (hh : ContDiff ℝ ∞ h) {R M_loc : ℝ} (a j : ℕ) {t τ : ℝ}
    (hloc : ∀ σ ∈ Set.uIcc t τ, ∀ x ∈ closedBall (0 : E3) R,
      ‖iteratedFDeriv ℝ (a + (j + 1)) h (TauCeti.mkSpacetime σ x)‖ ≤ M_loc)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) :
    ‖iteratedFDeriv ℝ a (timeSliceDeriv h j τ - timeSliceDeriv h j t) x‖ ≤ M_loc * |τ - t| := by
  have hcd_τ : ContDiffAt ℝ a (timeSliceDeriv h j τ) x :=
    ((contDiff_timeSliceDeriv hh j τ).of_le (by simp : (a : WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hcd_t : ContDiffAt ℝ a (timeSliceDeriv h j t) x :=
    ((contDiff_timeSliceDeriv hh j t).of_le (by simp : (a : WithTop ℕ∞) ≤ ∞)).contDiffAt
  rw [iteratedFDeriv_sub_apply (f := timeSliceDeriv h j τ) (g := timeSliceDeriv h j t)
    hcd_τ hcd_t]
  have hdiff : ∀ σ ∈ Set.uIcc t τ,
      DifferentiableAt ℝ (fun y : ℝ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h j y) x) σ := fun σ _ ↦
    (hasDerivAt_iteratedFDeriv_timeSliceDeriv hh a j x σ).differentiableAt
  have hbound : ∀ σ ∈ Set.uIcc t τ,
      ‖deriv (fun y : ℝ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h j y) x) σ‖ ≤ M_loc := fun σ hσ ↦ by
    rw [(hasDerivAt_iteratedFDeriv_timeSliceDeriv hh a j x σ).deriv]
    exact (norm_iteratedFDeriv_timeSliceDeriv_le hh a (j + 1) σ x).trans (hloc σ hσ x hx)
  have hmv := (convex_Icc (min t τ) (max t τ)).norm_image_sub_le_of_norm_deriv_le hdiff hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs] using hmv

private lemma norm_iteratedFDeriv_timeSliceDeriv_taylor_le {h : TauCeti.Spacetime3 → ℝ}
    (hh : ContDiff ℝ ∞ h) {R M_loc : ℝ} (a j : ℕ) {t τ : ℝ}
    (hloc : ∀ σ ∈ Set.uIcc t τ, ∀ x ∈ closedBall (0 : E3) R,
      ‖iteratedFDeriv ℝ (a + (j + 2)) h (TauCeti.mkSpacetime σ x)‖ ≤ M_loc)
    {x : E3} (hx : x ∈ closedBall (0 : E3) R) :
    ‖iteratedFDeriv ℝ a (timeSliceDeriv h j τ - timeSliceDeriv h j t -
        (τ - t) • timeSliceDeriv h (j + 1) t) x‖ ≤ M_loc * |τ - t| ^ 2 := by
  have hcd_τ : ContDiffAt ℝ a (timeSliceDeriv h j τ) x :=
    ((contDiff_timeSliceDeriv hh j τ).of_le (by simp : (a : WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hcd_t : ContDiffAt ℝ a (timeSliceDeriv h j t) x :=
    ((contDiff_timeSliceDeriv hh j t).of_le (by simp : (a : WithTop ℕ∞) ≤ ∞)).contDiffAt
  have hcd_d : ContDiffAt ℝ a (timeSliceDeriv h (j + 1) t) x :=
    ((contDiff_timeSliceDeriv hh (j + 1) t).of_le (by simp : (a : WithTop ℕ∞) ≤ ∞)).contDiffAt
  rw [iteratedFDeriv_sub_apply (f := timeSliceDeriv h j τ - timeSliceDeriv h j t)
      (g := (τ - t) • timeSliceDeriv h (j + 1) t) (hcd_τ.sub hcd_t) (hcd_d.const_smul (τ - t)),
    iteratedFDeriv_sub_apply (f := timeSliceDeriv h j τ) (g := timeSliceDeriv h j t) hcd_τ hcd_t,
    iteratedFDeriv_const_smul_apply hcd_d]
  let Φ : ℝ → E3 [×a]→L[ℝ] ℝ := fun σ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h j σ) x
  let d0 : E3 [×a]→L[ℝ] ℝ := iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) t) x
  let ψ : ℝ → E3 [×a]→L[ℝ] ℝ := fun σ ↦ Φ σ - Φ t - (σ - t) • d0
  have hd_ψ : ∀ σ : ℝ, HasDerivAt ψ
      (iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) σ) x - d0) σ := fun σ ↦ by
    have h1 := (hasDerivAt_iteratedFDeriv_timeSliceDeriv hh a j x σ).sub_const (Φ t)
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - t) • d0) ((1 : ℝ) • d0) σ :=
      ((hasDerivAt_id σ).sub_const t).smul_const d0
    rw [one_smul] at h2
    exact h1.sub h2
  have hdiff_d : ∀ σ : ℝ,
      DifferentiableAt ℝ (fun y : ℝ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) y) x) σ :=
    fun σ ↦ (hasDerivAt_iteratedFDeriv_timeSliceDeriv hh a (j + 1) x σ).differentiableAt
  have hbound_ψ : ∀ σ ∈ Set.uIcc t τ,
      ‖deriv ψ σ‖ ≤ M_loc * |τ - t| := fun σ hσ ↦ by
    rw [(hd_ψ σ).deriv]
    have hbound1 : ∀ z ∈ Set.uIcc t σ,
        ‖deriv (fun y : ℝ ↦ iteratedFDeriv ℝ a (timeSliceDeriv h (j + 1) y) x) z‖ ≤ M_loc :=
      fun z hz ↦ by
        rw [(hasDerivAt_iteratedFDeriv_timeSliceDeriv hh a (j + 1) x z).deriv]
        have hz_sub : z ∈ Set.uIcc t τ := Set.uIcc_subset_uIcc_left hσ hz
        exact (norm_iteratedFDeriv_timeSliceDeriv_le hh a (j + 2) z x).trans (hloc z hz_sub x hx)
    have hmv1 := (convex_Icc (min t σ) (max t σ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hdiff_d z) hbound1 Set.left_mem_uIcc Set.right_mem_uIcc
    have hdist : |σ - t| ≤ |τ - t| := by
      rcases le_total t τ with hle | hle
      · rw [Set.uIcc_of_le hle] at hσ
        rw [abs_of_nonneg (sub_nonneg.mpr hσ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hσ.2]
      · rw [Set.uIcc_of_ge hle] at hσ
        rw [abs_of_nonpos (sub_nonpos.mpr hσ.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hσ.1]
    have hMloc_nonneg : 0 ≤ M_loc :=
      (norm_nonneg _).trans ((norm_iteratedFDeriv_timeSliceDeriv_le hh a (j + 2) t x).trans
        (hloc t Set.left_mem_uIcc x hx))
    rw [Real.norm_eq_abs] at hmv1
    exact hmv1.trans (mul_le_mul_of_nonneg_left hdist hMloc_nonneg)
  have hmv2 := (convex_Icc (min t τ) (max t τ)).norm_image_sub_le_of_norm_deriv_le
    (fun σ _ ↦ (hd_ψ σ).differentiableAt) hbound_ψ Set.left_mem_uIcc Set.right_mem_uIcc
  have hψt : ψ t = 0 := by simp [ψ]
  rw [hψt, sub_zero, Real.norm_eq_abs] at hmv2
  exact hmv2.trans_eq (by ring)

/-! ### 2. Smooth-coefficient multiplication on active spacetime sources -/

private def clamp0T (T t : ℝ) : ℝ := min T (max 0 t)

private lemma clamp0T_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp0T T t ∈ Set.Icc 0 T :=
  ⟨le_min hT (le_max_left 0 t), min_le_left T _⟩

private lemma clamp0T_of_mem_Icc {T t : ℝ} (ht : t ∈ Set.Icc 0 T) : clamp0T T t = t := by
  simp only [clamp0T, max_eq_right ht.1, min_eq_right ht.2]

private lemma clamp0T_of_lt_zero {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t < 0) :
    clamp0T T t = 0 := by
  simp only [clamp0T, max_eq_left ht.le, min_eq_right hT]

private lemma clamp0T_of_gt_top {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : T < t) :
    clamp0T T t = T := by
  have ht0 : 0 ≤ t := hT.trans ht.le
  simp only [clamp0T, max_eq_right ht0, min_eq_left ht.le]

private lemma abs_clamp0T_sub_le (T t τ : ℝ) : |clamp0T T τ - clamp0T T t| ≤ |τ - t| := by
  have h1 : dist (max 0 τ) (max 0 t) ≤ dist τ t := by
    simpa using (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul τ t
  have h2 : dist (min T (max 0 τ)) (min T (max 0 t)) ≤ dist (max 0 τ) (max 0 t) := by
    simpa using (LipschitzWith.id.const_min T).dist_le_mul (max 0 τ) (max 0 t)
  simpa only [clamp0T, Real.dist_eq] using h2.trans h1

private lemma obsSource_slice_mem_ker {R T : ℝ} {s k : ℕ} (hk : k ≤ s)
    (u : TauCeti.obsSourceSubmodule R s T) (t : ℝ) :
    TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) (s - k)
        (u.1.slice k hk t) = 0 := by
  have hmem := (TauCeti.mem_obsSourceSubmodule_iff u.1).mp u.2
  have h := congrArg (fun f : TauCeti.SpacetimeSobolev _ s T ↦ f.slice k hk t) hmem
  simpa only [TauCeti.SpacetimeSobolev.restrictSpatial_slice,
    TauCeti.SpacetimeSobolev.zero_slice] using h

private lemma obsSource_lowerOrderIter_mem_ker {R T : ℝ} {s m i : ℕ} (hm : m ≤ s - i)
    (hi : i ≤ s) (u : TauCeti.obsSourceSubmodule R s T) (t : ℝ) :
    TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) m
        (TauCeti.Wkp.lowerOrderIter hm (u.1.slice i hi t)) = 0 := by
  rw [TauCeti.Wkp.restrictL_lowerOrderIter, obsSource_slice_mem_ker hi u t,
    TauCeti.Wkp.lowerOrderIter_zero]

private lemma slice_le_of_le {s k i : ℕ} (hk : k ≤ s) (hi : i ≤ k) : i ≤ s := hi.trans hk

private lemma order_le_of_le (s : ℕ) {k i : ℕ} (hi : i ≤ k) : s - k ≤ s - i :=
  Nat.sub_le_sub_left hi s

private def smoothMulTerm (R : ℝ) {T : ℝ} (s : ℕ) (h : TauCeti.Spacetime3 → ℝ)
    (u : TauCeti.obsSourceSubmodule R s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - k) :=
  if hi : i ≤ k then
    (k.choose i : ℝ) •
      wkpKerSmoothMul R (s - k) (timeSliceDeriv h (k - i) (clamp0T T t))
        (TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
          (u.1.slice i (slice_le_of_le hk hi) t))
  else 0

private lemma smoothMulTerm_of_le (R : ℝ) {T : ℝ} (s : ℕ)
    (h : TauCeti.Spacetime3 → ℝ) (u : TauCeti.obsSourceSubmodule R s T) {k i : ℕ} (hk : k ≤ s)
    (hi : i ≤ k) (t : ℝ) :
    smoothMulTerm R s h u k hk t i =
      (k.choose i : ℝ) •
        wkpKerSmoothMul R (s - k) (timeSliceDeriv h (k - i) (clamp0T T t))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
            (u.1.slice i (slice_le_of_le hk hi) t)) :=
  dite_eq_left hi

private lemma smoothMulTerm_add (R : ℝ) {T : ℝ} (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u v : TauCeti.obsSourceSubmodule R s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    smoothMulTerm R s h (u + v) k hk t i =
      smoothMulTerm R s h u k hk t i + smoothMulTerm R s h v k hk t i := by
  by_cases hi : i ≤ k
  · simp only [smoothMulTerm_of_le R s h _ hk hi, Submodule.coe_add,
      TauCeti.SpacetimeSobolev.add_slice]
    rw [← TauCeti.Wkp.lowerOrderIterL_apply, map_add, TauCeti.Wkp.lowerOrderIterL_apply,
      TauCeti.Wkp.lowerOrderIterL_apply]
    rw [wkpKerSmoothMul_add (contDiff_timeSliceDeriv hh _ _)
      (obsSource_lowerOrderIter_mem_ker _ _ u t) (obsSource_lowerOrderIter_mem_ker _ _ v t),
      smul_add]
  · simp [smoothMulTerm, hi]

private lemma smoothMulTerm_smul (R : ℝ) {T : ℝ} (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ)
    (u : TauCeti.obsSourceSubmodule R s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) (i : ℕ) :
    smoothMulTerm R s h (c • u) k hk t i = c • smoothMulTerm R s h u k hk t i := by
  by_cases hi : i ≤ k
  · simp only [smoothMulTerm_of_le R s h _ hk hi, Submodule.coe_smul,
      TauCeti.SpacetimeSobolev.smul_slice, ← TauCeti.Wkp.lowerOrderIterL_apply, map_smul]
    rw [TauCeti.Wkp.lowerOrderIterL_apply,
      wkpKerSmoothMul_smul (contDiff_timeSliceDeriv hh _ _) c
        (obsSource_lowerOrderIter_mem_ker _ _ u t), smul_comm c]
  · simp [smoothMulTerm, hi]

private lemma continuousOn_smoothMulTerm (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) (k : ℕ) (hk : k ≤ s) (i : ℕ) :
    ContinuousOn (fun t ↦ smoothMulTerm R s h u k hk t i) (Set.Icc 0 (max 0 T)) := by
  by_cases hi : i ≤ k
  · let m := s - k
    let j := k - i
    let w : ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 m := fun t ↦
      TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi) (u.1.slice i (slice_le_of_le hk hi) t)
    have hw_cont : ContinuousOn w (Set.Icc 0 (max 0 T)) := by
      simpa only [Function.comp_def, TauCeti.Wkp.lowerOrderIterL_apply] using
        (TauCeti.Wkp.lowerOrderIterL m (order_le_of_le s hi)).continuous.comp_continuousOn
          (u.1.continuousOn_slice i (slice_le_of_le hk hi))
    have hw_ker : ∀ t, TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (w t) = 0 :=
      fun t ↦ obsSource_lowerOrderIter_mem_ker _ _ u t
    obtain ⟨M_loc, hMloc_pos, hMloc⟩ :=
      TauCeti.exists_hasCompactCkBound_of_contDiff
        ((isCompact_Icc.prod (isCompact_closedBall (0 : E3) R)).image continuous_mkSpacetime_prod)
        hh (s + 1)
    rw [TauCeti.hasCompactCkBound_iff] at hMloc
    have hcont_unscaled : ContinuousOn
        (fun t ↦ wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T t)) (w t))
        (Set.Icc 0 (max 0 T)) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      let C₁ : ℝ := 2 ^ (m + 1) * M_loc * (‖u‖ + 1)
      let C₂ : ℝ := 2 ^ (m + 1) * M_loc
      have hC1 : 0 < C₁ := by positivity
      have hC2 : 0 < C₂ := by positivity
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousWithinAt_iff.mp (hw_cont t ht) (ε / (2 * C₂)) (by positivity)
      let δ := min δ₁ (ε / (2 * C₁))
      refine ⟨δ, lt_min hδ₁_pos (by positivity), fun τ hτ hdist ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub_eq : wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T τ)) (w τ) -
            wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T t)) (w t) =
          wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T τ) -
            timeSliceDeriv h j (clamp0T T t)) (w τ) +
          wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T t)) (w τ - w t) := by
        rw [wkpKerSmoothMul_sub_coeff (contDiff_timeSliceDeriv hh _ _)
          (contDiff_timeSliceDeriv hh _ _) (hw_ker τ),
          wkpKerSmoothMul_sub (contDiff_timeSliceDeriv hh _ _) (hw_ker τ) (hw_ker t)]
        abel
      rw [hsub_eq]
      have hloc_diff : ∀ σ ∈ Set.uIcc (clamp0T T t) (clamp0T T τ), ∀ x ∈ closedBall (0 : E3) R,
          ∀ a ≤ m, ‖iteratedFDeriv ℝ (a + (j + 1)) h (TauCeti.mkSpacetime σ x)‖ ≤ M_loc :=
        fun σ hσ x hx a ha ↦ hMloc.2 (a + (j + 1)) (by omega) _
          ⟨(σ, x), ⟨Set.uIcc_subset_Icc (clamp0T_mem_Icc hT t) (clamp0T_mem_Icc hT τ) hσ, hx⟩,
            rfl⟩
      have hn1 : ‖wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T τ) -
            timeSliceDeriv h j (clamp0T T t)) (w τ)‖ ≤
          2 ^ (m + 1) * (M_loc * |τ - t|) * ‖w τ‖ := by
        refine norm_wkpKerSmoothMul_le (M_g := M_loc * |τ - t|)
          ((contDiff_timeSliceDeriv hh j _).sub (contDiff_timeSliceDeriv hh j _))
          (mul_nonneg hMloc_pos.le (abs_nonneg _))
          (fun a ha x hx ↦ ?_) (hw_ker τ)
        exact (norm_iteratedFDeriv_timeSliceDeriv_diff_le hh a j
          (fun σ hσ y hy ↦ hloc_diff σ hσ y hy a ha) hx).trans
          (mul_le_mul_of_nonneg_left (abs_clamp0T_sub_le T t τ) hMloc_pos.le)
      have hn1' : ‖wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T τ) -
            timeSliceDeriv h j (clamp0T T t)) (w τ)‖ < ε / 2 := by
        have hwt : ‖w τ‖ ≤ ‖u‖ + 1 := by
          have h1 : ‖w τ‖ ≤ ‖u.1‖ := (TauCeti.Wkp.norm_lowerOrderIter_le _ _).trans
            (u.1.norm_slice_le i (slice_le_of_le hk hi) τ)
          exact h1.trans (lt_add_one _).le
        have hlt_tau : |τ - t| < ε / (2 * C₁) := by
          rw [← Real.dist_eq]
          exact hdist.trans_le (min_le_right _ _)
        refine hn1.trans_lt ?_
        calc 2 ^ (m + 1) * (M_loc * |τ - t|) * ‖w τ‖
            ≤ 2 ^ (m + 1) * (M_loc * |τ - t|) * (‖u‖ + 1) :=
              mul_le_mul_of_nonneg_left hwt (by positivity)
          _ = C₁ * |τ - t| := by dsimp only [C₁]; ring
          _ < C₁ * (ε / (2 * C₁)) := mul_lt_mul_of_pos_left hlt_tau hC1
          _ = ε / 2 := by field_simp [hC1.ne']
      have hw_sub_ker : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
          (TauCeti.extComplOpens_le (⊤ : Opens E3)
            (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (w τ - w t) = 0 := by
        rw [map_sub, hw_ker τ, hw_ker t, sub_zero]
      have hn2 : ‖wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T t)) (w τ - w t)‖ ≤
          C₂ * ‖w τ - w t‖ := by
        refine norm_wkpKerSmoothMul_le (M_g := M_loc) (contDiff_timeSliceDeriv hh j _) hMloc_pos.le
          (fun a ha x hx ↦ ?_) hw_sub_ker
        exact (norm_iteratedFDeriv_timeSliceDeriv_le hh a j _ x).trans
          (hMloc.2 (a + j) (by omega) _ ⟨(clamp0T T t, x), ⟨clamp0T_mem_Icc hT t, hx⟩, rfl⟩)
      have hn2' : ‖wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T t)) (w τ - w t)‖ < ε / 2 := by
        have hwt : ‖w τ - w t‖ < ε / (2 * C₂) := by
          rw [← dist_eq_norm]
          exact hδ₁ hτ (hdist.trans_le (min_le_left _ _))
        refine hn2.trans_lt ?_
        calc C₂ * ‖w τ - w t‖ < C₂ * (ε / (2 * C₂)) := mul_lt_mul_of_pos_left hwt hC2
          _ = ε / 2 := by field_simp [hC2.ne']
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hfun : (fun t ↦ smoothMulTerm R s h u k hk t i) =
        fun t ↦ (k.choose i : ℝ) • wkpKerSmoothMul R m (timeSliceDeriv h j (clamp0T T t)) (w t) :=
      funext fun t ↦ smoothMulTerm_of_le R s h u hk hi t
    rw [hfun]
    exact continuousOn_const.smul hcont_unscaled
  · have hfun : (fun t ↦ smoothMulTerm R s h u k hk t i) = 0 :=
      funext fun t ↦ dite_eq_right hi
    rw [hfun]
    exact continuousOn_const

private lemma hasDerivWithinAt_wkpKerSmoothMul_timeSlice {R : ℝ} {h : TauCeti.Spacetime3 → ℝ}
    (hh : ContDiff ℝ ∞ h) {m j : ℕ} {S : Set ℝ} {t : ℝ}
    {v : ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    {v' : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hv_ker : ∀ τ, TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (v τ) = 0)
    (hv'_ker : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m v' = 0)
    (hv_deriv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt
      (fun τ ↦ wkpKerSmoothMul R m (timeSliceDeriv h j τ) (v τ))
      (wkpKerSmoothMul R m (timeSliceDeriv h (j + 1) t) (v t) +
        wkpKerSmoothMul R m (timeSliceDeriv h j t) v')
      S t := by
  let g := timeSliceDeriv h j
  let g' := timeSliceDeriv h (j + 1) t
  have hg_cd : ∀ τ, ContDiff ℝ ∞ (g τ) := fun τ ↦ contDiff_timeSliceDeriv hh j τ
  have hg'_cd : ContDiff ℝ ∞ g' := contDiff_timeSliceDeriv hh (j + 1) t
  let K_loc : Set TauCeti.Spacetime3 :=
    (fun p : ℝ × E3 ↦ TauCeti.mkSpacetime p.1 p.2) '' (closedBall t 1 ×ˢ closedBall (0 : E3) R)
  obtain ⟨M_loc, hMloc_pos, hMloc⟩ :=
    TauCeti.exists_hasCompactCkBound_of_contDiff
      (((isCompact_closedBall t 1).prod (isCompact_closedBall (0 : E3) R)).image
        continuous_mkSpacetime_prod)
      hh (m + j + 2)
  rw [TauCeti.hasCompactCkBound_iff] at hMloc
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let B := 2 ^ (m + 1) * M_loc
  have hB : 0 < B := by positivity
  have hdiff_o := (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hv_deriv))
    (show 0 < c / (3 * B) by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hv_deriv.continuousWithinAt
    (c / (3 * (B + 1))) (by positivity)
  let δ_ball := min 1 (min δ₂ (c / (3 * (B * (‖v t‖ + 1) + 1))))
  have hδ_pos : 0 < δ_ball := lt_min zero_lt_one (lt_min hδ₂_pos (by positivity))
  have hball : ∀ᶠ τ in 𝓝[S] t, τ ∈ Metric.ball t δ_ball :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos)
  filter_upwards [hdiff_o, self_mem_nhdsWithin, hball] with τ hτ_o hτ_S hτ_ball
  have hτ_c : dist (v τ) (v t) < c / (3 * (B + 1)) :=
    hδ₂ hτ_S (hτ_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_dist : |τ - t| < δ_ball := by
    rw [← Real.dist_eq]; exact hτ_ball
  have hτ_cb : τ ∈ closedBall t 1 := by
    rw [mem_closedBall, Real.dist_eq]
    exact (hτ_dist.trans_le (min_le_left _ _)).le
  have huicc_sub : ∀ σ ∈ Set.uIcc t τ, σ ∈ closedBall t 1 := fun σ hσ ↦ by
    rw [mem_closedBall, Real.dist_eq]
    have hdist1 : |τ - t| ≤ 1 := (hτ_dist.trans_le (min_le_left _ _)).le
    rcases le_total t τ with hle | hle
    · rw [Set.uIcc_of_le hle] at hσ
      rw [abs_of_nonneg (sub_nonneg.mpr hσ.1)]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist1
      linarith [hσ.2]
    · rw [Set.uIcc_of_ge hle] at hσ
      rw [abs_of_nonpos (sub_nonpos.mpr hσ.2)]
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist1
      linarith [hσ.1]
  have hcs : ContDiff ℝ ∞ ((τ - t) • g') := hg'_cd.const_smul (τ - t)
  have hsplit : wkpKerSmoothMul R m (g τ) (v τ) - wkpKerSmoothMul R m (g t) (v t) -
        (τ - t) • (wkpKerSmoothMul R m g' (v t) + wkpKerSmoothMul R m (g t) v') =
      wkpKerSmoothMul R m (g τ - g t - (τ - t) • g') (v t) +
        wkpKerSmoothMul R m (g τ - g t) (v τ - v t) +
        wkpKerSmoothMul R m (g t) (v τ - v t - (τ - t) • v') := by
    have h1 : wkpKerSmoothMul R m (g τ - g t - (τ - t) • g') (v t) =
        wkpKerSmoothMul R m (g τ) (v t) - wkpKerSmoothMul R m (g t) (v t) -
          (τ - t) • wkpKerSmoothMul R m g' (v t) := by
      rw [wkpKerSmoothMul_sub_coeff (g₁ := g τ - g t) (g₂ := (τ - t) • g')
          ((hg_cd τ).sub (hg_cd t)) hcs (hv_ker t),
        wkpKerSmoothMul_sub_coeff (hg_cd τ) (hg_cd t) (hv_ker t),
        wkpKerSmoothMul_smul_coeff (τ - t) hg'_cd (hv_ker t)]
    have h2 : wkpKerSmoothMul R m (g τ - g t) (v τ - v t) =
        wkpKerSmoothMul R m (g τ) (v τ) - wkpKerSmoothMul R m (g τ) (v t) -
          (wkpKerSmoothMul R m (g t) (v τ) - wkpKerSmoothMul R m (g t) (v t)) := by
      rw [wkpKerSmoothMul_sub_coeff (hg_cd τ) (hg_cd t)
          (by rw [map_sub, hv_ker τ, hv_ker t, sub_zero]),
        wkpKerSmoothMul_sub (hg_cd τ) (hv_ker τ) (hv_ker t),
        wkpKerSmoothMul_sub (hg_cd t) (hv_ker τ) (hv_ker t)]
    have h3 : wkpKerSmoothMul R m (g t) (v τ - v t - (τ - t) • v') =
        wkpKerSmoothMul R m (g t) (v τ) - wkpKerSmoothMul R m (g t) (v t) -
          (τ - t) • wkpKerSmoothMul R m (g t) v' := by
      have hv_sub_ker : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
          (TauCeti.extComplOpens_le (⊤ : Opens E3)
            (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (v τ - v t) = 0 := by
        rw [map_sub, hv_ker τ, hv_ker t, sub_zero]
      have hsm_ker : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
          (TauCeti.extComplOpens_le (⊤ : Opens E3)
            (isClosed_closedBall (x := (0 : E3)) (ε := R))) m ((τ - t) • v') = 0 := by
        rw [map_smul, hv'_ker, smul_zero]
      rw [wkpKerSmoothMul_sub (hg_cd t) hv_sub_ker hsm_ker,
        wkpKerSmoothMul_sub (hg_cd t) (hv_ker τ) (hv_ker t),
        wkpKerSmoothMul_smul (hg_cd t) (τ - t) hv'_ker]
    rw [h1, h2, h3, smul_add]
    abel
  have hn1 : ‖wkpKerSmoothMul R m (g τ - g t - (τ - t) • g') (v t)‖ ≤
      B * |τ - t| ^ 2 * ‖v t‖ := by
    refine (norm_wkpKerSmoothMul_le (M_g := M_loc * |τ - t| ^ 2)
      (((hg_cd τ).sub (hg_cd t)).sub hcs)
      (mul_nonneg hMloc_pos.le (sq_nonneg _)) (fun a ha x hx ↦ ?_) (hv_ker t)).trans_eq
      (by dsimp only [B]; ring)
    exact norm_iteratedFDeriv_timeSliceDeriv_taylor_le hh a j (fun σ hσ y hy ↦
      hMloc.2 (a + (j + 2)) (by omega) _ ⟨(σ, y), ⟨huicc_sub σ hσ, hy⟩, rfl⟩) hx
  have hn1' : ‖wkpKerSmoothMul R m (g τ - g t - (τ - t) • g') (v t)‖ ≤ c / 3 * ‖τ - t‖ := by
    have hlt : B * ‖v t‖ * |τ - t| ≤ c / 3 := by
      have h0 : |τ - t| ≤ c / (3 * (B * (‖v t‖ + 1) + 1)) :=
        hτ_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : B * ‖v t‖ ≤ B * (‖v t‖ + 1) + 1 := by
        nlinarith [norm_nonneg (v t)]
      calc B * ‖v t‖ * |τ - t|
          ≤ (B * (‖v t‖ + 1) + 1) * (c / (3 * (B * (‖v t‖ + 1) + 1))) :=
            mul_le_mul h1 h0 (abs_nonneg _) (by positivity)
        _ = c / 3 := by field_simp [show (B * (‖v t‖ + 1) + 1) ≠ 0 by positivity]
    calc ‖wkpKerSmoothMul R m (g τ - g t - (τ - t) • g') (v t)‖
        ≤ B * |τ - t| ^ 2 * ‖v t‖ := hn1
      _ = (B * ‖v t‖ * |τ - t|) * |τ - t| := by ring
      _ ≤ (c / 3) * |τ - t| := mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
      _ = c / 3 * ‖τ - t‖ := by rw [Real.norm_eq_abs]
  have hn2 : ‖wkpKerSmoothMul R m (g τ - g t) (v τ - v t)‖ ≤ B * |τ - t| * ‖v τ - v t‖ := by
    refine (norm_wkpKerSmoothMul_le (M_g := M_loc * |τ - t|) ((hg_cd τ).sub (hg_cd t))
      (mul_nonneg hMloc_pos.le (abs_nonneg _)) (fun a ha x hx ↦ ?_)
      (by rw [map_sub, hv_ker τ, hv_ker t, sub_zero])).trans_eq (by dsimp only [B]; ring)
    exact norm_iteratedFDeriv_timeSliceDeriv_diff_le hh a j (fun σ hσ y hy ↦
      hMloc.2 (a + (j + 1)) (by omega) _ ⟨(σ, y), ⟨huicc_sub σ hσ, hy⟩, rfl⟩) hx
  have hn2' : ‖wkpKerSmoothMul R m (g τ - g t) (v τ - v t)‖ ≤ c / 3 * ‖τ - t‖ := by
    have hvc : ‖v τ - v t‖ ≤ c / (3 * (B + 1)) := by
      rw [← dist_eq_norm]; exact hτ_c.le
    calc ‖wkpKerSmoothMul R m (g τ - g t) (v τ - v t)‖
        ≤ B * |τ - t| * ‖v τ - v t‖ := hn2
      _ = (B * ‖v τ - v t‖) * |τ - t| := by ring
      _ ≤ ((B + 1) * (c / (3 * (B + 1)))) * |τ - t| := by
          gcongr; linarith
      _ = c / 3 * ‖τ - t‖ := by
          rw [Real.norm_eq_abs]; field_simp [show (B + 1) ≠ 0 by positivity]
  have hn3 : ‖wkpKerSmoothMul R m (g t) (v τ - v t - (τ - t) • v')‖ ≤
      B * ‖v τ - v t - (τ - t) • v'‖ := by
    refine (norm_wkpKerSmoothMul_le (M_g := M_loc) (hg_cd t) hMloc_pos.le (fun a ha x hx ↦ ?_)
      (by rw [map_sub, map_sub, map_smul, hv_ker τ, hv_ker t, hv'_ker, sub_zero, smul_zero,
        sub_zero])).trans_eq (by dsimp only [B])
    exact (norm_iteratedFDeriv_timeSliceDeriv_le hh a j t x).trans
      (hMloc.2 (a + j) (by omega) _ ⟨(t, x), ⟨mem_closedBall_self zero_le_one, hx⟩, rfl⟩)
  have hn3' : ‖wkpKerSmoothMul R m (g t) (v τ - v t - (τ - t) • v')‖ ≤ c / 3 * ‖τ - t‖ := by
    calc ‖wkpKerSmoothMul R m (g t) (v τ - v t - (τ - t) • v')‖
        ≤ B * ‖v τ - v t - (τ - t) • v'‖ := hn3
      _ ≤ B * (c / (3 * B) * ‖τ - t‖) := mul_le_mul_of_nonneg_left hτ_o hB.le
      _ = c / 3 * ‖τ - t‖ := by field_simp [hB.ne']
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hn3')).trans
    (by linarith [hn1', hn2'])

private lemma hasDerivWithinAt_smoothMulTerm_unscaled (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ}
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) {k i : ℕ} (hk : k + 1 ≤ s) (hi : i ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt
      (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
        (wkpKerSmoothMul R (s - k) (timeSliceDeriv h (k - i) (clamp0T T τ))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
            (u.1.slice i (slice_le_of_le (Nat.le_of_succ_le hk) hi) τ))))
      (wkpKerSmoothMul R (s - (k + 1)) (timeSliceDeriv h (k + 1 - i) (clamp0T T t))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.le_succ_of_le hi))
            (u.1.slice i (slice_le_of_le hk (Nat.le_succ_of_le hi)) t)) +
        wkpKerSmoothMul R (s - (k + 1)) (timeSliceDeriv h (k + 1 - (i + 1)) (clamp0T T t))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.succ_le_succ hi))
            (u.1.slice (i + 1) (slice_le_of_le hk (Nat.succ_le_succ hi)) t)))
      (Set.Icc 0 (max 0 T)) t := by
  let m := s - (k + 1)
  let hk0 : k ≤ s := Nat.le_of_succ_le hk
  have hi_succ : i + 1 ≤ s := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hi hk)
  have hm_sub : m ≤ s - (i + 1) := Nat.sub_le_sub_left (Nat.succ_le_succ hi) s
  let v : ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 m := fun τ ↦
    TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.le_succ_of_le hi))
      (u.1.slice i (slice_le_of_le hk (Nat.le_succ_of_le hi)) τ)
  let v' : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m :=
    TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.succ_le_succ hi))
      (u.1.slice (i + 1) (slice_le_of_le hk (Nat.succ_le_succ hi)) t)
  have hv_ker : ∀ τ, TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (v τ) = 0 :=
    fun τ ↦ obsSource_lowerOrderIter_mem_ker _ _ u τ
  have hv'_ker : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m v' = 0 :=
    obsSource_lowerOrderIter_mem_ker _ _ u t
  have hv_deriv : HasDerivWithinAt v v' (Set.Icc 0 (max 0 T)) t := by
    have hu_d := (TauCeti.Wkp.lowerOrderIterL m hm_sub).hasFDerivAt.comp_hasDerivWithinAt t
      (u.1.hasDerivWithinAt_slice i hi_succ t ht)
    have hfun_v : ((TauCeti.Wkp.lowerOrderIterL m hm_sub) ∘ fun τ ↦
        TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ i) s)
          (u.1.slice i (Nat.le_of_succ_le hi_succ) τ)) = v := by
      ext1 τ
      simp only [Function.comp_apply, TauCeti.Wkp.lowerOrderIterL_apply,
        TauCeti.Wkp.lowerOrderIter_lowerOrderIter]
      rfl
    have hder_v : TauCeti.Wkp.lowerOrderIterL m hm_sub (u.1.slice (i + 1) hi_succ t) = v' := by
      rw [TauCeti.Wkp.lowerOrderIterL_apply]
    rw [hfun_v, hder_v] at hu_d
    exact hu_d
  have hbase := hasDerivWithinAt_wkpKerSmoothMul_timeSlice (j := k - i) hh hv_ker hv'_ker hv_deriv
  have hS_eq : Set.Icc (0 : ℝ) (max 0 T) = Set.Icc (0 : ℝ) T := by rw [max_eq_right hT]
  have ht_icc : t ∈ Set.Icc (0 : ℝ) T := hS_eq ▸ ht
  have hj1 : k - i + 1 = k + 1 - i := by omega
  have hj2 : k - i = k + 1 - (i + 1) := by omega
  have hfun_on : Set.EqOn
      (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
        (wkpKerSmoothMul R (s - k) (timeSliceDeriv h (k - i) (clamp0T T τ))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
            (u.1.slice i (slice_le_of_le hk0 hi) τ))))
      (fun τ ↦ wkpKerSmoothMul R m (timeSliceDeriv h (k - i) τ) (v τ))
      (Set.Icc 0 (max 0 T)) := fun τ hτ ↦ by
    dsimp only
    rw [clamp0T_of_mem_Icc (hS_eq ▸ hτ),
      lowerOrderIter_wkpKerSmoothMul (Nat.sub_le_sub_left (Nat.le_succ k) s)
        (contDiff_timeSliceDeriv hh (k - i) τ) (obsSource_lowerOrderIter_mem_ker _ _ u τ),
      TauCeti.Wkp.lowerOrderIter_lowerOrderIter]
  have hder_eq : wkpKerSmoothMul R m (timeSliceDeriv h (k - i + 1) t) (v t) +
        wkpKerSmoothMul R m (timeSliceDeriv h (k - i) t) v' =
      wkpKerSmoothMul R m (timeSliceDeriv h (k + 1 - i) (clamp0T T t)) (v t) +
        wkpKerSmoothMul R m (timeSliceDeriv h (k + 1 - (i + 1)) (clamp0T T t)) v' := by
    rw [clamp0T_of_mem_Icc ht_icc, hj1, hj2]
  rw [hder_eq] at hbase
  exact hbase.congr hfun_on (hfun_on ht)

private lemma sum_smoothMulTerm_hasDerivWithinAt (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ}
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) {k : ℕ} (hk : k + 1 ≤ s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt
      (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
        (∑ i ∈ Finset.range (k + 1), smoothMulTerm R s h u k (Nat.le_of_succ_le hk) τ i))
      (∑ j ∈ Finset.range (k + 2), smoothMulTerm R s h u (k + 1) hk t j)
      (Set.Icc 0 (max 0 T)) t := by
  let hk0 : k ≤ s := Nat.le_of_succ_le hk
  let hsub : s - (k + 1) ≤ s - k := Nat.sub_le_sub_left (Nat.le_succ k) s
  let L : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - (k + 1)) := fun i ↦
    if hi : i ≤ k then
      (k.choose i : ℝ) •
        wkpKerSmoothMul R (s - (k + 1)) (timeSliceDeriv h (k + 1 - i) (clamp0T T t))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.le_succ_of_le hi))
            (u.1.slice i (slice_le_of_le hk (Nat.le_succ_of_le hi)) t))
    else 0
  let Rterm : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - (k + 1)) := fun i ↦
    if hi : i ≤ k then
      (k.choose i : ℝ) •
        wkpKerSmoothMul R (s - (k + 1)) (timeSliceDeriv h (k + 1 - (i + 1)) (clamp0T T t))
          (TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.succ_le_succ hi))
            (u.1.slice (i + 1) (slice_le_of_le hk (Nat.succ_le_succ hi)) t))
    else 0
  have hd_each : ∀ i ∈ Finset.range (k + 1),
      HasDerivWithinAt
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub (smoothMulTerm R s h u k hk0 τ i))
        (L i + Rterm i) (Set.Icc 0 (max 0 T)) t := by
    intro i hi_mem
    have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hd_u := (hasDerivWithinAt_smoothMulTerm_unscaled R hT hh u hk hi ht).const_smul
      (k.choose i : ℝ)
    have hfun : ∀ τ, TauCeti.Wkp.lowerOrderIter hsub (smoothMulTerm R s h u k hk0 τ i) =
        ((k.choose i : ℝ) • fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub
          (wkpKerSmoothMul R (s - k) (timeSliceDeriv h (k - i) (clamp0T T τ))
            (TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
              (u.1.slice i (slice_le_of_le hk0 hi) τ)))) τ := fun τ ↦ by
      rw [Pi.smul_apply, smoothMulTerm_of_le R s h u hk0 hi τ,
        ← TauCeti.Wkp.lowerOrderIterL_apply, map_smul, TauCeti.Wkp.lowerOrderIterL_apply]
    have hder : (k.choose i : ℝ) •
        (wkpKerSmoothMul R (s - (k + 1)) (timeSliceDeriv h (k + 1 - i) (clamp0T T t))
            (TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.le_succ_of_le hi))
              (u.1.slice i (slice_le_of_le hk (Nat.le_succ_of_le hi)) t)) +
          wkpKerSmoothMul R (s - (k + 1)) (timeSliceDeriv h (k + 1 - (i + 1)) (clamp0T T t))
            (TauCeti.Wkp.lowerOrderIter (order_le_of_le s (Nat.succ_le_succ hi))
              (u.1.slice (i + 1) (slice_le_of_le hk (Nat.succ_le_succ hi)) t))) =
        L i + Rterm i := by
      simp only [L, Rterm, dite_eq_left hi, smul_add]
    rw [hder] at hd_u
    exact hd_u.congr (fun τ _ ↦ hfun τ) (hfun t)
  have hd_sum := HasDerivWithinAt.fun_sum hd_each
  have hfun_sum : ∀ τ,
      TauCeti.Wkp.lowerOrderIter hsub
          (∑ i ∈ Finset.range (k + 1), smoothMulTerm R s h u k hk0 τ i) =
        ∑ i ∈ Finset.range (k + 1),
          TauCeti.Wkp.lowerOrderIter hsub (smoothMulTerm R s h u k hk0 τ i) :=
    fun τ ↦ by
      rw [← TauCeti.Wkp.lowerOrderIterL_apply, map_sum]
      simp only [TauCeti.Wkp.lowerOrderIterL_apply]
  have hsum_pascal : ∑ i ∈ Finset.range (k + 1), (L i + Rterm i) =
      ∑ j ∈ Finset.range (k + 2), smoothMulTerm R s h u (k + 1) hk t j := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' L k, Finset.sum_range_succ Rterm k]
    have hL0 : L 0 = smoothMulTerm R s h u (k + 1) hk t 0 := by
      simp only [L, dite_eq_left (Nat.zero_le k), Nat.choose_zero_right, Nat.cast_one, one_smul,
        smoothMulTerm_of_le R s h u hk (Nat.zero_le (k + 1))]
    have hRk : Rterm k = smoothMulTerm R s h u (k + 1) hk t (k + 1) := by
      simp only [Rterm, dite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_smul,
        smoothMulTerm_of_le R s h u hk le_rfl]
    have hmid : (∑ i ∈ Finset.range k, L (i + 1)) + ∑ i ∈ Finset.range k, Rterm i =
        ∑ i ∈ Finset.range k, smoothMulTerm R s h u (k + 1) hk t (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
      have hi : i < k := Finset.mem_range.mp hi_mem
      simp only [L, Rterm, dite_eq_left hi.le, dite_eq_left (by omega : i + 1 ≤ k)]
      rw [← add_smul, smoothMulTerm_of_le R s h u hk (by omega : i + 1 ≤ k + 1)]
      have hch : (k.choose (i + 1) : ℝ) + (k.choose i : ℝ) = ((k + 1).choose (i + 1) : ℝ) := by
        exact_mod_cast (add_comm (k.choose (i + 1)) (k.choose i)).trans
          (Nat.choose_succ_succ k i).symm
      rw [hch]
    rw [Finset.sum_range_succ (fun j ↦ smoothMulTerm R s h u (k + 1) hk t j) (k + 1),
      Finset.sum_range_succ' (fun j ↦ smoothMulTerm R s h u (k + 1) hk t j) k,
      ← hL0, ← hmid, ← hRk]
    abel
  rw [hsum_pascal] at hd_sum
  exact hd_sum.congr (fun τ _ ↦ hfun_sum τ) (hfun_sum t)

private def obsSourceSmoothMulFun (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) : TauCeti.SpacetimeSobolev ⊤ s T where
  slice k hk t := ∑ i ∈ Finset.range (k + 1), smoothMulTerm R s h u k hk t i
  continuousOn_slice k hk :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_smoothMulTerm R hT s hh u k hk i
  slice_of_lt_zero k hk t ht := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ≤ k
    · simp only [smoothMulTerm_of_le R s h u hk hi, clamp0T_of_lt_zero hT ht,
        clamp0T_of_mem_Icc (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Set.Icc 0 T), u.1.slice_of_lt_zero _ _ t ht]
    · simp [smoothMulTerm, hi]
  slice_of_gt_top k hk t ht := by
    have ht' : T < t := by rwa [max_eq_right hT] at ht
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ≤ k
    · simp only [smoothMulTerm_of_le R s h u hk hi, clamp0T_of_gt_top hT ht',
        max_eq_right hT, clamp0T_of_mem_Icc ⟨hT, le_rfl⟩, u.1.slice_of_gt_top _ _ t ht]
    · simp [smoothMulTerm, hi]
  hasDerivWithinAt_slice _k hk _t ht := sum_smoothMulTerm_hasDerivWithinAt R hT hh u hk ht

private lemma obsSourceSmoothMulFun_slice (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    (obsSourceSmoothMulFun R hT s hh u).slice k hk t =
      ∑ i ∈ Finset.range (k + 1), smoothMulTerm R s h u k hk t i := (rfl)

private lemma obsSourceSmoothMulFun_mem (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) :
    obsSourceSmoothMulFun R hT s hh u ∈ TauCeti.obsSourceSubmodule R s T := by
  rw [TauCeti.mem_obsSourceSubmodule_iff]
  refine TauCeti.SpacetimeSobolev.ext fun k hk t ↦ ?_
  rw [TauCeti.SpacetimeSobolev.restrictSpatial_slice, TauCeti.SpacetimeSobolev.zero_slice,
    obsSourceSmoothMulFun_slice, map_sum]
  refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  rw [smoothMulTerm_of_le R s h u hk hi t, map_smul,
    (wkpKerSmoothMul_spec (contDiff_timeSliceDeriv hh _ _)
      (obsSource_lowerOrderIter_mem_ker _ _ u t)).1, smul_zero]

private lemma norm_obsSourceSmoothMulFun_le (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {M_h : ℝ}
    (hbnd : TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T R) M_h h)
    (u : TauCeti.obsSourceSubmodule R s T) :
    ‖obsSourceSmoothMulFun R hT s hh u‖ ≤ ((s : ℝ) + 1) * 2 ^ (s + 1) * M_h * ‖u‖ := by
  rw [TauCeti.SpacetimeSobolev.norm_def]
  have hslice_le : ∀ k : Fin (s + 1),
      sSup ((fun t ↦ ‖(obsSourceSmoothMulFun R hT s hh u).slice k.1
        (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T)) ≤
        2 ^ (s + 1) * M_h * ‖u‖ := by
    intro k
    let hk : k.1 ≤ s := Nat.lt_succ_iff.mp k.isLt
    have hne : ((fun t ↦ ‖(obsSourceSmoothMulFun R hT s hh u).slice k.1 hk t‖) ''
        Set.Icc 0 (max 0 T)).Nonempty :=
      ⟨‖(obsSourceSmoothMulFun R hT s hh u).slice k.1 hk 0‖, 0, ⟨le_rfl, le_max_left 0 T⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    rw [obsSourceSmoothMulFun_slice]
    obtain ⟨hMh0, hMhb⟩ := TauCeti.hasCompactCkBound_iff.mp hbnd
    calc ‖∑ i ∈ Finset.range (k.1 + 1), smoothMulTerm R s h u k.1 hk t i‖
        ≤ ∑ i ∈ Finset.range (k.1 + 1), ‖smoothMulTerm R s h u k.1 hk t i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (k.1 + 1),
            (k.1.choose i : ℝ) * (2 ^ (s - k.1 + 1) * M_h * ‖u‖) := by
          refine Finset.sum_le_sum fun i hi_mem ↦ ?_
          have hi : i ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
          rw [smoothMulTerm_of_le R s h u hk hi t, norm_smul, Real.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hw_ker := obsSource_lowerOrderIter_mem_ker (order_le_of_le s hi)
            (slice_le_of_le hk hi) u t
          have hmul_le := norm_wkpKerSmoothMul_le (contDiff_timeSliceDeriv hh _ _) hMh0
            (fun a ha x hx ↦ (norm_iteratedFDeriv_timeSliceDeriv_le hh a (k.1 - i)
              (clamp0T T t) x).trans (hMhb (a + (k.1 - i)) (by omega) _
                (TauCeti.mem_spacetimeCylinderCompact_iff.mpr
                  ⟨by simpa only [TauCeti.mkSpacetime_snd] using clamp0T_mem_Icc hT t,
                   by rw [TauCeti.mkSpacetime_fst]; exact mem_closedBall_zero_iff.mp hx⟩)))
            hw_ker
          have hu_le : ‖TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
              (u.1.slice i (slice_le_of_le hk hi) t)‖ ≤ ‖u‖ :=
            (TauCeti.Wkp.norm_lowerOrderIter_le _ _).trans
              (u.1.norm_slice_le i (slice_le_of_le hk hi) t)
          exact hmul_le.trans (mul_le_mul_of_nonneg_left hu_le (by positivity))
      _ = (∑ i ∈ Finset.range (k.1 + 1), (k.1.choose i : ℝ)) * (2 ^ (s - k.1 + 1) * M_h * ‖u‖) :=
          (Finset.sum_mul ..).symm
      _ = (2 : ℝ) ^ k.1 * (2 ^ (s - k.1 + 1) * M_h * ‖u‖) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
      _ = (2 : ℝ) ^ (s + 1) * M_h * ‖u‖ := by
          have hexp : k.1 + (s - k.1 + 1) = s + 1 := by omega
          have hpow : (2 : ℝ) ^ k.1 * 2 ^ (s - k.1 + 1) = 2 ^ (s + 1) := by
            rw [← pow_add, hexp]
          calc (2 : ℝ) ^ k.1 * (2 ^ (s - k.1 + 1) * M_h * ‖u‖)
              = ((2 : ℝ) ^ k.1 * 2 ^ (s - k.1 + 1)) * (M_h * ‖u‖) := by ring
            _ = (2 : ℝ) ^ (s + 1) * M_h * ‖u‖ := by rw [hpow]; ring
  calc ∑ k : Fin (s + 1),
        sSup ((fun t ↦ ‖(obsSourceSmoothMulFun R hT s hh u).slice k.1
          (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T))
      ≤ ∑ _ : Fin (s + 1), (2 ^ (s + 1) * M_h * ‖u‖) := Finset.sum_le_sum fun k _ ↦ hslice_le k
    _ = ((s : ℝ) + 1) * 2 ^ (s + 1) * M_h * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        ring

private lemma obsSourceSmoothMul_exists_bound (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ C : ℝ, ∀ u : TauCeti.obsSourceSubmodule R s T,
      ‖obsSourceSmoothMulFun R hT s hh u‖ ≤ C * ‖u‖ := by
  obtain ⟨M₀, _, hbnd₀⟩ := TauCeti.exists_hasCompactCkBound_of_contDiff
    (TauCeti.isCompact_spacetimeCylinderCompact T R) hh s
  exact ⟨((s : ℝ) + 1) * 2 ^ (s + 1) * M₀, fun u ↦ norm_obsSourceSmoothMulFun_le R hT s hh hbnd₀ u⟩

/-- Continuous linear multiplication `u ↦ h · u` on `TauCeti.obsSourceSubmodule R s T` for
`0 ≤ T` and `h ∈ C^∞(ℝ^{1+3})`. -/
def obsSourceSmoothMul (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) :
    TauCeti.obsSourceSubmodule R s T →L[ℝ] TauCeti.obsSourceSubmodule R s T :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨obsSourceSmoothMulFun R hT s hh u, obsSourceSmoothMulFun_mem R hT s hh u⟩
      map_add' := fun u v ↦ Subtype.ext <| TauCeti.SpacetimeSobolev.ext fun k hk t ↦ by
        change (obsSourceSmoothMulFun R hT s hh (u + v)).slice k hk t =
          (obsSourceSmoothMulFun R hT s hh u).slice k hk t +
            (obsSourceSmoothMulFun R hT s hh v).slice k hk t
        simp only [obsSourceSmoothMulFun_slice, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ smoothMulTerm_add R s hh u v k hk t i
      map_smul' := fun c u ↦ Subtype.ext <| TauCeti.SpacetimeSobolev.ext fun k hk t ↦ by
        change (obsSourceSmoothMulFun R hT s hh (c • u)).slice k hk t =
          c • (obsSourceSmoothMulFun R hT s hh u).slice k hk t
        simp only [obsSourceSmoothMulFun_slice, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smoothMulTerm_smul R s hh c u k hk t i }
    (obsSourceSmoothMul_exists_bound R hT s hh).choose
    (obsSourceSmoothMul_exists_bound R hT s hh).choose_spec

/-- Operator-norm bound `‖obsSourceSmoothMul R hT s hh‖ ≤ ((s : ℝ) + 1) * 2^(s + 1) * M_h`
from `HasCompactCkBound s (spacetimeCylinderCompact T R) M_h h`. -/
theorem norm_obsSourceSmoothMul_le (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {M_h : ℝ}
    (hbnd : TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T R) M_h h) :
    ‖obsSourceSmoothMul R hT s hh‖ ≤ ((s : ℝ) + 1) * 2 ^ (s + 1) * M_h :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (TauCeti.hasCompactCkBound_iff.mp hbnd).1)
    fun u ↦ norm_obsSourceSmoothMulFun_le R hT s hh hbnd u

/-- Pointwise-in-time slice norm bound for `obsSourceSmoothMul`: for every `k ≤ s` and `t : ℝ`,
the `k`-th time slice of `h · u` depends only on `u.slice i t` for `i ≤ k`. -/
theorem norm_slice_obsSourceSmoothMul_le (R : ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {M_h : ℝ}
    (hbnd : TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T R) M_h h)
    (u : TauCeti.obsSourceSubmodule R s T) (k : ℕ) (hk : k ≤ s) (t : ℝ) :
    ‖(obsSourceSmoothMul R hT s hh u).1.slice k hk t‖ ≤
      2 ^ (s + 1) * M_h *
        ∑ i : Fin (k + 1), ‖u.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk) t‖ := by
  change ‖(obsSourceSmoothMulFun R hT s hh u).slice k hk t‖ ≤ _
  rw [obsSourceSmoothMulFun_slice]
  obtain ⟨hMh0, hMhb⟩ := TauCeti.hasCompactCkBound_iff.mp hbnd
  have hterm : ∀ i : Fin (k + 1),
      ‖smoothMulTerm R s h u k hk t i.1‖ ≤
        2 ^ (s + 1) * M_h * ‖u.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk) t‖ := by
    intro i
    have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.isLt
    rw [smoothMulTerm_of_le R s h u hk hi t, norm_smul, Real.norm_natCast]
    have hw_ker := obsSource_lowerOrderIter_mem_ker (order_le_of_le s hi)
      (slice_le_of_le hk hi) u t
    have hmul_le := norm_wkpKerSmoothMul_le (contDiff_timeSliceDeriv hh _ _) hMh0
      (fun a ha x hx ↦ (norm_iteratedFDeriv_timeSliceDeriv_le hh a (k - i.1)
        (clamp0T T t) x).trans (hMhb (a + (k - i.1)) (by omega) _
          (TauCeti.mem_spacetimeCylinderCompact_iff.mpr
            ⟨by simpa only [TauCeti.mkSpacetime_snd] using clamp0T_mem_Icc hT t,
             by rw [TauCeti.mkSpacetime_fst]; exact mem_closedBall_zero_iff.mp hx⟩)))
      hw_ker
    have hu_le : ‖TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
        (u.1.slice i.1 (slice_le_of_le hk hi) t)‖ ≤
        ‖u.1.slice i.1 (Nat.le_trans hi hk) t‖ :=
      TauCeti.Wkp.norm_lowerOrderIter_le _ _
    have hchoose : (k.choose i.1 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k.choose j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans_eq (Nat.sum_range_choose k)
    have hexp : (2 : ℝ) ^ k * 2 ^ (s - k + 1) = 2 ^ (s + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (k.choose i.1 : ℝ) *
          ‖wkpKerSmoothMul R (s - k) (timeSliceDeriv h (k - i.1) (clamp0T T t))
            (TauCeti.Wkp.lowerOrderIter (order_le_of_le s hi)
              (u.1.slice i.1 (slice_le_of_le hk hi) t))‖
        ≤ (k.choose i.1 : ℝ) *
            (2 ^ (s - k + 1) * M_h * ‖u.1.slice i.1 (Nat.le_trans hi hk) t‖) :=
          mul_le_mul_of_nonneg_left
            (hmul_le.trans (mul_le_mul_of_nonneg_left hu_le (by positivity)))
            (Nat.cast_nonneg (k.choose i.1))
      _ ≤ (2 : ℝ) ^ k * (2 ^ (s - k + 1) * M_h * ‖u.1.slice i.1 (Nat.le_trans hi hk) t‖) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = ((2 : ℝ) ^ k * 2 ^ (s - k + 1)) * M_h * ‖u.1.slice i.1 (Nat.le_trans hi hk) t‖ := by
          ring
      _ = 2 ^ (s + 1) * M_h * ‖u.1.slice i.1 (Nat.le_trans hi hk) t‖ := by rw [hexp]
  calc ‖∑ i ∈ Finset.range (k + 1), smoothMulTerm R s h u k hk t i‖
      ≤ ∑ i ∈ Finset.range (k + 1), ‖smoothMulTerm R s h u k hk t i‖ := norm_sum_le _ _
    _ = ∑ i : Fin (k + 1), ‖smoothMulTerm R s h u k hk t i.1‖ :=
        (Fin.sum_univ_eq_sum_range _ _).symm
    _ ≤ ∑ i : Fin (k + 1),
          2 ^ (s + 1) * M_h * ‖u.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk) t‖ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 ^ (s + 1) * M_h *
          ∑ i : Fin (k + 1), ‖u.1.slice i.1 (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk) t‖ :=
        (Finset.mul_sum ..).symm

/-- Pointwise continuous representative `((obsSourceSmoothMul ... u).1.continuousRep hs p) =
h p * u.1.continuousRep hs p` for `p.snd ∈ [0, T]`. -/
@[simp]
theorem continuousRep_obsSourceSmoothMul (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : TauCeti.obsSourceSubmodule R s T) {p : TauCeti.Spacetime3} (hp : p.snd ∈ Set.Icc 0 T) :
    (obsSourceSmoothMul R hT s hh u).1.continuousRep hs p =
      h p * u.1.continuousRep hs p := by
  let t : ℝ := p.snd
  have heval : (obsSourceSmoothMul R hT s hh u).1.evalTime t =
      wkpKerSmoothMul R s (timeSliceDeriv h 0 t) (u.1.evalTime t) := by
    rw [TauCeti.SpacetimeSobolev.evalTime_def, TauCeti.SpacetimeSobolev.evalTime_def]
    change (obsSourceSmoothMulFun R hT s hh u).slice 0 (Nat.zero_le s) t =
      wkpKerSmoothMul R s (timeSliceDeriv h 0 t) (u.1.slice 0 (Nat.zero_le s) t)
    rw [obsSourceSmoothMulFun_slice, zero_add, Finset.range_one, Finset.sum_singleton,
      smoothMulTerm_of_le R s h u (Nat.zero_le s) le_rfl t, Nat.choose_zero_right,
      Nat.cast_one, one_smul, clamp0T_of_mem_Icc hp, TauCeti.Wkp.lowerOrderIter_self]
    rfl
  have hae : (fun x : E3 ↦
        (obsSourceSmoothMul R hT s hh u).1.continuousRep hs (TauCeti.mkSpacetime t x)) =ᵐ[volume]
      fun x : E3 ↦
        h (TauCeti.mkSpacetime t x) * u.1.continuousRep hs (TauCeti.mkSpacetime t x) := by
    have hker_eval : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) s (u.1.evalTime t) = 0 := by
      rw [TauCeti.SpacetimeSobolev.evalTime_def]
      exact obsSource_slice_mem_ker (Nat.zero_le s) u t
    have hval : (TauCeti.Wkp.value s
          (wkpKerSmoothMul R s (timeSliceDeriv h 0 t) (u.1.evalTime t)) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ timeSliceDeriv h 0 t x * (TauCeti.Wkp.value s (u.1.evalTime t) : E3 → ℝ) x :=
      (wkpKerSmoothMul_spec (contDiff_timeSliceDeriv hh 0 t) hker_eval).2
    rw [← heval] at hval
    filter_upwards [(obsSourceSmoothMul R hT s hh u).1.evalTime_ae_eq_continuousRep hs t, hval,
      u.1.evalTime_ae_eq_continuousRep hs t] with x h0 h1 h2
    rw [← h0, h1, h2]
    rfl
  have hmk : Continuous (fun x : E3 ↦ TauCeti.mkSpacetime t x) :=
    continuous_mkSpacetime_prod.comp (continuous_const.prodMk continuous_id)
  have hcl : Continuous (fun x : E3 ↦
      (obsSourceSmoothMul R hT s hh u).1.continuousRep hs (TauCeti.mkSpacetime t x)) :=
    ((obsSourceSmoothMul R hT s hh u).1.continuous_continuousRep hs).comp hmk
  have hcr : Continuous (fun x : E3 ↦
      h (TauCeti.mkSpacetime t x) * u.1.continuousRep hs (TauCeti.mkSpacetime t x)) :=
    (hh.continuous.comp hmk).mul ((u.1.continuous_continuousRep hs).comp hmk)
  have heq := congrFun ((hcl.ae_eq_iff_eq volume hcr).mp hae) p.fst
  simpa only [t, TauCeti.mkSpacetime_snd_fst] using heq

/-! ### 3. Symmetric continuous trilinear cubic product operator -/

/-- Constant `((s : ℝ) + 1) * 2 ^ (s + 1) * (spacetimeMulBound s) ^ 2` bounding the cubic
operator `cubicProdOp R hT hs hh`. -/
def cubicProdBound (s : ℕ) : ℝ :=
  ((s : ℝ) + 1) * 2 ^ (s + 1) * (spacetimeMulBound s) ^ 2

/-- Definitional unfolding of `HyperbolicWave.cubicProdBound`. -/
theorem cubicProdBound_def (s : ℕ) :
    cubicProdBound s = ((s : ℝ) + 1) * 2 ^ (s + 1) * (spacetimeMulBound s) ^ 2 := (rfl)

/-- `cubicProdBound s` is strictly positive for every `s : ℕ`. -/
theorem cubicProdBound_pos (s : ℕ) : 0 < cubicProdBound s := by
  rw [cubicProdBound_def]
  have hm := spacetimeMulBound_pos s
  positivity

private lemma cubicProd_norm_bound (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {M_h : ℝ}
    (hbnd : TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T R) M_h h)
    (u : Fin 3 → TauCeti.obsSourceSubmodule R s T) :
    ‖obsSourceSmoothMul R hT s hh
        (spacetimeMulSub R hs T (u 0) (spacetimeMulSub R hs T (u 1) (u 2)))‖ ≤
      (cubicProdBound s * M_h) * ∏ i : Fin 3, ‖u i‖ := by
  let S := obsSourceSmoothMul R hT s hh
  let P := spacetimeMulSub R hs T
  have hS : ‖S‖ ≤ ((s : ℝ) + 1) * 2 ^ (s + 1) * M_h :=
    norm_obsSourceSmoothMul_le R hT s hh hbnd
  have hP : ‖P‖ ≤ spacetimeMulBound s := norm_spacetimeMulSub_le R hs T
  have h12 : ‖P (u 1) (u 2)‖ ≤ spacetimeMulBound s * ‖u 1‖ * ‖u 2‖ :=
    ((P (u 1)).le_opNorm (u 2)).trans
      (mul_le_mul_of_nonneg_right ((P.le_opNorm (u 1)).trans
        (mul_le_mul_of_nonneg_right hP (norm_nonneg _))) (norm_nonneg _))
  have h012 : ‖P (u 0) (P (u 1) (u 2))‖ ≤
      (spacetimeMulBound s) ^ 2 * ‖u 0‖ * ‖u 1‖ * ‖u 2‖ := by
    have ha := ((P (u 0)).le_opNorm (P (u 1) (u 2))).trans
      (mul_le_mul ((P.le_opNorm (u 0)).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
        h12 (norm_nonneg _) (mul_nonneg (spacetimeMulBound_pos s).le (norm_nonneg _)))
    exact ha.trans_eq (by ring)
  have hfull := (S.le_opNorm _).trans (mul_le_mul hS h012 (norm_nonneg _)
    (mul_nonneg (by positivity) (TauCeti.hasCompactCkBound_iff.mp hbnd).1))
  rw [Fin.prod_univ_three, cubicProdBound_def]
  exact hfull.trans_eq (by ring)

private lemma cubicProd_exists_bound (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ C : ℝ, ∀ u : Fin 3 → TauCeti.obsSourceSubmodule R s T,
      ‖obsSourceSmoothMul R hT s hh
        (spacetimeMulSub R hs T (u 0) (spacetimeMulSub R hs T (u 1) (u 2)))‖ ≤
        C * ∏ i : Fin 3, ‖u i‖ := by
  obtain ⟨M₀, _, hbnd₀⟩ := TauCeti.exists_hasCompactCkBound_of_contDiff
    (TauCeti.isCompact_spacetimeCylinderCompact T R) hh s
  exact ⟨cubicProdBound s * M₀, cubicProd_norm_bound R hT hs hh hbnd₀⟩

private lemma cubic_map_update_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdec : DecidableEq (Fin 3)) (S : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] E)
    (u : Fin 3 → E) (i : Fin 3) (x y : E) :
    S (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i (x + y) 0)
        (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i (x + y) 1)
          (@Function.update (Fin 3) (fun _ ↦ E) hdec u i (x + y) 2))) =
      S (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i x 0)
          (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i x 1)
            (@Function.update (Fin 3) (fun _ ↦ E) hdec u i x 2))) +
        S (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i y 0)
          (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i y 1)
            (@Function.update (Fin 3) (fun _ ↦ E) hdec u i y 2))) := by
  have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
  have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · simp only [show (⟨0, hk⟩ : Fin 3) = 0 from rfl,
      @Function.update_self (Fin 3) (fun _ ↦ E) hdec,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h01.symm,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h02.symm,
      P.map_add, add_apply, S.map_add]
  · simp only [show (⟨1, hk⟩ : Fin 3) = 1 from rfl,
      @Function.update_self (Fin 3) (fun _ ↦ E) hdec,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h01,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h12.symm,
      P.map_add, add_apply, (P (u 0)).map_add, S.map_add]
  · simp only [show (⟨2, hk⟩ : Fin 3) = 2 from rfl,
      @Function.update_self (Fin 3) (fun _ ↦ E) hdec,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h02,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h12,
      (P (u 1)).map_add, (P (u 0)).map_add, S.map_add]
  · omega

private lemma cubic_map_update_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdec : DecidableEq (Fin 3)) (S : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] E)
    (u : Fin 3 → E) (i : Fin 3) (c : ℝ) (x : E) :
    S (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i (c • x) 0)
        (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i (c • x) 1)
          (@Function.update (Fin 3) (fun _ ↦ E) hdec u i (c • x) 2))) =
      c • S (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i x 0)
        (P (@Function.update (Fin 3) (fun _ ↦ E) hdec u i x 1)
          (@Function.update (Fin 3) (fun _ ↦ E) hdec u i x 2))) := by
  have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
  have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by omega)
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · simp only [show (⟨0, hk⟩ : Fin 3) = 0 from rfl,
      @Function.update_self (Fin 3) (fun _ ↦ E) hdec,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h01.symm,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h02.symm,
      P.map_smul, smul_apply, S.map_smul]
  · simp only [show (⟨1, hk⟩ : Fin 3) = 1 from rfl,
      @Function.update_self (Fin 3) (fun _ ↦ E) hdec,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h01,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h12.symm,
      P.map_smul, smul_apply, (P (u 0)).map_smul, S.map_smul]
  · simp only [show (⟨2, hk⟩ : Fin 3) = 2 from rfl,
      @Function.update_self (Fin 3) (fun _ ↦ E) hdec,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h02,
      @Function.update_of_ne (Fin 3) (fun _ ↦ E) hdec _ _ h12,
      (P (u 1)).map_smul, (P (u 0)).map_smul, S.map_smul]
  · omega

/-- Continuous trilinear cubic multiplication operator `(u₀, u₁, u₂) ↦ h · u₀ · u₁ · u₂` on
`TauCeti.obsSourceSubmodule R s T` (`3 ≤ s`, `0 ≤ T`). -/
def cubicProdOp (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ TauCeti.obsSourceSubmodule R s T)
      (TauCeti.obsSourceSubmodule R s T) :=
  MultilinearMap.mkContinuous
    { toFun := fun u ↦
        obsSourceSmoothMul R hT s hh
          (spacetimeMulSub R hs T (u 0) (spacetimeMulSub R hs T (u 1) (u 2)))
      map_update_add' := fun u i x y ↦
        cubic_map_update_add _ (obsSourceSmoothMul R hT s hh) (spacetimeMulSub R hs T) u i x y
      map_update_smul' := fun u i c x ↦
        cubic_map_update_smul _ (obsSourceSmoothMul R hT s hh) (spacetimeMulSub R hs T) u i c x }
    (cubicProd_exists_bound R hT hs hh).choose
    (cubicProd_exists_bound R hT hs hh).choose_spec

/-- Evaluation unfolding of `HyperbolicWave.cubicProdOp`. -/
@[simp]
theorem cubicProdOp_apply (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : Fin 3 → TauCeti.obsSourceSubmodule R s T) :
    cubicProdOp R hT hs hh u =
      obsSourceSmoothMul R hT s hh
        (spacetimeMulSub R hs T (u 0) (spacetimeMulSub R hs T (u 1) (u 2))) := (rfl)

/-- Operator-norm bound `‖cubicProdOp R hT hs hh‖ ≤ cubicProdBound s * M_h` whenever
`HasCompactCkBound s (spacetimeCylinderCompact T R) M_h h`. -/
theorem norm_cubicProdOp_le (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {M_h : ℝ}
    (hbnd : TauCeti.HasCompactCkBound s (TauCeti.spacetimeCylinderCompact T R) M_h h) :
    ‖cubicProdOp R hT hs hh‖ ≤ cubicProdBound s * M_h :=
  ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (cubicProdBound_pos s).le (TauCeti.hasCompactCkBound_iff.mp hbnd).1)
    (cubicProd_norm_bound R hT hs hh hbnd)

/-- Pointwise continuous representative identity `(cubicProdOp R hT hs hh u).1.continuousRep _ p =
h p * ∏ i : Fin 3, (u i).1.continuousRep _ p` for `p.snd ∈ [0, T]`. -/
theorem continuousRep_cubicProdOp (R : ℝ) {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (u : Fin 3 → TauCeti.obsSourceSubmodule R s T) {p : TauCeti.Spacetime3}
    (hp : p.snd ∈ Set.Icc 0 T) :
    (cubicProdOp R hT hs hh u).1.continuousRep (Nat.le_of_succ_le hs) p =
      h p * ∏ i : Fin 3, (u i).1.continuousRep (Nat.le_of_succ_le hs) p := by
  rw [cubicProdOp_apply,
    continuousRep_obsSourceSmoothMul R hT (Nat.le_of_succ_le hs) hh _ hp,
    coe_spacetimeMulSub, continuousRep_spacetimeMul hs,
    coe_spacetimeMulSub, continuousRep_spacetimeMul hs, Fin.prod_univ_three, mul_assoc]

/-- Full `S₃`-permutation symmetry of `cubicProdOp` when `0 < T`. -/
theorem cubicProdOp_perm (R : ℝ) {T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 3 ≤ s)
    {h : TauCeti.Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) (σ : Equiv.Perm (Fin 3))
    (u : Fin 3 → TauCeti.obsSourceSubmodule R s T) :
    cubicProdOp R hT.le hs hh (u ∘ σ) = cubicProdOp R hT.le hs hh u := by
  apply Subtype.ext
  refine TauCeti.SpacetimeSobolev.ext_evalTime hT fun t ht ↦ TauCeti.Wkp.ext s (Lp.ext ?_)
  have hs2 : 2 ≤ s := Nat.le_of_succ_le hs
  have hae : (TauCeti.Wkp.value s ((cubicProdOp R hT.le hs hh (u ∘ σ)).1.evalTime t) : E3 → ℝ)
      =ᵐ[volume]
      (TauCeti.Wkp.value s ((cubicProdOp R hT.le hs hh u).1.evalTime t) : E3 → ℝ) := by
    filter_upwards [(cubicProdOp R hT.le hs hh (u ∘ σ)).1.evalTime_ae_eq_continuousRep hs2 t,
      (cubicProdOp R hT.le hs hh u).1.evalTime_ae_eq_continuousRep hs2 t] with x h1 h2
    rw [h1, h2, continuousRep_cubicProdOp R hT.le hs hh (u ∘ σ)
        (by simpa only [TauCeti.mkSpacetime_snd] using ht),
      continuousRep_cubicProdOp R hT.le hs hh u
        (by simpa only [TauCeti.mkSpacetime_snd] using ht)]
    congr 1
    exact Equiv.prod_comp σ fun i ↦ (u i).1.continuousRep hs2 (TauCeti.mkSpacetime t x)
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

end HyperbolicWave

end
