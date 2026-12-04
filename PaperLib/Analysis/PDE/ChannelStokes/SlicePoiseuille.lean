module

public import PaperLib.Analysis.PDE.ChannelStokes.StripSobolev

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.ChannelStokes.SliceCutoff
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

/-!
# Planar Weak Laplacian, Horizontal Cutoff Rules, and Poiseuille Profile

This module provides the continuous weak Laplacian on planar open sets, horizontal cutoff product
and norm rules on arbitrary finite channel slices $S_{a,b} = (a, b) \times (-1, 1)$, and the
canonical Poiseuille velocity profile $P(x, y) = \frac{3}{4}(1 - y^2) \in W^{2,2}(S_{a,b})$ with
unit cross-sectional flux and zero wall trace.

## Main declarations

* `PaperLib.Analysis.PDE.ChannelStokes.planarLaplacianL`: continuous weak Laplacian
  $\Delta = \partial_{xx} + \partial_{yy} : W^{2,2}(\Omega) \to L^2(\Omega)$ on any open
  planar domain $\Omega \subseteq \mathbb{R}^2$.
* `PaperLib.Analysis.PDE.ChannelStokes.inner_neg_planarLaplacianL_eq`: Green's first identity
  for `-planarLaplacianL u` against `w ∈ wkp0Submodule volume Ω 2 1`.
* `PaperLib.Analysis.PDE.ChannelStokes.norm_horizCutoff0_le`,
  `PaperLib.Analysis.PDE.ChannelStokes.partXL_horizCutoffSliceL`,
  `PaperLib.Analysis.PDE.ChannelStokes.partYL_horizCutoffSliceL`,
  `PaperLib.Analysis.PDE.ChannelStokes.inner_horizCutoff0_left`,
  `PaperLib.Analysis.PDE.ChannelStokes.horizCutoff0_comp`: horizontal cutoff product, $L^2$
  bound, symmetry, and composition rules on arbitrary finite slices $S_{a,b}$.
* `PaperLib.Analysis.PDE.ChannelStokes.poiseuilleSlice`: canonical Poiseuille velocity profile
  $P(x, y) = \frac{3}{4}(1 - y^2)$ in $W^{2,2}(S_{a,b})$ with unit cross-sectional flux on every
  interior cross-section $x_0 \in [a + 1/2, b - 1/2]$, zero wall trace, and integration-by-parts
  identity `poiseuilleSlice_ibp`.
-/

public section

noncomputable section

open _root_.MeasureTheory _root_.Topology _root_.TopologicalSpace _root_.Filter _root_.Set
  _root_.Function _root_.TauCeti
open scoped _root_.ContDiff _root_.Distributions _root_.InnerProductSpace

namespace PaperLib.Analysis.PDE.ChannelStokes

open TauCeti.PDE.ChannelStokes

/-! ### Section 1: Planar Weak Laplacian and Coordinate Derivative Bounds -/

section PlanarLaplacianAndPoiseuille

private theorem inner_wkpLineDerivL_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ξ : EuclideanSpace ℝ (Fin 2)) (u w : Wkp volume Ω 2 1)
    (hw0 : w ∈ wkp0Submodule volume Ω 2 1) :
    ⟪wkpLineDerivL ξ 0 u, Wkp.value 1 w⟫_ℝ =
      -⟪Wkp.value 1 u, wkpLineDerivL ξ 0 w⟫_ℝ := by
  have hweak := hasWeakLineDerivOn_wkpLineDerivL ξ 0 u
  rw [Wkp.value_zero] at hweak
  have hibp := integral_hasWeakLineDerivOn_mul_wkp0
    (Lp.memLp (Wkp.value 1 u)) (Lp.memLp (wkpLineDerivL ξ 0 u)) hweak hw0
  rw [L2.inner_def, L2.inner_def]
  have h1 :
      ∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪(wkpLineDerivL ξ 0 u : _ → ℝ) p, (Wkp.value 1 w : _ → ℝ) p⟫_ℝ =
      ∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (wkpLineDerivL ξ 0 u : _ → ℝ) p * (Wkp.value 1 w : _ → ℝ) p := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 :
      ∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪(Wkp.value 1 u : _ → ℝ) p, (wkpLineDerivL ξ 0 w : _ → ℝ) p⟫_ℝ =
      ∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (Wkp.value 1 u : _ → ℝ) p * (wkpLineDerivL ξ 0 w : _ → ℝ) p := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, h2]
  linarith

/-- Continuous scalar weak Laplacian `Δ = ∂_{xx} + ∂_{yy} : W^{2,2}(Ω) →L[ℝ] L²(Ω)`
on any open planar domain `Ω`. -/
def planarLaplacianL {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    Wkp volume Ω 2 2 →L[ℝ] Wkp volume Ω 2 0 :=
  (partXL 0).comp (partXL 1) + (partYL 0).comp (partYL 1)

theorem planarLaplacianL_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    planarLaplacianL (Ω := Ω) = (partXL 0).comp (partXL 1) + (partYL 0).comp (partYL 1) := by
  rfl

theorem planarLaplacianL_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 2) :
    planarLaplacianL u = partXL 0 (partXL 1 u) + partYL 0 (partYL 1 u) := by
  rfl

theorem restrictL_planarLaplacianL {U Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hU : U ≤ Ω)
    (u : Wkp volume Ω 2 2) :
    Wkp.restrictL hU 0 (planarLaplacianL u) = planarLaplacianL (Wkp.restrictL hU 2 u) := by
  rw [planarLaplacianL_apply, planarLaplacianL_apply, map_add, partXL_def, partXL_def,
    partXL_def, partXL_def, partYL_def, partYL_def, partYL_def, partYL_def,
    restrictL_wkpLineDerivL, restrictL_wkpLineDerivL,
    restrictL_wkpLineDerivL, restrictL_wkpLineDerivL]

/-- Green's first identity for `-planarLaplacianL u` against `w ∈ wkp0Submodule volume Ω 2 1`. -/
theorem inner_neg_planarLaplacianL_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 2) (w : Wkp volume Ω 2 1) (hw0 : w ∈ wkp0Submodule volume Ω 2 1) :
    ⟪-planarLaplacianL u, Wkp.value 1 w⟫_ℝ =
      ⟪partXL 0 (Wkp.lowerOrder 1 u), partXL 0 w⟫_ℝ +
        ⟪partYL 0 (Wkp.lowerOrder 1 u), partYL 0 w⟫_ℝ := by
  rw [planarLaplacianL_apply, neg_add, inner_add_left, inner_neg_left, inner_neg_left]
  have hx := inner_wkpLineDerivL_eq_neg eX (partXL 1 u) w hw0
  have hy := inner_wkpLineDerivL_eq_neg eY (partYL 1 u) w hw0
  rw [partXL_def 0, partYL_def 0, hx, hy, neg_neg, neg_neg]
  have hpx : Wkp.value 1 (partXL 1 u) = partXL 0 (Wkp.lowerOrder 1 u) := by
    rw [Wkp.value_succ 0, partXL_def, lowerOrder_wkpLineDerivL, Wkp.value_zero, partXL_def]
  have hpy : Wkp.value 1 (partYL 1 u) = partYL 0 (Wkp.lowerOrder 1 u) := by
    rw [Wkp.value_succ 0, partYL_def, lowerOrder_wkpLineDerivL, Wkp.value_zero, partYL_def]
  rw [hpx, hpy, partXL_def 0, partYL_def 0]

theorem norm_partXL_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) : ‖partXL 0 u‖ ≤ ‖u‖ := by
  have hL : ‖partXL 0 u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 :
        ∫ p in (Ω : Set _), ⟪(partXL 0 u : _ → ℝ) p, (partXL 0 u : _ → ℝ) p⟫_ℝ =
          ∫ p in (Ω : Set _), ((W1p.gradient u p) 0) ^ 2 := by
      refine integral_congr_ae ((wkp_gradient_coords_ae_open u).1.mono fun p hp ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hp, sq]
    have h2 : ∫ p in (Ω : Set _), ⟪W1p.gradient u p, W1p.gradient u p⟫_ℝ =
        ∫ p in (Ω : Set _), (((W1p.gradient u p) 0) ^ 2 + ((W1p.gradient u p) 1) ^ 2) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, h2]
    have hi1 :
        Integrable (fun p ↦ ((W1p.gradient u p) 0) ^ 2) (volume.restrict (Ω : Set _)) := by
      have hsq : Integrable (fun p ↦ ((partXL 0 u : _ → ℝ) p) ^ 2)
          (volume.restrict (Ω : Set _)) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (partXL 0 u)).integrable_norm_pow two_ne_zero
      exact hsq.congr ((wkp_gradient_coords_ae_open u).1.mono fun p hp ↦ by
        dsimp only; rw [hp])
    have hi2 : Integrable (fun p ↦ ((W1p.gradient u p) 0) ^ 2 + ((W1p.gradient u p) 1) ^ 2)
        (volume.restrict (Ω : Set _)) := by
      have hsq : Integrable (fun p ↦ ‖W1p.gradient u p‖ ^ 2) (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero
      exact hsq.congr (.of_forall fun p ↦ by
        dsimp only; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs])
    exact integral_mono hi1 hi2 fun p ↦ by linarith [sq_nonneg ((W1p.gradient u p) 1)]
  have hgu : ‖W1p.gradient u‖ ≤ ‖u‖ := W1p.norm_gradient_le u
  have hsq : ‖partXL 0 u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hL.trans (pow_le_pow_left₀ (norm_nonneg _) hgu 2)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

theorem norm_partYL_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) : ‖partYL 0 u‖ ≤ ‖u‖ := by
  have hL : ‖partYL 0 u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 :
        ∫ p in (Ω : Set _), ⟪(partYL 0 u : _ → ℝ) p, (partYL 0 u : _ → ℝ) p⟫_ℝ =
          ∫ p in (Ω : Set _), ((W1p.gradient u p) 1) ^ 2 := by
      refine integral_congr_ae ((wkp_gradient_coords_ae_open u).2.mono fun p hp ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hp, sq]
    have h2 : ∫ p in (Ω : Set _), ⟪W1p.gradient u p, W1p.gradient u p⟫_ℝ =
        ∫ p in (Ω : Set _), (((W1p.gradient u p) 0) ^ 2 + ((W1p.gradient u p) 1) ^ 2) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, h2]
    have hi1 :
        Integrable (fun p ↦ ((W1p.gradient u p) 1) ^ 2) (volume.restrict (Ω : Set _)) := by
      have hsq : Integrable (fun p ↦ ((partYL 0 u : _ → ℝ) p) ^ 2)
          (volume.restrict (Ω : Set _)) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (partYL 0 u)).integrable_norm_pow two_ne_zero
      exact hsq.congr ((wkp_gradient_coords_ae_open u).2.mono fun p hp ↦ by
        dsimp only; rw [hp])
    have hi2 : Integrable (fun p ↦ ((W1p.gradient u p) 0) ^ 2 + ((W1p.gradient u p) 1) ^ 2)
        (volume.restrict (Ω : Set _)) := by
      have hsq : Integrable (fun p ↦ ‖W1p.gradient u p‖ ^ 2) (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero
      exact hsq.congr (.of_forall fun p ↦ by
        dsimp only; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs])
    exact integral_mono hi1 hi2 fun p ↦ by linarith [sq_nonneg ((W1p.gradient u p) 0)]
  have hgu : ‖W1p.gradient u‖ ≤ ‖u‖ := W1p.norm_gradient_le u
  have hsq : ‖partYL 0 u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hL.trans (pow_le_pow_left₀ (norm_nonneg _) hgu 2)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-! ### Section 2: Horizontal Cutoff Product, Norm, and Adjoint Rules on Channel Slices -/

/-- Pointwise multiplication by a smooth horizontal profile `ζ(p 0)` on `L²(S_{a,b})`, realized
as `horizCutoffSliceL 0 ζ hζ`. -/
theorem norm_horizCutoff0_le {a b : ℝ} {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x : ℝ, |ζ x| ≤ M)
    (f : Wkp volume (channelSlice a b) 2 0) :
    ‖horizCutoffSliceL 0 ζ hζ f‖ ≤ M * ‖f‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  have hae := value_horizCutoffSliceL_ae 0 ζ hζ f
  rw [Wkp.value_zero, Wkp.value_zero] at hae
  have hL : ‖horizCutoffSliceL 0 ζ hζ f‖ ^ 2 =
      ∫ p in (channelSlice a b : Set _), (ζ (p 0) * (f : _ → ℝ) p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hp, sq]
  have hR : ‖f‖ ^ 2 = ∫ p in (channelSlice a b : Set _), ((f : _ → ℝ) p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq]
  have hsq : ‖horizCutoffSliceL 0 ζ hζ f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [hL, mul_pow, hR, ← integral_const_mul]
    have hi1 : Integrable (fun p ↦ (ζ (p 0) * (f : _ → ℝ) p) ^ 2) μ := by
      have h0 : Integrable (fun p ↦ ((horizCutoffSliceL 0 ζ hζ f : _ → ℝ) p) ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (horizCutoffSliceL 0 ζ hζ f)).integrable_norm_pow two_ne_zero
      exact h0.congr (hae.mono fun p hp ↦ by dsimp only; rw [hp])
    have hi2 : Integrable (fun p ↦ M ^ 2 * ((f : _ → ℝ) p) ^ 2) μ := by
      have hf2 : Integrable (fun p ↦ ((f : _ → ℝ) p) ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_norm_pow two_ne_zero
      exact hf2.const_mul (M ^ 2)
    refine integral_mono hi1 hi2 fun p ↦ ?_
    rw [mul_pow]
    have hζsq : ζ (p 0) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (ζ (p 0))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM (p 0)) 2
    exact mul_le_mul_of_nonneg_right hζsq (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))).1 hsq

/-- Product rule for `partXL 0` and `horizCutoffSliceL 1`:
`∂_x (ζ u) = ζ ∂_x u + ζ' u`. -/
theorem partXL_horizCutoffSliceL {a b : ℝ} (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (u : Wkp volume (channelSlice a b) 2 1) :
    partXL 0 (horizCutoffSliceL 1 ζ hζ u) =
      horizCutoffSliceL 0 ζ hζ (partXL 0 u) +
        horizCutoffSliceL 0 (deriv ζ) (contDiff_infty_iff_deriv.1 hζ).2 (Wkp.value 1 u) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  have hζ' : ContDiff ℝ ∞ (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ).2
  have hLHS := hasWeakLineDerivOn_wkpLineDerivL eX 0 (horizCutoffSliceL 1 ζ hζ u)
  rw [Wkp.value_zero, ← partXL_def] at hLHS
  have hRHS_weak : HasWeakLineDerivOn volume (channelSlice a b)
      (Wkp.value 1 (horizCutoffSliceL 1 ζ hζ u))
      (horizCutoffSliceL 0 ζ hζ (partXL 0 u) +
        horizCutoffSliceL 0 (deriv ζ) hζ' (Wkp.value 1 u) :
        Wkp volume (channelSlice a b) 2 0) eX := by
    have hg : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ ζ (p 0)) :=
      hζ.comp (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hprod := (W1p.hasWeakFDerivOn u).contDiff_smul hg
    have hline := hprod.hasWeakLineDerivOn eX
    have hval_ae : (fun p ↦ ζ (p 0) • W1p.value u p) =ᵐ[μ]
        Wkp.value 1 (horizCutoffSliceL 1 ζ hζ u) := by
      rw [← Wkp.value_one]
      exact (value_horizCutoffSliceL_ae 1 ζ hζ u).symm.mono fun p hp ↦ by
        simpa only [smul_eq_mul] using hp
    refine (hline.congr_ae hval_ae).congr_ae_deriv ?_
    have h1 := value_horizCutoffSliceL_ae 0 ζ hζ (partXL 0 u)
    have h2 := value_horizCutoffSliceL_ae 0 (deriv ζ) hζ' (Wkp.value 1 u)
    rw [Wkp.value_zero, Wkp.value_zero] at h1 h2
    filter_upwards [Lp.coeFn_add (horizCutoffSliceL 0 ζ hζ (partXL 0 u))
        (horizCutoffSliceL 0 (deriv ζ) hζ' (Wkp.value 1 u)),
      h1, h2, (wkp_gradient_coords_ae_open u).1] with p hadd hp1 hp2 hgx
    rw [hadd, Pi.add_apply, hp1, hp2, hgx, ← Wkp.value_one]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hfg :
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0)) p eX = deriv ζ (p 0) := by
      have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0))
          (deriv ζ (p 0) • (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
        (hζ.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      rw [hd.fderiv]; simp [eX_zero]
    have hin : ⟪W1p.gradient u p, eX⟫_ℝ = (W1p.gradient u p) 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
    rw [hfg, hin]
  exact Lp.ext (hLHS.ae_eq hRHS_weak)

/-- Product rule for `partYL 0` and `horizCutoffSliceL 1`: `∂_y (ζ u) = ζ ∂_y u`. -/
theorem partYL_horizCutoffSliceL {a b : ℝ} (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (u : Wkp volume (channelSlice a b) 2 1) :
    partYL 0 (horizCutoffSliceL 1 ζ hζ u) = horizCutoffSliceL 0 ζ hζ (partYL 0 u) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  have hLHS := hasWeakLineDerivOn_wkpLineDerivL eY 0 (horizCutoffSliceL 1 ζ hζ u)
  rw [Wkp.value_zero, ← partYL_def] at hLHS
  have hRHS_weak : HasWeakLineDerivOn volume (channelSlice a b)
      (Wkp.value 1 (horizCutoffSliceL 1 ζ hζ u))
      (horizCutoffSliceL 0 ζ hζ (partYL 0 u) : Wkp volume (channelSlice a b) 2 0) eY := by
    have hg : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ ζ (p 0)) :=
      hζ.comp (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hline := ((W1p.hasWeakFDerivOn u).contDiff_smul hg).hasWeakLineDerivOn eY
    have hval_ae : (fun p ↦ ζ (p 0) • W1p.value u p) =ᵐ[μ]
        Wkp.value 1 (horizCutoffSliceL 1 ζ hζ u) := by
      rw [← Wkp.value_one]
      exact (value_horizCutoffSliceL_ae 1 ζ hζ u).symm.mono fun p hp ↦ by
        simpa only [smul_eq_mul] using hp
    refine (hline.congr_ae hval_ae).congr_ae_deriv ?_
    have h1 := value_horizCutoffSliceL_ae 0 ζ hζ (partYL 0 u)
    rw [Wkp.value_zero, Wkp.value_zero] at h1
    filter_upwards [h1, (wkp_gradient_coords_ae_open u).2] with p hp1 hgy
    rw [hp1, hgy]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hfg : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0)) p eY = 0 := by
      have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0))
          (deriv ζ (p 0) • (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
        (hζ.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      rw [hd.fderiv]; simp [eY_zero]
    have hin : ⟪W1p.gradient u p, eY⟫_ℝ = (W1p.gradient u p) 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
    rw [hfg, hin]; ring
  exact Lp.ext (hLHS.ae_eq hRHS_weak)

/-- Self-adjointness of multiplication by a smooth horizontal profile `ζ(p 0)` in
`L²(S_{a,b})`. -/
theorem inner_horizCutoff0_left {a b : ℝ} (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (f g : Wkp volume (channelSlice a b) 2 0) :
    ⟪horizCutoffSliceL 0 ζ hζ f, g⟫_ℝ = ⟪f, horizCutoffSliceL 0 ζ hζ g⟫_ℝ := by
  have hf := value_horizCutoffSliceL_ae 0 ζ hζ f
  have hg := value_horizCutoffSliceL_ae 0 ζ hζ g
  rw [Wkp.value_zero, Wkp.value_zero] at hf hg
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with p hfp hgp
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hfp, hgp]
  ring

/-- Composition of two horizontal `L²` multiplications on `S_{a,b}`. -/
theorem horizCutoff0_comp {a b : ℝ} (ζ₁ ζ₂ : ℝ → ℝ) (h₁ : ContDiff ℝ ∞ ζ₁)
    (h₂ : ContDiff ℝ ∞ ζ₂) (f : Wkp volume (channelSlice a b) 2 0) :
    horizCutoffSliceL 0 ζ₁ h₁ (horizCutoffSliceL 0 ζ₂ h₂ f) =
      horizCutoffSliceL 0 (fun x ↦ ζ₁ x * ζ₂ x) (h₁.mul h₂) f := by
  apply Lp.ext
  have ha := value_horizCutoffSliceL_ae 0 ζ₁ h₁ (horizCutoffSliceL 0 ζ₂ h₂ f)
  have hb := value_horizCutoffSliceL_ae 0 ζ₂ h₂ f
  have hc := value_horizCutoffSliceL_ae 0 (fun x ↦ ζ₁ x * ζ₂ x) (h₁.mul h₂) f
  rw [Wkp.value_zero, Wkp.value_zero] at ha hb hc
  filter_upwards [ha, hb, hc] with p hpa hpb hpc
  rw [hpa, hpb, hpc]; ring

/-! ### Section 3: Canonical Poiseuille Profile on Arbitrary Finite Channel Slices -/

/-- Canonical Poiseuille profile `P(x, y) = (3 / 4) * (1 - y²)` on planar coordinates. -/
def poiseuilleFun (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * (1 - (p 1) ^ 2)

theorem poiseuilleFun_apply (p : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleFun p = (3 / 4 : ℝ) * (1 - (p 1) ^ 2) := by
  rfl

@[fun_prop] theorem contDiff_poiseuilleFun : ContDiff ℝ ∞ poiseuilleFun := by
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (contDiff_const.sub (h1.pow 2))

private lemma smoothTransition_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B := by
  have hcs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1)) ?_
    intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply ht
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge hlt)] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]
    · by_contra hgt
      apply ht
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge hgt)] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2.continuous
  exact ⟨max B 0, le_max_right _ _, fun t ↦ by
    have h := hB t
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)⟩

private def poiseuilleVertCutoff (n : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) *
    Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1)

private lemma contDiff_poiseuilleVertCutoff (n : ℕ) :
    ContDiff ℝ ∞ (poiseuilleVertCutoff n) := by
  unfold poiseuilleVertCutoff; fun_prop

private lemma poiseuilleVertCutoff_bounds (n : ℕ) (y : ℝ) :
    0 ≤ poiseuilleVertCutoff n y ∧ poiseuilleVertCutoff n y ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  calc Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) *
        Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1)
      ≤ 1 * Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _)
    _ = Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1) := one_mul _
    _ ≤ 1 := Real.smoothTransition.le_one _

private lemma poiseuilleVertCutoff_eq_one {n : ℕ} {y : ℝ}
    (hy1 : -1 + 2 / ((n : ℝ) + 3) ≤ y) (hy2 : y ≤ 1 - 2 / ((n : ℝ) + 3)) :
    poiseuilleVertCutoff n y = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h1 : 1 ≤ ((n : ℝ) + 3) * (y + 1) - 1 := by
    have : 2 ≤ ((n : ℝ) + 3) * (y + 1) := by
      calc (2 : ℝ) = ((n : ℝ) + 3) * (2 / ((n : ℝ) + 3)) := by field_simp
        _ ≤ ((n : ℝ) + 3) * (y + 1) := mul_le_mul_of_nonneg_left (by linarith) hn.le
    linarith
  have h2 : 1 ≤ ((n : ℝ) + 3) * (1 - y) - 1 := by
    have : 2 ≤ ((n : ℝ) + 3) * (1 - y) := by
      calc (2 : ℝ) = ((n : ℝ) + 3) * (2 / ((n : ℝ) + 3)) := by field_simp
        _ ≤ ((n : ℝ) + 3) * (1 - y) := mul_le_mul_of_nonneg_left (by linarith) hn.le
    linarith
  simp [poiseuilleVertCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma poiseuilleVertCutoff_eq_zero_of_le {n : ℕ} {y : ℝ}
    (hy : y ≤ -1 + 1 / ((n : ℝ) + 3)) : poiseuilleVertCutoff n y = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hle : ((n : ℝ) + 3) * (y + 1) - 1 ≤ 0 := by
    have : ((n : ℝ) + 3) * (y + 1) ≤ ((n : ℝ) + 3) * (1 / ((n : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn.le
    have hmul : ((n : ℝ) + 3) * (1 / ((n : ℝ) + 3)) = 1 := by field_simp
    linarith
  simp [poiseuilleVertCutoff, Real.smoothTransition.zero_of_nonpos hle]

private lemma poiseuilleVertCutoff_eq_zero_of_ge {n : ℕ} {y : ℝ}
    (hy : 1 - 1 / ((n : ℝ) + 3) ≤ y) : poiseuilleVertCutoff n y = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hle : ((n : ℝ) + 3) * (1 - y) - 1 ≤ 0 := by
    have : ((n : ℝ) + 3) * (1 - y) ≤ ((n : ℝ) + 3) * (1 / ((n : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn.le
    have hmul : ((n : ℝ) + 3) * (1 / ((n : ℝ) + 3)) = 1 := by field_simp
    linarith
  simp [poiseuilleVertCutoff, Real.smoothTransition.zero_of_nonpos hle]

private lemma deriv_poiseuilleVertCutoff_eq_zero {n : ℕ} {y : ℝ}
    (hy1 : -1 + 2 / ((n : ℝ) + 3) < y) (hy2 : y < 1 - 2 / ((n : ℝ) + 3)) :
    deriv (poiseuilleVertCutoff n) y = 0 := by
  have hev : poiseuilleVertCutoff n =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hy1 hy2] with t ht
    exact poiseuilleVertCutoff_eq_one ht.1.le ht.2.le
  rw [hev.deriv_eq, deriv_const]

private lemma abs_deriv_poiseuilleVertCutoff_le {B : ℝ}
    (hB : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B) (n : ℕ) (y : ℝ) :
    |deriv (poiseuilleVertCutoff n) y| ≤ 2 * ((n : ℝ) + 3) * B := by
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.smoothTransition (((n : ℝ) + 3) * (t + 1) - 1))
      (deriv Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) * ((n : ℝ) + 3)) y := by
    have hi : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 3) * (t + 1) - 1) ((n : ℝ) + 3) y := by
      simpa using (((hasDerivAt_id y).add_const (1 : ℝ)).const_mul ((n : ℝ) + 3)).sub_const 1
    exact (hst.differentiable (by simp) _).hasDerivAt.comp y hi
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.smoothTransition (((n : ℝ) + 3) * (1 - t) - 1))
      (deriv Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1) * (-((n : ℝ) + 3))) y := by
    have hi : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 3) * (1 - t) - 1) (-((n : ℝ) + 3)) y := by
      simpa using (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).const_mul
        ((n : ℝ) + 3)).sub_const 1
    exact (hst.differentiable (by simp) _).hasDerivAt.comp y hi
  have hprod := hd1.mul hd2
  change |deriv ((fun t : ℝ ↦ Real.smoothTransition (((n : ℝ) + 3) * (t + 1) - 1)) *
    (fun t : ℝ ↦ Real.smoothTransition (((n : ℝ) + 3) * (1 - t) - 1))) y| ≤ _
  rw [hprod.deriv]
  have h1 := hB (((n : ℝ) + 3) * (y + 1) - 1)
  have h2 := hB (((n : ℝ) + 3) * (1 - y) - 1)
  have h3 : |Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have h4 : |Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  calc |deriv Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) * ((n : ℝ) + 3) *
          Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1) +
          Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) *
            (deriv Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1) * (-((n : ℝ) + 3)))|
      ≤ |deriv Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) * ((n : ℝ) + 3) *
          Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1)| +
        |Real.smoothTransition (((n : ℝ) + 3) * (y + 1) - 1) *
          (deriv Real.smoothTransition (((n : ℝ) + 3) * (1 - y) - 1) * (-((n : ℝ) + 3)))| :=
        abs_add_le _ _
    _ ≤ (B * ((n : ℝ) + 3) * 1) + (1 * (B * ((n : ℝ) + 3))) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 3)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h4 (abs_nonneg _)
            (by positivity)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 3)]
          exact mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
            zero_le_one
    _ = 2 * ((n : ℝ) + 3) * B := by ring

private lemma wkp1_norm_sq_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (w : Wkp volume Ω 2 1) :
    ‖w‖ ^ 2 = ‖Wkp.value 1 w‖ ^ 2 + (‖partXL 0 w‖ ^ 2 + ‖partYL 0 w‖ ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (Ω : Set _)
  have h1 : ‖w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
  have h2 : ‖W1p.gradient w‖ ^ 2 = ‖partXL 0 w‖ ^ 2 + ‖partYL 0 w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def]
    have hi0 : Integrable (fun p ↦ ((W1p.gradient w p) 0) ^ 2) μ := by
      have hsq0 : Integrable (fun p ↦ ((partXL 0 w : _ → ℝ) p) ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (partXL 0 w)).integrable_norm_pow two_ne_zero
      exact hsq0.congr ((wkp_gradient_coords_ae_open w).1.mono fun p hp ↦ by
        dsimp only; rw [hp])
    have hi1 : Integrable (fun p ↦ ((W1p.gradient w p) 1) ^ 2) μ := by
      have hsq1 : Integrable (fun p ↦ ((partYL 0 w : _ → ℝ) p) ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (partYL 0 w)).integrable_norm_pow two_ne_zero
      exact hsq1.congr ((wkp_gradient_coords_ae_open w).2.mono fun p hp ↦ by
        dsimp only; rw [hp])
    have hpx : ∫ p in (Ω : Set _),
          ⟪(partXL 0 w : _ → ℝ) p, (partXL 0 w : _ → ℝ) p⟫_ℝ =
        ∫ p in (Ω : Set _), ((W1p.gradient w p) 0) ^ 2 := by
      refine integral_congr_ae ((wkp_gradient_coords_ae_open w).1.mono fun p hp ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hp, sq]
    have hpy : ∫ p in (Ω : Set _),
          ⟪(partYL 0 w : _ → ℝ) p, (partYL 0 w : _ → ℝ) p⟫_ℝ =
        ∫ p in (Ω : Set _), ((W1p.gradient w p) 1) ^ 2 := by
      refine integral_congr_ae ((wkp_gradient_coords_ae_open w).2.mono fun p hp ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hp, sq]
    have hg : ∫ p in (Ω : Set _), ⟪W1p.gradient w p, W1p.gradient w p⟫_ℝ =
        ∫ p in (Ω : Set _), (((W1p.gradient w p) 0) ^ 2 + ((W1p.gradient w p) 1) ^ 2) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hpx, hpy, hg, integral_add hi0 hi1]
  rw [h1, h2, Wkp.value_one]

private lemma tendsto_poiseuilleVertCutoff_gap {a b : ℝ}
    {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ x : ℝ, |g x| ≤ M) :
    Tendsto (fun n : ℕ ↦
      ∫ p in (channelSlice a b : Set _),
        (g (p 0) * (1 - poiseuilleVertCutoff n (p 1)) * poiseuilleFun p) ^ 2)
      atTop (𝓝 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.restrict_apply_univ]
    exact (isBounded_channelSlice a b).measure_lt_top⟩
  let K : ℝ := (|M| * 1 * (3 / 4 : ℝ)) ^ 2
  change Tendsto (fun n : ℕ ↦
    ∫ p, (g (p 0) * (1 - poiseuilleVertCutoff n (p 1)) * poiseuilleFun p) ^ 2 ∂μ) atTop (𝓝 0)
  rw [← integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) ?_ (integrable_const K) ?_ ?_
  · intro n
    have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (g (p 0) * (1 - poiseuilleVertCutoff n (p 1)) * poiseuilleFun p) ^ 2) :=
      (((hg_cont.comp hp0).mul
        (continuous_const.sub ((contDiff_poiseuilleVertCutoff n).continuous.comp hp1))).mul
        contDiff_poiseuilleFun.continuous).pow 2
    exact hc.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hz : |g (p 0)| ≤ |M| := (hM (p 0)).trans (le_abs_self M)
    have hρ1 : |1 - poiseuilleVertCutoff n (p 1)| ≤ 1 := by
      have hb := poiseuilleVertCutoff_bounds n (p 1)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hp_bd : |poiseuilleFun p| ≤ 3 / 4 := by
      have hsq : (p 1) ^ 2 ≤ 1 := by nlinarith [hp.2.2.1, hp.2.2.2]
      have hnn : 0 ≤ (p 1) ^ 2 := sq_nonneg (p 1)
      rw [poiseuilleFun_apply, abs_of_nonneg (by linarith)]
      linarith
    have hab : |g (p 0) * (1 - poiseuilleVertCutoff n (p 1)) * poiseuilleFun p| ≤
        |M| * 1 * (3 / 4 : ℝ) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hz hρ1 (abs_nonneg _) (abs_nonneg _)) hp_bd (abs_nonneg _)
        (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  · filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    have hd : 0 < min (p 1 + 1) (1 - p 1) :=
      lt_min (by linarith [hp.2.2.1]) (by linarith [hp.2.2.2])
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < min (p 1 + 1) (1 - p 1) / 2)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hlt : 2 / ((n : ℝ) + 3) < min (p 1 + 1) (1 - p 1) := by
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) < min (p 1 + 1) (1 - p 1) / 2 := hN
      have h2 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / ((N : ℝ) + 1) := by gcongr; linarith
      calc 2 / ((n : ℝ) + 3) = 2 * (1 / ((n : ℝ) + 3)) := by ring
        _ ≤ 2 * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ < 2 * (min (p 1 + 1) (1 - p 1) / 2) := mul_lt_mul_of_pos_left h1 (by norm_num)
        _ = min (p 1 + 1) (1 - p 1) := by ring
    have hy1 : -1 + 2 / ((n : ℝ) + 3) ≤ p 1 := by linarith [hlt.le.trans (min_le_left _ _)]
    have hy2 : p 1 ≤ 1 - 2 / ((n : ℝ) + 3) := by linarith [hlt.le.trans (min_le_right _ _)]
    dsimp only
    rw [poiseuilleVertCutoff_eq_one hy1 hy2]
    simp

private lemma tendsto_poiseuilleVertCutoff_deriv_gap {a b : ℝ}
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {M : ℝ} (hM : ∀ x : ℝ, |ζ x| ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B) :
    Tendsto (fun n : ℕ ↦
      ∫ p in (channelSlice a b : Set _),
        (ζ (p 0) * ((1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
          deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p)) ^ 2)
      atTop (𝓝 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.restrict_apply_univ]
    exact (isBounded_channelSlice a b).measure_lt_top⟩
  let K : ℝ := (|M| * ((3 / 2 : ℝ) + 6 * B)) ^ 2
  change Tendsto (fun n : ℕ ↦
    ∫ p, (ζ (p 0) * ((1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
      deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p)) ^ 2 ∂μ) atTop (𝓝 0)
  rw [← integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) ?_ (integrable_const K) ?_ ?_
  · intro n
    have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hd_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ deriv (poiseuilleVertCutoff n) (p 1)) :=
      (contDiff_infty_iff_deriv.1 (contDiff_poiseuilleVertCutoff n)).2.continuous.comp hp1
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (ζ (p 0) * ((1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
          deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p)) ^ 2) :=
      ((hζ.continuous.comp hp0).mul
        (((continuous_const.sub ((contDiff_poiseuilleVertCutoff n).continuous.comp hp1)).mul
          (continuous_const.mul hp1)).sub
          (hd_cont.mul contDiff_poiseuilleFun.continuous))).pow 2
    exact hc.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hz : |ζ (p 0)| ≤ |M| := (hM (p 0)).trans (le_abs_self M)
    have hρ1 : |1 - poiseuilleVertCutoff n (p 1)| ≤ 1 := by
      have hb := poiseuilleVertCutoff_bounds n (p 1)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hy_bd : |-(3 / 2 : ℝ) * p 1| ≤ 3 / 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have hy1 : |p 1| ≤ 1 := abs_le.2 ⟨hp.2.2.1.le, hp.2.2.2.le⟩
      linarith
    have hdr_bd : |deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p| ≤ 6 * B := by
      by_cases hmid : -1 + 2 / ((n : ℝ) + 3) < p 1 ∧ p 1 < 1 - 2 / ((n : ℝ) + 3)
      · rw [deriv_poiseuilleVertCutoff_eq_zero hmid.1 hmid.2, zero_mul, abs_zero]; positivity
      · have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have hp_dist : 1 - (p 1) ^ 2 ≤ 4 / ((n : ℝ) + 3) := by
          rw [not_and_or, not_lt, not_lt] at hmid
          rcases hmid with hlo | hhi
          · have h1 : 1 + p 1 ≤ 2 / ((n : ℝ) + 3) := by linarith
            have h2 : 1 - p 1 ≤ 2 := by linarith [hp.2.2.1]
            have h3 : 1 - (p 1) ^ 2 = (1 - p 1) * (1 + p 1) := by ring
            rw [h3]
            calc (1 - p 1) * (1 + p 1) ≤ 2 * (2 / ((n : ℝ) + 3)) :=
                  mul_le_mul h2 h1 (by linarith [hp.2.2.1]) (by norm_num)
              _ = 4 / ((n : ℝ) + 3) := by ring
          · have h1 : 1 - p 1 ≤ 2 / ((n : ℝ) + 3) := by linarith
            have h2 : 1 + p 1 ≤ 2 := by linarith [hp.2.2.2]
            have h3 : 1 - (p 1) ^ 2 = (1 - p 1) * (1 + p 1) := by ring
            rw [h3]
            calc (1 - p 1) * (1 + p 1) ≤ (2 / ((n : ℝ) + 3)) * 2 :=
                  mul_le_mul h1 h2 (by linarith [hp.2.2.1]) (by positivity)
              _ = 4 / ((n : ℝ) + 3) := by ring
        have hp_abs : |poiseuilleFun p| ≤ 3 / ((n : ℝ) + 3) := by
          have hnn : 0 ≤ 1 - (p 1) ^ 2 := by nlinarith [hp.2.2.1, hp.2.2.2]
          rw [poiseuilleFun_apply, abs_of_nonneg (by positivity)]
          calc (3 / 4 : ℝ) * (1 - (p 1) ^ 2) ≤ (3 / 4 : ℝ) * (4 / ((n : ℝ) + 3)) := by linarith
            _ = 3 / ((n : ℝ) + 3) := by ring
        rw [abs_mul]
        calc |deriv (poiseuilleVertCutoff n) (p 1)| * |poiseuilleFun p|
            ≤ (2 * ((n : ℝ) + 3) * B) * (3 / ((n : ℝ) + 3)) :=
              mul_le_mul (abs_deriv_poiseuilleVertCutoff_le hB n (p 1)) hp_abs (abs_nonneg _)
                (by positivity)
          _ = 6 * B := by field_simp; ring
    have hterm : |(1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
        deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p| ≤ (3 / 2 : ℝ) + 6 * B := by
      calc |(1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
            deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p|
          ≤ |(1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1)| +
            |deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p| := abs_sub _ _
        _ ≤ 1 * (3 / 2 : ℝ) + 6 * B := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul hρ1 hy_bd (abs_nonneg _) zero_le_one) hdr_bd
        _ = (3 / 2 : ℝ) + 6 * B := by ring
    have hab : |ζ (p 0) * ((1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
        deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p)| ≤
        |M| * ((3 / 2 : ℝ) + 6 * B) := by
      rw [abs_mul]
      exact mul_le_mul hz hterm (abs_nonneg _) (abs_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  · filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    have hd : 0 < min (p 1 + 1) (1 - p 1) :=
      lt_min (by linarith [hp.2.2.1]) (by linarith [hp.2.2.2])
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < min (p 1 + 1) (1 - p 1) / 2)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hlt : 2 / ((n : ℝ) + 3) < min (p 1 + 1) (1 - p 1) := by
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) < min (p 1 + 1) (1 - p 1) / 2 := hN
      have h2 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / ((N : ℝ) + 1) := by gcongr; linarith
      calc 2 / ((n : ℝ) + 3) = 2 * (1 / ((n : ℝ) + 3)) := by ring
        _ ≤ 2 * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ < 2 * (min (p 1 + 1) (1 - p 1) / 2) := mul_lt_mul_of_pos_left h1 (by norm_num)
        _ = min (p 1 + 1) (1 - p 1) := by ring
    have hy1 : -1 + 2 / ((n : ℝ) + 3) < p 1 := by linarith [lt_of_lt_of_le hlt (min_le_left _ _)]
    have hy2 : p 1 < 1 - 2 / ((n : ℝ) + 3) := by linarith [lt_of_lt_of_le hlt (min_le_right _ _)]
    dsimp only
    rw [poiseuilleVertCutoff_eq_one hy1.le hy2.le, deriv_poiseuilleVertCutoff_eq_zero hy1 hy2]
    simp

private lemma hasZeroWallTraceSlice_poiseuille {a b : ℝ}
    (P1 : Wkp volume (channelSlice a b) 2 1)
    (hP1_ae : (Wkp.value 1 P1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set _)] poiseuilleFun)
    (hPx : partXL 0 P1 = 0)
    (hPy : (partYL 0 P1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set _)] fun p ↦ -(3 / 2 : ℝ) * p 1) :
    HasZeroWallTraceSlice a b P1 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  refine (hasZeroWallTraceSlice_def a b P1).2 fun ζ hζ hζ_cs hζ_tsupp ↦ ?_
  set u : Wkp volume (channelSlice a b) 2 1 := horizCutoffSliceL 1 ζ hζ P1
  have hu_ae : (Wkp.value 1 u : _ → ℝ) =ᵐ[μ] fun p ↦ ζ (p 0) * poiseuilleFun p := by
    have h := value_horizCutoffSliceL_ae 1 ζ hζ P1
    filter_upwards [h, hP1_ae] with p hp1 hp2
    rw [hp1, hp2]
  have hux_ae : (partXL 0 u : _ → ℝ) =ᵐ[μ] fun p ↦ deriv ζ (p 0) * poiseuilleFun p := by
    have hpx := partXL_horizCutoffSliceL ζ hζ P1
    have h1 := value_horizCutoffSliceL_ae 0 ζ hζ (partXL 0 P1)
    have h2 := value_horizCutoffSliceL_ae 0 (deriv ζ) (contDiff_infty_iff_deriv.1 hζ).2
      (Wkp.value 1 P1)
    rw [Wkp.value_zero, Wkp.value_zero] at h1 h2
    have hz0 : (partXL 0 P1 : _ → ℝ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      rw [hPx]; exact Lp.coeFn_zero ℝ 2 μ
    filter_upwards [Lp.coeFn_add (horizCutoffSliceL 0 ζ hζ (partXL 0 P1))
        (horizCutoffSliceL 0 (deriv ζ) (contDiff_infty_iff_deriv.1 hζ).2 (Wkp.value 1 P1)),
      h1, h2, hz0, hP1_ae] with p hadd hp1 hp2 hpz hpp
    rw [hpx, hadd, Pi.add_apply, hp1, hp2, hpz, hpp, mul_zero, zero_add]
  have huy_ae : (partYL 0 u : _ → ℝ) =ᵐ[μ]
      fun p ↦ ζ (p 0) * (-(3 / 2 : ℝ) * p 1) := by
    have hpy := partYL_horizCutoffSliceL ζ hζ P1
    have h1 := value_horizCutoffSliceL_ae 0 ζ hζ (partYL 0 P1)
    rw [Wkp.value_zero, Wkp.value_zero] at h1
    filter_upwards [h1, hPy] with p hp1 hp2
    rw [hpy, hp1, hp2]
  obtain ⟨M0, hM0⟩ := hζ_cs.exists_bound_of_continuous hζ.continuous
  obtain ⟨M1, hM1⟩ :=
    hζ_cs.deriv.exists_bound_of_continuous
      (contDiff_infty_iff_deriv.1 hζ).2.continuous
  obtain ⟨B, hB_nn, hB⟩ := smoothTransition_deriv_bound
  let φFn (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    ζ (p 0) * poiseuilleVertCutoff n (p 1) * poiseuilleFun p
  have hφ_cd (n : ℕ) : ContDiff ℝ ∞ (φFn n) := by
    have hp0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact ((hζ.comp hp0).mul ((contDiff_poiseuilleVertCutoff n).comp hp1)).mul
      contDiff_poiseuilleFun
  let Φ (n : ℕ) : 𝓓(channelSlice a b, ℝ) := by
    let S_box : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ tsupport ζ ∧
        p 1 ∈ Icc (-1 + 1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
    have hS_supp : Function.support (φFn n) ⊆ S_box := by
      intro p hp
      have hnz1 : ζ (p 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
      have hnz2 : poiseuilleVertCutoff n (p 1) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hp)
      refine ⟨subset_tsupport ζ hnz1, ⟨?_, ?_⟩⟩
      · by_contra hlt
        exact hnz2 (poiseuilleVertCutoff_eq_zero_of_le (by linarith [lt_of_not_ge hlt]))
      · by_contra hgt
        exact hnz2 (poiseuilleVertCutoff_eq_zero_of_ge (by linarith [lt_of_not_ge hgt]))
    have hS_closed : IsClosed S_box :=
      ((isClosed_tsupport (f := ζ)).preimage (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)
    refine ⟨φFn n, hφ_cd n, ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact
        (Metric.isCompact_of_isClosed_isBounded hS_closed ?_) hS_supp
      obtain ⟨R, hR⟩ := hζ_cs.isBounded.subset_closedBall (0 : ℝ)
      refine isBounded_iff_forall_norm_le.2 ⟨max R 0 + 1, fun p hp ↦ ?_⟩
      have h0 : |p 0| ≤ max R 0 := by
        have hp0 : p 0 ∈ Metric.closedBall (0 : ℝ) R := hR hp.1
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp0
        exact hp0.trans (le_max_left _ _)
      have h1 : |p 1| ≤ 1 := by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
        exact abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have h0sq : p 0 ^ 2 ≤ (max R 0) ^ 2 := by
        rw [← sq_abs (p 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1sq : p 1 ^ 2 ≤ 1 := by
        rw [← sq_abs (p 1)]; simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq : ‖p‖ ^ 2 ≤ (max R 0 + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [le_max_right R 0]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    · refine (closure_minimal hS_supp hS_closed).trans fun p hp ↦ ?_
      rw [SetLike.mem_coe, mem_channelSlice_iff]
      have hx := hζ_tsupp hp.1
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      exact ⟨hx.1, hx.2, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let v (n : ℕ) : Wkp volume (channelSlice a b) 2 1 :=
    (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 1 (Φ n) : Wkp volume (channelSlice a b) 2 1)
  have hv_mem (n : ℕ) : v n ∈ wkp0Submodule volume (channelSlice a b) 2 1 :=
    (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) 1 (Φ n)).2
  have hv_val_ae (n : ℕ) : (Wkp.value 1 (v n) : _ → ℝ) =ᵐ[μ] φFn n := by
    dsimp only [v]
    rw [Wkp0.coe_ofTestFunctionₗ]
    exact Wkp.value_ofTestFunctionₗ_ae 1 (Φ n)
  have hv_px_ae (n : ℕ) : (partXL 0 (v n) : _ → ℝ) =ᵐ[μ]
      fun p ↦ deriv ζ (p 0) * poiseuilleVertCutoff n (p 1) * poiseuilleFun p := by
    have h := value_wkpLineDerivL_ae_of_contDiffOn eX 0 (v n) (hφ_cd n).contDiffOn (hv_val_ae n)
    refine h.mono fun p hp ↦ ?_
    rw [Wkp.value_zero] at hp
    rw [partXL_def, hp]
    have hd1 : HasDerivAt (fun t : ℝ ↦ φFn n (pt2D t (p 1)))
        (fderiv ℝ (φFn n) p eX) (p 0) := by
      have hpt : HasDerivAt (fun t : ℝ ↦ pt2D t (p 1)) eX (p 0) := by
        have h : (fun t : ℝ ↦ pt2D t (p 1)) = fun t ↦ t • eX + (p 1) • eY := by
          ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
        rw [h]; simpa using ((hasDerivAt_id (p 0)).smul_const eX).add_const ((p 1) • eY)
      have hpfd : HasFDerivAt (φFn n) (fderiv ℝ (φFn n) p) (pt2D (p 0) (p 1)) := by
        rw [pt2D_coords]; exact ((hφ_cd n).differentiable (by simp) p).hasFDerivAt
      exact hpfd.comp_hasDerivAt (p 0) hpt
    have hd2 : HasDerivAt (fun t : ℝ ↦ φFn n (pt2D t (p 1)))
        (deriv ζ (p 0) * poiseuilleVertCutoff n (p 1) * poiseuilleFun p) (p 0) := by
      have hfn : (fun t : ℝ ↦ φFn n (pt2D t (p 1))) =
          fun t ↦ ζ t * (poiseuilleVertCutoff n (p 1) * poiseuilleFun p) := by
        ext t; simp only [φFn, pt2D_zero, poiseuilleFun, pt2D_one]; ring
      rw [hfn]
      exact ((hζ.differentiable (by simp) (p 0)).hasDerivAt.mul_const _).congr_deriv (by ring)
    exact hd1.unique hd2
  have hv_py_ae (n : ℕ) : (partYL 0 (v n) : _ → ℝ) =ᵐ[μ]
      fun p ↦ ζ (p 0) * (deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p +
        poiseuilleVertCutoff n (p 1) * (-(3 / 2 : ℝ) * p 1)) := by
    have h := value_wkpLineDerivL_ae_of_contDiffOn eY 0 (v n) (hφ_cd n).contDiffOn (hv_val_ae n)
    refine h.mono fun p hp ↦ ?_
    rw [Wkp.value_zero] at hp
    rw [partYL_def, hp]
    have hd1 : HasDerivAt (fun t : ℝ ↦ φFn n (pt2D (p 0) t))
        (fderiv ℝ (φFn n) p eY) (p 1) := by
      have hpt : HasDerivAt (fun t : ℝ ↦ pt2D (p 0) t) eY (p 1) := by
        have h : (fun t : ℝ ↦ pt2D (p 0) t) = fun t ↦ (p 0) • eX + t • eY := by
          ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
        rw [h]; simpa using ((hasDerivAt_id (p 1)).smul_const eY).const_add ((p 0) • eX)
      have hpfd : HasFDerivAt (φFn n) (fderiv ℝ (φFn n) p) (pt2D (p 0) (p 1)) := by
        rw [pt2D_coords]; exact ((hφ_cd n).differentiable (by simp) p).hasFDerivAt
      exact hpfd.comp_hasDerivAt (p 1) hpt
    have hd2 : HasDerivAt (fun t : ℝ ↦ φFn n (pt2D (p 0) t))
        (ζ (p 0) * (deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p +
          poiseuilleVertCutoff n (p 1) * (-(3 / 2 : ℝ) * p 1))) (p 1) := by
      have hfn : (fun t : ℝ ↦ φFn n (pt2D (p 0) t)) =
          fun t ↦ ζ (p 0) * (poiseuilleVertCutoff n t * ((3 / 4 : ℝ) * (1 - t ^ 2))) := by
        ext t; simp only [φFn, pt2D_zero, poiseuilleFun, pt2D_one]; ring
      rw [hfn]
      have hρd := ((contDiff_poiseuilleVertCutoff n).differentiable (by simp) (p 1)).hasDerivAt
      have hpd : HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * (1 - t ^ 2)) (-(3 / 2 : ℝ) * p 1) (p 1) := by
        have h2 := (hasDerivAt_const (p 1) (1 : ℝ)).sub (hasDerivAt_pow 2 (p 1))
        convert h2.const_mul (3 / 4 : ℝ) using 1; ring
      have hm := hρd.mul hpd
      simpa [poiseuilleFun] using hm.const_mul (ζ (p 0))
    exact hd1.unique hd2
  have htend_val : Tendsto (fun n : ℕ ↦ ‖Wkp.value 1 (u - v n)‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖Wkp.value 1 (u - v n)‖ ^ 2 =
        ∫ p in (channelSlice a b : Set _),
          (ζ (p 0) * (1 - poiseuilleVertCutoff n (p 1)) * poiseuilleFun p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      have hsub : (Wkp.value 1 (u - v n) : _ → ℝ) =ᵐ[μ]
          fun p ↦ Wkp.value 1 u p - Wkp.value 1 (v n) p := by
        rw [← Wkp.valueL_apply 1, map_sub, Wkp.valueL_apply 1, Wkp.valueL_apply 1]
        exact Lp.coeFn_sub (Wkp.value 1 u) (Wkp.value 1 (v n))
      filter_upwards [hsub, hu_ae, hv_val_ae n] with p hps hpu hpv
      rw [RCLike.inner_apply, conj_trivial, hps, hpu, hpv]
      dsimp only [φFn]
      ring
    simp_rw [heq]
    exact tendsto_poiseuilleVertCutoff_gap hζ.continuous fun x ↦
      by simpa only [Real.norm_eq_abs] using hM0 x
  have htend_px : Tendsto (fun n : ℕ ↦ ‖partXL 0 (u - v n)‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖partXL 0 (u - v n)‖ ^ 2 =
        ∫ p in (channelSlice a b : Set _),
          (deriv ζ (p 0) * (1 - poiseuilleVertCutoff n (p 1)) * poiseuilleFun p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      have hsub : (partXL 0 (u - v n) : _ → ℝ) =ᵐ[μ]
          fun p ↦ (partXL 0 u : _ → ℝ) p - (partXL 0 (v n) : _ → ℝ) p := by
        rw [map_sub]
        exact Lp.coeFn_sub (partXL 0 u) (partXL 0 (v n))
      filter_upwards [hsub, hux_ae, hv_px_ae n] with p hps hpu hpv
      rw [RCLike.inner_apply, conj_trivial, hps, hpu, hpv]; ring
    simp_rw [heq]
    exact tendsto_poiseuilleVertCutoff_gap (contDiff_infty_iff_deriv.1 hζ).2.continuous fun x ↦
      by simpa only [Real.norm_eq_abs] using hM1 x
  have htend_py : Tendsto (fun n : ℕ ↦ ‖partYL 0 (u - v n)‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖partYL 0 (u - v n)‖ ^ 2 =
        ∫ p in (channelSlice a b : Set _),
          (ζ (p 0) * ((1 - poiseuilleVertCutoff n (p 1)) * (-(3 / 2 : ℝ) * p 1) -
            deriv (poiseuilleVertCutoff n) (p 1) * poiseuilleFun p)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      have hsub : (partYL 0 (u - v n) : _ → ℝ) =ᵐ[μ]
          fun p ↦ (partYL 0 u : _ → ℝ) p - (partYL 0 (v n) : _ → ℝ) p := by
        rw [map_sub]
        exact Lp.coeFn_sub (partYL 0 u) (partYL 0 (v n))
      filter_upwards [hsub, huy_ae, hv_py_ae n] with p hps hpu hpv
      rw [RCLike.inner_apply, conj_trivial, hps, hpu, hpv]; ring
    simp_rw [heq]
    exact tendsto_poiseuilleVertCutoff_deriv_gap hζ
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hM0 x) hB_nn hB
  have htend_sq : Tendsto (fun n : ℕ ↦ ‖u - v n‖ ^ 2) atTop (𝓝 0) := by
    have hsum := htend_val.add (htend_px.add htend_py)
    rw [add_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ (wkp1_norm_sq_eq (u - v n)).symm
  have htend : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖v n - u‖) = fun n ↦ Real.sqrt (‖u - v n‖ ^ 2) := by
      ext n; rw [norm_sub_rev, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]
    simpa only [Real.sqrt_zero] using htend_sq.sqrt
  exact (wkp0Submodule volume (channelSlice a b) 2 1).isClosed.mem_of_tendsto htend
    (Eventually.of_forall hv_mem)

theorem exists_poiseuilleSlice (a b : ℝ) :
    ∃ P : Wkp volume (channelSlice a b) 2 2,
      ((Wkp.value 2 P : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice a b : Set _)] poiseuilleFun) ∧
      HasZeroWallTraceSlice a b (Wkp.lowerOrder 1 P) ∧
      partXL 0 (Wkp.lowerOrder 1 P) = 0 ∧
      ((partYL 0 (Wkp.lowerOrder 1 P) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice a b : Set _)] fun p ↦ -(3 / 2 : ℝ) * p 1) ∧
      (∀ x₀ : ℝ, ∀ (hax : a ≤ x₀ - 1 / 2) (hxb : x₀ + 1 / 2 ≤ b),
        crossSectionFluxSliceL x₀
          (Wkp.restrictL (channelSlice_mono hax hxb) 1 (Wkp.lowerOrder 1 P)) = 1) ∧
      (∀ φ : Wkp volume (channelSlice a b) 2 1,
        φ ∈ wkp0Submodule volume (channelSlice a b) 2 1 →
        ⟪partYL 0 (Wkp.lowerOrder 1 P), partYL 0 φ⟫_ℝ =
          (3 / 2 : ℝ) * ∫ p in (channelSlice a b : Set _), (Wkp.value 1 φ : _ → ℝ) p) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (channelSlice a b : Set _)
  have : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact (isBounded_channelSlice a b).measure_lt_top⟩
  have hone_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have hzero_grad : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      2 μ := memLp_const 0
  have hweak1 : HasWeakFDerivOn volume (channelSlice a b) (hone_mem.toLp _)
      (fun p ↦ innerSL ℝ (hzero_grad.toLp _ p)) := by
    have h0 : HasWeakFDerivOn volume (channelSlice a b) (fun _ ↦ (1 : ℝ))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :=
      (hasWeakFDerivOn_of_differentiableOn
        (by
          have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =
              fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
            funext fun x ↦ fderiv_const_apply (1 : ℝ) (x := x)
          rw [hf]
          exact locallyIntegrableOn_zero (μ := volume)
            (s := (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
        fun _ _ ↦ differentiableAt_const (1 : ℝ)).congr_ae_deriv
        (.of_forall fun _ ↦ by simp)
    refine (h0.congr_ae hone_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hzero_grad.coeFn_toLp] with p hp
    rw [hp]; ext ξ; simp
  let one1 : Wkp volume (channelSlice a b) 2 1 :=
    W1p.mk (hone_mem.toLp _) (hzero_grad.toLp _) hweak1
  have hone1_ae : (Wkp.value 1 one1 : _ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [Wkp.value_one, W1p.value_mk]; exact hone_mem.coeFn_toLp
  have hzero_grad_ae :
      (Wkp.iteratedGradient 0 one1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[μ] fun _ ↦ 0 := by
    rw [Wkp.iteratedGradient_zero, W1p.gradient_mk]; exact hzero_grad.coeFn_toLp
  have hweak2 : HasWeakFDerivOn volume (channelSlice a b) (Wkp.iteratedGradient 0 one1)
      (0 : Lp (IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1) 2 μ) := by
    have h0 : HasWeakFDerivOn volume (channelSlice a b)
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
      (hasWeakFDerivOn_of_differentiableOn
        (by
          have hf : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
              (0 : EuclideanSpace ℝ (Fin 2))) =
              fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
            funext fun x ↦ fderiv_const_apply (0 : EuclideanSpace ℝ (Fin 2)) (x := x)
          rw [hf]
          exact locallyIntegrableOn_zero (μ := volume)
            (s := (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
        fun _ _ ↦ differentiableAt_const (0 : EuclideanSpace ℝ (Fin 2))).congr_ae_deriv
        (.of_forall fun _ ↦ by simp)
    refine (h0.congr_ae hzero_grad_ae.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1) 2 μ]
      with p hp
    rw [hp]; rfl
  let one2 : Wkp volume (channelSlice a b) 2 2 := Wkp.mk 0 one1 0 hweak2
  have hone2_ae : (Wkp.value 2 one2 : _ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    rw [Wkp.value_mk]; exact hone1_ae
  let P : Wkp volume (channelSlice a b) 2 2 :=
    Wkp.contDiffOnSMulL uniqueDiffOn_univ (isBounded_channelSlice a b).isCompact_closure
      (subset_univ _) 2 contDiff_poiseuilleFun.contDiffOn one2
  have hP_ae : (Wkp.value 2 P : _ → ℝ) =ᵐ[μ] poiseuilleFun := by
    filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ
        (isBounded_channelSlice a b).isCompact_closure (subset_univ _) 2
        contDiff_poiseuilleFun.contDiffOn one2, hone2_ae] with p h1 h2
    rw [h1, h2, mul_one]
  have hP1_ae : (Wkp.value 1 (Wkp.lowerOrder 1 P) : _ → ℝ) =ᵐ[μ] poiseuilleFun := by
    rwa [← Wkp.value_succ 1]
  have hfd_P (p : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ poiseuilleFun p =
        (-(3 / 2 : ℝ) * p 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    have hpr := (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := p)
    have hsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1) ^ 2)
        ((2 * p 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
      simpa [pow_one, mul_comm] using hpr.pow 2
    have hmul : HasFDerivAt poiseuilleFun
        ((3 / 4 : ℝ) • (0 - (2 * p 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) p :=
      ((hasFDerivAt_const (1 : ℝ) p).sub hsq).const_mul (3 / 4 : ℝ)
    rw [hmul.fderiv]; ext ξ; simp; ring
  have hPx : partXL 0 (Wkp.lowerOrder 1 P) = 0 := by
    have hpx := value_wkpLineDerivL_ae_of_contDiffOn eX 0 _
      contDiff_poiseuilleFun.contDiffOn hP1_ae
    apply Lp.ext
    filter_upwards [hpx, Lp.coeFn_zero ℝ 2 μ] with p h1 h2
    rw [Wkp.value_zero] at h1; rw [partXL_def, h1, h2, Pi.zero_apply]
    rw [hfd_P p]; simp [eX_one]
  have hPy : (partYL 0 (Wkp.lowerOrder 1 P) : _ → ℝ) =ᵐ[μ]
      fun p ↦ -(3 / 2 : ℝ) * p 1 := by
    have hpy := value_wkpLineDerivL_ae_of_contDiffOn eY 0 _
      contDiff_poiseuilleFun.contDiffOn hP1_ae
    refine hpy.mono fun p hp ↦ ?_
    rw [Wkp.value_zero] at hp; rw [partYL_def, hp]
    dsimp only; rw [hfd_P p]; simp [eY_one]
  have hPyy : (partYL 0 (partYL 1 P) : _ → ℝ) =ᵐ[μ] fun _ ↦ -(3 / 2 : ℝ) := by
    have hpy1_ae : (Wkp.value 1 (partYL 1 P) : _ → ℝ) =ᵐ[μ]
        fun p ↦ -(3 / 2 : ℝ) * p 1 := by
      rw [Wkp.value_succ 0, partYL_def, lowerOrder_wkpLineDerivL, Wkp.value_zero, ← partYL_def]
      exact hPy
    have hcd_py : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * p 1) :=
      contDiff_const.mul
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hpyy := value_wkpLineDerivL_ae_of_contDiffOn eY 0 _ hcd_py.contDiffOn hpy1_ae
    refine hpyy.mono fun p hp ↦ ?_
    rw [Wkp.value_zero] at hp; rw [partYL_def, hp]
    have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * q 1)
        ((-(3 / 2 : ℝ)) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
      (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul (-(3 / 2 : ℝ))
    dsimp only; rw [hd.fderiv]; simp [eY_one]
  have hP_flux (x₀ : ℝ) (hax : a ≤ x₀ - 1 / 2) (hxb : x₀ + 1 / 2 ≤ b) :
      crossSectionFluxSliceL x₀
        (Wkp.restrictL (channelSlice_mono hax hxb) 1 (Wkp.lowerOrder 1 P)) = 1 := by
    have hsub : channelSlice (x₀ - 1 / 2) (x₀ + 1 / 2) ≤ channelSlice a b :=
      channelSlice_mono hax hxb
    have hres_ae : (Wkp.value 1 (Wkp.restrictL hsub 1 (Wkp.lowerOrder 1 P)) : _ → ℝ)
        =ᵐ[volume.restrict (channelSlice (x₀ - 1 / 2) (x₀ + 1 / 2) : Set _)] poiseuilleFun :=
      (Wkp.value_restrictL_ae hsub 1 _).trans (ae_restrict_of_ae_restrict_of_subset hsub hP1_ae)
    rw [(crossSectionFluxSliceL_eq_intervalIntegral x₀ _ contDiff_poiseuilleFun.contDiffOn
      hres_ae).2]
    have hd (y : ℝ) (_ : y ∈ uIcc (-1 : ℝ) 1) :
        HasDerivAt (fun t ↦ (3 / 4 : ℝ) * (t - t ^ 3 / 3))
          (poiseuilleFun (pt2D x₀ y)) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 3) (1 - y ^ 2) y := by
        have hp := (hasDerivAt_pow 3 y).div_const (3 : ℝ)
        have hsub' := (hasDerivAt_id y).sub hp
        have hval : (1 : ℝ) - ↑(3 : ℕ) * y ^ (3 - 1) / 3 = 1 - y ^ 2 := by
          push_cast; norm_num
        rwa [hval] at hsub'
      simpa [poiseuilleFun_apply, pt2D_one] using h1.const_mul (3 / 4 : ℝ)
    have hcont : Continuous (fun y : ℝ ↦ poiseuilleFun (pt2D x₀ y)) := by
      have h : (fun y : ℝ ↦ poiseuilleFun (pt2D x₀ y)) =
          fun y ↦ (3 / 4 : ℝ) * (1 - y ^ 2) := by
        ext y; simp [poiseuilleFun_apply, pt2D_one]
      rw [h]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    norm_num
  have hP_wall : HasZeroWallTraceSlice a b (Wkp.lowerOrder 1 P) :=
    hasZeroWallTraceSlice_poiseuille (Wkp.lowerOrder 1 P) hP1_ae hPx hPy
  have hP_ibp : ∀ φ : Wkp volume (channelSlice a b) 2 1,
      φ ∈ wkp0Submodule volume (channelSlice a b) 2 1 →
      ⟪partYL 0 (Wkp.lowerOrder 1 P), partYL 0 φ⟫_ℝ =
        (3 / 2 : ℝ) * ∫ p in (channelSlice a b : Set _), (Wkp.value 1 φ : _ → ℝ) p := by
    intro φ hφ0
    have hibp := inner_wkpLineDerivL_eq_neg eY (partYL 1 P) φ hφ0
    have hpy_val : Wkp.value 1 (partYL 1 P) = partYL 0 (Wkp.lowerOrder 1 P) := by
      rw [Wkp.value_succ 0, partYL_def, lowerOrder_wkpLineDerivL, Wkp.value_zero, partYL_def]
    rw [hpy_val, ← partYL_def] at hibp
    have hneg : ⟪partYL 0 (Wkp.lowerOrder 1 P), partYL 0 φ⟫_ℝ =
        -⟪partYL 0 (partYL 1 P), Wkp.value 1 φ⟫_ℝ := by linarith
    rw [hneg, L2.inner_def, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (hPyy.mono fun p hp ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hp]; ring
  exact ⟨P, hP_ae, hP_wall, hPx, hPy, hP_flux, hP_ibp⟩

/-- Canonical Poiseuille velocity profile `P(x, y) = (3 / 4)(1 - y²)` in `W^{2,2}(S_{a,b})`. -/
def poiseuilleSlice (a b : ℝ) : Wkp volume (channelSlice a b) 2 2 :=
  (exists_poiseuilleSlice a b).choose

theorem poiseuilleSlice_value_ae (a b : ℝ) :
    (Wkp.value 2 (poiseuilleSlice a b) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set _)] poiseuilleFun :=
  (exists_poiseuilleSlice a b).choose_spec.1

theorem poiseuilleSlice_wall (a b : ℝ) :
    HasZeroWallTraceSlice a b (Wkp.lowerOrder 1 (poiseuilleSlice a b)) :=
  (exists_poiseuilleSlice a b).choose_spec.2.1

theorem poiseuilleSlice_partXL (a b : ℝ) :
    partXL 0 (Wkp.lowerOrder 1 (poiseuilleSlice a b)) = 0 :=
  (exists_poiseuilleSlice a b).choose_spec.2.2.1

theorem poiseuilleSlice_partYL_ae (a b : ℝ) :
    (partYL 0 (Wkp.lowerOrder 1 (poiseuilleSlice a b)) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set _)] fun p ↦ -(3 / 2 : ℝ) * p 1 :=
  (exists_poiseuilleSlice a b).choose_spec.2.2.2.1

theorem poiseuilleSlice_flux {a b x₀ : ℝ} (hax : a ≤ x₀ - 1 / 2) (hxb : x₀ + 1 / 2 ≤ b) :
    crossSectionFluxSliceL x₀
      (Wkp.restrictL (channelSlice_mono hax hxb) 1
        (Wkp.lowerOrder 1 (poiseuilleSlice a b))) = 1 :=
  (exists_poiseuilleSlice a b).choose_spec.2.2.2.2.1 x₀ hax hxb

theorem poiseuilleSlice_ibp {a b : ℝ} (φ : Wkp volume (channelSlice a b) 2 1)
    (hφ0 : φ ∈ wkp0Submodule volume (channelSlice a b) 2 1) :
    ⟪partYL 0 (Wkp.lowerOrder 1 (poiseuilleSlice a b)), partYL 0 φ⟫_ℝ =
      (3 / 2 : ℝ) * ∫ p in (channelSlice a b : Set _), (Wkp.value 1 φ : _ → ℝ) p :=
  (exists_poiseuilleSlice a b).choose_spec.2.2.2.2.2 φ hφ0

end PlanarLaplacianAndPoiseuille

end PaperLib.Analysis.PDE.ChannelStokes
