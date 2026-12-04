module

public import PaperLib.Analysis.PDE.MongeAmpere.BarrierEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import PaperLib.Analysis.PDE.MongeAmpere.BoundaryHeight
import PaperLib.Analysis.PDE.MongeAmpere.BoundaryStrip
import PaperLib.Analysis.PDE.MongeAmpere.HessianSpectral
import PaperLib.Analysis.PDE.MongeAmpere.InteriorRegularity
import PaperLib.Analysis.PDE.MongeAmpere.LaplacianIntegral
import PaperLib.Analysis.PDE.MongeAmpere.StoppingSection
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.MongeAmpere.Vitali

/-!
# Global `W^{2, 1+ε}` Regularity for Monge–Ampère Solutions

This module establishes the global `W^{2, 1+ε}` boundary regularity estimate for convex `C²`
Monge–Ampère solutions on bounded uniformly convex `C³` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`), combining:

1. the quadratic boundary section height lower bound `(E1)` (`BoundaryHeight`);
2. the boundary strip Laplacian `L¹` decay estimate `(E2)` (`BoundaryStrip`);
3. the interior De Philippis–Figalli–Savin stopping-section, Vitali covering, and good-subset
   machinery (`StoppingSection`, `LaplacianIntegral`, `InteriorRegularity`); and
4. the global barrier, gradient, and `W^{2,q}` bridge estimates (`BarrierEstimate`).
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section GlobalHelpers

/-- A continuous nonnegative function `f` on an open set `Ω` satisfying an `L^p` Lebesgue
integral bound `∫⁻ x in Ω, (f x)^p ≤ C` belongs to `MemLp f (ofReal p) (volume.restrict Ω)` with
`eLpNorm ≤ ofReal (C^(1/p))`. -/
private lemma memLp_and_eLpNorm_of_lintegral_rpow_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p C : ℝ}
    (hΩo : IsOpen Ω) (hf_cont : ContinuousOn f Ω) (hf_nn : ∀ x ∈ Ω, 0 ≤ f x)
    (hp1 : 1 ≤ p) (hC : 0 ≤ C)
    (hint : ∫⁻ x in Ω, ENNReal.ofReal (f x) ^ p ≤ ENNReal.ofReal C) :
    MemLp f (ENNReal.ofReal p) (volume.restrict Ω) ∧
      eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ≤ ENNReal.ofReal (C ^ p⁻¹) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_ne0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hf_meas : AEStronglyMeasurable f (volume.restrict Ω) :=
    hf_cont.aestronglyMeasurable hΩo.measurableSet
  have heLp_eq :
      eLpNorm f q (volume.restrict Ω) =
        (∫⁻ x in Ω, ENNReal.ofReal (f x) ^ p) ^ p⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hf_meas, hq_toReal, one_div]
    congr 1
    refine setLIntegral_congr_fun hΩo.measurableSet fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal (hf_nn x hx)]
  have hnorm_le : eLpNorm f q (volume.restrict Ω) ≤ ENNReal.ofReal (C ^ p⁻¹) := by
    rw [heLp_eq, ← ENNReal.ofReal_rpow_of_nonneg hC (by positivity)]
    exact ENNReal.rpow_le_rpow hint (by positivity)
  exact ⟨lt_of_le_of_lt hnorm_le ENNReal.ofReal_lt_top, hnorm_le⟩

/-- At a differentiable interior point `z ∈ Ω`, the only supporting linear functional of `u` on `Ω`
is `(fderiv ℝ u z).toLinearMap`. -/
private lemma supporting_linearMap_eq_fderiv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hΩo : IsOpen Ω) (hz : z ∈ Ω) (hdu : DifferentiableAt ℝ u z)
    (hm : ∀ y ∈ Ω, u z + (m y - m z) ≤ u y) :
    m = (fderiv ℝ u z).toLinearMap := by
  let E := EuclideanSpace ℝ (Fin n)
  let mC : E →L[ℝ] ℝ := m.toContinuousLinearMap
  have hmin : IsLocalMin (fun y : E ↦ u y - mC y) z := by
    filter_upwards [hΩo.mem_nhds hz] with y hy
    have h1 := hm y hy
    change u z - m z ≤ u y - m y
    linarith
  have hfd : HasFDerivAt (fun y : E ↦ u y - mC y) (fderiv ℝ u z - mC) z :=
    hdu.hasFDerivAt.sub mC.hasFDerivAt
  have hzero : fderiv ℝ u z - mC = 0 := hmin.hasFDerivAt_eq_zero hfd
  ext v
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (sub_eq_zero.1 hzero)
  exact hv.symm

/-- At any interior point `x ∈ Ω` where a convex `C²` function `u` has strictly positive Hessian
determinant, the sections `S(x, ∇u(x), h)` shrink into any prescribed ball `ball x δ` for
sufficiently small `h > 0`. -/
private lemma exists_small_section_subset_ball_of_det_pos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hx : x ∈ Ω) (hdet : 0 < (fderiv ℝ (∇ u) x).det) (hδ : 0 < δ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      convexSection Ω u x (fderiv ℝ u x).toLinearMap h ⊆ ball x δ := by
  let E := EuclideanSpace ℝ (Fin n)
  set H : E →L[ℝ] E := fderiv ℝ (∇ u) x
  have hx_at : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hΩo.mem_nhds hx)
  have hH_sym : ∀ v w : E, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ := fun v w ↦ by
    dsimp only [H]; rw [TauCeti.fderiv_gradient]
    exact hx_at.isSelfAdjoint_hessianOperator.isSymmetric v w
  have hH_psd : ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ := fun v ↦
    (hu_conv.isPositive_of_hasFDerivAt_gradient (hΩo.mem_nhds hx)
      (eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦
        (hu_cd.contDiffAt (hΩo.mem_nhds hy)).differentiableAt two_ne_zero)
      ((hx_at.eventually_differentiableAt_gradient le_rfl).self_of_nhds).hasFDerivAt)
      |>.inner_nonneg_left v
  have hH_inj : ∀ v : E, H v = 0 → v = 0 := fun v hv ↦ by
    by_contra hne
    have hker : LinearMap.ker (H : E →ₗ[ℝ] E) ≠ ⊥ := by
      intro hbot
      have hmem : v ∈ LinearMap.ker (H : E →ₗ[ℝ] E) := hv
      rw [hbot] at hmem
      exact hne hmem
    have hdet0 : (H : E →ₗ[ℝ] E).det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker
    exact hdet.ne' hdet0
  have hH_pos : ∀ v : E, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ := fun v hv ↦ by
    rcases eq_or_lt_of_le (hH_psd v) with h0 | hpos
    · exfalso
      set w : E := H v
      set a : ℝ := ⟪H w, w⟫_ℝ
      set b : ℝ := ‖w‖ ^ 2
      have ha_nn : 0 ≤ a := hH_psd w
      have hb_pos : 0 < b := sq_pos_of_pos (norm_pos_iff.2 fun hw ↦ hv (hH_inj v hw))
      set t : ℝ := -b / (a + 1)
      have hquad : 0 ≤ ⟪H (v + t • w), v + t • w⟫_ℝ := hH_psd (v + t • w)
      have hexp : ⟪H (v + t • w), v + t • w⟫_ℝ = 2 * t * b + t ^ 2 * a := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, ← h0, hH_sym w v, real_inner_comm w (H v),
          show ⟪H v, w⟫_ℝ = b by dsimp only [w, b]; exact real_inner_self_eq_norm_sq w]
        dsimp only [a]; ring
      have hneg : 2 * t * b + t ^ 2 * a = -((a + 2) * b ^ 2) / (a + 1) ^ 2 := by
        dsimp only [t]; field_simp [show a + 1 ≠ 0 by linarith]; ring
      rw [hexp, hneg] at hquad
      have hlt : -((a + 2) * b ^ 2) / (a + 1) ^ 2 < 0 := by
        rw [div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < a + 1)), zero_mul]
        nlinarith [sq_pos_of_pos hb_pos]
      linarith
    · exact hpos
  have hsphere_ne : (sphere (0 : E) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm]
    have hbasis := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
    rwa [EuclideanSpace.basisFun_apply (Fin n) ℝ ⟨0, hn⟩] at hbasis
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hsphere_ne
    (H.continuous.inner (𝕜 := ℝ) continuous_id).continuousOn
  set lam_x : ℝ := ⟪H v₀, v₀⟫_ℝ
  have hlamx_pos : 0 < lam_x := hH_pos v₀ (by
    intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv₀_mem; norm_num at hv₀_mem)
  have hH_coerc : ∀ v : E, lam_x * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hne
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hne
    set uv : E := ‖v‖⁻¹ • v
    have huv_mem : uv ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [uv]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hle : lam_x ≤ ⟪H uv, uv⟫_ℝ := hv₀_min huv_mem
    have hsc : ⟪H v, v⟫_ℝ = ‖v‖ ^ 2 * ⟪H uv, uv⟫_ℝ := by
      have hv_eq : v = ‖v‖ • uv := by dsimp only [uv]; rw [smul_inv_smul₀ hvn.ne']
      conv_lhs => rw [hv_eq]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsc]; nlinarith [sq_nonneg ‖v‖]
  have hH_cont : ContinuousAt (fderiv ℝ (∇ u)) x := by
    have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
        (hu_cd.fderiv_of_isOpen hΩo (by norm_num))
    exact (hgrad_cd.contDiffAt (hΩo.mem_nhds hx)).continuousAt_fderiv one_ne_zero
  obtain ⟨δ_o, hδo_pos, hδo_Ω⟩ := Metric.isOpen_iff.1 hΩo x hx
  obtain ⟨δ_c, hδc_pos, hδc_H⟩ := Metric.continuousAt_iff.1 hH_cont (lam_x / 2) (half_pos hlamx_pos)
  set δ' : ℝ := min δ (min δ_o δ_c)
  have hδ'_pos : 0 < δ' := lt_min hδ (lt_min hδo_pos hδc_pos)
  have hB_Ω : ball x δ' ⊆ Ω :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hδo_Ω
  have hB_H : ∀ y ∈ ball x δ', ‖fderiv ℝ (∇ u) y - H‖ ≤ lam_x / 2 := fun y hy ↦ by
    have hdist : dist (fderiv ℝ (∇ u) y) H < lam_x / 2 :=
      hδc_H (lt_of_lt_of_le (mem_ball.1 hy) ((min_le_right _ _).trans (min_le_right _ _)))
    rw [dist_eq_norm] at hdist; exact hdist.le
  set g : E → ℝ := fun y ↦ u y - u x - ⟪∇ u x, y - x⟫_ℝ - (lam_x / 4) * ‖y - x‖ ^ 2
  have hg_cd : ContDiffOn ℝ 2 g (ball x δ') := by
    have hfn : g = fun y ↦ u y - u x - ⟪∇ u x, y - x⟫_ℝ - (lam_x / 4) * ⟪y - x, y - x⟫_ℝ := by
      ext y; dsimp only [g]; rw [real_inner_self_eq_norm_sq]
    rw [hfn]
    exact (((hu_cd.mono hB_Ω).sub contDiffOn_const).sub
      (contDiffOn_const.inner ℝ (contDiffOn_id.sub contDiffOn_const))).sub
      (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).inner ℝ
        (contDiffOn_id.sub contDiffOn_const)))
  have hg_grad : ∀ y ∈ ball x δ', ∇ g y = ∇ u y - ∇ u x - (lam_x / 2) • (y - x) := fun y hy ↦ by
    have hdu := (hu_cd.contDiffAt (hΩo.mem_nhds (hB_Ω hy))).differentiableAt two_ne_zero
    have hlin : HasFDerivAt (fun p : E ↦ ⟪∇ u x, p - x⟫_ℝ)
        (InnerProductSpace.toDual ℝ E (∇ u x)) y := by
      have := (InnerProductSpace.toDual ℝ E (∇ u x)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const x)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq,
        InnerProductSpace.toDual_apply_apply] using this
    have hquad : HasFDerivAt (fun p : E ↦ ‖p - x‖ ^ 2)
        (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (y - x))) y := by
      have hfn : (fun p : E ↦ ‖p - x‖ ^ 2) = fun p ↦ ⟪p - x, p - x⟫_ℝ := by
        ext p; exact (real_inner_self_eq_norm_sq (p - x)).symm
      rw [hfn]
      have h1 := ((hasFDerivAt_id y).sub_const x).inner ℝ ((hasFDerivAt_id y).sub_const x)
      refine h1.congr_fderiv ?_
      ext v
      dsimp only [E]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_comm v (y - x)]
      ring
    have hfd : HasFDerivAt g
        (InnerProductSpace.toDual ℝ E (∇ u y - ∇ u x - (lam_x / 2) • (y - x))) y := by
      have hq2 := hquad.const_mul (lam_x / 4)
      have h1 := ((hdu.hasGradientAt.hasFDerivAt.sub_const (u x)).sub hlin).sub hq2
      refine h1.congr_fderiv ?_
      ext v
      dsimp only [E]
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_sub_left, real_inner_smul_left]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hg_hess : ∀ y ∈ ball x δ', ∀ v : E, 0 ≤ ⟪fderiv ℝ (∇ g) y v, v⟫_ℝ := fun y hy v ↦ by
    have hev : ∇ g =ᶠ[𝓝 y] fun p ↦ ∇ u p - ∇ u x - (lam_x / 2) • (p - x) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun p hp ↦ hg_grad p hp
    have hd_u : DifferentiableAt ℝ (∇ u) y :=
      ((hu_cd.contDiffAt (hΩo.mem_nhds (hB_Ω hy))).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds
    have hfd_g : HasFDerivAt (fun p : E ↦ ∇ u p - ∇ u x - (lam_x / 2) • (p - x))
        (fderiv ℝ (∇ u) y - (lam_x / 2) • ContinuousLinearMap.id ℝ E) y :=
      (hd_u.hasFDerivAt.sub_const (∇ u x)).sub
        (((hasFDerivAt_id y).sub_const x).const_smul (lam_x / 2))
    rw [hev.fderiv_eq, hfd_g.fderiv]
    simp only [_root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hdiff : |⟪fderiv ℝ (∇ u) y v - H v, v⟫_ℝ| ≤ (lam_x / 2) * ‖v‖ ^ 2 := by
      calc |⟪(fderiv ℝ (∇ u) y - H) v, v⟫_ℝ|
          ≤ ‖(fderiv ℝ (∇ u) y - H) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (∇ u) y - H‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (∇ u) y - H).le_opNorm v) (norm_nonneg v)
        _ ≤ ((lam_x / 2) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB_H y hy) (norm_nonneg v))
              (norm_nonneg v)
        _ = (lam_x / 2) * ‖v‖ ^ 2 := by ring
    rw [inner_sub_left] at hdiff
    linarith [(abs_le.1 hdiff).1, hH_coerc v]
  have hg_conv : ConvexOn ℝ (ball x δ') g :=
    convexOn_of_hessian_nonneg isOpen_ball (convex_ball x δ') hg_cd hg_hess
  have hg_nonneg : ∀ z ∈ ball x δ', 0 ≤ g z := fun z hz ↦ by
    have hxB : x ∈ ball x δ' := mem_ball_self hδ'_pos
    have hsubg := fderiv_sub_le_of_convexOn isOpen_ball hg_conv hxB
      ((hg_cd.contDiffAt (isOpen_ball.mem_nhds hxB)).differentiableAt two_ne_zero) hz
    rw [((hg_cd.contDiffAt (isOpen_ball.mem_nhds hxB)).differentiableAt
      two_ne_zero).hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, hg_grad x hxB] at hsubg
    have hgx : g x = 0 := by simp [g]
    have hgr0 : ∇ u x - ∇ u x - (lam_x / 2) • (x - x) = 0 := by simp
    rw [hgx, hgr0, inner_zero_left, add_zero] at hsubg
    exact hsubg
  set δ₁ : ℝ := δ' / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ'_pos
  set h₀ : ℝ := (lam_x / 4) * δ₁ ^ 2
  refine ⟨h₀, by positivity, fun h hh_pos hh_le y hy ↦ ?_⟩
  have hyΩ : y ∈ Ω := convexSection_subset hy
  have hylt : u y - u x - ⟪∇ u x, y - x⟫_ℝ < h := by
    have h1 := (mem_convexSection_iff.1 hy).2
    have hfd_eq : (fderiv ℝ u x).toLinearMap (y - x) = ⟪∇ u x, y - x⟫_ℝ := by
      have hdu := (hu_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt two_ne_zero
      change fderiv ℝ u x (y - x) = _
      rw [hdu.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    rw [hfd_eq] at h1; linarith
  by_contra hnot_ball
  have hge_δ₁ : δ₁ ≤ ‖y - x‖ := by
    have hge_δ : δ ≤ ‖y - x‖ := by rwa [mem_ball_iff_norm, not_lt] at hnot_ball
    have hδ₁_le_δ : δ₁ ≤ δ := by
      have h1 : δ' ≤ δ := min_le_left _ _
      dsimp only [δ₁]; linarith
    exact hδ₁_le_δ.trans hge_δ
  have hny_pos : 0 < ‖y - x‖ := lt_of_lt_of_le hδ₁_pos hge_δ₁
  set t : ℝ := δ₁ / ‖y - x‖
  have ht_pos : 0 < t := div_pos hδ₁_pos hny_pos
  have ht_le1 : t ≤ 1 := (div_le_one hny_pos).2 hge_δ₁
  set z : E := (1 - t) • x + t • y
  have hzx : z - x = t • (y - x) := by dsimp only [z]; module
  have hzx_norm : ‖z - x‖ = δ₁ := by
    rw [hzx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]; exact div_mul_cancel₀ δ₁ hny_pos.ne'
  have hzB : z ∈ ball x δ' := by
    rw [mem_ball_iff_norm, hzx_norm]; dsimp only [δ₁]; linarith
  have hgz : h₀ ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ := by
    have h1 := hg_nonneg z hzB
    dsimp only [g] at h1
    rw [hzx_norm] at h1
    dsimp only [h₀]; linarith
  have hcv := hu_conv.2 hx hyΩ (sub_nonneg.2 ht_le1) ht_pos.le (by ring)
  simp only [smul_eq_mul] at hcv
  have hlin : ⟪∇ u x, z - x⟫_ℝ = t * ⟪∇ u x, y - x⟫_ℝ := by
    rw [hzx, real_inner_smul_right]
  have hupper : u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ t * (u y - u x - ⟪∇ u x, y - x⟫_ℝ) := by
    rw [hlin]; dsimp only [z] at hcv ⊢; linarith
  have hlt_h : t * (u y - u x - ⟪∇ u x, y - x⟫_ℝ) < h := by
    calc t * (u y - u x - ⟪∇ u x, y - x⟫_ℝ) < t * h := mul_lt_mul_of_pos_left hylt ht_pos
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right ht_le1 hh_pos.le
      _ = h := one_mul h
  linarith

/-- Global dyadic stopping-time section for a point `x ∈ Ω` with `Δ u x > M_base * M^{k+1}`,
starting from the boundary-safe top height `h_top_k`. -/
private lemma exists_global_stopping_section {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {r h_top C_upper c₀ M_base M : ℝ}
    (hn2 : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hr : 0 < r) (hhtop_pos : 0 < h_top) (hc₀ : 0 < c₀) (hMbase_pos : 0 < M_base)
    (hM_ge2 : 2 ≤ M) (hM_low : 32 / (r ^ 2 * c₀) ≤ M)
    (hnorm : ∀ s : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ s → Bornology.IsBounded s →
      (interior s).Nonempty →
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1)
    (hupper : ∀ (z : EuclideanSpace ℝ (Fin n)) (h : ℝ)
      (T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)), z ∈ Ω → 0 < h →
      closure (convexSection Ω u z (fderiv ℝ u z).toLinearMap h) ⊆ Ω →
      ball 0 r ⊆ T '' convexSection Ω u z (fderiv ℝ u z).toLinearMap h →
      T '' convexSection Ω u z (fderiv ℝ u z).toLinearMap h ⊆ ball 0 1 →
      h * frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
        h ^ (n - 1) ≤ C_upper)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω)
    (hdet_pos : 0 < (fderiv ℝ (∇ u) x).det)
    (hcl_top : closure (convexSection Ω u x (fderiv ℝ u x).toLinearMap h_top) ⊆ Ω)
    (htop_bd : C_upper / h_top ^ (n - 1) < (M_base / c₀) * M ^ k)
    (hΔx : M_base * M ^ (k + 1) < Δ u x) :
    ∃ (h_x : ℝ) (T_x : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
      0 < h_x ∧ h_x ≤ h_top ∧
      ball 0 r ⊆ T_x '' convexSection Ω u x (fderiv ℝ u x).toLinearMap h_x ∧
      T_x '' convexSection Ω u x (fderiv ℝ u x).toLinearMap h_x ⊆ ball 0 1 ∧
      (M_base / c₀) * M ^ k <
        h_x * frobSq (T_x.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      h_x * frobSq (T_x.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤
        (32 / r ^ 2) * ((M_base / c₀) * M ^ k) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : 0 < n := by omega
  have hfin : finrank ℝ E = n := finrank_euclideanSpace_fin
  set ℓ : E →ₗ[ℝ] ℝ := (fderiv ℝ u x).toLinearMap
  have hu_cont : ContinuousOn u Ω := hu_conv.continuousOn hΩo
  have hx_diff : DifferentiableAt ℝ u x :=
    (hu_cd.contDiffAt (hΩo.mem_nhds hxΩ)).differentiableAt two_ne_zero
  have hℓ_supp : ∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y := fun y hy ↦ by
    have h1 := fderiv_sub_le_of_convexOn hΩo hu_conv hxΩ hx_diff hy
    simp only [ℓ, ContinuousLinearMap.coe_coe, ← map_sub] at h1 ⊢; exact h1
  set hm : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ m * h_top
  have hhm_pos : ∀ m : ℕ, 0 < hm m := fun m ↦ by dsimp only [hm]; positivity
  have hhm_le : ∀ m : ℕ, hm m ≤ h_top := fun m ↦ by
    dsimp only [hm]
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hcl_m : ∀ m : ℕ, closure (convexSection Ω u x ℓ (hm m)) ⊆ Ω := fun m ↦
    (closure_mono (convexSection_mono_height (hhm_le m))).trans hcl_top
  have hexT : ∀ m : ℕ, ∃ T : E ≃ᵃ[ℝ] E,
      ball 0 r ⊆ T '' convexSection Ω u x ℓ (hm m) ∧
      T '' convexSection Ω u x ℓ (hm m) ⊆ ball 0 1 := fun m ↦ by
    have hSo : IsOpen (convexSection Ω u x ℓ (hm m)) :=
      isOpen_convexSection hΩo hu_cont ℓ.continuous_of_finiteDimensional
    have hne : (convexSection Ω u x ℓ (hm m)).Nonempty :=
      (convexSection_nonempty_iff hxΩ hℓ_supp).2 (hhm_pos m)
    exact hnorm _ (convex_convexSection hu_conv) (hΩb.subset convexSection_subset)
      (by rwa [hSo.interior_eq])
  choose Tm hTm_lo hTm_hi using hexT
  set Km : ℕ → ℝ := fun m ↦ hm m * frobSq ((Tm m).linear : E →ₗ[ℝ] E)
  set Tk : ℝ := (M_base / c₀) * M ^ k
  have hM_pos : 0 < M := by linarith
  have hex_large : ∃ m : ℕ, Tk < Km m := by
    have hΔ_pos : 0 < Δ u x := lt_trans (by positivity) hΔx
    have hD2_cont : ContinuousAt (iteratedFDeriv ℝ 2 u) x :=
      (hu_cd.contDiffAt (hΩo.mem_nhds hxΩ)).continuousAt_iteratedFDeriv le_rfl
    set ε_osc : ℝ := Δ u x / (2 * (n : ℝ))
    have hε_pos : 0 < ε_osc := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁_Ω⟩ := Metric.isOpen_iff.1 hΩo x hxΩ
    obtain ⟨δ₂, hδ₂_pos, hδ₂_c⟩ := Metric.continuousAt_iff.1 hD2_cont ε_osc hε_pos
    set δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hball_Ω : ball x δ ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hδ₁_Ω
    have hosc : ∀ y ∈ ball x δ, ∀ i : Fin (finrank ℝ E),
        iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] -
          Δ u x / (2 * (finrank ℝ E : ℝ)) ≤
        iteratedFDeriv ℝ 2 u y ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] := by
      intro y hy i
      have hdist : dist (iteratedFDeriv ℝ 2 u y) (iteratedFDeriv ℝ 2 u x) < ε_osc :=
        hδ₂_c (lt_of_lt_of_le (mem_ball.1 hy) (min_le_right _ _))
      rw [dist_eq_norm] at hdist
      have heval : ‖(iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u x)
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]‖ ≤
          ‖iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u x‖ := by
        have h1 := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u x)
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
        have hprod : ∏ j : Fin 2, ‖(![stdOrthonormalBasis ℝ E i,
            stdOrthonormalBasis ℝ E i] : Fin 2 → E) j‖ = 1 := by
          rw [Fin.prod_univ_two]
          simp [(stdOrthonormalBasis ℝ E).norm_eq_one i]
        rwa [hprod, mul_one] at h1
      have hdiff : |iteratedFDeriv ℝ 2 u y
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] -
          iteratedFDeriv ℝ 2 u x
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]| ≤
          ‖iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u x‖ := by
        simpa only [_root_.sub_apply, Real.norm_eq_abs] using heval
      have hε_eq : Δ u x / (2 * (finrank ℝ E : ℝ)) = ε_osc := by
        dsimp only [ε_osc]; rw [hfin]
      linarith [(abs_le.1 (hdiff.trans hdist.le)).1, hε_eq]
    obtain ⟨h₀, hh₀_pos, hh₀_ball⟩ :=
      exists_small_section_subset_ball_of_det_pos hn_pos hΩo hu_conv hu_cd hxΩ hdet_pos hδ_pos
    have htend : Tendsto hm atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [zero_mul] using h0.mul_const h_top
    obtain ⟨m, hm_small⟩ := (htend.eventually (gt_mem_nhds hh₀_pos)).exists
    refine ⟨m, ?_⟩
    have hlow := laplacian_le_mul_height_frobSq_of_small_section hΩo hu_conv hu_cd hxΩ hr
      (hhm_pos m) hΔ_pos hball_Ω (hh₀_ball (hm m) (hhm_pos m) hm_small.le) (hTm_lo m) hosc
    have hTk_lt : Tk < (r ^ 2 / 16) * Δ u x := by
      have hstep : Tk ≤ (r ^ 2 / 32) * (M_base * M ^ (k + 1)) := by
        have hM1 : 32 ≤ r ^ 2 * c₀ * M := by
          have := (div_le_iff₀ (by positivity : 0 < r ^ 2 * c₀)).1 hM_low; linarith
        rw [pow_succ M k]
        have hc32 : 0 < 32 * c₀ := by positivity
        rw [show Tk = (32 * M_base * M ^ k) / (32 * c₀) by dsimp only [Tk]; field_simp,
          show (r ^ 2 / 32) * (M_base * (M ^ k * M)) =
            (r ^ 2 * c₀ * M * M_base * M ^ k) / (32 * c₀) by field_simp]
        refine div_le_div_of_nonneg_right ?_ hc32.le
        have hmul := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ M_base * M ^ k)
        linarith
      have h3 : (r ^ 2 / 32) * (M_base * M ^ (k + 1)) <
          (r ^ 2 / 16) * (M_base * M ^ (k + 1)) :=
        mul_lt_mul_of_pos_right (by linarith [sq_pos_of_pos hr]) (by positivity)
      have h4 : (r ^ 2 / 16) * (M_base * M ^ (k + 1)) < (r ^ 2 / 16) * Δ u x :=
        mul_lt_mul_of_pos_left hΔx (by positivity)
      linarith
    exact hTk_lt.trans_le hlow
  set mstar := Nat.find hex_large
  have hKm_gt : Tk < Km mstar := Nat.find_spec hex_large
  have hK0_le : Km 0 ≤ Tk := by
    have hup := hupper x (hm 0) (Tm 0) hxΩ (hhm_pos 0) (hcl_m 0) (hTm_lo 0) (hTm_hi 0)
    have hhm0 : hm 0 = h_top := by simp [hm]
    rw [hhm0] at hup
    have hK0 : Km 0 ≤ C_upper / h_top ^ (n - 1) := by
      have : Km 0 * h_top ^ (n - 1) ≤ C_upper := by simpa [Km, hhm0] using hup
      exact (le_div_iff₀ (by positivity)).2 this
    exact hK0.trans htop_bd.le
  have hmstar_pos : 0 < mstar := by
    by_contra h0
    have hm0 : mstar = 0 := by omega
    rw [hm0] at hKm_gt; linarith
  set mprev := mstar - 1
  have hmstar_eq : mstar = mprev + 1 := by omega
  have hKprev_le : Km mprev ≤ Tk := not_lt.1 (Nat.find_min hex_large (by omega : mprev < mstar))
  have hKm_le : Km mstar ≤ (32 / r ^ 2) * Tk := by
    have hhm_half : hm mstar = (1 / 2 : ℝ) * hm mprev := by
      rw [hmstar_eq]; dsimp only [hm]; rw [pow_succ]; ring
    have hcontr : ∀ y ∈ convexSection Ω u x ℓ (hm mprev),
        x + (1 / 2 : ℝ) • (y - x) ∈ convexSection Ω u x ℓ (hm mstar) := fun y hy ↦ by
      have hyΩ : y ∈ Ω := convexSection_subset hy
      have hxy : x + (1 / 2 : ℝ) • (y - x) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by module
      have hmemΩ : x + (1 / 2 : ℝ) • (y - x) ∈ Ω := by
        rw [hxy]; exact hu_conv.1 hxΩ hyΩ (by norm_num) (by norm_num) (by norm_num)
      refine mem_convexSection_iff.2 ⟨hmemΩ, ?_⟩
      have hconv := hu_conv.2 hxΩ hyΩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← hxy] at hconv
      simp only [smul_eq_mul] at hconv
      have hylt := (mem_convexSection_iff.1 hy).2
      rw [map_sub] at hylt ⊢
      have hlin : ℓ (x + (1 / 2 : ℝ) • (y - x)) - ℓ x = (1 / 2 : ℝ) * (ℓ y - ℓ x) := by
        simp only [map_add, map_smul, map_sub, smul_eq_mul]; ring
      linarith
    have hfrob := frobSq_le_of_contracted_normalized hr (by norm_num : (0 : ℝ) < 1 / 2)
      (hTm_lo mprev) (hTm_hi mstar) hcontr
    calc Km mstar = ((1 / 2 : ℝ) * hm mprev) * frobSq ((Tm mstar).linear : E →ₗ[ℝ] E) := by
          rw [← hhm_half]
      _ ≤ ((1 / 2 : ℝ) * hm mprev) * ((16 / ((1 / 2 : ℝ) ^ 2 * r ^ 2)) *
            frobSq ((Tm mprev).linear : E →ₗ[ℝ] E)) := by gcongr
      _ = (32 / r ^ 2) * Km mprev := by dsimp only [Km]; ring
      _ ≤ (32 / r ^ 2) * Tk := mul_le_mul_of_nonneg_left hKprev_le (by positivity)
  exact ⟨hm mstar, Tm mstar, hhm_pos mstar, hhm_le mstar, hTm_lo mstar, hTm_hi mstar,
    hKm_gt, hKm_le⟩

/-- One step of the global De Philippis–Figalli–Savin superlevel decay: splits `A_{k+1}` into the
interior part `{-ρ ≥ r_k}` (covered by Vitali sections inside `D_k`) and the boundary strip
`{-ρ < r_k}` (bounded by `S_k`). -/
private lemma global_dfs_decay_step {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {u ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam Lam : ℝ≥0}
    {r C_int M₀ c₀ δ₁ θ H_outer h_top M_base M R_step D_vit r_k S_k : ℝ}
    {D_k : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (hΩo : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hr_pos : 0 < r) (hCint_pos : 0 < C_int) (hM₀_pos : 0 < M₀) (hc₀_pos : 0 < c₀)
    (hδ₁_pos : 0 < δ₁) (hθ_ge1 : 1 ≤ θ) (hMbase_pos : 0 < M_base) (hM_ge2 : 2 ≤ M)
    (hRstep_pos : 0 < R_step) (hDvit_pos : 0 < D_vit) (_hSk_nn : 0 ≤ S_k)
    (hhtop_outer : 4 * θ ^ 2 * h_top ≤ H_outer)
    (hM_good : 2 * M₀ * R_step / c₀ ≤ M)
    (_hMAlo : (lam : ℝ≥0∞) • volume.restrict Ω ≤
      mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))
    (_hMAhi : mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • volume.restrict Ω)
    (hD_loc : ∀ z ∈ D_k, ∀ m : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
      (∀ y ∈ Ω, u z + (m y - m z) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u z m H_outer) ∧
      closure (convexSection Ω u z m H_outer) ⊆ Ω)
    (hnorm : ∀ s : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ s → Bornology.IsBounded s →
      (interior s).Nonempty →
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1)
    (hsec_int : ∀ (y : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
      (H : ℝ) (T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
      y ∈ Ω → (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) → 0 < H →
      Bornology.IsBounded (convexSection Ω u y ℓ H) →
      closure (convexSection Ω u y ℓ H) ⊆ Ω →
      ball 0 r ⊆ T '' convexSection Ω u y ℓ H →
      T '' convexSection Ω u y ℓ H ⊆ ball 0 1 →
      ∫⁻ x in convexSection Ω u y ℓ (H / 2), ENNReal.ofReal (Δ u x) ≤
          ENNReal.ofReal (C_int * (H *
            frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))) *
            volume (convexSection Ω u y ℓ H) ∧
        ∃ E_sub : Set (EuclideanSpace ℝ (Fin n)),
          E_sub ⊆ convexSection Ω u y ℓ (H / 2) ∧ MeasurableSet E_sub ∧
          ENNReal.ofReal δ₁ * volume (convexSection Ω u y ℓ H) ≤ volume E_sub ∧
          ∀ x ∈ E_sub,
            c₀ * (H *
              frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ≤
                Δ u x ∧
            Δ u x ≤ M₀ * (H *
              frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))))
    (hvit : ∀ (S : Set (EuclideanSpace ℝ (Fin n)))
      (c_pt : S → EuclideanSpace ℝ (Fin n))
      (ℓ_pt : S → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hx_h : S → ℝ),
      (∀ i, c_pt i ∈ Ω) → (∀ i, ∀ y ∈ Ω, u (c_pt i) + (ℓ_pt i y - ℓ_pt i (c_pt i)) ≤ u y) →
      (∀ i, convexSection Ω u (c_pt i) (ℓ_pt i) (hx_h i) ⊆ D_k) → (∀ i, 0 < hx_h i) →
      (∀ i, 4 * θ * hx_h i ≤ H_outer) →
      ∃ s : Set S, s.Countable ∧
        s.PairwiseDisjoint (fun i ↦ convexSection Ω u (c_pt i) (ℓ_pt i) (hx_h i)) ∧
        ∀ i, ∃ j ∈ s, convexSection Ω u (c_pt i) (ℓ_pt i) (hx_h i) ⊆
          convexSection Ω u (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j))
    (hdbl : ∀ (y : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (h : ℝ),
      y ∈ Ω → (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) →
      Bornology.IsBounded (convexSection Ω u y ℓ (4 * θ ^ 2 * h)) →
      closure (convexSection Ω u y ℓ (4 * θ ^ 2 * h)) ⊆ Ω →
      volume (convexSection Ω u y ℓ (4 * θ ^ 2 * h)) ≤
        ENNReal.ofReal D_vit * volume (convexSection Ω u y ℓ h))
    (hstop : ∀ p : {x ∈ Ω | M_base * M ^ (k + 1) < Δ u x ∧ r_k ≤ -ρ x},
      ∃ (h_x : ℝ) (T_x : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
        0 < h_x ∧ h_x ≤ h_top ∧
        ball 0 r ⊆ T_x '' convexSection Ω u p.1 (fderiv ℝ u p.1).toLinearMap h_x ∧
        T_x '' convexSection Ω u p.1 (fderiv ℝ u p.1).toLinearMap h_x ⊆ ball 0 1 ∧
        (M_base / c₀) * M ^ k <
          h_x * frobSq (T_x.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∧
        h_x * frobSq (T_x.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤
          R_step * ((M_base / c₀) * M ^ k) ∧
        convexSection Ω u p.1 (fderiv ℝ u p.1).toLinearMap h_x ⊆ D_k)
    (hstrip : ∫⁻ x in {y ∈ Ω | -r_k < ρ y}, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal S_k) :
    let L := (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁)
    ∫⁻ x in {x ∈ Ω | M_base * M ^ (k + 1) < Δ u x}, ENNReal.ofReal (Δ u x) ≤
      ENNReal.ofReal (L / (L + 1)) *
        (∫⁻ x in {x ∈ Ω | M_base * M ^ k < Δ u x}, ENNReal.ofReal (Δ u x)) +
      ENNReal.ofReal (S_k / (L + 1)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hu_cont : ContinuousOn u Ω := hu_conv.continuousOn hΩo
  have hΔ_cont : ContinuousOn (Δ u) Ω := hu_cd.continuousOn_laplacian hΩo
  have hM_pos : 0 < M := by linarith
  set L : ℝ := (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁)
  have hL_pos : 0 < L := by positivity
  set Tk : ℝ := (M_base / c₀) * M ^ k
  have hTk_pos : 0 < Tk := by positivity
  set Ak : Set E := {x ∈ Ω | M_base * M ^ k < Δ u x}
  set Ak1 : Set E := {x ∈ Ω | M_base * M ^ (k + 1) < Δ u x}
  set Ak1_int : Set E := {x ∈ Ω | M_base * M ^ (k + 1) < Δ u x ∧ r_k ≤ -ρ x}
  have hAk1_open : IsOpen Ak1 := hΔ_cont.isOpen_inter_preimage hΩo isOpen_Ioi
  have hAk_anti : Ak1 ⊆ Ak := fun x hx ↦ by
    refine ⟨hx.1, ?_⟩
    have hM_le : M_base * M ^ k ≤ M_base * M ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (pow_nonneg hM_pos.le k) (by linarith)) hMbase_pos.le
    linarith [hx.2]
  choose hx_h hx_T hh_pos hh_le hT_lo hT_hi hK_gt hK_le hS_sub_Dk using hstop
  set c_pt : Ak1_int → E := fun p ↦ p.1
  set ℓ_pt : Ak1_int → E →ₗ[ℝ] ℝ := fun p ↦ (fderiv ℝ u p.1).toLinearMap
  have hc_Ω : ∀ p : Ak1_int, c_pt p ∈ Ω := fun p ↦ p.2.1
  have hℓ_supp : ∀ p : Ak1_int, ∀ y ∈ Ω, u (c_pt p) + (ℓ_pt p y - ℓ_pt p (c_pt p)) ≤ u y :=
    fun p y hy ↦ by
      have h1 := fderiv_sub_le_of_convexOn hΩo hu_conv (hc_Ω p)
        ((hu_cd.contDiffAt (hΩo.mem_nhds (hc_Ω p))).differentiableAt two_ne_zero) hy
      simp only [c_pt, ℓ_pt, ContinuousLinearMap.coe_coe, ← map_sub] at h1 ⊢; exact h1
  have hD_mem : ∀ p : Ak1_int, c_pt p ∈ D_k := fun p ↦
    hS_sub_Dk p (mem_convexSection_iff.2 ⟨hc_Ω p, by simp [c_pt, hh_pos p]⟩)
  obtain ⟨s, hs_cnt, hs_disj, hs_cov⟩ := hvit Ak1_int c_pt ℓ_pt hx_h hc_Ω hℓ_supp hS_sub_Dk hh_pos
    (fun p ↦ by
      have hθ2 : θ ≤ θ ^ 2 := by nlinarith
      exact (by nlinarith [hh_pos p, hh_le p] : 4 * θ * hx_h p ≤ 4 * θ ^ 2 * h_top).trans
        hhtop_outer)
  have hper_sec : ∀ j : Ak1_int,
      ∃ E_j : Set E, E_j ⊆ convexSection Ω u (c_pt j) (ℓ_pt j) (hx_h j) ∧
        MeasurableSet E_j ∧ E_j ⊆ Ak \ Ak1 ∧
        ∫⁻ x in convexSection Ω u (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j),
            ENNReal.ofReal (Δ u x) ≤
          ENNReal.ofReal L * ∫⁻ x in E_j, ENNReal.ofReal (Δ u x) := fun j ↦ by
    set Sj := convexSection Ω u (c_pt j) (ℓ_pt j) (hx_h j)
    set Hj_big : ℝ := 4 * θ ^ 2 * hx_h j
    set Sj_big := convexSection Ω u (c_pt j) (ℓ_pt j) Hj_big
    have hHj_big_pos : 0 < Hj_big := by positivity [hh_pos j]
    have hHj_big_le : Hj_big ≤ H_outer :=
      (mul_le_mul_of_nonneg_left (hh_le j) (by positivity)).trans hhtop_outer
    have hloc_big : Bornology.IsBounded Sj_big ∧ closure Sj_big ⊆ Ω :=
      isBounded_convexSection_and_closure_subset_of_le hHj_big_le
        (hD_loc (c_pt j) (hD_mem j) (ℓ_pt j) (hℓ_supp j))
    have hxh_le_big : hx_h j ≤ Hj_big := by
      have hθsq : 1 ≤ θ ^ 2 := by nlinarith [hθ_ge1]
      dsimp only [Hj_big]; nlinarith [hh_pos j, hθsq]
    have hloc_j : Bornology.IsBounded Sj ∧ closure Sj ⊆ Ω :=
      isBounded_convexSection_and_closure_subset_of_le (hxh_le_big.trans hHj_big_le)
        (hD_loc (c_pt j) (hD_mem j) (ℓ_pt j) (hℓ_supp j))
    have hSo_big : IsOpen Sj_big :=
      isOpen_convexSection hΩo hu_cont (ℓ_pt j).continuous_of_finiteDimensional
    have hne_big : Sj_big.Nonempty :=
      (convexSection_nonempty_iff (hc_Ω j) (hℓ_supp j)).2 hHj_big_pos
    obtain ⟨Tj_big, hTj_big_lo, hTj_big_hi⟩ :=
      hnorm Sj_big (convex_convexSection hu_conv) hloc_big.1 (by rwa [hSo_big.interior_eq])
    have hSj_sub_big : Sj ⊆ Sj_big := convexSection_mono_height hxh_le_big
    have hfrob_big : frobSq (Tj_big.linear : E →ₗ[ℝ] E) ≤
        (16 / r ^ 2) * frobSq ((hx_T j).linear : E →ₗ[ℝ] E) :=
      frobSq_le_of_nested_normalized hr_pos (hT_lo j) hTj_big_hi hSj_sub_big
    have hK_big_le : Hj_big * frobSq (Tj_big.linear : E →ₗ[ℝ] E) ≤
        (64 * θ ^ 2 / r ^ 2) * R_step * Tk := by
      calc Hj_big * frobSq (Tj_big.linear : E →ₗ[ℝ] E)
          ≤ (4 * θ ^ 2 * hx_h j) *
              ((16 / r ^ 2) * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) := by gcongr
        _ = (64 * θ ^ 2 / r ^ 2) * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) := by ring
        _ ≤ (64 * θ ^ 2 / r ^ 2) * (R_step * Tk) :=
            mul_le_mul_of_nonneg_left (hK_le j) (by positivity)
        _ = (64 * θ ^ 2 / r ^ 2) * R_step * Tk := by ring
    have hL1_big :=
      (hsec_int (c_pt j) (ℓ_pt j) Hj_big Tj_big (hc_Ω j) (hℓ_supp j)
        hHj_big_pos hloc_big.1 hloc_big.2 hTj_big_lo hTj_big_hi).1
    rw [show Hj_big / 2 = 2 * θ ^ 2 * hx_h j by dsimp only [Hj_big]; ring] at hL1_big
    have hμ_dbl : volume Sj_big ≤ ENNReal.ofReal D_vit * volume Sj :=
      hdbl (c_pt j) (ℓ_pt j) (hx_h j) (hc_Ω j) (hℓ_supp j) hloc_big.1 hloc_big.2
    obtain ⟨-, E_j, hEj_half, hEj_meas, hμEj_ge, hEj_bd⟩ :=
      hsec_int (c_pt j) (ℓ_pt j) (hx_h j) (hx_T j) (hc_Ω j) (hℓ_supp j)
        (hh_pos j) hloc_j.1 hloc_j.2 (hT_lo j) (hT_hi j)
    have hEj_sub_Sj : E_j ⊆ Sj :=
      hEj_half.trans (convexSection_mono_height (by linarith [hh_pos j]))
    have hEj_sub_diff : E_j ⊆ Ak \ Ak1 := fun x hx ↦ by
      have hxΩ : x ∈ Ω := convexSection_subset (hEj_sub_Sj hx)
      have hbd := hEj_bd x hx
      have hΔ_gt : M_base * M ^ k < Δ u x := by
        have h1 : c₀ * Tk < c₀ * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) :=
          mul_lt_mul_of_pos_left (hK_gt j) hc₀_pos
        have h2 : c₀ * Tk = M_base * M ^ k := by dsimp only [Tk]; field_simp
        linarith [hbd.1]
      have hΔ_le : Δ u x ≤ M_base * M ^ (k + 1) := by
        have h1 : M₀ * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) ≤ M₀ * (R_step * Tk) :=
          mul_le_mul_of_nonneg_left (hK_le j) hM₀_pos.le
        have h2 : M₀ * (R_step * Tk) ≤ M_base * M ^ (k + 1) := by
          have hM1 : 2 * M₀ * R_step ≤ M * c₀ := (div_le_iff₀ hc₀_pos).1 hM_good
          have hM2 : M₀ * R_step ≤ M * c₀ := by nlinarith [hM₀_pos, hRstep_pos]
          rw [pow_succ]
          have h3 : M₀ * (R_step * Tk) = ((M₀ * R_step) * M_base * M ^ k) / c₀ := by
            dsimp only [Tk]; ring
          have h4 : M_base * (M ^ k * M) = ((M * c₀) * M_base * M ^ k) / c₀ := by field_simp
          rw [h3, h4]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hMbase_pos.le)
              (pow_nonneg hM_pos.le k)) hc₀_pos.le
        linarith [hbd.2]
      exact ⟨⟨hxΩ, hΔ_gt⟩, fun hmem ↦ not_lt.2 hΔ_le hmem.2⟩
    have hEj_int_lo : ENNReal.ofReal (c₀ * Tk * δ₁) * volume Sj ≤
        ∫⁻ x in E_j, ENNReal.ofReal (Δ u x) := by
      calc ENNReal.ofReal (c₀ * Tk * δ₁) * volume Sj
          = ENNReal.ofReal (c₀ * Tk) * (ENNReal.ofReal δ₁ * volume Sj) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ ENNReal.ofReal (c₀ * Tk) * volume E_j := by gcongr
        _ = ∫⁻ _ in E_j, ENNReal.ofReal (c₀ * Tk) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in E_j, ENNReal.ofReal (Δ u x) :=
              setLIntegral_mono' hEj_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (by
                have h1 :
                    c₀ * Tk < c₀ * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) :=
                  mul_lt_mul_of_pos_left (hK_gt j) hc₀_pos
                linarith [(hEj_bd x hx).1])
    refine ⟨E_j, hEj_sub_Sj, hEj_meas, hEj_sub_diff, ?_⟩
    calc ∫⁻ x in convexSection Ω u (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j),
            ENNReal.ofReal (Δ u x)
        ≤ ENNReal.ofReal (C_int * (Hj_big * frobSq (Tj_big.linear : E →ₗ[ℝ] E))) *
            volume Sj_big := hL1_big
      _ ≤ ENNReal.ofReal (C_int * ((64 * θ ^ 2 / r ^ 2) * R_step * Tk)) *
            (ENNReal.ofReal D_vit * volume Sj) := by gcongr
      _ = ENNReal.ofReal L * (ENNReal.ofReal (c₀ * Tk * δ₁) * volume Sj) := by
          rw [← mul_assoc (ENNReal.ofReal L), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL_pos.le]
          congr 2; dsimp only [L]; field_simp
      _ ≤ ENNReal.ofReal L * ∫⁻ x in E_j, ENNReal.ofReal (Δ u x) := by gcongr
  choose E_sec hE_sub_S hE_meas hE_sub_diff hE_int using hper_sec
  have hAk1_int_cov : Ak1_int ⊆
      ⋃ j : s, convexSection Ω u (c_pt j.1) (ℓ_pt j.1) (2 * θ ^ 2 * hx_h j.1) := by
    intro x hx
    obtain ⟨j, hjs, hjcov⟩ := hs_cov ⟨x, hx⟩
    refine mem_iUnion.2 ⟨⟨j, hjs⟩, hjcov ?_⟩
    exact mem_convexSection_iff.2 ⟨hc_Ω ⟨x, hx⟩, by simp [c_pt, hh_pos ⟨x, hx⟩]⟩
  have hE_disj : s.PairwiseDisjoint E_sec := fun i hi j hj hij ↦
    (hs_disj hi hj hij).mono (hE_sub_S i) (hE_sub_S j)
  let _ : Countable s := hs_cnt.to_subtype
  have hI_int_le : ∫⁻ x in Ak1_int, ENNReal.ofReal (Δ u x) ≤
      ENNReal.ofReal L * ∫⁻ x in Ak \ Ak1, ENNReal.ofReal (Δ u x) := by
    calc ∫⁻ x in Ak1_int, ENNReal.ofReal (Δ u x)
        ≤ ∫⁻ x in
            ⋃ j : s, convexSection Ω u (c_pt j.1) (ℓ_pt j.1) (2 * θ ^ 2 * hx_h j.1),
            ENNReal.ofReal (Δ u x) := lintegral_mono_set hAk1_int_cov
      _ ≤ ∑' j : s,
            ∫⁻ x in convexSection Ω u (c_pt j.1) (ℓ_pt j.1) (2 * θ ^ 2 * hx_h j.1),
              ENNReal.ofReal (Δ u x) := lintegral_iUnion_le _ _
      _ ≤ ∑' j : s, ENNReal.ofReal L * ∫⁻ x in E_sec j.1, ENNReal.ofReal (Δ u x) :=
          tsum_le_tsum fun j ↦ hE_int j.1
      _ = ENNReal.ofReal L * ∑' j : s, ∫⁻ x in E_sec j.1, ENNReal.ofReal (Δ u x) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal L * ∫⁻ x in ⋃ j ∈ s, E_sec j, ENNReal.ofReal (Δ u x) := by
          rw [lintegral_biUnion hs_cnt (fun j _ ↦ hE_meas j) hE_disj]
      _ ≤ ENNReal.ofReal L * ∫⁻ x in Ak \ Ak1, ENNReal.ofReal (Δ u x) := by
          gcongr; exact iUnion₂_subset fun j _ ↦ hE_sub_diff j
  have hAk1_split : Ak1 ⊆ Ak1_int ∪ {y ∈ Ω | -r_k < ρ y} := fun x hx ↦ by
    rcases le_or_gt r_k (-ρ x) with hge | hlt
    · exact Or.inl ⟨hx.1, hx.2, hge⟩
    · exact Or.inr ⟨hx.1, by linarith⟩
  have hI_Ak1_le : ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x) ≤
      ENNReal.ofReal L * (∫⁻ x in Ak \ Ak1, ENNReal.ofReal (Δ u x)) + ENNReal.ofReal S_k := by
    calc ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)
        ≤ ∫⁻ x in Ak1_int ∪ {y ∈ Ω | -r_k < ρ y}, ENNReal.ofReal (Δ u x) :=
          lintegral_mono_set hAk1_split
      _ ≤ (∫⁻ x in Ak1_int, ENNReal.ofReal (Δ u x)) +
            ∫⁻ x in {y ∈ Ω | -r_k < ρ y}, ENNReal.ofReal (Δ u x) := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal L * (∫⁻ x in Ak \ Ak1, ENNReal.ofReal (Δ u x)) + ENNReal.ofReal S_k :=
          add_le_add hI_int_le hstrip
  have hsplit : (∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)) +
      ∫⁻ x in Ak \ Ak1, ENNReal.ofReal (Δ u x) =
      ∫⁻ x in Ak, ENNReal.ofReal (Δ u x) := by
    have h1 := lintegral_inter_add_sdiff (μ := volume) (fun x ↦ ENNReal.ofReal (Δ u x))
      Ak hAk1_open.measurableSet
    rwa [inter_eq_right.2 hAk_anti] at h1
  have hadd : ENNReal.ofReal (L + 1) * ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x) ≤
      ENNReal.ofReal L * (∫⁻ x in Ak, ENNReal.ofReal (Δ u x)) + ENNReal.ofReal S_k := by
    calc ENNReal.ofReal (L + 1) * ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)
        = ENNReal.ofReal L * (∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)) +
            ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x) := by
            rw [ENNReal.ofReal_add hL_pos.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ ENNReal.ofReal L * (∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)) +
            (ENNReal.ofReal L * (∫⁻ x in Ak \ Ak1, ENNReal.ofReal (Δ u x)) +
              ENNReal.ofReal S_k) := add_le_add le_rfl hI_Ak1_le
      _ = ENNReal.ofReal L * (∫⁻ x in Ak, ENNReal.ofReal (Δ u x)) + ENNReal.ofReal S_k := by
          rw [← add_assoc, ← mul_add, hsplit]
  calc ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)
      = ENNReal.ofReal ((L + 1)⁻¹) *
          (ENNReal.ofReal (L + 1) * ∫⁻ x in Ak1, ENNReal.ofReal (Δ u x)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((L + 1)⁻¹) *
          (ENNReal.ofReal L * (∫⁻ x in Ak, ENNReal.ofReal (Δ u x)) + ENNReal.ofReal S_k) := by
          gcongr
    _ = ENNReal.ofReal (L / (L + 1)) * (∫⁻ x in Ak, ENNReal.ofReal (Δ u x)) +
          ENNReal.ofReal (S_k / (L + 1)) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact congrArg₂ (· + ·) (congrArg (· * _) (congrArg ENNReal.ofReal (by ring)))
            (congrArg ENNReal.ofReal (by ring))

end GlobalHelpers

section GlobalMain

/-- One-dimensional case `n = 1` of global `W^{2, 1+ε}` Monge–Ampère regularity (takes `q = 2`
since `Δ u = det D²u ≤ Lam` pointwise). -/
private lemma global_w2q_of_dim_one {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn1 : n = 1) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (q : ℝ≥0∞) (C₀ : ℝ), 1 < q ∧ q ≠ ⊤ ∧ 0 < C₀ ∧
      ∀ [Fact (1 ≤ q)], ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
          eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
          ∃ uW : Wkp volume ⟨Ω, hΩo⟩ q 2,
            (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C₀ := by
  have hn_pos : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨_, _, M₀, L₀, _, _, hM₀_pos, hL₀_pos, hglob⟩ :=
    exists_global_barrier_and_grad_bounds hn_pos hΩo hΩb hΩc hWo hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hLam hMφ
  set q : ℝ≥0∞ := ENNReal.ofReal (2 : ℝ)
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set C_pow : ℝ := Lam ^ 2 * (volume Ω).toReal
  have hCpow_nn : 0 ≤ C_pow := mul_nonneg (sq_nonneg Lam) ENNReal.toReal_nonneg
  set CΔ : ℝ := C_pow ^ (2 : ℝ)⁻¹ + 1
  have hCΔ_pos : 0 < CΔ := by positivity
  set C₀ : ℝ := (M₀ + L₀) * ((volume Ω).toReal) ^ q.toReal⁻¹ + CΔ
  have hC₀_pos : 0 < C₀ := add_pos_of_nonneg_of_pos (by positivity) hCΔ_pos
  refine ⟨q, C₀, hq1, hq_top, hC₀_pos,
    fun [Fact (1 ≤ q)] {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hdet_hi : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam := fun x hx ↦ (hdet x hx).2
  have hbds := hglob hu_c hu_cd hu_conv hdet_hi hφ_c hφ_cd hφ_b hbdry
  have hLinf : ∀ x ∈ Ω, |u x| ≤ M₀ := fun x hx ↦ hbds.2.1 x (subset_closure hx)
  have hGrad : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀ := hbds.2.2
  have hΔ_cont : ContinuousOn (Δ u) Ω := hu_cd.continuousOn_laplacian hΩo
  have hΔ_nn : ∀ x ∈ Ω, 0 ≤ Δ u x := fun x hx ↦
    (norm_iteratedFDeriv_two_le_laplacian hΩo hu_conv hu_cd hx).1
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = 1 := by
    rw [finrank_euclideanSpace_fin, hn1]
  have hint : ∫⁻ x in Ω, ENNReal.ofReal (Δ u x) ^ (2 : ℝ) ≤ ENNReal.ofReal C_pow := by
    have hpt : ∀ x ∈ Ω, ENNReal.ofReal (Δ u x) ^ (2 : ℝ) ≤ ENNReal.ofReal (Lam ^ 2) := fun x hx ↦ by
      have hΔ_le : Δ u x ≤ Lam := by
        rw [laplacian_eq_det_fderiv_gradient_of_finrank_eq_one u x hfin]
        exact (hdet x hx).2
      rw [ENNReal.ofReal_rpow_of_nonneg (hΔ_nn x hx) (by norm_num), Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [hΔ_nn x hx]) hΔ_le)
    calc ∫⁻ x in Ω, ENNReal.ofReal (Δ u x) ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ω, ENNReal.ofReal (Lam ^ 2) := setLIntegral_mono' hΩo.measurableSet hpt
      _ = ENNReal.ofReal (Lam ^ 2) * volume Ω := setLIntegral_const _ _
      _ = ENNReal.ofReal (Lam ^ 2) * ENNReal.ofReal (volume Ω).toReal := by
          rw [ENNReal.ofReal_toReal hΩb.measure_lt_top.ne]
      _ = ENNReal.ofReal C_pow := (ENNReal.ofReal_mul (sq_nonneg Lam)).symm
  obtain ⟨hΔ_mem, hΔ_norm⟩ :=
    memLp_and_eLpNorm_of_lintegral_rpow_le hΩo hΔ_cont hΔ_nn (by norm_num) hCpow_nn hint
  have hΔ_norm' : eLpNorm (Δ u) q (volume.restrict Ω) ≤ ENNReal.ofReal CΔ :=
    hΔ_norm.trans (ENNReal.ofReal_le_ofReal (by dsimp only [CΔ]; linarith))
  obtain ⟨hD2_mem, hD2_norm, uW, huW_ae, huW_norm⟩ :=
    w2q_of_laplacian_eLpNorm_le hΩo hΩb hu_cd hu_conv hM₀_pos.le hL₀_pos.le hCΔ_pos.le
      hLinf hGrad hΔ_mem hΔ_norm'
  have hCΔ_le_C₀ : CΔ ≤ C₀ := by
    dsimp only [C₀]
    have hnn : 0 ≤ (M₀ + L₀) * ((volume Ω).toReal) ^ q.toReal⁻¹ := by positivity
    linarith
  exact ⟨hD2_mem, hD2_norm.trans (ENNReal.ofReal_le_ofReal hCΔ_le_C₀), uW, huW_ae, huW_norm⟩

/-- Per-solution `W^{2, q}` estimate in dimension `n ≥ 2` given fixed universal parameters and
a priori bounds `(E1)`, `L¹`, `(E2)`, Aleksandrov section upper bound, and Vitali/doubling
estimates. Extracted from `global_w2q_of_dim_ge_two` so all universal parameters stay opaque
during elaboration. -/
private lemma global_w2q_of_dim_ge_two_solution {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {ρ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} {lam_nn Lam_nn : ℝ≥0}
    {M₀_u L₀ c_H c_strip C_L1_glob r_strip C_strip r C_int M₀_sec c₀ δ₁ θ C_upper R_step M
      r₀ c_top M_base D_vit L γ β ρ₀ γ₁ γ₂ C_s C_I C_I_norm ε₀ p C_pow CΔ C₀ : ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hn2 : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hlam : 0 < lam) (hdet_lo : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det)
    (hM₀u_pos : 0 < M₀_u) (hL₀_pos : 0 < L₀)
    (hcH_pos : 0 < c_H) (hcstrip_pos : 0 < c_strip)
    (hr_pos : 0 < r) (hCint_pos : 0 < C_int) (hM₀sec_pos : 0 < M₀_sec) (hc₀_pos : 0 < c₀)
    (hδ₁_pos : 0 < δ₁) (hθ_ge1 : 1 ≤ θ) (hRstep_pos : 0 < R_step) (hRstep_eq : R_step = 32 / r ^ 2)
    (hDvit_pos : 0 < D_vit)
    (hM_ge2 : 2 ≤ M) (hM_low : 32 / (r ^ 2 * c₀) ≤ M) (hM_good : 2 * M₀_sec * R_step / c₀ ≤ M)
    (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1) (hr₀_le_strip : r₀ ≤ r_strip)
    (hctop_pos : 0 < c_top) (hctop_1 : 4 * θ ^ 2 * c_top ≤ (c_H / 2) * c_strip ^ 2)
    (hctop_2 : c_top ≤ c_H / 2)
    (hMbase_pos : 0 < M_base)
    (hMbase_gt : C_upper / (c_top ^ (n - 1) * r₀ ^ (4 * (n - 1))) < M_base / c₀)
    (hL_eq : L = (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁))
    (hγ_eq : γ = L / (L + 1)) (hγ_pos : 0 < γ) (hγ_le : γ ≤ γ₁)
    (hρ₀_eq : ρ₀ = M ^ (-β / (4 * ((n - 1 : ℕ) : ℝ)))) (hρ₀_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ γ₂)
    (hγ₂_pos : 0 < γ₂) (hγ₁_lt_γ₂ : γ₁ < γ₂)
    (hCs_eq : C_s = C_strip * r₀ ^ β / (L + 1)) (hCs_pos : 0 < C_s)
    (hCs_le : C_s ≤ (γ₂ - γ₁) * C_I) (hCL1_le_CI : C_L1_glob ≤ C_I)
    (hCInorm_eq : C_I_norm = C_I / (volume Ω).toReal) (hCInorm_pos : 0 < C_I_norm)
    (hε₀_pos : 0 < ε₀) (hq_lt1 : M ^ ε₀ * γ₂ < 1)
    (hp_eq : p = 1 + ε₀) (hq_eq : q = ENNReal.ofReal p)
    (hCpow_eq : C_pow = (M_base ^ p + (M_base * M) ^ ε₀ * C_I_norm * (1 - M ^ ε₀ * γ₂)⁻¹) *
      (volume Ω).toReal)
    (hCpow_pos : 0 < C_pow) (hCΔ_eq : CΔ = C_pow ^ p⁻¹) (hCΔ_pos : 0 < CΔ)
    (hC₀_eq : C₀ = (M₀_u + L₀) * ((volume Ω).toReal) ^ q.toReal⁻¹ + CΔ)
    (hCstrip_pos : 0 < C_strip)
    (hLinf : ∀ x ∈ Ω, |u x| ≤ M₀_u) (hGrad : ∀ x ∈ Ω, ‖∇ u x‖ ≤ L₀)
    (hE1_cl : ∀ z ∈ Ω, ∀ h : ℝ, 0 < h → h < c_H * (-ρ z) ^ 2 →
      closure (convexSection Ω u z (fderiv ℝ u z).toLinearMap h) ⊆ Ω)
    (hE1_strip : ∀ z ∈ Ω, ∀ h : ℝ, 0 < h → h ≤ (c_H / 2) * (-ρ z) ^ 2 →
      ∀ y ∈ convexSection Ω u z (fderiv ℝ u z).toLinearMap h, c_strip * (-ρ z) ^ 2 ≤ -ρ y)
    (hL1_u : ∫⁻ x in Ω, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal C_L1_glob)
    (hE2_u : ∀ r' : ℝ, 0 < r' → r' ≤ r_strip →
      ∫⁻ x in {y ∈ Ω | -r' < ρ y}, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal (C_strip * r' ^ β))
    (hMAlo : (lam_nn : ℝ≥0∞) • volume.restrict Ω ≤
      mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))
    (hMAhi : mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (Lam_nn : ℝ≥0∞) • volume.restrict Ω)
    (hnorm : ∀ s : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ s → Bornology.IsBounded s →
      (interior s).Nonempty →
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1)
    (hupper : ∀ (z : EuclideanSpace ℝ (Fin n)) (h : ℝ)
      (T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)), z ∈ Ω → 0 < h →
      closure (convexSection Ω u z (fderiv ℝ u z).toLinearMap h) ⊆ Ω →
      ball 0 r ⊆ T '' convexSection Ω u z (fderiv ℝ u z).toLinearMap h →
      T '' convexSection Ω u z (fderiv ℝ u z).toLinearMap h ⊆ ball 0 1 →
      h * frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
        h ^ (n - 1) ≤ C_upper)
    (hsec_int_u : ∀ (y : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
      (H : ℝ) (T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
      y ∈ Ω → (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) → 0 < H →
      Bornology.IsBounded (convexSection Ω u y ℓ H) →
      closure (convexSection Ω u y ℓ H) ⊆ Ω →
      ball 0 r ⊆ T '' convexSection Ω u y ℓ H →
      T '' convexSection Ω u y ℓ H ⊆ ball 0 1 →
      ∫⁻ x in convexSection Ω u y ℓ (H / 2), ENNReal.ofReal (Δ u x) ≤
          ENNReal.ofReal (C_int * (H *
            frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))) *
            volume (convexSection Ω u y ℓ H) ∧
        ∃ E_sub : Set (EuclideanSpace ℝ (Fin n)),
          E_sub ⊆ convexSection Ω u y ℓ (H / 2) ∧ MeasurableSet E_sub ∧
          ENNReal.ofReal δ₁ * volume (convexSection Ω u y ℓ H) ≤ volume E_sub ∧
          ∀ x ∈ E_sub,
            c₀ * (H *
              frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ≤
                Δ u x ∧
            Δ u x ≤ M₀_sec * (H *
              frobSq (T.linear : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))))
    (hvit_u : ∀ (D_k : Set (EuclideanSpace ℝ (Fin n))) (H_outer : ℝ),
      (∀ z ∈ D_k, ∀ m : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
        (∀ y ∈ Ω, u z + (m y - m z) ≤ u y) →
        Bornology.IsBounded (convexSection Ω u z m H_outer) ∧
        closure (convexSection Ω u z m H_outer) ⊆ Ω) →
      ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (c_pt : S → EuclideanSpace ℝ (Fin n))
        (ℓ_pt : S → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hx_h : S → ℝ),
        (∀ i, c_pt i ∈ Ω) →
        (∀ i, ∀ y ∈ Ω, u (c_pt i) + (ℓ_pt i y - ℓ_pt i (c_pt i)) ≤ u y) →
        (∀ i, convexSection Ω u (c_pt i) (ℓ_pt i) (hx_h i) ⊆ D_k) → (∀ i, 0 < hx_h i) →
        (∀ i, 4 * θ * hx_h i ≤ H_outer) →
        ∃ s : Set S, s.Countable ∧
          s.PairwiseDisjoint (fun i ↦ convexSection Ω u (c_pt i) (ℓ_pt i) (hx_h i)) ∧
          ∀ i, ∃ j ∈ s, convexSection Ω u (c_pt i) (ℓ_pt i) (hx_h i) ⊆
            convexSection Ω u (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j))
    (hdbl_u : ∀ (y : EuclideanSpace ℝ (Fin n)) (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (h : ℝ),
      y ∈ Ω → (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) →
      Bornology.IsBounded (convexSection Ω u y ℓ (4 * θ ^ 2 * h)) →
      closure (convexSection Ω u y ℓ (4 * θ ^ 2 * h)) ⊆ Ω →
      volume (convexSection Ω u y ℓ (4 * θ ^ 2 * h)) ≤
        ENNReal.ofReal D_vit * volume (convexSection Ω u y ℓ h)) :
    MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
      eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
      ∃ uW : Wkp volume ⟨Ω, hΩo⟩ q 2,
        (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖uW‖ ≤ C₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hM_pos : 0 < M := by linarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hvolΩ_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
  have hΔ_cont : ContinuousOn (Δ u) Ω := hu_cd.continuousOn_laplacian hΩo
  have hΔ_nn : ∀ x ∈ Ω, 0 ≤ Δ u x := fun x hx ↦
    (norm_iteratedFDeriv_two_le_laplacian hΩo hu_conv hu_cd hx).1
  set rk : ℕ → ℝ := fun k ↦ r₀ * M ^ (-(k : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)))
  set Hout : ℕ → ℝ := fun k ↦ (c_H / 2) * (c_strip * rk k ^ 2) ^ 2
  set htop : ℕ → ℝ := fun k ↦ c_top * rk k ^ 4
  set Dk : ℕ → Set E := fun k ↦ {z ∈ Ω | c_strip * rk k ^ 2 ≤ -ρ z}
  set A : ℕ → Set E := fun k ↦ {x ∈ Ω | M_base * M ^ k < Δ u x}
  have hrk_pos : ∀ k : ℕ, 0 < rk k := fun k ↦ mul_pos hr₀_pos (Real.rpow_pos_of_pos hM_pos _)
  have hrk_le_r0 : ∀ k : ℕ, rk k ≤ r₀ := fun k ↦ by
    have h1 : M ^ (-(k : ℝ) / (4 * ((n - 1 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg k)) (by positivity))
    calc rk k = r₀ * M ^ (-(k : ℝ) / (4 * ((n - 1 : ℕ) : ℝ))) := rfl
      _ ≤ r₀ * 1 := mul_le_mul_of_nonneg_left h1 hr₀_pos.le
      _ = r₀ := mul_one r₀
  have hrk_rpow_β : ∀ k : ℕ, rk k ^ β = r₀ ^ β * ρ₀ ^ k := fun k ↦ by
    dsimp only [rk]; rw [hρ₀_eq]
    rw [Real.mul_rpow hr₀_pos.le (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast (M ^ _) k, ← Real.rpow_mul hM_pos.le]
    congr 2; ring
  have hhtop_pos : ∀ k : ℕ, 0 < htop k := fun k ↦ mul_pos hctop_pos (pow_pos (hrk_pos k) 4)
  have hhtop_outer : ∀ k : ℕ, 4 * θ ^ 2 * htop k ≤ Hout k := fun k ↦ by
    dsimp only [htop, Hout]
    calc 4 * θ ^ 2 * (c_top * rk k ^ 4) = (4 * θ ^ 2 * c_top) * rk k ^ 4 := by ring
      _ ≤ ((c_H / 2) * c_strip ^ 2) * rk k ^ 4 :=
          mul_le_mul_of_nonneg_right hctop_1 (pow_nonneg (hrk_pos k).le 4)
      _ = (c_H / 2) * (c_strip * rk k ^ 2) ^ 2 := by ring
  have hhtop_cH : ∀ k : ℕ, htop k ≤ (c_H / 2) * rk k ^ 2 := fun k ↦ by
    have hrk_le1 : rk k ≤ 1 := (hrk_le_r0 k).trans hr₀_le1
    have hpow42 : rk k ^ 4 ≤ rk k ^ 2 := by
      have hsq1 : rk k ^ 2 ≤ 1 :=
        (sq_le_one_iff_abs_le_one (rk k)).2 (by rwa [abs_of_pos (hrk_pos k)])
      calc rk k ^ 4 = rk k ^ 2 * rk k ^ 2 := by ring
        _ ≤ 1 * rk k ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
        _ = rk k ^ 2 := one_mul _
    dsimp only [htop]
    exact mul_le_mul hctop_2 hpow42 (pow_nonneg (hrk_pos k).le 4) (by positivity)
  have htop_bd : ∀ k : ℕ, C_upper / htop k ^ (n - 1) < (M_base / c₀) * M ^ k := fun k ↦ by
    have hrk_pow : rk k ^ (4 * (n - 1)) = r₀ ^ (4 * (n - 1)) * (M ^ k)⁻¹ := by
      dsimp only [rk]
      rw [mul_pow, ← Real.rpow_natCast (M ^ _) (4 * (n - 1)), ← Real.rpow_mul hM_pos.le]
      have hexp : -(k : ℝ) / (4 * ((n - 1 : ℕ) : ℝ)) * ((4 * (n - 1) : ℕ) : ℝ) = -(k : ℝ) := by
        push_cast; field_simp [hn1_pos.ne']
      rw [hexp, Real.rpow_neg hM_pos.le, Real.rpow_natCast]
    have hhtop_pow : htop k ^ (n - 1) = (c_top ^ (n - 1) * r₀ ^ (4 * (n - 1))) * (M ^ k)⁻¹ := by
      dsimp only [htop]; rw [mul_pow, ← pow_mul, hrk_pow]; ring
    rw [hhtop_pow, div_mul_eq_div_div, div_inv_eq_mul]
    exact mul_lt_mul_of_pos_right hMbase_gt (pow_pos hM_pos k)
  have hstep : ∀ k : ℕ,
      ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ u x) ≤
        ENNReal.ofReal γ * (∫⁻ x in A k, ENNReal.ofReal (Δ u x)) +
        ENNReal.ofReal (C_s * ρ₀ ^ k) := fun k ↦ by
    have hD_loc : ∀ z ∈ Dk k, ∀ m : E →ₗ[ℝ] ℝ, (∀ y ∈ Ω, u z + (m y - m z) ≤ u y) →
        Bornology.IsBounded (convexSection Ω u z m (Hout k)) ∧
        closure (convexSection Ω u z m (Hout k)) ⊆ Ω := fun z hz m hm ↦ by
      have hm_eq : m = (fderiv ℝ u z).toLinearMap :=
        supporting_linearMap_eq_fderiv hΩo hz.1
          ((hu_cd.contDiffAt (hΩo.mem_nhds hz.1)).differentiableAt two_ne_zero) hm
      rw [hm_eq]
      refine ⟨hΩb.subset convexSection_subset, hE1_cl z hz.1 (Hout k) (by positivity) ?_⟩
      have hsq : (c_strip * rk k ^ 2) ^ 2 ≤ (-ρ z) ^ 2 :=
        (sq_le_sq₀ (by positivity) (le_trans (by positivity) hz.2)).2 hz.2
      have hpos_sq : 0 < (-ρ z) ^ 2 := lt_of_lt_of_le (by positivity) hsq
      dsimp only [Hout]
      calc (c_H / 2) * (c_strip * rk k ^ 2) ^ 2
          ≤ (c_H / 2) * (-ρ z) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ < c_H * (-ρ z) ^ 2 := mul_lt_mul_of_pos_right (by linarith only [hcH_pos]) hpos_sq
    have hstrip_k : ∫⁻ x in {y ∈ Ω | -rk k < ρ y}, ENNReal.ofReal (Δ u x) ≤
        ENNReal.ofReal (C_strip * r₀ ^ β * ρ₀ ^ k) := by
      have h1 := hE2_u (rk k) (hrk_pos k) ((hrk_le_r0 k).trans hr₀_le_strip)
      rw [hrk_rpow_β k, ← mul_assoc] at h1
      exact h1
    have hdec := global_dfs_decay_step (Ω := Ω) (u := u) (ρ := ρ) (lam := lam_nn) (Lam := Lam_nn)
      (r := r) (C_int := C_int) (M₀ := M₀_sec) (c₀ := c₀) (δ₁ := δ₁) (θ := θ)
      (H_outer := Hout k) (h_top := htop k) (M_base := M_base) (M := M) (R_step := R_step)
      (D_vit := D_vit) (r_k := rk k) (S_k := C_strip * r₀ ^ β * ρ₀ ^ k) (D_k := Dk k) (k := k)
      hΩo hu_conv hu_cd hr_pos hCint_pos hM₀sec_pos hc₀_pos hδ₁_pos hθ_ge1 hMbase_pos hM_ge2
      hRstep_pos hDvit_pos (by positivity) (hhtop_outer k) hM_good hMAlo hMAhi hD_loc hnorm
      hsec_int_u (hvit_u (Dk k) (Hout k) hD_loc) hdbl_u
      (fun p ↦ by
        have hp_sq : rk k ^ 2 ≤ (-ρ p.1) ^ 2 :=
          (sq_le_sq₀ (hrk_pos k).le (le_trans (hrk_pos k).le p.2.2.2)).2 p.2.2.2
        have htop_lt : htop k < c_H * (-ρ p.1) ^ 2 := by
          have h1 : htop k ≤ (c_H / 2) * (-ρ p.1) ^ 2 :=
            (hhtop_cH k).trans (mul_le_mul_of_nonneg_left hp_sq (by positivity))
          have hpos : 0 < (-ρ p.1) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (hrk_pos k)) hp_sq
          calc htop k ≤ (c_H / 2) * (-ρ p.1) ^ 2 := h1
            _ < c_H * (-ρ p.1) ^ 2 :=
                mul_lt_mul_of_pos_right (by linarith only [hcH_pos]) hpos
        obtain ⟨hx, Tx, hhx_pos, hhx_le, hTx_lo, hTx_hi, hK_gt, hK_le⟩ :=
          exists_global_stopping_section hn2 hΩo hΩb hu_conv hu_cd hr_pos (hhtop_pos k) hc₀_pos
            hMbase_pos hM_ge2 hM_low hnorm hupper k p.2.1 (lt_of_lt_of_le hlam (hdet_lo p.1 p.2.1))
            (hE1_cl p.1 p.2.1 (htop k) (hhtop_pos k) htop_lt) (htop_bd k) p.2.2.1
        refine ⟨hx, Tx, hhx_pos, hhx_le, hTx_lo, hTx_hi, hK_gt, hRstep_eq.symm ▸ hK_le,
          fun y hy ↦ ?_⟩
        refine ⟨convexSection_subset hy, ?_⟩
        have h1 : c_strip * (-ρ p.1) ^ 2 ≤ -ρ y :=
          hE1_strip p.1 p.2.1 hx hhx_pos
            ((hhx_le.trans (hhtop_cH k)).trans (mul_le_mul_of_nonneg_left hp_sq (by positivity)))
            y hy
        exact (mul_le_mul_of_nonneg_left hp_sq hcstrip_pos.le).trans h1)
      hstrip_k
    dsimp only at hdec
    rw [← hL_eq, ← hγ_eq, mul_div_right_comm, ← hCs_eq] at hdec
    exact hdec
  have hIk_le : ∀ k : ℕ,
      ∫⁻ x in A k, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal (γ₂ ^ k * C_I_norm) * volume Ω := by
    have hkey : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal (γ₂ ^ k * C_I) := by
      intro k
      induction k with
      | zero =>
          calc ∫⁻ x in A 0, ENNReal.ofReal (Δ u x)
              ≤ ∫⁻ x in Ω, ENNReal.ofReal (Δ u x) := lintegral_mono_set fun _ hx ↦ hx.1
            _ ≤ ENNReal.ofReal C_L1_glob := hL1_u
            _ ≤ ENNReal.ofReal (γ₂ ^ 0 * C_I) := by
                rw [pow_zero, one_mul]; exact ENNReal.ofReal_le_ofReal hCL1_le_CI
      | succ k ih =>
          have hCI_pos : 0 < C_I :=
            pos_of_mul_pos_right (lt_of_lt_of_le hCs_pos hCs_le) (sub_nonneg.2 hγ₁_lt_γ₂.le)
          calc ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ u x)
              ≤ ENNReal.ofReal γ * (∫⁻ x in A k, ENNReal.ofReal (Δ u x)) +
                  ENNReal.ofReal (C_s * ρ₀ ^ k) := hstep k
            _ ≤ ENNReal.ofReal γ * ENNReal.ofReal (γ₂ ^ k * C_I) +
                  ENNReal.ofReal (C_s * ρ₀ ^ k) := by gcongr
            _ = ENNReal.ofReal (γ * (γ₂ ^ k * C_I) + C_s * ρ₀ ^ k) := by
                rw [← ENNReal.ofReal_mul hγ_pos.le, ← ENNReal.ofReal_add (by positivity)
                  (by positivity)]
            _ ≤ ENNReal.ofReal (γ₂ ^ (k + 1) * C_I) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have ht1 : γ * (γ₂ ^ k * C_I) ≤ γ₁ * (γ₂ ^ k * C_I) :=
                  mul_le_mul_of_nonneg_right hγ_le (by positivity)
                have ht2 : C_s * ρ₀ ^ k ≤ ((γ₂ - γ₁) * C_I) * γ₂ ^ k :=
                  mul_le_mul hCs_le (pow_le_pow_left₀ hρ₀_pos.le hρ_le k) (by positivity)
                    (by positivity)
                rw [pow_succ']
                linarith only [ht1, ht2]
    intro k
    refine (hkey k).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hΩb.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [hCInorm_eq]; field_simp [hvolΩ_pos.ne']
  have hint_rpow :
      ∫⁻ x in Ω, ENNReal.ofReal (Δ u x) ^ p ≤ ENNReal.ofReal C_pow := by
    have h1 := lintegral_rpow_le_of_geometric_decay (A := A) volume hΩo subset_rfl hΔ_cont
      hMbase_pos (by linarith) hγ₂_pos hε₀_pos hCInorm_pos.le hq_lt1 (fun _ _ hx ↦ hx) hIk_le
    rw [← hp_eq] at h1
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hΩb.measure_lt_top.ne,
      ← ENNReal.ofReal_mul (by have : 0 < 1 - M ^ ε₀ * γ₂ := sub_pos.2 hq_lt1; positivity),
      ← hCpow_eq]
  have hp1 : 1 < p := by rw [hp_eq]; linarith
  obtain ⟨hΔ_mem, hΔ_norm⟩ :=
    memLp_and_eLpNorm_of_lintegral_rpow_le hΩo hΔ_cont hΔ_nn hp1.le hCpow_pos.le hint_rpow
  rw [← hq_eq] at hΔ_mem hΔ_norm
  rw [← hCΔ_eq] at hΔ_norm
  obtain ⟨hD2_mem, hD2_norm, uW, huW_ae, huW_norm⟩ :=
    w2q_of_laplacian_eLpNorm_le hΩo hΩb hu_cd hu_conv hM₀u_pos.le hL₀_pos.le hCΔ_pos.le
      hLinf hGrad hΔ_mem hΔ_norm
  have hCΔ_le_C₀ : CΔ ≤ C₀ := by
    rw [hC₀_eq]
    have hnn : 0 ≤ (M₀_u + L₀) * ((volume Ω).toReal) ^ q.toReal⁻¹ := by positivity
    linarith
  rw [← hC₀_eq] at huW_norm
  exact ⟨hD2_mem, hD2_norm.trans (ENNReal.ofReal_le_ofReal hCΔ_le_C₀), uW, huW_ae, huW_norm⟩

/-- Higher-dimensional case `n ≥ 2` of global `W^{2, 1+ε}` Monge–Ampère regularity via the global
De Philippis–Figalli–Savin superlevel iteration combining `(E1)` and `(E2)`. -/
private lemma global_w2q_of_dim_ge_two {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn2 : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (q : ℝ≥0∞) (C₀ : ℝ), 1 < q ∧ q ≠ ⊤ ∧ 0 < C₀ ∧
      ∀ [Fact (1 ≤ q)], ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
          eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
          ∃ uW : Wkp volume ⟨Ω, hΩo⟩ q 2,
            (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C₀ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hfin : finrank ℝ E = n := finrank_euclideanSpace_fin
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  set lam_nn : ℝ≥0 := lam.toNNReal
  set Lam_nn : ℝ≥0 := Lam.toNNReal
  have hlam_coe : (lam_nn : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  have hLam_coe : (Lam_nn : ℝ) = Lam := Real.coe_toNNReal Lam hLam.le
  have hlam_nn : 0 < lam_nn := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, hlam_coe]; exact hlam
  have hlamLam_nn : lam_nn ≤ Lam_nn := by
    rw [← NNReal.coe_le_coe, hlam_coe, hLam_coe]; exact hlamLam
  obtain ⟨R₀, hΩ_R₀⟩ := hΩb.subset_ball (0 : E)
  set R_Ω : ℝ := max 1 R₀
  have hRΩ_pos : 0 < R_Ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hΩ_R : Ω ⊆ ball (0 : E) R_Ω := hΩ_R₀.trans (ball_subset_ball (le_max_right _ _))
  have hvolΩ_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hΩo.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
  -- Universal constants from global barrier, `(E1)`, `L¹`, `(E2)`, and Monge–Ampère Vitali.
  obtain ⟨_, _, M₀_u, L₀, _, _, hM₀u_pos, hL₀_pos, hglob⟩ :=
    exists_global_barrier_and_grad_bounds hn_pos hΩo hΩb hΩc hWo hclW
      (hρ3.of_le (m := 2) (by norm_num)) hc hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hLam hMφ
  obtain ⟨c_H, c_strip, hcH_pos, hcstrip_pos, hE1⟩ :=
    exists_boundary_section_height_lower_bound hn_pos hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign
      hfrρ hhessρ hlam hlamLam hMφ
  obtain ⟨C_L1_glob, hCL1_pos, hL1_glob⟩ :=
    exists_global_lintegral_laplacian_le hn_pos hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign hfrρ
      hhessρ hLam hMφ
  obtain ⟨r_strip, C_strip, hrstrip_pos, hCstrip_pos, hE2⟩ :=
    exists_boundary_strip_lintegral_laplacian_le hn2 hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign
      hfrρ hhessρ hLam hMφ
  obtain ⟨r, hr_pos, hnorm⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  obtain ⟨C_int, M₀_sec, c₀, δ₁, hCint_pos, hM₀sec_pos, hc₀_pos, hδ₁_pos, hsec_int⟩ :=
    exists_laplacian_integral_and_good_subset_of_convexSection (E := E) volume lam_nn Lam_nn
      hlam_nn hlamLam_nn hr_pos
  obtain ⟨C_vit, hCvit⟩ := exists_countable_pairwiseDisjoint_convexSection volume (E := E)
  obtain ⟨C_dbl, hCdbl⟩ := exists_measure_convexSection_le_sqrt_mul volume (E := E)
  obtain ⟨C_lo, hClo⟩ :=
    exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure volume (E := E)
  set θ : ℝ := 1 + (C_vit : ℝ) * (Lam_nn : ℝ) / (lam_nn : ℝ)
  have hθ_ge1 : 1 ≤ θ := le_add_of_nonneg_right (by positivity)
  set B1 : ℝ := (volume (ball (0 : E) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_lo' : ℝ := max 1 (C_lo : ℝ)
  set C_upper : ℝ := (n : ℝ) * (4 * R_Ω / r) ^ (2 * (n - 1)) * C_lo' * ((Lam_nn : ℝ) + 1) * B1 ^ 2
  have hCupper_pos : 0 < C_upper := by
    have : 0 < C_lo' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  set R_step : ℝ := 32 / r ^ 2
  have hRstep_pos : 0 < R_step := by positivity
  set M : ℝ := max (max 2 (32 / (r ^ 2 * c₀))) (2 * M₀_sec * R_step / c₀)
  have hM_ge2 : 2 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_low : 32 / (r ^ 2 * c₀) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_good : 2 * M₀_sec * R_step / c₀ ≤ M := le_max_right _ _
  set r₀ : ℝ := min 1 r_strip
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one hrstrip_pos
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀_le_strip : r₀ ≤ r_strip := min_le_right _ _
  set c_top : ℝ := min ((c_H / 2) * c_strip ^ 2 / (4 * θ ^ 2)) (c_H / 2)
  have hctop_pos : 0 < c_top := lt_min (by positivity) (by positivity)
  have hctop_1 : 4 * θ ^ 2 * c_top ≤ (c_H / 2) * c_strip ^ 2 := by
    have h1 : c_top ≤ (c_H / 2) * c_strip ^ 2 / (4 * θ ^ 2) := min_le_left _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * θ ^ 2)).1 h1
    linarith
  have hctop_2 : c_top ≤ c_H / 2 := min_le_right _ _
  set M_base : ℝ := c₀ * C_upper / (c_top ^ (n - 1) * r₀ ^ (4 * (n - 1))) + 1
  have hMbase_pos : 0 < M_base := by positivity
  have hMbase_gt : C_upper / (c_top ^ (n - 1) * r₀ ^ (4 * (n - 1))) < M_base / c₀ := by
    rw [lt_div_iff₀ hc₀_pos]
    dsimp only [M_base]
    have : C_upper / (c_top ^ (n - 1) * r₀ ^ (4 * (n - 1))) * c₀ =
        c₀ * C_upper / (c_top ^ (n - 1) * r₀ ^ (4 * (n - 1))) := by ring
    linarith
  set K_vit : ℝ≥0 := (4 * θ ^ 2).toNNReal
  have hKvit_val : (K_vit : ℝ) = 4 * θ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hKvit_ge1 : (1 : ℝ≥0) ≤ K_vit := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hKvit_val]
    have hsq : 1 ≤ θ ^ 2 := one_le_pow₀ hθ_ge1
    linarith only [hsq]
  set D_vit : ℝ := max 1 ((NNReal.sqrt (C_dbl * K_vit ^ n * Lam_nn / lam_nn) : ℝ≥0) : ℝ)
  have hDvit_pos : 0 < D_vit := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L : ℝ := (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁)
  have hL_pos : 0 < L := by positivity
  set γ : ℝ := L / (L + 1)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt1 : γ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set β : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hβ_pos : 0 < β := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  set ρ₀ : ℝ := M ^ (-β / (4 * ((n - 1 : ℕ) : ℝ)))
  have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos hM_pos _
  have hρ₀_lt1 : ρ₀ < 1 := by
    dsimp only [ρ₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith)
      (div_neg_of_neg_of_pos (neg_neg_of_pos hβ_pos) (by positivity))
  set γ₁ : ℝ := max γ ρ₀
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le hγ_pos (le_max_left _ _)
  have hγ₁_lt1 : γ₁ < 1 := max_lt hγ_lt1 hρ₀_lt1
  set γ₂ : ℝ := (1 + γ₁) / 2
  have hγ₂_pos : 0 < γ₂ := by dsimp only [γ₂]; linarith
  have hγ₁_lt_γ₂ : γ₁ < γ₂ := by dsimp only [γ₂]; linarith
  have hγ₂_lt1 : γ₂ < 1 := by dsimp only [γ₂]; linarith
  set C_s : ℝ := C_strip * r₀ ^ β / (L + 1)
  have hCs_pos : 0 < C_s := by positivity
  set C_I : ℝ := max C_L1_glob (C_s / (γ₂ - γ₁))
  have hCI_pos : 0 < C_I := lt_of_lt_of_le hCL1_pos (le_max_left _ _)
  have hCs_le : C_s ≤ (γ₂ - γ₁) * C_I := by
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.2 hγ₁_lt_γ₂)).1 (le_max_right _ _)
  set C_I_norm : ℝ := C_I / (volume Ω).toReal
  have hCInorm_pos : 0 < C_I_norm := div_pos hCI_pos hvolΩ_pos
  set ε₀ : ℝ := min 1 (Real.log (1 / γ₂) / (2 * Real.log M))
  have hlogγ₂_pos : 0 < Real.log (1 / γ₂) := Real.log_pos ((one_lt_div hγ₂_pos).2 hγ₂_lt1)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos hlogγ₂_pos (by positivity))
  have hq_lt1 : M ^ ε₀ * γ₂ < 1 := by
    have hε_le : ε₀ ≤ Real.log (1 / γ₂) / (2 * Real.log M) := min_le_right _ _
    have hmul : ε₀ * Real.log M ≤ Real.log (1 / γ₂) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hε_le hlogM_pos.le
      refine h1.trans_eq ?_; field_simp
    have hMrpow : M ^ ε₀ ≤ Real.sqrt (1 / γ₂) := by
      rw [Real.rpow_def_of_pos hM_pos, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (one_div_pos.2 hγ₂_pos), mul_comm (Real.log M)]
      exact Real.exp_le_exp.2 (by linarith)
    have hsqrt : Real.sqrt (1 / γ₂) * γ₂ = Real.sqrt γ₂ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsq : 0 < Real.sqrt γ₂ := Real.sqrt_pos.2 hγ₂_pos
      field_simp; exact (Real.sq_sqrt hγ₂_pos.le).symm
    have hsq_lt1 : Real.sqrt γ₂ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    calc M ^ ε₀ * γ₂ ≤ Real.sqrt (1 / γ₂) * γ₂ := mul_le_mul_of_nonneg_right hMrpow hγ₂_pos.le
      _ = Real.sqrt γ₂ := hsqrt
      _ < 1 := hsq_lt1
  set p : ℝ := 1 + ε₀
  have hp1 : 1 < p := by dsimp only [p]; linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp1
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set C_pow : ℝ := (M_base ^ p + (M_base * M) ^ ε₀ * C_I_norm * (1 - M ^ ε₀ * γ₂)⁻¹) *
    (volume Ω).toReal
  have hCpow_pos : 0 < C_pow := by
    have : 0 < 1 - M ^ ε₀ * γ₂ := sub_pos.2 hq_lt1
    positivity
  set CΔ : ℝ := C_pow ^ p⁻¹
  have hCΔ_pos : 0 < CΔ := Real.rpow_pos_of_pos hCpow_pos _
  set C₀ : ℝ := (M₀_u + L₀) * ((volume Ω).toReal) ^ q.toReal⁻¹ + CΔ
  have hC₀_pos : 0 < C₀ := add_pos_of_nonneg_of_pos (by positivity) hCΔ_pos
  refine ⟨q, C₀, hq1, hq_top, hC₀_pos,
    fun [Fact (1 ≤ q)] {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry ↦ ?_⟩
  have hdet_hi : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det ≤ Lam := fun x hx ↦ (hdet x hx).2
  have hbds := hglob hu_c hu_cd hu_conv hdet_hi hφ_c hφ_cd hφ_b hbdry
  have hE1_u := hE1 hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
  have hL1_u := hL1_glob hu_c hu_cd hu_conv hdet_hi hφ_c hφ_cd hφ_b hbdry
  have hE2_u := hE2 hu_c hu_cd hu_conv hdet_hi hφ_c hφ_cd hφ_b hbdry
  obtain ⟨hMAlo, hMAhi⟩ :=
    mongeAmpereMeasure_ite_bounds_of_det hΩo hu_conv hu_cd hlam.le hLam.le hdet
  refine global_w2q_of_dim_ge_two_solution (lam_nn := lam_nn) (Lam_nn := Lam_nn)
    hn2 hΩo hΩb hΩne hu_cd hu_conv hlam (fun x hx ↦ (hdet x hx).1) hM₀u_pos hL₀_pos
    hcH_pos hcstrip_pos hr_pos hCint_pos hM₀sec_pos hc₀_pos hδ₁_pos hθ_ge1 hRstep_pos rfl hDvit_pos
    hM_ge2 hM_low hM_good hr₀_pos hr₀_le1 hr₀_le_strip hctop_pos hctop_1 hctop_2 hMbase_pos
    hMbase_gt rfl rfl hγ_pos (le_max_left _ _) rfl hρ₀_pos
    ((le_max_right _ _).trans hγ₁_lt_γ₂.le) hγ₂_pos hγ₁_lt_γ₂ rfl hCs_pos hCs_le
    (le_max_left _ _) rfl hCInorm_pos hε₀_pos hq_lt1 rfl rfl rfl hCpow_pos rfl hCΔ_pos rfl
    hCstrip_pos (fun x hx ↦ hbds.2.1 x (subset_closure hx)) hbds.2.2
    (fun z hz ↦ (hE1_u z hz).2.1) (fun z hz ↦ (hE1_u z hz).2.2) hL1_u hE2_u hMAlo hMAhi hnorm
    (fun z h T hz hh hcl hTr hT1 ↦ by
      have h1 := height_frobSq_mul_pow_le_of_normalized volume hΩo hΩ_R hh hr_pos hRΩ_pos hTr hT1
        hMAhi (hClo Ω u z (fderiv ℝ u z).toLinearMap h hΩo hu_conv hz
          (hΩb.subset convexSection_subset) hcl)
      simpa only [finrank_euclideanSpace_fin, C_upper, C_lo', B1, Lam_nn] using h1)
    (fun y ℓ H T hy hℓ hH hbd hcl hTr hT1 ↦
      hsec_int Ω u y ℓ H T hΩo hu_conv hu_cd hy hℓ hH hbd hcl hTr hT1 hMAlo hMAhi)
    (fun D_k H_outer hD_loc S c_pt ℓ_pt hx_h hcΩ hℓs hsubD hhp hhH ↦ by
      obtain ⟨s, -, hs_cnt, hs_disj, hs_cov⟩ :=
        hCvit Ω u D_k H_outer lam_nn Lam_nn Set.univ c_pt ℓ_pt hx_h hΩo hu_conv hD_loc
          hlam_nn hMAlo hMAhi (fun p _ ↦ hcΩ p) (fun p _ ↦ hℓs p) (fun p _ ↦ hsubD p)
          (fun p _ ↦ hhp p) (fun p _ ↦ hhH p)
      exact ⟨s, hs_cnt, hs_disj, fun p ↦ hs_cov p (Set.mem_univ _)⟩)
    (fun y ℓ h hyΩ hℓs hbd hcl ↦ by
      have hEqH : (K_vit : ℝ) * h = 4 * θ ^ 2 * h := by rw [hKvit_val]
      have hdbl := hCdbl Ω u y ℓ h K_vit lam_nn Lam_nn hΩo hu_conv hyΩ hℓs hKvit_ge1
        (by rw [hEqH]; exact hbd) (by rw [hEqH]; exact hcl) hlam_nn hMAlo hMAhi
      rw [hEqH, hfin] at hdbl
      refine hdbl.trans ?_
      have hle : (NNReal.sqrt (C_dbl * K_vit ^ n * Lam_nn / lam_nn) : ℝ≥0∞) ≤
          ENNReal.ofReal D_vit := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      gcongr)

/-- **Global `W^{2, 1+ε}` Monge–Ampère boundary regularity** (De Philippis–Figalli–Savin 2013;
Schmidt 2013; Savin 2013) in unpacked domain-defining-function form. -/
theorem exists_global_w2_one_plus_eps {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hn : 0 < n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩc : Convex ℝ Ω) (hWo : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfrρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (q : ℝ≥0∞) (C₀ : ℝ), 1 < q ∧ q ≠ ⊤ ∧ 0 < C₀ ∧
      ∀ [Fact (1 ≤ q)], ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        MemLp (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ∧
          eLpNorm (iteratedFDeriv ℝ 2 u) q (volume.restrict Ω) ≤ ENNReal.ofReal C₀ ∧
          ∃ uW : Wkp volume ⟨Ω, hΩo⟩ q 2,
            (Wkp.value 2 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C₀ := by
  by_cases hn1 : n = 1
  · exact global_w2q_of_dim_one hn1 hΩo hΩb hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ hlam hlamLam
      hMφ
  · exact global_w2q_of_dim_ge_two (by omega) hΩo hΩb hΩne hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ
      hlam hlamLam hMφ

end GlobalMain

end TauCeti.PDE.MongeAmpere
