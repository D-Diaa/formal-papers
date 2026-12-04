module

public import PaperLib.Analysis.PDE.MongeAmpere.ChordSeparation
public import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Interior Section Height Localization for Monge–Ampère Solutions

This module establishes quantitative two-sided bounds on the maximal interior section height
`h_max(y) = inf_{p ∈ frontier Ω} (u(p) - u(y) - ⟪∇ u y, p - y⟫)` for convex classical solutions
`u ∈ C(closure Ω) ∩ C²(Ω)` of `lam ≤ det D² u ≤ Lam` with `C³` boundary data on a bounded
uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`).

Using the two-point boundary chord separation (`twoPoint_chord_separation_interior`) and the
Aleksandrov chord-balance estimate (`TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le`),
we prove a polynomial lower bound `c_h * (infDist y (frontier Ω)) ^ P ≤ h_max(y)` together with
the linear upper bound `h_max(y) ≤ C_h * infDist y (frontier Ω)`, strict interiority of all
submaximal sections `S_u(y, t)` (`0 < t < h_max(y)`), and uniform boundary geometry of the
maximal section `S_u(y, h_max(y))`.

## Main declarations

* `TauCeti.PDE.mongeAmpere_interior_section_height_bounds`
* `TauCeti.PDE.mongeAmpere_maximal_section_geometry`
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian mongeAmpereDet
  mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section Helpers

/-- Convexity extends from an open set `Ω` to `closure Ω` when `u` is continuous on `closure Ω`.
-/
private lemma convexOn_closure_of_continuous {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_c : ContinuousOn u (closure Ω)) :
    ConvexOn ℝ (closure Ω) u := by
  refine ⟨hu_conv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
  have hcomb_mem : ∀ k, a • sx k + b • sy k ∈ Ω := fun k ↦
    hu_conv.1 (hsx_mem k) (hsy_mem k) ha hb hab
  have hcomb_lim : Tendsto (fun k ↦ a • sx k + b • sy k) atTop (nhds (a • x + b • y)) :=
    (hsx_lim.const_smul a).add (hsy_lim.const_smul b)
  have hzu : Tendsto (fun k ↦ u (a • sx k + b • sy k)) atTop (nhds (u (a • x + b • y))) :=
    (hu_c.continuousWithinAt (hu_conv.1.closure hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcomb_lim
        (Eventually.of_forall fun k ↦ subset_closure (hcomb_mem k)))
  have hxu : Tendsto (fun k ↦ u (sx k)) atTop (nhds (u x)) :=
    (hu_c.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
  have hyu : Tendsto (fun k ↦ u (sy k)) atTop (nhds (u y)) :=
    (hu_c.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
  exact le_of_tendsto_of_tendsto hzu ((hxu.const_mul a).add (hyu.const_mul b))
    (Eventually.of_forall fun k ↦ hu_conv.2 (hsx_mem k) (hsy_mem k) ha hb hab)

/-- Supporting tangent-plane subtraction is nonnegative on `closure Ω`. -/
private lemma tangent_sub_nonneg_on_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ∀ x ∈ closure Ω, 0 ≤ u x - (u y + ⟪∇ u y, x - y⟫_ℝ) := by
  have hΩ_nn : ∀ x ∈ Ω, 0 ≤ u x - (u y + ⟪∇ u y, x - y⟫_ℝ) := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ u y :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
    have hderiv : HasDerivAt (fun r : ℝ ↦ u (y + r • (x - y))) ⟪∇ u y, x - y⟫_ℝ 0 := by
      have hline : HasDerivAt (fun r : ℝ ↦ y + r • (x - y)) (x - y) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - y)).const_add y
      have hfd0 : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (∇ u y))
          (y + (0 : ℝ) • (x - y)) := by
        simpa using hdiff.hasGradientAt.hasFDerivAt
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd0.comp_hasDerivAt 0 hline
    have hlim : Tendsto (fun r : ℝ ↦ (u (y + r • (x - y)) - u y) / r) (𝓝[>] 0)
        (𝓝 ⟪∇ u y, x - y⟫_ℝ) := by
      simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
    have hle : ⟪∇ u y, x - y⟫_ℝ ≤ u x - u y := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hcomb : y + r • (x - y) = (1 - r) • y + r • x := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hcv := hu_conv.2 hy hx (show (0 : ℝ) ≤ 1 - r by linarith [hr.2]) hr.1.le (by ring)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
      rw [div_le_iff₀ hr.1]
      linarith
    linarith
  have hut_c : ContinuousOn (fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) (closure Ω) :=
    hu_c.sub (continuousOn_const.add
      ((innerSL ℝ (∇ u y)).continuous.continuousOn.comp
        (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))
  intro x hx
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
  have hlim := (hut_c.continuousWithinAt hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
      (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hΩ_nn (sx k) (hsx_mem k))

/-- Subtracting an affine function leaves the Hessian and Monge–Ampère determinant unchanged. -/
private lemma mongeAmpereDet_sub_affine {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (v₀ : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    mongeAmpereDet (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) x = mongeAmpereDet u x := by
  have hfd_eq : fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ u w - innerSL ℝ v₀ := by
    filter_upwards [hΩ.mem_nhds hx] with w hw
    have hdu : DifferentiableAt ℝ u w :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hw)).differentiableAt two_ne_zero
    have hdL : HasFDerivAt (fun z ↦ ⟪v₀, z⟫_ℝ + c₀) (innerSL ℝ v₀) w :=
      (innerSL ℝ v₀).hasFDerivAt.add_const c₀
    rw [fderiv_fun_sub hdu hdL.differentiableAt, hdL.fderiv]
  have hfd2_eq : fderiv ℝ (fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀))) x =
      fderiv ℝ (fderiv ℝ u) x := by
    rw [hfd_eq.fderiv_eq]
    have hdfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_fun_sub hdfu (differentiableAt_const _), fderiv_const_apply, sub_zero]
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
  congr 1
  ext i j
  rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfd2_eq]

/-- Second-order Taylor upper bound along a segment for a `C²` function with bounded Hessian. -/
private lemma second_order_upper_bound_on_segment {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ2 : ContDiffOn ℝ 2 ρ W)
    {C_ρ : ℝ} (_hC_ρ : 0 ≤ C_ρ)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x₀ x ⊆ W)
    (hhess : ∀ z ∈ segment ℝ x₀ x, ‖fderiv ℝ (∇ ρ) z‖ ≤ C_ρ) :
    ρ x ≤ ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ + (C_ρ / 2) * ‖x - x₀‖ ^ 2 := by
  set d := x - x₀
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x₀ x := fun t ht ↦ by
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    simp only [γ, d, sub_smul, one_smul, smul_sub]; abel
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd := hρ2.fderiv_of_isOpen hW (m := 1) (by norm_num)
    have heq : ∇ ρ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ ρ :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ρ (γ s)) ⟪∇ ρ (γ t), d⟫_ℝ t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hdiff : DifferentiableAt ℝ ρ (γ t) :=
      (hρ2.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt two_ne_zero
    simpa [Function.comp_def] using hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ⟪∇ ρ (γ s), d⟫_ℝ) ⟪fderiv ℝ (∇ ρ) (γ t) d, d⟫_ℝ t := fun t ht ↦ by
    have hline : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hdg : DifferentiableAt ℝ (∇ ρ) (γ t) :=
      (hgrad_cd.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt one_ne_zero
    have hcomp := hdg.hasFDerivAt.comp_hasDerivAt t hline
    have hinner := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hcomp
    simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hinner
  have hslope_le : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪∇ ρ (γ t), d⟫_ℝ ≤ ⟪∇ ρ x₀, d⟫_ℝ + (C_ρ * ‖d‖ ^ 2) * t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [γ]
    · have hcont : ContinuousOn (fun s ↦ ⟪∇ ρ (γ s), d⟫_ℝ) (Icc 0 t) :=
        fun s hs ↦ (hg_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hder : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt (fun r ↦ ⟪∇ ρ (γ r), d⟫_ℝ) ⟪fderiv ℝ (∇ ρ) (γ s) d, d⟫_ℝ s :=
        fun s hs ↦ hg_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ⟪∇ ρ (γ s), d⟫_ℝ)
        (fun s ↦ ⟪fderiv ℝ (∇ ρ) (γ s) d, d⟫_ℝ) ht_pos hcont hder
      have hξ_mem : γ ξ ∈ segment ℝ x₀ x := hγ_mem ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
      have hbd : ⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ ≤ C_ρ * ‖d‖ ^ 2 := by
        calc ⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ
            ≤ |⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ| := le_abs_self _
          _ ≤ ‖fderiv ℝ (∇ ρ) (γ ξ) d‖ * ‖d‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ (∇ ρ) (γ ξ)‖ * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (C_ρ * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hhess _ hξ_mem) (norm_nonneg _)) (norm_nonneg _)
          _ = C_ρ * ‖d‖ ^ 2 := by ring
      have hdiff : ⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ x₀, d⟫_ℝ = ⟪fderiv ℝ (∇ ρ) (γ ξ) d, d⟫_ℝ * t := by
        have h0 : γ 0 = x₀ := by simp [γ]
        rw [← h0, show ⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ (γ 0), d⟫_ℝ =
            ((⟪∇ ρ (γ t), d⟫_ℝ - ⟪∇ ρ (γ 0), d⟫_ℝ) / (t - 0)) * t by
              rw [sub_zero, div_mul_cancel₀ _ ht_pos.ne'], ← hmv]
      nlinarith [mul_le_mul_of_nonneg_right hbd ht_pos.le]
  let g : ℝ → ℝ := fun t ↦ ρ (γ t) - (ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * t + (C_ρ / 2) * ‖d‖ ^ 2 * t ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro t ht
    exact ((hψ_deriv t ht).continuousAt.sub
      (by fun_prop : Continuous fun s : ℝ ↦
        ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * s + (C_ρ / 2) * ‖d‖ ^ 2 * s ^ 2).continuousAt).continuousWithinAt
  have hg_der : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (⟪∇ ρ (γ t), d⟫_ℝ - (⟪∇ ρ x₀, d⟫_ℝ + C_ρ * ‖d‖ ^ 2 * t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * s) ⟪∇ ρ x₀, d⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).const_mul ⟪∇ ρ x₀, d⟫_ℝ).const_add (ρ x₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ (C_ρ / 2) * ‖d‖ ^ 2 * s ^ 2)
        (C_ρ * ‖d‖ ^ 2 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
        simpa [sq, two_mul] using h1
      convert hsq.const_mul ((C_ρ / 2) * ‖d‖ ^ 2) using 1
      ring
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ * s + (C_ρ / 2) * ‖d‖ ^ 2 * s ^ 2)
        (⟪∇ ρ x₀, d⟫_ℝ + C_ρ * ‖d‖ ^ 2 * t) t := h1.add h2
    exact (hψ_deriv t ⟨ht.1.le, ht.2.le⟩).sub hpoly
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ ⟪∇ ρ (γ t), d⟫_ℝ - (⟪∇ ρ x₀, d⟫_ℝ + C_ρ * ‖d‖ ^ 2 * t))
    zero_lt_one hg_cont hg_der
  have hle0 : g 1 - g 0 ≤ 0 := by
    have h1 : g 1 - g 0 = (g 1 - g 0) / (1 - 0) := by ring
    rw [h1, ← hmv]
    exact sub_nonpos.mpr (hslope_le ξ ⟨hξ.1.le, hξ.2.le⟩)
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = ρ x - (ρ x₀ + ⟪∇ ρ x₀, d⟫_ℝ + (C_ρ / 2) * ‖d‖ ^ 2) := by
    simp [g, γ, d]
  linarith

/-- Elementary quadratic-vs-cubic separation inequality without roots: for `c_sep, C_2 > 0`,
`K_3 := C_2 ^ 3 / c_sep ^ 2`, and any `a ≥ 0`, `r ≥ 0`, we have
`a * C_2 * r ^ 2 ≤ c_sep * r ^ 3 + K_3 * a ^ 3`. -/
private lemma quad_le_cubic_add_cube {c_sep C_2 a r : ℝ}
    (hc : 0 < c_sep) (hC : 0 < C_2) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    a * C_2 * r ^ 2 ≤ c_sep * r ^ 3 + (C_2 ^ 3 / c_sep ^ 2) * a ^ 3 := by
  by_cases h : C_2 * a ≤ c_sep * r
  · have h1 : a * C_2 * r ^ 2 ≤ c_sep * r ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right h (sq_nonneg r)
      nlinarith
    have h2 : 0 ≤ (C_2 ^ 3 / c_sep ^ 2) * a ^ 3 := by positivity
    linarith
  · push Not at h
    have hr_le : r ≤ (C_2 / c_sep) * a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hr2 : r ^ 2 ≤ ((C_2 / c_sep) * a) ^ 2 := pow_le_pow_left₀ hr hr_le 2
    have h1 : a * C_2 * r ^ 2 ≤ (C_2 ^ 3 / c_sep ^ 2) * a ^ 3 := by
      calc a * C_2 * r ^ 2 ≤ a * C_2 * ((C_2 / c_sep) * a) ^ 2 :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = (C_2 ^ 3 / c_sep ^ 2) * a ^ 3 := by field_simp [hc.ne']
    have h2 : 0 ≤ c_sep * r ^ 3 := by positivity
    linarith

/-- Uniform `C_0`-Lipschitz bound on `closure Ω` from `‖∇ u‖ ≤ C_0` on a convex open set `Ω`. -/
private lemma lipschitz_on_closure_of_grad_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) {C₀ : ℝ}
    (hgrad : ∀ x ∈ Ω, ‖∇ u x‖ ≤ C₀) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u x - u y| ≤ C₀ * ‖x - y‖ := by
  have hΩ_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |u x - u y| ≤ C₀ * ‖x - y‖ := fun x hx y hy ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := u) (f' := fun z ↦ InnerProductSpace.toDual ℝ _ (∇ u z))
      (s := Ω) (C := C₀)
      (fun z hz ↦ ((hu_cd.contDiffAt (hΩo.mem_nhds hz)).differentiableAt
        two_ne_zero).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ by rw [LinearIsometryEquiv.norm_map]; exact hgrad z hz)
      hΩc hy hx
    rwa [Real.norm_eq_abs] at h
  intro x hx y hy
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
  have hux := (hu_c.continuousWithinAt hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
      (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
  have huy := (hu_c.continuousWithinAt hy).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
      (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
  exact le_of_tendsto_of_tendsto (hux.sub huy).abs ((hsx_lim.sub hsy_lim).norm.const_mul C₀)
    (Eventually.of_forall fun k ↦ hΩ_lip (sx k) (hsx_mem k) (sy k) (hsy_mem k))

/-- Single geometric cap growth step: given `xk ∈ Ω` with `ut xk ≤ B⁻¹ * ak * ℓ xk`,
`sk = K_3 * ak ^ 3 ≤ δ * ak * ℓ xk`, and `h_max ≤ sk`, Aleksandrov chord-balance on the tilted
cap `Dk = {w ∈ Ω | ut w + sk - ak * ℓ w < 0}` produces `xnext ∈ Ω` with
`(1 + t₀ / 2) * ℓ xk ≤ ℓ xnext` and `ut xnext ≤ ak * ℓ xnext`. -/
private lemma geometric_cap_step {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : Convex ℝ Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    {y p₀ ν xk : EuclideanSpace ℝ (Fin n)} (hp₀_fr : p₀ ∈ frontier Ω) (hxkΩ : xk ∈ Ω)
    {c_sep C_2 K_3 t₀ B δ ak h_max : ℝ}
    (hc_sep_pos : 0 < c_sep) (hC_2_pos : 0 < C_2) (hK_3_def : K_3 = C_2 ^ 3 / c_sep ^ 2)
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1 / 2) (hB_pos : 0 < B) (hB_inv_le : B⁻¹ ≤ t₀ / 8)
    (hδ_def : δ = t₀ / 64) (hak_pos : 0 < ak)
    {C_eng : ℝ≥0} (ht₀_eng : (C_eng : ℝ) * Lam * t₀ < lam)
    (hC_eng : ∀ (U : Set (EuclideanSpace ℝ (Fin n))) [DecidablePred (· ∈ U)]
      (v : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ≥0) (m M : ℝ),
      IsOpen U → Bornology.IsBounded U → ConvexOn ℝ U v →
      ContinuousOn v (closure U) → (∀ z ∈ frontier U, v z = 0) →
      (∀ z ∈ U, -M ≤ v z) →
      (a : ℝ≥0∞) • volume.restrict U ≤
        TauCeti.mongeAmpereMeasure volume (fun z ↦ if z ∈ U then (v z : EReal) else ⊤) →
      TauCeti.mongeAmpereMeasure volume (fun z ↦ if z ∈ U then (v z : EReal) else ⊤) U ≤
        (b : ℝ≥0∞) * volume U →
      ∀ x ∈ U, 0 ≤ m → v x ≤ -m → ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t →
      (C_eng : ℝ) * (b : ℝ) * M ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t <
        (a : ℝ) * m ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) →
      x + t • (x - z) ∈ U)
    (hut_c : ContinuousOn (fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) (closure Ω))
    (hut_conv_cl : ConvexOn ℝ (closure Ω) (fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)))
    (hut_nn : ∀ w ∈ closure Ω, 0 ≤ u w - (u y + ⟪∇ u y, w - y⟫_ℝ))
    (hh_max_eq : u p₀ - (u y + ⟪∇ u y, p₀ - y⟫_ℝ) = h_max)
    (hℓ_fr_up : ∀ w ∈ frontier Ω, ⟪ν, w - p₀⟫_ℝ ≤ C_2 * ‖w - p₀‖ ^ 2)
    (hut_fr_sep : ∀ w ∈ frontier Ω, c_sep * ‖w - p₀‖ ^ 3 ≤ u w - (u y + ⟪∇ u y, w - y⟫_ℝ))
    (hℓk_pos : 0 < ⟪ν, xk - p₀⟫_ℝ)
    (hutk : u xk - (u y + ⟪∇ u y, xk - y⟫_ℝ) ≤ B⁻¹ * ak * ⟪ν, xk - p₀⟫_ℝ)
    (hsk_le : K_3 * ak ^ 3 ≤ δ * ak * ⟪ν, xk - p₀⟫_ℝ)
    (hh_le_sk : h_max ≤ K_3 * ak ^ 3) :
    ∃ xnext ∈ Ω,
      (1 + t₀ / 2) * ⟪ν, xk - p₀⟫_ℝ ≤ ⟪ν, xnext - p₀⟫_ℝ ∧
      u xnext - (u y + ⟪∇ u y, xnext - y⟫_ℝ) ≤ ak * ⟪ν, xnext - p₀⟫_ℝ := by
  classical
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ⟪ν, w - p₀⟫_ℝ
  set sk : ℝ := K_3 * ak ^ 3
  have hK_3_pos : 0 < K_3 := by rw [hK_3_def]; positivity
  have hsk_pos : 0 < sk := by positivity
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  set vk : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ut w + sk - ak * ℓ w
  set Dk : Set (EuclideanSpace ℝ (Fin n)) := {w ∈ Ω | vk w < 0}
  have hvk_c : ContinuousOn vk (closure Ω) :=
    (hut_c.add continuousOn_const).sub
      (continuousOn_const.mul ((innerSL ℝ ν).continuous.continuousOn.comp
        (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))
  have hvk_fr_nn : ∀ w ∈ frontier Ω, 0 ≤ vk w := fun w hw ↦ by
    have h1 := hut_fr_sep w hw
    have h2 := hℓ_fr_up w hw
    have h3 := quad_le_cubic_add_cube hc_sep_pos hC_2_pos hak_pos.le (norm_nonneg (w - p₀))
    have h4 : ak * ℓ w ≤ ak * C_2 * ‖w - p₀‖ ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hak_pos.le
    simp only [vk, sk, hK_3_def] at *
    linarith
  have hDk_open : IsOpen Dk := by
    have heq : Dk = Ω ∩ vk ⁻¹' Iio 0 := rfl
    rw [heq]
    exact (hvk_c.mono subset_closure).isOpen_inter_preimage hΩo isOpen_Iio
  have hDk_sub : Dk ⊆ Ω := fun _ hw ↦ hw.1
  have hDk_bdd : Bornology.IsBounded Dk := hΩb.subset hDk_sub
  have hDk_fr : ∀ w ∈ frontier Dk, vk w = 0 := fun w hw ↦ by
    have hw_cl : w ∈ closure Ω := closure_mono hDk_sub hw.1
    have hw_le : vk w ≤ 0 := by
      obtain ⟨sw, hsw_mem, hsw_lim⟩ := mem_closure_iff_seq_limit.mp hw.1
      have hlim := (hvk_c.continuousWithinAt hw_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsw_lim
          (Eventually.of_forall fun j ↦ subset_closure (hDk_sub (hsw_mem j))))
      exact le_of_tendsto hlim (Eventually.of_forall fun j ↦ (hsw_mem j).2.le)
    have hw_ge : 0 ≤ vk w := by
      by_cases hwΩ : w ∈ Ω
      · by_contra hneg
        push Not at hneg
        exact hw.2 (hDk_open.interior_eq.symm ▸ ⟨hwΩ, hneg⟩)
      · exact hvk_fr_nn w ⟨hw_cl, by rwa [hΩo.interior_eq]⟩
    linarith
  have hvk_xk : vk xk ≤ -((1 - B⁻¹ - δ) * ak * ℓ xk) := by
    simp only [vk]
    have h1 : -((1 - B⁻¹ - δ) * ak * ℓ xk) = B⁻¹ * ak * ℓ xk + δ * ak * ℓ xk - ak * ℓ xk := by
      ring
    rw [h1]; linarith
  have hcoeff_pos : 0 < 1 - B⁻¹ - δ := by
    have : B⁻¹ ≤ 1 / 16 := hB_inv_le.trans (by linarith)
    have : δ ≤ 1 / 128 := by rw [hδ_def]; linarith
    linarith
  have hxk_Dk : xk ∈ Dk := by
    refine ⟨hxkΩ, lt_of_le_of_lt hvk_xk ?_⟩
    have hpos : 0 < (1 - B⁻¹ - δ) * ak * ℓ xk := mul_pos (mul_pos hcoeff_pos hak_pos) hℓk_pos
    linarith
  have hDk_comp : IsCompact (closure Dk) := hDk_bdd.isCompact_closure
  obtain ⟨xm, hxm_cl, hxm_min⟩ :=
    hDk_comp.exists_isMinOn ⟨xk, subset_closure hxk_Dk⟩ (hvk_c.mono (closure_mono hDk_sub))
  have hxm_lt : vk xm < 0 := lt_of_le_of_lt (hxm_min (subset_closure hxk_Dk)) hxk_Dk.2
  have hxm_Dk : xm ∈ Dk := by
    by_contra hnot
    have hfr : xm ∈ frontier Dk := ⟨hxm_cl, by rwa [hDk_open.interior_eq]⟩
    linarith [hDk_fr xm hfr]
  set H : ℝ := -vk xm
  have hH_pos : 0 < H := by simp only [H]; linarith
  have hℓm_lo : (1 - B⁻¹ - δ) * ℓ xk ≤ ℓ xm := by
    have hxm_le : vk xm ≤ vk xk := hxm_min (subset_closure hxk_Dk)
    have h1 : (1 - B⁻¹ - δ) * ak * ℓ xk ≤ H := by simp only [H]; linarith
    have h2 : H ≤ ak * ℓ xm := by
      have hnn := hut_nn xm (subset_closure hxm_Dk.1)
      simp only [H, vk]; linarith
    have h3 : ak * ((1 - B⁻¹ - δ) * ℓ xk) ≤ ak * ℓ xm := by linarith
    exact le_of_mul_le_mul_left h3 hak_pos
  set μ : ℝ := 4 * δ / (1 - B⁻¹)
  have h1mB_ge : 1 / 2 ≤ 1 - B⁻¹ := by linarith [hB_inv_le]
  have hμ_pos : 0 < μ := div_pos (by positivity) (by linarith)
  have hμ_le : μ ≤ 8 * δ := by
    simp only [μ]
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left h1mB_ge (show 0 ≤ 8 * δ by positivity)
    linarith
  have hμ_lt1 : μ < 1 := by
    have : 8 * δ ≤ 1 / 16 := by rw [hδ_def]; linarith
    linarith
  set z₀ : EuclideanSpace ℝ (Fin n) := (1 - μ) • p₀ + μ • xk
  have hz₀_Ω : z₀ ∈ Ω := by
    have h1 := hΩc.combo_closure_interior_mem_interior
      (frontier_subset_closure hp₀_fr) (hΩo.interior_eq.symm ▸ hxkΩ)
      (show (0 : ℝ) ≤ 1 - μ by linarith) hμ_pos (by ring)
    rwa [hΩo.interior_eq] at h1
  have hℓ_z₀ : ℓ z₀ = μ * ℓ xk := by
    have hsub : z₀ - p₀ = μ • (xk - p₀) := by
      simp only [z₀, sub_smul, one_smul, smul_sub]; abel
    simp only [ℓ, hsub, real_inner_smul_right]
  have hut_z₀ : ut z₀ ≤ (1 - μ) * h_max + μ * ut xk := by
    have hcv := hut_conv_cl.2 (frontier_subset_closure hp₀_fr) (subset_closure hxkΩ)
      (show (0 : ℝ) ≤ 1 - μ by linarith) hμ_pos.le (by ring)
    simp only [smul_eq_mul] at hcv
    rw [show ut p₀ = h_max from hh_max_eq] at hcv
    exact hcv
  have hz₀_Dk : z₀ ∈ Dk := by
    refine ⟨hz₀_Ω, ?_⟩
    have hh_nn : 0 ≤ h_max := hh_max_eq ▸ hut_nn p₀ (frontier_subset_closure hp₀_fr)
    have h1 : (1 - μ) * h_max ≤ sk := by
      have ha : (1 - μ) * h_max ≤ 1 * h_max :=
        mul_le_mul_of_nonneg_right (by linarith) hh_nn
      linarith
    have h2 : μ * ut xk ≤ μ * (B⁻¹ * ak * ℓ xk) :=
      mul_le_mul_of_nonneg_left hutk hμ_pos.le
    have h3 : μ * (1 - B⁻¹) = 4 * δ := div_mul_cancel₀ _ (by linarith)
    have h4 : μ * (ak * ℓ xk) - μ * (B⁻¹ * ak * ℓ xk) = 4 * δ * ak * ℓ xk := by
      calc μ * (ak * ℓ xk) - μ * (B⁻¹ * ak * ℓ xk)
          = (μ * (1 - B⁻¹)) * (ak * ℓ xk) := by ring
        _ = 4 * δ * ak * ℓ xk := by rw [h3]; ring
    have h5 : 0 < δ * ak * ℓ xk := mul_pos (mul_pos hδ_pos hak_pos) hℓk_pos
    simp only [vk, hℓ_z₀]
    linarith
  have hvk_cd : ContDiffOn ℝ 2 vk Dk := by
    have hcd_aff : ContDiff ℝ 2 (fun w ↦ u y + ⟪∇ u y, w - y⟫_ℝ - sk + ak * ℓ w) := by
      have h1 : ContDiff ℝ 2 (fun w ↦ ⟪∇ u y, w - y⟫_ℝ) :=
        ((innerSL ℝ (∇ u y)).contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)
      have h2 : ContDiff ℝ 2 ℓ :=
        ((innerSL ℝ ν).contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)
      exact ((contDiff_const.add h1).sub contDiff_const).add (contDiff_const.mul h2)
    have heq : vk = fun w ↦ u w - (u y + ⟪∇ u y, w - y⟫_ℝ - sk + ak * ℓ w) := by
      ext w; simp only [vk, ut]; ring
    rw [heq]
    exact (hu_cd.mono hDk_sub).sub hcd_aff.contDiffOn
  have hvk_conv : ConvexOn ℝ Dk vk := by
    have hℓ_aff : ∀ a b : EuclideanSpace ℝ (Fin n), ∀ s t : ℝ, s + t = 1 →
        ℓ (s • a + t • b) = s * ℓ a + t * ℓ b := fun a b s t hst ↦ by
      have hsub : (s • a + t • b) - p₀ = s • (a - p₀) + t • (b - p₀) := by
        calc (s • a + t • b) - p₀ = (s • a + t • b) - (s + t) • p₀ := by rw [hst, one_smul]
          _ = s • (a - p₀) + t • (b - p₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [ℓ, hsub, inner_add_right, real_inner_smul_right]
    refine ⟨?_, fun a ha b hb s t hs ht hst ↦ ?_⟩
    · intro a ha b hb s t hs ht hst
      have hmemΩ : s • a + t • b ∈ Ω := hΩc ha.1 hb.1 hs ht hst
      have hcv := hut_conv_cl.2 (subset_closure ha.1) (subset_closure hb.1) hs ht hst
      have hsk_id : sk = s * sk + t * sk := by linear_combination -sk * hst
      refine ⟨hmemΩ, ?_⟩
      simp only [vk, hℓ_aff a b s t hst, smul_eq_mul] at hcv ha hb ⊢
      have h1 : s * vk a + t * vk b < 0 := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          rw [ht1, zero_mul, zero_add, one_mul]; exact hb.2
        · have hta : s * vk a < 0 := mul_neg_of_pos_of_neg hs_pos ha.2
          have htb : t * vk b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hb.2.le
          linarith
      simp only [vk] at h1
      linarith
    · have hcv := hut_conv_cl.2 (subset_closure ha.1) (subset_closure hb.1) hs ht hst
      have hsk_id : sk = s * sk + t * sk := by linear_combination -sk * hst
      simp only [vk, hℓ_aff a b s t hst, smul_eq_mul] at hcv ⊢
      linarith
  have hvk_det : ∀ x ∈ Dk, lam ≤ mongeAmpereDet vk x ∧ mongeAmpereDet vk x ≤ Lam := by
    intro x hx
    have heq : vk = fun w ↦ u w -
        (⟪∇ u y + ak • ν, w⟫_ℝ + (u y - ⟪∇ u y, y⟫_ℝ - sk - ak * ⟪ν, p₀⟫_ℝ)) := by
      ext w
      simp only [vk, ut, ℓ, inner_add_left, inner_sub_right, real_inner_smul_left]
      ring
    rw [heq, mongeAmpereDet_sub_affine hΩo hu_cd _ _ hx.1]
    exact hdet x hx.1
  obtain ⟨hMA_lo, hMA_hi⟩ := ln_maMeas_bds_of_det_bds hDk_open hvk_cd hvk_conv
    hlam.le hLam.le hvk_det
  have hMA_hi_Dk : TauCeti.mongeAmpereMeasure volume
      (fun w ↦ if w ∈ Dk then (vk w : EReal) else ⊤) Dk ≤ Lam.toNNReal * volume Dk := by
    have h := Measure.le_iff'.1 hMA_hi Dk
    simpa [Measure.restrict_apply_self] using h
  have hstep_lt : (C_eng : ℝ) * (Lam.toNNReal : ℝ) * H ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) *
      t₀ < (lam.toNNReal : ℝ) * H ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Real.coe_toNNReal Lam hLam.le, Real.coe_toNNReal lam hlam.le]
    have hHpow : 0 < H ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos hH_pos _
    calc (C_eng : ℝ) * Lam * H ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀
        = ((C_eng : ℝ) * Lam * t₀) * H ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by ring
      _ < lam * H ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
          mul_lt_mul_of_pos_right ht₀_eng hHpow
  have hxnext_Dk : xm + t₀ • (xm - z₀) ∈ Dk :=
    hC_eng Dk vk lam.toNNReal Lam.toNNReal H H hDk_open hDk_bdd hvk_conv
      (hvk_c.mono (closure_mono hDk_sub)) hDk_fr
      (fun w hw ↦ by
        have hmin : vk xm ≤ vk w := hxm_min (subset_closure hw)
        dsimp only [H]; linarith)
      hMA_lo hMA_hi_Dk xm hxm_Dk hH_pos.le (by simp [H]) z₀ hz₀_Dk t₀ ht₀_pos.le hstep_lt
  refine ⟨xm + t₀ • (xm - z₀), hxnext_Dk.1, ?_, ?_⟩
  · have hℓ_next : ℓ (xm + t₀ • (xm - z₀)) = (1 + t₀) * ℓ xm - t₀ * ℓ z₀ := by
      have hsub : (xm + t₀ • (xm - z₀)) - p₀ = (1 + t₀) • (xm - p₀) - t₀ • (z₀ - p₀) := by
        rw [add_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
      dsimp only [ℓ]
      rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    change (1 + t₀ / 2) * ℓ xk ≤ ℓ (xm + t₀ • (xm - z₀))
    rw [hℓ_next, hℓ_z₀]
    have hcoef : 1 + t₀ / 2 ≤ (1 + t₀) * (1 - B⁻¹ - δ) - t₀ * μ := by
      have h1 : (1 + t₀) * B⁻¹ ≤ (3 / 2) * (t₀ / 8) :=
        mul_le_mul (by linarith) hB_inv_le (inv_nonneg.mpr hB_pos.le) (by linarith)
      have h2 : (1 + t₀) * δ ≤ (3 / 2) * (t₀ / 64) :=
        mul_le_mul (by linarith) (by rw [hδ_def]) hδ_pos.le (by linarith)
      have h3 : t₀ * μ ≤ (1 / 2) * (8 * δ) :=
        mul_le_mul ht₀_le hμ_le hμ_pos.le (by norm_num)
      have h4 : 8 * δ = t₀ / 8 := by rw [hδ_def]; ring
      linarith
    calc (1 + t₀ / 2) * ℓ xk
        ≤ ((1 + t₀) * (1 - B⁻¹ - δ) - t₀ * μ) * ℓ xk :=
          mul_le_mul_of_nonneg_right hcoef hℓk_pos.le
      _ = (1 + t₀) * ((1 - B⁻¹ - δ) * ℓ xk) - t₀ * (μ * ℓ xk) := by ring
      _ ≤ (1 + t₀) * ℓ xm - t₀ * (μ * ℓ xk) := by
          have := mul_le_mul_of_nonneg_left hℓm_lo (by linarith : 0 ≤ 1 + t₀)
          linarith
  · have hvk_lt : ut (xm + t₀ • (xm - z₀)) + sk - ak * ℓ (xm + t₀ • (xm - z₀)) < 0 := hxnext_Dk.2
    linarith

end Helpers

section HeightBounds

/-- **Quantitative two-sided interior section height localization** for classical convex
Monge–Ampère solutions on bounded uniformly convex `C³` domains in dimension `n ≥ 2`.
For every interior point `y ∈ Ω`, the maximal interior section height
`h_max(y) = sInf {u(p) - u(y) - ⟪∇ u y, p - y⟫ | p ∈ frontier Ω}` is attained on `frontier Ω`,
satisfies `c_h * (infDist y (frontier Ω)) ^ P ≤ h_max(y) ≤ C_h * infDist y (frontier Ω)` for
universal constants `P ≥ 1`, `c_h, C_h > 0`, every submaximal section `S_u(y, t)` (`0 < t < h_max`)
has `closure S_u(y, t) ⊆ Ω`, and `u - (u y + ⟪∇ u y, · - y⟫) = h_max` on `frontier S_u(y, h_max)`.
-/
theorem mongeAmpere_interior_section_height_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (P : ℕ) (c_h C_h : ℝ), 1 ≤ P ∧ 0 < c_h ∧ 0 < C_h ∧
      ∀ {u φ_u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
        Set.EqOn u φ_u (frontier Ω) →
        ∀ y ∈ Ω,
          let ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)
          let h_max : ℝ := sInf (ut '' frontier Ω)
          (∃ p₀ ∈ frontier Ω, ut p₀ = h_max ∧ ∀ z ∈ frontier Ω, h_max ≤ ut z) ∧
          0 < h_max ∧
          c_h * (infDist y (frontier Ω)) ^ P ≤ h_max ∧
          h_max ≤ C_h * infDist y (frontier Ω) ∧
          (∀ t : ℝ, 0 < t → t < h_max →
            closure (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) t)
              ⊆ Ω) ∧
          (∀ z ∈ frontier
              (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h_max),
            ut z = h_max) := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hfr_props := frontier_nonempty_and_infDist_of_uniformlyConvex hΩ
  have hfr_ne : (frontier Ω).Nonempty := hfr_props.1
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, -, -, -, hWo, hclW, hρ3,
    hc_ρ, hC_ρ, hg_min, hg_min_le, -, -, -, -, hρ_le0, hfr_ρ, hgrad_ρ, -, hquad_ρ, -, -⟩ :=
    exists_uniformlyConvex_domain_geometry hΩ
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hg_max : 0 < g_max := lt_of_lt_of_le hg_min hg_min_le
  obtain ⟨C₀, hC₀_pos, hC01⟩ := mongeAmpere_global_c01_bounds hΩ hLam hMφ
  obtain ⟨c_sep, hc_sep_pos, hsep⟩ := twoPoint_chord_separation_interior hn hΩ hlam hlamLam hMφ
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C_eng, hC_eng⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume
      (E := EuclideanSpace ℝ (Fin n))
  let D_Ω : ℝ := max 1 (Metric.diam (closure Ω))
  have hD_Ω_ge1 : 1 ≤ D_Ω := le_max_left _ _
  have hD_Ω_pos : 0 < D_Ω := by linarith
  have hdiam : ∀ x ∈ closure Ω, ∀ z ∈ closure Ω, ‖x - z‖ ≤ D_Ω := fun x hx z hz ↦ by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hΩ.isBounded.closure hx hz).trans (le_max_right _ _)
  let c_1 : ℝ := c_ρ / (2 * g_max)
  have hc_1_pos : 0 < c_1 := by positivity
  let C_2 : ℝ := C_ρ / (2 * g_min)
  have hC_2_pos : 0 < C_2 := by positivity
  let K_3 : ℝ := C_2 ^ 3 / c_sep ^ 2
  have hK_3_pos : 0 < K_3 := by positivity
  let t₀ : ℝ := min (1 / 2) (lam / (2 * ((C_eng : ℝ) + 1) * Lam))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
  have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht₀_eng : (C_eng : ℝ) * Lam * t₀ < lam := by
    have h1 : t₀ ≤ lam / (2 * ((C_eng : ℝ) + 1) * Lam) := min_le_right _ _
    have hden : 0 < 2 * ((C_eng : ℝ) + 1) * Lam := by positivity
    have hmul : (C_eng : ℝ) * Lam * t₀ ≤
        (C_eng : ℝ) * Lam * (lam / (2 * ((C_eng : ℝ) + 1) * Lam)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsimp : (C_eng : ℝ) * Lam * (lam / (2 * ((C_eng : ℝ) + 1) * Lam)) =
        ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam := by
      field_simp [hLam.ne', (show (C_eng : ℝ) + 1 ≠ 0 by positivity)]
    have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [C_eng.coe_nonneg]
    calc (C_eng : ℝ) * Lam * t₀
        ≤ ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam := hsimp ▸ hmul
      _ < 1 * lam := mul_lt_mul_of_pos_right hfrac hlam
      _ = lam := one_mul lam
  let B : ℝ := 8 / t₀ + 2
  have hB_ge18 : 18 ≤ B := by
    have : 16 ≤ 8 / t₀ := by rw [le_div_iff₀ ht₀_pos]; linarith
    dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hB_inv_le : B⁻¹ ≤ t₀ / 8 := by
    rw [inv_le_comm₀ hB_pos (by positivity)]
    have : (t₀ / 8)⁻¹ = 8 / t₀ := by field_simp [ht₀_pos.ne']
    rw [this]; dsimp only [B]; linarith
  let δ : ℝ := t₀ / 64
  have hδ_pos : 0 < δ := by positivity
  have hgrowth_gt1 : 1 < 1 + t₀ / 2 := by linarith
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (B ^ 2) hgrowth_gt1
  let m : ℕ := max 1 m₀
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_pow : B ^ 2 ≤ (1 + t₀ / 2) ^ m :=
    hm₀.le.trans (pow_le_pow_right₀ hgrowth_gt1.le (le_max_right _ _))
  let c_a : ℝ := min 1 (δ / (K_3 * D_Ω ^ (2 * m - 1)))
  have hc_a_pos : 0 < c_a := lt_min zero_lt_one (by positivity)
  have hc_a_le1 : c_a ≤ 1 := min_le_left _ _
  have hc_a_bound : c_a ^ 2 * K_3 * D_Ω ^ (2 * m - 1) ≤ δ := by
    have hsq : c_a ^ 2 ≤ c_a := by nlinarith
    have hle : c_a ≤ δ / (K_3 * D_Ω ^ (2 * m - 1)) := min_le_right _ _
    have hden : 0 < K_3 * D_Ω ^ (2 * m - 1) := by positivity
    calc c_a ^ 2 * K_3 * D_Ω ^ (2 * m - 1)
        ≤ c_a * (K_3 * D_Ω ^ (2 * m - 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hsq hden.le
      _ ≤ δ := (le_div_iff₀ hden).mp hle
  let P : ℕ := 6 * m
  have hP_ge1 : 1 ≤ P := by omega
  let c_h : ℝ := K_3 * c_a ^ 3 * c_1 ^ (3 * m)
  have hc_h_pos : 0 < c_h := by positivity
  let C_h : ℝ := 2 * C₀
  have hC_h_pos : 0 < C_h := by positivity
  refine ⟨P, c_h, C_h, hP_ge1, hc_h_pos, hC_h_pos,
    fun {u φ_u} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry y hy ↦ ?_⟩
  obtain ⟨-, hgu_sup⟩ := hC01 hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_bd hbdry
  have hu_lip := lipschitz_on_closure_of_grad_bound hΩ.isOpen hΩ.convex hu_c hu_cd hgu_sup
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)
  set h_max : ℝ := sInf (ut '' frontier Ω)
  have hut_c : ContinuousOn ut (closure Ω) :=
    hu_c.sub (continuousOn_const.add
      ((innerSL ℝ (∇ u y)).continuous.continuousOn.comp
        (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))
  have hut_nn : ∀ x ∈ closure Ω, 0 ≤ ut x :=
    tangent_sub_nonneg_on_closure hΩ.isOpen hu_c hu_cd hu_conv hy
  have hut_conv_cl : ConvexOn ℝ (closure Ω) ut := by
    have hconv_u : ConvexOn ℝ (closure Ω) u := convexOn_closure_of_continuous hu_conv hu_c
    refine ⟨hΩ.convex.closure, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have hcv := hconv_u.2 ha hb hs ht hst
    have hsub : (s • a + t • b) - y = s • (a - y) + t • (b - y) := by
      calc (s • a + t • b) - y = (s • a + t • b) - (s + t) • y := by rw [hst, one_smul]
        _ = s • (a - y) + t • (b - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [ut, hsub, inner_add_right, real_inner_smul_right, smul_eq_mul] at hcv ⊢
    linear_combination hcv + u y * hst
  -- Attainment of `h_max` at some `p₀ ∈ frontier Ω`.
  obtain ⟨p₀, hp₀_fr, hp₀_min⟩ :=
    hfr_comp.exists_isMinOn hfr_ne (hut_c.mono frontier_subset_closure)
  have hh_max_eq : ut p₀ = h_max := by
    apply le_antisymm
    · exact le_csInf (hfr_ne.image ut) fun r ⟨z, hz, hzr⟩ ↦ hzr ▸ hp₀_min hz
    · exact csInf_le ⟨ut p₀, fun r ⟨z, hz, hzr⟩ ↦ hzr ▸ hp₀_min hz⟩ ⟨p₀, hp₀_fr, rfl⟩
  have hh_max_le : ∀ z ∈ frontier Ω, h_max ≤ ut z := fun z hz ↦ hh_max_eq ▸ hp₀_min hz
  -- Upper bound `h_max ≤ 2 C₀ * infDist y (frontier Ω)`.
  have hh_upper : h_max ≤ C_h * infDist y (frontier Ω) := by
    obtain ⟨p_near, hp_near, hd_near⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne y
    calc h_max ≤ ut p_near := hh_max_le p_near hp_near
      _ = (u p_near - u y) - ⟪∇ u y, p_near - y⟫_ℝ := by simp only [ut]; ring
      _ ≤ |u p_near - u y| + |⟪∇ u y, p_near - y⟫_ℝ| := by
          linarith [le_abs_self (u p_near - u y), neg_le_abs ⟪∇ u y, p_near - y⟫_ℝ]
      _ ≤ C₀ * ‖p_near - y‖ + ‖∇ u y‖ * ‖p_near - y‖ :=
          add_le_add (hu_lip p_near (frontier_subset_closure hp_near) y (subset_closure hy))
            (abs_real_inner_le_norm _ _)
      _ ≤ C₀ * ‖p_near - y‖ + C₀ * ‖p_near - y‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hgu_sup y hy) (norm_nonneg _))
      _ = C_h * infDist y (frontier Ω) := by
          rw [hd_near, dist_eq_norm, norm_sub_rev]; simp only [C_h]; ring
  -- Lower bound `c_h * (infDist y (frontier Ω)) ^ P ≤ h_max` via geometric growth of tilted caps.
  have hh_lower : c_h * (infDist y (frontier Ω)) ^ P ≤ h_max := by
    have hρp₀ := hfr_ρ p₀ hp₀_fr
    have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := lt_of_lt_of_le hg_min hρp₀.2.1
    set ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
    have hν_norm : ‖ν‖ = 1 := by
      simp [ν, norm_smul, inv_mul_cancel₀ hgp₀_pos.ne']
    set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ⟪ν, w - p₀⟫_ℝ
    have hℓ_lo : ∀ w ∈ closure Ω, c_1 * ‖w - p₀‖ ^ 2 ≤ ℓ w := fun w hw ↦ by
      have hq := hquad_ρ p₀ (frontier_subset_closure hp₀_fr) w hw
      rw [hρp₀.1, zero_add] at hq
      have hneg : (c_ρ / 2) * ‖w - p₀‖ ^ 2 ≤ ⟪-(∇ ρ p₀), w - p₀⟫_ℝ := by
        rw [inner_neg_left]; linarith [hρ_le0 w hw]
      have hν_eq : ℓ w = ‖∇ ρ p₀‖⁻¹ * ⟪-(∇ ρ p₀), w - p₀⟫_ℝ := by
        simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]; ring
      rw [hν_eq]
      have hinv : g_max⁻¹ ≤ ‖∇ ρ p₀‖⁻¹ := (inv_le_inv₀ hg_max hgp₀_pos).mpr hρp₀.2.2
      calc c_1 * ‖w - p₀‖ ^ 2 = g_max⁻¹ * ((c_ρ / 2) * ‖w - p₀‖ ^ 2) := by
            simp only [c_1]; ring
        _ ≤ ‖∇ ρ p₀‖⁻¹ * ((c_ρ / 2) * ‖w - p₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ ≤ ‖∇ ρ p₀‖⁻¹ * ⟪-(∇ ρ p₀), w - p₀⟫_ℝ :=
            mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr hgp₀_pos.le)
    have hℓ_le_D : ∀ w ∈ closure Ω, ℓ w ≤ D_Ω := fun w hw ↦ by
      calc ℓ w ≤ |⟪ν, w - p₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖ν‖ * ‖w - p₀‖ := abs_real_inner_le_norm _ _
        _ = ‖w - p₀‖ := by rw [hν_norm, one_mul]
        _ ≤ D_Ω := hdiam w hw p₀ (frontier_subset_closure hp₀_fr)
    have hℓ_fr_up : ∀ w ∈ frontier Ω, ℓ w ≤ C_2 * ‖w - p₀‖ ^ 2 := fun w hw ↦ by
      have hseg_cl : segment ℝ p₀ w ⊆ closure Ω :=
        hΩ.convex.closure.segment_subset (frontier_subset_closure hp₀_fr)
          (frontier_subset_closure hw)
      have hup := second_order_upper_bound_on_segment hWo hρ2 hC_ρ.le (hseg_cl.trans hclW)
        (fun z hz ↦ (hgrad_ρ z (hseg_cl hz)).2)
      rw [hρp₀.1, (hfr_ρ w hw).1, zero_add] at hup
      have hneg : ⟪-(∇ ρ p₀), w - p₀⟫_ℝ ≤ (C_ρ / 2) * ‖w - p₀‖ ^ 2 := by
        rw [inner_neg_left]; linarith
      have hν_eq : ℓ w = ‖∇ ρ p₀‖⁻¹ * ⟪-(∇ ρ p₀), w - p₀⟫_ℝ := by
        simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]; ring
      rw [hν_eq]
      have hinv : ‖∇ ρ p₀‖⁻¹ ≤ g_min⁻¹ := (inv_le_inv₀ hgp₀_pos hg_min).mpr hρp₀.2.1
      calc ‖∇ ρ p₀‖⁻¹ * ⟪-(∇ ρ p₀), w - p₀⟫_ℝ
          ≤ ‖∇ ρ p₀‖⁻¹ * ((C_ρ / 2) * ‖w - p₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr hgp₀_pos.le)
        _ ≤ g_min⁻¹ * ((C_ρ / 2) * ‖w - p₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = C_2 * ‖w - p₀‖ ^ 2 := by simp only [C_2]; ring
    have hut_fr_sep : ∀ w ∈ frontier Ω, c_sep * ‖w - p₀‖ ^ 3 ≤ ut w := fun w hw ↦ by
      have h2 := hsep hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry y hy w hw p₀ hp₀_fr
      have hle : u p₀ - (u y + ⟪∇ u y, p₀ - y⟫_ℝ) ≤ u w - (u y + ⟪∇ u y, w - y⟫_ℝ) := by
        have h1 := hh_max_le w hw
        simp only [ut] at hh_max_eq h1
        linarith
      rw [max_eq_left hle] at h2
      exact h2
    have hℓy_lo : c_1 * (infDist y (frontier Ω)) ^ 2 ≤ ℓ y := by
      have hinf_le : infDist y (frontier Ω) ≤ ‖y - p₀‖ := by
        rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hp₀_fr
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ infDist_nonneg hinf_le 2) hc_1_pos.le).trans (hℓ_lo y (subset_closure hy))
    have hℓy_pos : 0 < ℓ y :=
      lt_of_lt_of_le (mul_pos hc_1_pos (pow_pos (hfr_props.2.1 y hy) 2)) hℓy_lo
    have hℓy_le_D : ℓ y ≤ D_Ω := hℓ_le_D y (subset_closure hy)
    -- Contradiction if `h_max < c_h * (infDist y (frontier Ω)) ^ P`: set `a₀ = c_a * (ℓ y) ^ m`.
    set a₀ : ℝ := c_a * (ℓ y) ^ m
    have ha₀_pos : 0 < a₀ := by positivity
    set s₀ : ℝ := K_3 * a₀ ^ 3
    have hs₀_ge : c_h * (infDist y (frontier Ω)) ^ P ≤ s₀ := by
      have hpow : (c_1 * (infDist y (frontier Ω)) ^ 2) ^ (3 * m) ≤ (ℓ y) ^ (3 * m) :=
        pow_le_pow_left₀ (by positivity) hℓy_lo (3 * m)
      have heq1 : (c_1 * (infDist y (frontier Ω)) ^ 2) ^ (3 * m) =
          c_1 ^ (3 * m) * (infDist y (frontier Ω)) ^ P := by
        rw [mul_pow, ← pow_mul]; simp only [P]; ring_nf
      have heq2 : s₀ = K_3 * c_a ^ 3 * (ℓ y) ^ (3 * m) := by
        simp only [s₀, a₀, mul_pow, ← pow_mul]; ring_nf
      rw [heq2]
      calc c_h * (infDist y (frontier Ω)) ^ P
          = K_3 * c_a ^ 3 * (c_1 ^ (3 * m) * (infDist y (frontier Ω)) ^ P) := by
            simp only [c_h]; ring
        _ = K_3 * c_a ^ 3 * (c_1 * (infDist y (frontier Ω)) ^ 2) ^ (3 * m) := by rw [heq1]
        _ ≤ K_3 * c_a ^ 3 * (ℓ y) ^ (3 * m) := mul_le_mul_of_nonneg_left hpow (by positivity)
    suffices hs₀_le : s₀ ≤ h_max from hs₀_ge.trans hs₀_le
    by_contra hlt
    push Not at hlt
    -- Choose minimal `K` with `D_Ω < (1 + t₀ / 2) ^ K * ℓ y`.
    have hex_K : ∃ k : ℕ, D_Ω < (1 + t₀ / 2) ^ k * ℓ y := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (D_Ω / ℓ y) hgrowth_gt1
      exact ⟨k, (div_lt_iff₀ hℓy_pos).mp hk⟩
    classical
    let K : ℕ := Nat.find hex_K
    have hK_gt : D_Ω < (1 + t₀ / 2) ^ K * ℓ y := Nat.find_spec hex_K
    have hK_pos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0, pow_zero, one_mul] at hK_gt; linarith
      · exact hpos
    have hK_min : (1 + t₀ / 2) ^ (K - 1) * ℓ y ≤ D_Ω := by
      have h := Nat.find_min hex_K (Nat.sub_lt hK_pos zero_lt_one)
      linarith
    -- Induction produces `x_k ∈ Ω` with `ℓ x_k ≥ (1 + t₀ / 2) ^ k * ℓ y` for all `k ≤ K`.
    have hind : ∀ k ≤ K, ∃ x ∈ Ω,
        (1 + t₀ / 2) ^ k * ℓ y ≤ ℓ x ∧ ut x ≤ B⁻¹ * (B ^ k * a₀) * ℓ x := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨y, hy, by simp, ?_⟩
        have huty : ut y = 0 := by simp [ut]
        rw [huty]; positivity
      | succ k ih =>
        obtain ⟨xk, hxkΩ, hℓk, hutk⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k ≤ K - 1 := Nat.le_sub_one_of_lt hk
        set ak : ℝ := B ^ k * a₀
        set sk : ℝ := K_3 * ak ^ 3
        have hak_pos : 0 < ak := by positivity
        have hℓk_pos : 0 < ℓ xk :=
          lt_of_lt_of_le (mul_pos (pow_pos (by linarith) k) hℓy_pos) hℓk
        have hℓy_le_ℓk : ℓ y ≤ ℓ xk := by
          have h1 : (1 : ℝ) ≤ (1 + t₀ / 2) ^ k := one_le_pow₀ (by linarith)
          exact (le_mul_of_one_le_left hℓy_pos.le h1).trans hℓk
        have hB2k_le : B ^ (2 * k) ≤ (D_Ω / ℓ y) ^ m := by
          have h1 : B ^ (2 * k) = (B ^ 2) ^ k := by rw [pow_mul]
          have h2 : (B ^ 2) ^ k ≤ ((1 + t₀ / 2) ^ m) ^ k :=
            pow_le_pow_left₀ (by positivity) hm_pow k
          have h3 : ((1 + t₀ / 2) ^ m) ^ k = ((1 + t₀ / 2) ^ k) ^ m := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          have h4 : (1 + t₀ / 2) ^ k ≤ (1 + t₀ / 2) ^ (K - 1) :=
            pow_le_pow_right₀ hgrowth_gt1.le hk_lt
          have h5 : (1 + t₀ / 2) ^ (K - 1) ≤ D_Ω / ℓ y := (le_div_iff₀ hℓy_pos).mpr hK_min
          calc B ^ (2 * k) = (B ^ 2) ^ k := h1
            _ ≤ ((1 + t₀ / 2) ^ k) ^ m := h3 ▸ h2
            _ ≤ (D_Ω / ℓ y) ^ m := pow_le_pow_left₀ (by positivity) (h4.trans h5) m
        have hsk_le : sk ≤ δ * ak * ℓ xk := by
          have hsk_eq : sk = ak * (K_3 * B ^ (2 * k) * a₀ ^ 2) := by
            simp only [sk, ak]; rw [mul_comm 2 k, pow_mul, mul_pow]; ring
          rw [hsk_eq, show δ * ak * ℓ xk = ak * (δ * ℓ xk) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hak_pos.le
          have hℓm1 : (ℓ y) ^ (m - 1) ≤ D_Ω ^ (m - 1) :=
            pow_le_pow_left₀ hℓy_pos.le hℓy_le_D (m - 1)
          have hm_eq : (ℓ y) ^ (2 * m) / (ℓ y) ^ m = (ℓ y) ^ (m - 1) * ℓ y := by
            have h1 : 2 * m = (m - 1) + 1 + m := by omega
            rw [h1, pow_add, pow_add, pow_one, mul_div_cancel_right₀ _ (pow_ne_zero m hℓy_pos.ne')]
          have hDm_eq : D_Ω ^ m * D_Ω ^ (m - 1) = D_Ω ^ (2 * m - 1) := by
            rw [← pow_add]; congr 1; omega
          calc K_3 * B ^ (2 * k) * a₀ ^ 2
              ≤ K_3 * (D_Ω / ℓ y) ^ m * a₀ ^ 2 := by
                have := mul_le_mul_of_nonneg_left hB2k_le hK_3_pos.le
                exact mul_le_mul_of_nonneg_right this (sq_nonneg a₀)
            _ = K_3 * c_a ^ 2 * D_Ω ^ m * ((ℓ y) ^ (2 * m) / (ℓ y) ^ m) := by
                simp only [a₀, div_pow, mul_pow, ← pow_mul]
                rw [mul_comm m 2]; ring
            _ = K_3 * c_a ^ 2 * D_Ω ^ m * ((ℓ y) ^ (m - 1) * ℓ y) := by rw [hm_eq]
            _ ≤ K_3 * c_a ^ 2 * D_Ω ^ m * (D_Ω ^ (m - 1) * ℓ y) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hℓm1 hℓy_pos.le) (by positivity)
            _ = (c_a ^ 2 * K_3 * D_Ω ^ (2 * m - 1)) * ℓ y := by
                rw [← hDm_eq]; ring
            _ ≤ δ * ℓ y := mul_le_mul_of_nonneg_right hc_a_bound hℓy_pos.le
            _ ≤ δ * ℓ xk := mul_le_mul_of_nonneg_left hℓy_le_ℓk hδ_pos.le
        have hh_le_sk : h_max ≤ sk := by
          have h1 : (1 : ℝ) ≤ (B ^ k) ^ 3 := one_le_pow₀ (one_le_pow₀ (by linarith))
          have hsk0 : sk = (B ^ k) ^ 3 * s₀ := by simp only [sk, ak, s₀, mul_pow]; ring
          have hs₀_pos : 0 < s₀ := by positivity
          exact hlt.le.trans (by rw [hsk0]; exact le_mul_of_one_le_left hs₀_pos.le h1)
        obtain ⟨xnext, hxnextΩ, hℓ_next, hut_next⟩ :=
          geometric_cap_step hn hΩ.isOpen hΩ.isBounded hΩ.convex hu_cd hlam hLam hdet hp₀_fr hxkΩ
            hc_sep_pos hC_2_pos rfl ht₀_pos ht₀_le hB_pos hB_inv_le rfl hak_pos ht₀_eng hC_eng
            hut_c hut_conv_cl hut_nn hh_max_eq hℓ_fr_up hut_fr_sep hℓk_pos hutk hsk_le hh_le_sk
        refine ⟨xnext, hxnextΩ, ?_, ?_⟩
        · calc (1 + t₀ / 2) ^ (k + 1) * ℓ y
              = (1 + t₀ / 2) * ((1 + t₀ / 2) ^ k * ℓ y) := by rw [pow_succ']; ring
            _ ≤ (1 + t₀ / 2) * ℓ xk := mul_le_mul_of_nonneg_left hℓk (by linarith)
            _ ≤ ℓ xnext := hℓ_next
        · have hBa : B⁻¹ * (B ^ (k + 1) * a₀) = ak := by
            simp only [ak, pow_succ']
            rw [show B⁻¹ * (B * B ^ k * a₀) = (B⁻¹ * B) * (B ^ k * a₀) by ring,
              inv_mul_cancel₀ hB_pos.ne', one_mul]
          rw [hBa]; exact hut_next
    obtain ⟨xK, hxKΩ, hℓK, -⟩ := hind K le_rfl
    exact absurd (hℓK.trans (hℓ_le_D xK (subset_closure hxKΩ))) (not_le_of_gt hK_gt)
  have hh_max_pos : 0 < h_max :=
    lt_of_lt_of_le (mul_pos hc_h_pos (pow_pos (hfr_props.2.1 y hy) P)) hh_lower
  -- Closure of every submaximal section lies strictly inside `Ω`.
  have hsub_cl : ∀ t : ℝ, 0 < t → t < h_max →
      closure (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) t) ⊆ Ω := by
    intro t _ ht_lt z hz
    have hS_sub : TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) t ⊆ Ω :=
      TauCeti.convexSection_subset
    have hz_cl : z ∈ closure Ω := closure_mono hS_sub hz
    have hutz_le : ut z ≤ t := by
      obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz
      have hlim := (hut_c.continuousWithinAt hz_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsz_lim
          (Eventually.of_forall fun k ↦ subset_closure (hS_sub (hsz_mem k))))
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have hm := (TauCeti.mem_convexSection_iff.mp (hsz_mem k)).2
      simp only [Function.comp_apply, innerₗ_apply_apply, ut] at hm ⊢
      linarith
    by_contra hzΩ
    have hz_fr : z ∈ frontier Ω := ⟨hz_cl, by rwa [hΩ.isOpen.interior_eq]⟩
    linarith [hh_max_le z hz_fr]
  -- Exact boundary value `ut = h_max` on `frontier S_u(y, h_max)`.
  have hmax_fr : ∀ z ∈ frontier
      (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h_max),
      ut z = h_max := by
    intro z hz
    set S₀ := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h_max
    have hS₀_open : IsOpen S₀ :=
      TauCeti.isOpen_convexSection hΩ.isOpen (hu_c.mono subset_closure)
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)).continuous_of_finiteDimensional
    have hz_cl : z ∈ closure Ω := closure_mono TauCeti.convexSection_subset hz.1
    have hutz_le : ut z ≤ h_max := by
      obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz.1
      have hlim := (hut_c.continuousWithinAt hz_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsz_lim
          (Eventually.of_forall fun k ↦ subset_closure (TauCeti.convexSection_subset (hsz_mem k))))
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have hm := (TauCeti.mem_convexSection_iff.mp (hsz_mem k)).2
      simp only [Function.comp_apply, innerₗ_apply_apply, ut] at hm ⊢
      linarith
    have hutz_ge : h_max ≤ ut z := by
      by_cases hzΩ : z ∈ Ω
      · by_contra hlt
        push Not at hlt
        have hzS₀ : z ∈ S₀ := TauCeti.mem_convexSection_iff.mpr ⟨hzΩ, by
          simp only [innerₗ_apply_apply, ut] at hlt ⊢; linarith⟩
        exact hz.2 (hS₀_open.interior_eq.symm ▸ hzS₀)
      · exact hh_max_le z ⟨hz_cl, by rwa [hΩ.isOpen.interior_eq]⟩
    linarith
  exact ⟨⟨p₀, hp₀_fr, hh_max_eq, hh_max_le⟩, hh_max_pos, hh_lower, hh_upper, hsub_cl, hmax_fr⟩

/-- **Maximal section concavity and tangency geometry**: for any interior point `x₀ ∈ Ω` with
maximal interior section `S₀ = S_u(x₀, h₀)` tangent to `frontier Ω` at `p₀` (`ut p₀ = h₀`) and
`d₀ := -ρ x₀ > 0`, the defining function satisfies `-ρ z ≤ C₄ * d₀` on `closure S₀`,
`‖x₀ - p₀‖ ≤ C₅ * √d₀`, the inward normal coordinate `ℓ_{p₀}(z) = ⟪ν_{p₀}, z - p₀⟫` satisfies
`0 ≤ -ρ z ≤ g_max * ℓ_{p₀}(z)` on `closure Ω` and `ℓ_{p₀}(x₀) ≤ C₆ * d₀`, and for every
`τ ∈ (0, 1)` the strictly interior section `S_τ = S_u(x₀, (1 - τ) * h₀)` contains a boundary point
`q_τ ∈ frontier S_τ` on the segment `[x₀, p₀]` with `ℓ_{p₀}(q_τ) ≤ τ * ℓ_{p₀}(x₀)`. -/
theorem mongeAmpere_maximal_section_geometry {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (g_max C₄ C₅ C₆ : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 3 ρ W ∧
      0 < g_max ∧ 0 < C₄ ∧ 0 < C₅ ∧ 0 < C₆ ∧
      (∀ x ∈ Ω, ρ x < 0) ∧ (∀ x ∈ closure Ω, ρ x ≤ 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ 0 < ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ g_max) ∧
      ConvexOn ℝ (closure Ω) ρ ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω,
        ρ x₀ + ⟪∇ ρ x₀, x - x₀⟫_ℝ ≤ ρ x) ∧
      ∀ {u φ_u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
        Set.EqOn u φ_u (frontier Ω) →
        ∀ x₀ ∈ Ω,
          let ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
          let h₀ : ℝ := sInf (ut '' frontier Ω)
          let S₀ := TauCeti.convexSection Ω u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
          ∃ p₀ ∈ frontier Ω, ut p₀ = h₀ ∧
            let ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
            let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
            (∀ z ∈ closure Ω, 0 ≤ -ρ z ∧ -ρ z ≤ g_max * ℓ z) ∧
            (∀ z ∈ closure S₀, -ρ z ≤ C₄ * (-ρ x₀)) ∧
            ‖x₀ - p₀‖ ≤ C₅ * Real.sqrt (-ρ x₀) ∧
            ℓ x₀ ≤ C₆ * (-ρ x₀) ∧
            (∀ τ ∈ Ioo (0 : ℝ) 1,
              let Sτ := TauCeti.convexSection Ω u x₀
                (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) ((1 - τ) * h₀)
              closure Sτ ⊆ Ω ∧
              ∃ qτ ∈ frontier Sτ, ℓ qτ ≤ τ * ℓ x₀) := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨W, ρ, c_ρ, C_ρ, g_min, g_max, -, -, -, hWo, hclW, hρ3,
    hc_ρ, hC_ρ, hg_min, hg_min_le, -, -, -, hmem_ρ, hρ_le0, hfr_ρ, hgrad_ρ, -, hquad_ρ, -, -⟩ :=
    exists_uniformlyConvex_domain_geometry hΩ
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  have hg_max : 0 < g_max := lt_of_lt_of_le hg_min hg_min_le
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C_eng, hC_eng⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume
      (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨_, _, _, -, -, -, hheight⟩ :=
    mongeAmpere_interior_section_height_bounds hn hΩ hlam hlamLam hMφ
  let t₀ : ℝ := lam / (2 * ((C_eng : ℝ) + 1) * Lam)
  have ht₀_pos : 0 < t₀ := by positivity
  let C₄ : ℝ := (1 + t₀) / t₀
  have hC₄_pos : 0 < C₄ := by positivity
  let C₅ : ℝ := Real.sqrt (8 * C₄ / c_ρ)
  have hC₅_pos : 0 < C₅ := Real.sqrt_pos.mpr (by positivity)
  let C₆ : ℝ := (1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) / g_min
  have hC₆_pos : 0 < C₆ := by positivity
  have hρ_lin : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ρ a + ⟪∇ ρ a, b - a⟫_ℝ ≤ ρ b := fun a ha b hb ↦ by
    have hq := hquad_ρ a ha b hb
    have hnn : 0 ≤ (c_ρ / 2) * ‖b - a‖ ^ 2 := by positivity
    linarith
  have hρ_conv : ConvexOn ℝ (closure Ω) ρ := by
    refine ⟨hΩ.convex.closure, fun a ha b hb s t hs ht hst ↦ ?_⟩
    set z := s • a + t • b
    have hz : z ∈ closure Ω := hΩ.convex.closure ha hb hs ht hst
    have h1 := hρ_lin z hz a ha
    have h2 := hρ_lin z hz b hb
    have hlin : s • (a - z) + t • (b - z) = 0 := by
      have ha' : a - z = t • (a - b) := by
        calc a - (s • a + t • b) = (s + t) • a - (s • a + t • b) := by rw [hst, one_smul]
          _ = t • (a - b) := by rw [add_smul, smul_sub]; abel
      have hb' : b - z = -(s • (a - b)) := by
        calc b - (s • a + t • b) = (s + t) • b - (s • a + t • b) := by rw [hst, one_smul]
          _ = -(s • (a - b)) := by rw [add_smul, smul_sub]; abel
      rw [ha', hb', smul_neg, smul_smul, smul_smul, mul_comm s t, add_neg_cancel]
    have hin : s * ⟪∇ ρ z, a - z⟫_ℝ + t * ⟪∇ ρ z, b - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
        inner_zero_right]
    simp only [smul_eq_mul]
    have hsum : s * ρ z + t * ρ z = ρ z := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
  refine ⟨W, ρ, g_max, C₄, C₅, C₆, hWo, hclW, hρ3, hg_max, hC₄_pos, hC₅_pos, hC₆_pos,
    fun x hx ↦ (hmem_ρ x (hclW (subset_closure hx))).mp hx, hρ_le0,
    fun x hx ↦ ⟨(hfr_ρ x hx).1, lt_of_lt_of_le hg_min (hfr_ρ x hx).2.1, (hfr_ρ x hx).2.2⟩,
    hρ_conv, hρ_lin, fun {u φ_u} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨p₀, hp₀_fr, hp₀_eq, -⟩, hh₀_pos, -, -, hsub_cl, hmax_fr⟩ :=
    hheight hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry x₀ hx₀
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
  set h₀ : ℝ := sInf (ut '' frontier Ω)
  set S₀ := TauCeti.convexSection Ω u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h₀
  set ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
  have hρp₀ := hfr_ρ p₀ hp₀_fr
  have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := lt_of_lt_of_le hg_min hρp₀.2.1
  have hS₀_open : IsOpen S₀ :=
    TauCeti.isOpen_convexSection hΩ.isOpen (hu_c.mono subset_closure)
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)).continuous_of_finiteDimensional
  have hS₀_sub : S₀ ⊆ Ω := TauCeti.convexSection_subset
  have hS₀_bdd : Bornology.IsBounded S₀ := hΩ.isBounded.subset hS₀_sub
  have hx₀_S₀ : x₀ ∈ S₀ :=
    TauCeti.mem_convexSection_iff.mpr ⟨hx₀, by simp [hh₀_pos]⟩
  have hut_c : ContinuousOn ut (closure Ω) :=
    hu_c.sub (continuousOn_const.add
      ((innerSL ℝ (∇ u x₀)).continuous.continuousOn.comp
        (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))
  have hut_nn : ∀ x ∈ closure Ω, 0 ≤ ut x :=
    tangent_sub_nonneg_on_closure hΩ.isOpen hu_c hu_cd hu_conv hx₀
  have hut_conv_cl : ConvexOn ℝ (closure Ω) ut := by
    have hconv_u : ConvexOn ℝ (closure Ω) u := convexOn_closure_of_continuous hu_conv hu_c
    refine ⟨hΩ.convex.closure, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have hcv := hconv_u.2 ha hb hs ht hst
    have hsub : (s • a + t • b) - x₀ = s • (a - x₀) + t • (b - x₀) := by
      calc (s • a + t • b) - x₀ = (s • a + t • b) - (s + t) • x₀ := by rw [hst, one_smul]
        _ = s • (a - x₀) + t • (b - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [ut, hsub, inner_add_right, real_inner_smul_right, smul_eq_mul] at hcv ⊢
    linear_combination hcv + u x₀ * hst
  -- 1. Linear upper bound `-ρ z ≤ g_max * ℓ z` on `closure Ω`.
  have hρ_le_gℓ : ∀ z ∈ closure Ω, 0 ≤ -ρ z ∧ -ρ z ≤ g_max * ℓ z := fun z hz ↦ by
    refine ⟨neg_nonneg.mpr (hρ_le0 z hz), ?_⟩
    have hlin := hρ_lin p₀ (frontier_subset_closure hp₀_fr) z hz
    rw [hρp₀.1, zero_add] at hlin
    have hℓ_eq : ‖∇ ρ p₀‖ * ℓ z = -⟪∇ ρ p₀, z - p₀⟫_ℝ := by
      simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hgp₀_pos.ne', one_mul]
    have hℓ_nn : 0 ≤ ℓ z := by
      have h1 : 0 ≤ ‖∇ ρ p₀‖ * ℓ z := by linarith [hρ_le0 z hz]
      exact nonneg_of_mul_nonneg_right h1 hgp₀_pos
    calc -ρ z ≤ -⟪∇ ρ p₀, z - p₀⟫_ℝ := by linarith
      _ = ‖∇ ρ p₀‖ * ℓ z := hℓ_eq.symm
      _ ≤ g_max * ℓ z := mul_le_mul_of_nonneg_right hρp₀.2.2 hℓ_nn
  -- 2. Chord balance on `S₀` gives `-ρ z ≤ C₄ * (-ρ x₀)` on `closure S₀`.
  have hbal : ∀ z ∈ S₀, x₀ + t₀ • (x₀ - z) ∈ S₀ := by
    classical
    set v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ut w - h₀
    have hv₀_cd : ContDiffOn ℝ 2 v₀ S₀ := by
      have heq : v₀ = fun w ↦ u w - (⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h₀)) := by
        ext w; simp only [v₀, ut, inner_sub_right]; ring
      rw [heq]
      have haff : ContDiff ℝ 2 (fun w ↦ ⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h₀)) :=
        ((innerSL ℝ (∇ u x₀)).contDiff.of_le le_top).add contDiff_const
      exact (hu_cd.mono hS₀_sub).sub haff.contDiffOn
    have hv₀_conv : ConvexOn ℝ S₀ v₀ :=
      (hut_conv_cl.subset (hS₀_sub.trans subset_closure) (TauCeti.convex_convexSection hu_conv)).add
        (convexOn_const (-h₀) (TauCeti.convex_convexSection hu_conv))
    have hv₀_c : ContinuousOn v₀ (closure S₀) :=
      (hut_c.mono (closure_mono hS₀_sub)).sub continuousOn_const
    have hv₀_fr : ∀ z ∈ frontier S₀, v₀ z = 0 := fun z hz ↦ sub_eq_zero.mpr (hmax_fr z hz)
    have hv₀_det : ∀ x ∈ S₀, lam ≤ mongeAmpereDet v₀ x ∧ mongeAmpereDet v₀ x ≤ Lam := fun x hx ↦ by
      have heq : v₀ = fun w ↦ u w - (⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h₀)) := by
        ext w; simp only [v₀, ut, inner_sub_right]; ring
      rw [heq, mongeAmpereDet_sub_affine hΩ.isOpen hu_cd _ _ (hS₀_sub hx)]
      exact hdet x (hS₀_sub hx)
    obtain ⟨hMA_lo, hMA_hi⟩ := ln_maMeas_bds_of_det_bds hS₀_open hv₀_cd hv₀_conv
      hlam.le hLam.le hv₀_det
    have hMA_hi_S₀ : TauCeti.mongeAmpereMeasure volume
        (fun w ↦ if w ∈ S₀ then (v₀ w : EReal) else ⊤) S₀ ≤ Lam.toNNReal * volume S₀ := by
      simpa [Measure.restrict_apply_self] using Measure.le_iff'.1 hMA_hi S₀
    have hlt : (C_eng : ℝ) * (Lam.toNNReal : ℝ) * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀ <
        (lam.toNNReal : ℝ) * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Real.coe_toNNReal Lam hLam.le, Real.coe_toNNReal lam hlam.le]
      have hpow : 0 < h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos hh₀_pos _
      have h1 : (C_eng : ℝ) * Lam * t₀ < lam := by
        have hsimp : (C_eng : ℝ) * Lam * t₀ =
            ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam := by
          simp only [t₀]; field_simp [hLam.ne', (show (C_eng : ℝ) + 1 ≠ 0 by positivity)]
        rw [hsimp]
        have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [C_eng.coe_nonneg]
        nlinarith
      calc (C_eng : ℝ) * Lam * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀
          = ((C_eng : ℝ) * Lam * t₀) * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by ring
        _ < lam * h₀ ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
            mul_lt_mul_of_pos_right h1 hpow
    intro z hz
    exact hC_eng S₀ v₀ lam.toNNReal Lam.toNNReal h₀ h₀ hS₀_open hS₀_bdd hv₀_conv hv₀_c hv₀_fr
      (fun w hw ↦ by linarith [hut_nn w (subset_closure (hS₀_sub hw))])
      hMA_lo hMA_hi_S₀ x₀ hx₀_S₀ hh₀_pos.le (by simp [v₀, ut]) z hz t₀ ht₀_pos.le hlt
  have hρ_S₀_le : ∀ z ∈ closure S₀, -ρ z ≤ C₄ * (-ρ x₀) := by
    have hopen : ∀ z ∈ S₀, -ρ z ≤ C₄ * (-ρ x₀) := fun z hz ↦ by
      set z' := x₀ + t₀ • (x₀ - z)
      have hz' : z' ∈ S₀ := hbal z hz
      have hcomb : x₀ = (t₀ / (1 + t₀)) • z + (1 / (1 + t₀)) • z' := by
        have h1 : (1 + t₀ : ℝ) ≠ 0 := by positivity
        simp only [z', smul_add, smul_sub, smul_smul]
        calc x₀ = ((1 / (1 + t₀)) * (1 + t₀)) • x₀ := by
              rw [one_div_mul_cancel h1, one_smul]
          _ = (1 / (1 + t₀)) • x₀ + (1 / (1 + t₀) * t₀) • x₀ := by
              rw [mul_add, mul_one, add_smul]
          _ = (t₀ / (1 + t₀)) • z + ((1 / (1 + t₀)) • x₀ +
                ((1 / (1 + t₀) * t₀) • x₀ - (1 / (1 + t₀) * t₀) • z)) := by
              rw [show t₀ / (1 + t₀) = 1 / (1 + t₀) * t₀ by ring]; abel
      have hcv := hρ_conv.2 (subset_closure (hS₀_sub hz)) (subset_closure (hS₀_sub hz'))
        (show (0 : ℝ) ≤ t₀ / (1 + t₀) by positivity)
        (show (0 : ℝ) ≤ 1 / (1 + t₀) by positivity)
        (by field_simp [show (1 + t₀ : ℝ) ≠ 0 by positivity]; ring)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have hz'_le : ρ z' ≤ 0 := hρ_le0 z' (subset_closure (hS₀_sub hz'))
      have h1 : (t₀ / (1 + t₀)) * (-ρ z) ≤ -ρ x₀ := by
        have hnp := mul_nonpos_of_nonneg_of_nonpos
          (show (0 : ℝ) ≤ 1 / (1 + t₀) by positivity) hz'_le
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hC₄_pos.le
      have hcancel : C₄ * (t₀ / (1 + t₀)) = 1 := by
        simp only [C₄]; field_simp [ht₀_pos.ne', (show (1 + t₀ : ℝ) ≠ 0 by positivity)]
      rw [← mul_assoc, hcancel, one_mul] at h2
      exact h2
    intro z hz
    obtain ⟨sz, hsz_mem, hsz_lim⟩ := mem_closure_iff_seq_limit.mp hz
    have hρ_cont : ContinuousOn (fun w ↦ -ρ w) (closure Ω) :=
      (hρ2.continuousOn.mono hclW).neg
    have hlim := (hρ_cont.continuousWithinAt (closure_mono hS₀_sub hz)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsz_lim
        (Eventually.of_forall fun k ↦ subset_closure (hS₀_sub (hsz_mem k))))
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hopen (sz k) (hsz_mem k))
  -- 3. `p₀ ∈ closure S₀`, midpoint convexity gives `‖x₀ - p₀‖ ≤ C₅ * √(-ρ x₀)`.
  have hseg_S₀ : ∀ s ∈ Ico (0 : ℝ) 1, (1 - s) • x₀ + s • p₀ ∈ S₀ := fun s hs ↦ by
    have hmemΩ : (1 - s) • x₀ + s • p₀ ∈ Ω := by
      have hmem := hΩ.convex.combo_closure_interior_mem_interior
        (frontier_subset_closure hp₀_fr) (hΩ.isOpen.interior_eq.symm ▸ hx₀)
        hs.1 (show (0 : ℝ) < 1 - s by linarith [hs.2]) (by ring)
      rw [hΩ.isOpen.interior_eq, add_comm] at hmem
      exact hmem
    have hcv := hut_conv_cl.2 (subset_closure hx₀) (frontier_subset_closure hp₀_fr)
      (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
    have hut0 : ut x₀ = 0 := by simp [ut]
    rw [hut0, hp₀_eq, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
    refine TauCeti.mem_convexSection_iff.mpr ⟨hmemΩ, ?_⟩
    have hlt : ut ((1 - s) • x₀ + s • p₀) < h₀ := lt_of_le_of_lt hcv (by nlinarith [hs.2])
    simp only [innerₗ_apply_apply, ut] at hlt ⊢
    linarith
  have hmid_mem : ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • p₀) ∈ S₀ := by
    have := hseg_S₀ (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at this; exact this
  set d₀ : ℝ := -ρ x₀
  have hd₀_pos : 0 < d₀ := neg_pos.mpr ((hmem_ρ x₀ (hclW (subset_closure hx₀))).mp hx₀)
  have hdist_le : ‖x₀ - p₀‖ ≤ C₅ * Real.sqrt d₀ := by
    set mid := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • p₀
    have hmid_cl : mid ∈ closure Ω := subset_closure (hS₀_sub hmid_mem)
    have hq1 := hquad_ρ mid hmid_cl x₀ (subset_closure hx₀)
    have hq2 := hquad_ρ mid hmid_cl p₀ (frontier_subset_closure hp₀_fr)
    have hdiff1 : x₀ - mid = (1 / 2 : ℝ) • (x₀ - p₀) := by
      simp only [mid, smul_sub]; module
    have hdiff2 : p₀ - mid = -((1 / 2 : ℝ) • (x₀ - p₀)) := by
      simp only [mid, smul_sub]; module
    have hadd_in : ⟪∇ ρ mid, x₀ - mid⟫_ℝ + ⟪∇ ρ mid, p₀ - mid⟫_ℝ = 0 := by
      rw [hdiff1, hdiff2, inner_neg_right, add_neg_cancel]
    have hnorm1 : ‖x₀ - mid‖ ^ 2 = (1 / 4) * ‖x₀ - p₀‖ ^ 2 := by
      rw [hdiff1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
    have hnorm2 : ‖p₀ - mid‖ ^ 2 = (1 / 4) * ‖x₀ - p₀‖ ^ 2 := by
      rw [hdiff2, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
    have hmid_bd : -ρ mid ≤ C₄ * d₀ := hρ_S₀_le mid (subset_closure hmid_mem)
    have hsq : ‖x₀ - p₀‖ ^ 2 ≤ (8 * C₄ / c_ρ) * d₀ := by
      have hsum : 2 * ρ mid + (c_ρ / 4) * ‖x₀ - p₀‖ ^ 2 ≤ ρ x₀ + ρ p₀ := by
        rw [hnorm1] at hq1
        rw [hnorm2] at hq2
        linarith
      rw [hρp₀.1, add_zero] at hsum
      have h1 : (c_ρ / 4) * ‖x₀ - p₀‖ ^ 2 ≤ 2 * (C₄ * d₀) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / c_ρ by positivity)
      rwa [show 4 / c_ρ * (c_ρ / 4 * ‖x₀ - p₀‖ ^ 2) = ‖x₀ - p₀‖ ^ 2 by field_simp [hc_ρ.ne'],
        show 4 / c_ρ * (2 * (C₄ * d₀)) = (8 * C₄ / c_ρ) * d₀ by field_simp [hc_ρ.ne']; ring] at h2
    rw [← Real.sqrt_sq (norm_nonneg (x₀ - p₀)),
      ← Real.sqrt_mul (show 0 ≤ 8 * C₄ / c_ρ by positivity)]
    exact Real.sqrt_le_sqrt hsq
  -- 4. Taylor upper bound at `p₀` gives `ℓ x₀ ≤ C₆ * d₀`.
  have hℓx₀_le : ℓ x₀ ≤ C₆ * d₀ := by
    have hseg_cl : segment ℝ p₀ x₀ ⊆ closure Ω :=
      hΩ.convex.closure.segment_subset (frontier_subset_closure hp₀_fr) (subset_closure hx₀)
    have hup := second_order_upper_bound_on_segment hWo hρ2 hC_ρ.le (hseg_cl.trans hclW)
      (fun z hz ↦ (hgrad_ρ z (hseg_cl hz)).2)
    rw [hρp₀.1, zero_add] at hup
    have hℓ_eq : ‖∇ ρ p₀‖ * ℓ x₀ = -⟪∇ ρ p₀, x₀ - p₀⟫_ℝ := by
      simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hgp₀_pos.ne', one_mul]
    have hsq : ‖x₀ - p₀‖ ^ 2 ≤ (8 * C₄ / c_ρ) * d₀ := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd₀_pos.le] at h1
      exact h1
    have hmul : g_min * ℓ x₀ ≤ (1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) * d₀ := by
      have hℓ_nn : 0 ≤ ℓ x₀ := by
        have := (hρ_le_gℓ x₀ (subset_closure hx₀)).2
        exact nonneg_of_mul_nonneg_right (hd₀_pos.le.trans this) hg_max
      have h1 : g_min * ℓ x₀ ≤ ‖∇ ρ p₀‖ * ℓ x₀ := mul_le_mul_of_nonneg_right hρp₀.2.1 hℓ_nn
      nlinarith
    rw [show C₆ * d₀ = ((1 + (C_ρ / 2) * (8 * C₄ / c_ρ)) * d₀) / g_min by simp only [C₆]; ring,
      le_div_iff₀' hg_min]
    exact hmul
  -- 5. For `τ ∈ (0, 1)`, strictly interior section `S_τ` has `q_τ ∈ frontier S_τ` on `[x₀, p₀]`.
  refine ⟨p₀, hp₀_fr, hp₀_eq, hρ_le_gℓ, hρ_S₀_le, hdist_le, hℓx₀_le, fun τ hτ ↦ ?_⟩
  have h1mτ_pos : 0 < 1 - τ := by linarith [hτ.2]
  have hlt_h₀ : (1 - τ) * h₀ < h₀ := by nlinarith [hτ.1]
  refine ⟨hsub_cl ((1 - τ) * h₀) (mul_pos h1mτ_pos hh₀_pos) hlt_h₀, ?_⟩
  set Sτ := TauCeti.convexSection Ω u x₀
    (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) ((1 - τ) * h₀)
  have hSτ_open : IsOpen Sτ :=
    TauCeti.isOpen_convexSection hΩ.isOpen (hu_c.mono subset_closure)
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)).continuous_of_finiteDimensional
  set ray : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (1 - s) • x₀ + s • p₀
  set A : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ray s ∈ Sτ}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩,
    TauCeti.mem_convexSection_iff.mpr ⟨by simpa [ray] using hx₀, by
      simpa [ray] using mul_pos h1mτ_pos hh₀_pos⟩⟩
  have hA_bdd : BddAbove A := ⟨1, fun s hs ↦ hs.1.2⟩
  set sτ : ℝ := sSup A
  have hsτ_ge : 1 - τ ≤ sτ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set s' : ℝ := max 0 (1 - τ - ε / 2)
    have hs'_lt : s' < 1 - τ := max_lt h1mτ_pos (by linarith)
    have hs'_memΩ : ray s' ∈ Ω :=
      hS₀_sub (hseg_S₀ s' ⟨le_max_left _ _, hs'_lt.trans (by linarith [hτ.1])⟩)
    have hcv := hut_conv_cl.2 (subset_closure hx₀) (frontier_subset_closure hp₀_fr)
      (show (0 : ℝ) ≤ 1 - s' by linarith [hs'_lt, hτ.1]) (le_max_left _ _) (by ring)
    have hut0 : ut x₀ = 0 := by simp [ut]
    rw [hut0, hp₀_eq, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
    have hs'_in : s' ∈ A := by
      refine ⟨⟨le_max_left _ _, (hs'_lt.trans (by linarith [hτ.1])).le⟩,
        TauCeti.mem_convexSection_iff.mpr ⟨hs'_memΩ, ?_⟩⟩
      have hlt : ut (ray s') < (1 - τ) * h₀ := lt_of_le_of_lt hcv (by nlinarith)
      simp only [innerₗ_apply_apply, ut] at hlt ⊢
      linarith
    have hle := le_csSup hA_bdd hs'_in
    have hgt : 1 - τ < s' + ε := by linarith [le_max_right (0 : ℝ) (1 - τ - ε / 2)]
    linarith
  have hsτ_le1 : sτ ≤ 1 := csSup_le hA_ne fun s hs ↦ hs.1.2
  have hsτ_fr : ray sτ ∈ frontier Sτ := by
    have hcl : ray sτ ∈ closure Sτ := by
      have hcont_ray : Continuous ray := by
        simp only [ray]; fun_prop
      have hmem_clA : sτ ∈ closure A := csSup_mem_closure hA_ne hA_bdd
      have himg : ray '' A ⊆ Sτ := by rintro _ ⟨s, hs, rfl⟩; exact hs.2
      exact closure_mono himg ((image_closure_subset_closure_image hcont_ray) ⟨sτ, hmem_clA, rfl⟩)
    have hnot : ray sτ ∉ Sτ := by
      intro hmem
      have hsτ_lt1 : sτ < 1 := by
        rcases eq_or_lt_of_le hsτ_le1 with h1 | hlt
        · rw [h1] at hmem
          have hp₀_in : p₀ ∈ Ω := by
            have := TauCeti.convexSection_subset hmem
            simpa [ray] using this
          exact (hp₀_fr.2 (hΩ.isOpen.interior_eq.symm ▸ hp₀_in)).elim
        · exact hlt
      have hcont_ray : Continuous ray := by simp only [ray]; fun_prop
      obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp (hSτ_open.preimage hcont_ray) sτ hmem
      set s_next := min 1 (sτ + δ' / 2)
      have hs_next_in : s_next ∈ A := by
        have hsn_nn : 0 ≤ s_next :=
          le_min (by norm_num) (by linarith [hsτ_ge, h1mτ_pos])
        have hsn_lt : sτ < s_next := lt_min hsτ_lt1 (by linarith)
        have hsn_le : s_next ≤ sτ + δ' / 2 := min_le_right _ _
        refine ⟨⟨hsn_nn, min_le_left _ _⟩, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hle := le_csSup hA_bdd hs_next_in
      have hlt_next : sτ < s_next := lt_min hsτ_lt1 (by linarith)
      linarith
    exact ⟨hcl, by rwa [hSτ_open.interior_eq]⟩
  refine ⟨ray sτ, hsτ_fr, ?_⟩
  have hℓ_ray : ℓ (ray sτ) = (1 - sτ) * ℓ x₀ := by
    have hsub : ray sτ - p₀ = (1 - sτ) • (x₀ - p₀) := by
      simp only [ray, sub_smul, one_smul, smul_sub]; abel
    simp only [ℓ, hsub, real_inner_smul_right]
  change ℓ (ray sτ) ≤ τ * ℓ x₀
  rw [hℓ_ray]
  have hℓx₀_nn : 0 ≤ ℓ x₀ := by
    have := (hρ_le_gℓ x₀ (subset_closure hx₀)).2
    exact nonneg_of_mul_nonneg_right (hd₀_pos.le.trans this) hg_max
  exact mul_le_mul_of_nonneg_right (by linarith) hℓx₀_nn

end HeightBounds

end TauCeti.PDE
