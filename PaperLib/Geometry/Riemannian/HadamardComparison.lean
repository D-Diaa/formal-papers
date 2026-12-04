/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.CATSpace
public import PaperLib.Geometry.Metric.ComparisonAngle.Basic
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.HadamardSpaceForm

import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw
import PaperLib.Geometry.Metric.CATNegOne
import PaperLib.Geometry.Riemannian.HessianComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization

/-!
# Comparison Geometry on Hadamard Manifolds: CAT(κ), Alexandrov Angles, and Negative Curvature

This module establishes metric `CAT(κ)` comparison (`κ ≤ 0`) on Hadamard manifolds,
the Riemannian–Alexandrov angle identification on smooth Riemannian manifolds, and hyperbolic
triangle/angle-sum bounds under standard Lean axioms, building on
`PaperLib.Geometry.Riemannian.CartanHadamard`:

1. **Riemannian `CAT(κ)` comparison (`κ ≤ 0`)**:
   `isCATSpace_of_sectionalCurvature_le`.
2. **Riemannian tangent angle equals metric Alexandrov angle**:
   `hasAlexandrovAngle_riemannianExp`, `alexandrovAngle_riemannianExp_eq_arccos`,
   `hasAlexandrovAngle_log`, `alexandrovAngle_log_eq_arccos`,
   `alexandrovAngle_log_eq_pi_div_two_iff`, `alexandrovAngle_log_le_pi_div_two_iff`.
3. **Hyperbolic triangle comparison and negative-curvature angle sum**:
   `alexandrovAngle_le_hypComparisonAngle_scaled`, `cosh_mul_cosh_le_of_inner_le_zero`,
   `riemannian_angle_sum_lt_pi`, `not_two_angles_ge_pi_div_two_of_sectionalCurvature_lt_zero`,
   `not_two_right_angles_in_triangle`.
4. **Concrete witnesses**:
   `euclideanPlane_catZero_witness`, `hyperbolicPlane_hadamardComparison_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace

namespace Geometry.Riemannian

/-! ### 1. One-dimensional second-order comparison helpers -/

section OneDimComparison

private lemma sub_nonpos_of_endpoints_zero_of_deriv2_gt {f g g1 g2 : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hg_cont : Continuous g)
    (h0 : f 0 - g 0 = 0) (h1 : f 1 - g 1 = 0)
    (hf_d1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f t) t)
    (hg_d1 : ∀ t : ℝ, HasDerivAt g (g1 t) t)
    (hf_d2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ f2 : ℝ, HasDerivAt (deriv f) f2 t ∧
      (0 < f t - g t → g2 t < f2))
    (hg_d2 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ g t := by
  let h : ℝ → ℝ := fun u ↦ f u - g u
  have hh_cont : ContinuousOn h (Icc 0 1) := hf_cont.sub hg_cont.continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hh_cont
  have ht₀_le : h t₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun he ↦ by
      change h 0 = 0 at h0; rw [← he, h0] at hpos; exact lt_irrefl 0 hpos
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun he ↦ by
      change h 1 = 0 at h1; rw [he, h1] at hpos; exact lt_irrefl 0 hpos
    have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht₀_pos, ht₀_lt⟩
    have hderiv2_nonpos := TauCeti.deriv_deriv_nonpos_of_isLocalMax
      (hh_cont.continuousAt (Icc_mem_nhds ht₀_pos ht₀_lt))
      (hmax.isLocalMax (Icc_mem_nhds ht₀_pos ht₀_lt))
    obtain ⟨f2, hf2, hgt⟩ := hf_d2 t₀ ht₀_Ioo
    have hderiv_ev : deriv h =ᶠ[𝓝 t₀] fun u ↦ deriv f u - g1 u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_Ioo] with u hu
      exact ((hf_d1 u hu).sub (hg_d1 u)).deriv
    have hderiv2 := (hf2.sub (hg_d2 t₀)).congr_of_eventuallyEq hderiv_ev
    rw [hderiv2.deriv] at hderiv2_nonpos; linarith [hgt hpos]
  exact sub_nonpos.mp ((hmax ht).trans ht₀_le)

private theorem two_mul_cosh_half_mul_le_of_deriv_deriv_ge {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_d1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f t) t)
    (hf_d2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ f2 : ℝ, HasDerivAt (deriv f) f2 t ∧ c ^ 2 * f t ≤ f2) :
    2 * Real.cosh (c / 2) * f (1 / 2) ≤ f 0 + f 1 := by
  let S : ℝ := Real.sinh c
  have hsc_ne : S ≠ 0 := (Real.sinh_pos_iff.mpr hc).ne'
  let g : ℝ → ℝ := fun t ↦ (Real.sinh ((1 - t) * c) * f 0 + Real.sinh (t * c) * f 1) / S
  let g1 : ℝ → ℝ :=
    fun t ↦ (-c * Real.cosh ((1 - t) * c) * f 0 + c * Real.cosh (t * c) * f 1) / S
  have hg_d1 (u : ℝ) : HasDerivAt g (g1 u) u := by
    have ha := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).mul_const c).sinh
    have hb := ((hasDerivAt_id' u).mul_const c).sinh
    convert ((ha.mul_const (f 0)).add (hb.mul_const (f 1))).div_const S using 1
    dsimp only [g1]; ring
  have hg_d2 (u : ℝ) : HasDerivAt g1 (c ^ 2 * g u) u := by
    have ha := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).mul_const c).cosh
    have hb := ((hasDerivAt_id' u).mul_const c).cosh
    convert (((ha.const_mul (-c)).mul_const (f 0)).add
      ((hb.const_mul c).mul_const (f 1))).div_const S using 1
    dsimp only [g]; ring
  have hhalf := sub_nonpos_of_endpoints_zero_of_deriv2_gt hf_cont (by fun_prop)
    (by simp [g, S, hsc_ne]) (by simp [g, S, hsc_ne]) hf_d1 hg_d1
    (fun s hs ↦ let ⟨f2, hf2, hle⟩ := hf_d2 s hs
      ⟨f2, hf2, fun hgt ↦ by nlinarith [sq_pos_of_pos hc]⟩)
    hg_d2 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  have hmid : g (1 / 2) = (f 0 + f 1) / (2 * Real.cosh (c / 2)) := by
    dsimp only [g, S]
    rw [show (1 - (1 / 2 : ℝ)) * c = c / 2 by ring, show (1 / 2 : ℝ) * c = c / 2 by ring,
      show Real.sinh c = 2 * Real.sinh (c / 2) * Real.cosh (c / 2) by
        rw [← Real.sinh_two_mul (c / 2)]; congr 1; ring]
    field_simp [(Real.sinh_pos_iff.mpr (half_pos hc)).ne', (Real.cosh_pos (c / 2)).ne']
  rw [hmid, le_div_iff₀ (by positivity)] at hhalf; linarith

end OneDimComparison

private lemma norm_eq_of_totalSpace_mk_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {q₁ q₂ : M} {ξ₁ : TangentSpace I q₁} {ξ₂ : TangentSpace I q₂}
    (heq : TotalSpace.mk' E q₁ ξ₁ = TotalSpace.mk' E q₂ ξ₂) : ‖ξ₁‖ = ‖ξ₂‖ := by
  obtain ⟨hq, hξ⟩ := (TotalSpace.mk.injEq _ _ _ _).mp heq; subst hq; rw [eq_of_heq hξ]

/-! ### 2. Riemannian CAT(κ) comparison (`κ ≤ 0`) -/

section CATComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

private theorem radialPotential_comp_ode_bounds [Manifold.IsHadamardManifold I M]
    {b : ℝ} (hb : b ≤ 0)
    (hK : ∀ (p : M) (u w : TangentSpace I p), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        p u w ≤ b) (z x y : M) :
    let f : ℝ → ℝ := fun t ↦ TauCeti.Manifold.radialPotentialOnNormalBall I M b z
      (dist z x + dist x y + 1)
      (TauCeti.Manifold.riemannianExp I M x (t • Manifold.hadamardLog I x y))
    (∀ t ∈ Icc (0 : ℝ) 1, f t =
      TauCeti.radialDistancePotential b
        (dist z (TauCeti.Manifold.riemannianExp I M x (t • Manifold.hadamardLog I x y)))) ∧
      ContinuousOn f (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∃ f2 : ℝ, HasDerivAt (deriv f) f2 t ∧
        TauCeti.radialDistancePotentialSecondDeriv b
          (dist z (TauCeti.Manifold.riemannianExp I M x (t • Manifold.hadamardLog I x y))) *
          dist x y ^ 2 ≤ f2) := by
  intro f
  let R : ℝ := dist z x + dist x y + 1
  let η : ℝ → M := fun t ↦ TauCeti.Manifold.riemannianExp I M x (t • Manifold.hadamardLog I x y)
  have hR_pos : 0 < R := by positivity
  have hU := (Manifold.isNormalDomain_univ I z).ball (Set.subset_univ _) hR_pos
  have hr := TauCeti.InRadialComparisonDomain.of_nonpos hb hR_pos
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ Metric.ball z R := fun t ht ↦ by
    have hdx : dist x (η t) ≤ dist x y := by
      have h1 : dist x (η t) = ‖t • Manifold.hadamardLog I x y‖ := by
        simpa [η, Manifold.hadamardLog_riemannianExp] using
          (Manifold.norm_hadamardLog I x (η t)).symm
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, Manifold.norm_hadamardLog]
      nlinarith [ht.2, dist_nonneg (x := x) (y := y)]
    rw [Metric.mem_ball]; linarith [dist_triangle (η t) x z, dist_comm (η t) x, dist_comm x z]
  have hη_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ η :=
    (contMDiff_riemannianExp_of_complete x).comp (contDiff_id.smul contDiff_const).contMDiff
  have hf_sm : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f t := fun t ht ↦
    ((TauCeti.Manifold.contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hball t ht))).comp t (hη_sm t)
  refine ⟨fun t ht ↦ TauCeti.Manifold.radialPotentialOnNormalBall_eq_radialDistancePotential hU
      (hball t ht), fun t ht ↦ (hf_sm t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ ((contMDiffAt_iff_contDiffAt.mp
      (hf_sm t (Ioo_subset_Icc_self ht))).differentiableAt (by simp)).hasDerivAt, fun t ht ↦ ?_⟩
  have hη_curve := isGeodesicCurve_riemannianExp x (Manifold.hadamardLog I x y)
  have hshift := ((TauCeti.Manifold.isGeodesicCurveOn_univ.mpr hη_curve).mono
    (uniqueDiffOn_Ioo 0 1) (Set.subset_univ _)).isGeodesicCurveOnFrom_comp_add_const ht
  have hnhds : Ioo (0 - t) (1 - t) ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2
      (TauCeti.Manifold.radialPotentialOnNormalBall I M b z R) (η t) :=
    ((TauCeti.Manifold.contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hball t (Ioo_subset_Icc_self ht)))).of_le (by simp)
  have hη0 : (η ∘ fun u : ℝ ↦ u + t) 0 = η t := by simp
  have h2_shift := TauCeti.Manifold.hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf_c2 hnhds
    hshift.isGeodesicCurveOn hη0
  set w : TangentSpace I (η t) := hη0 ▸ TauCeti.Manifold.curveVelocity I (η ∘ fun u ↦ u + t) 0
  have h2_at_t : HasDerivAt (deriv f) (TauCeti.Manifold.hessian I
      (TauCeti.Manifold.radialPotentialOnNormalBall I M b z R) (η t) w w) t := by
    have h2_shift' : HasDerivAt (fun u : ℝ ↦ deriv f (u + t)) (TauCeti.Manifold.hessian I
        (TauCeti.Manifold.radialPotentialOnNormalBall I M b z R) (η t) w w) (t - t) := by
      rw [sub_self, ← show deriv (fun u : ℝ ↦ f (u + t)) = fun u ↦ deriv f (u + t) from
        funext fun u ↦ deriv_comp_add_const f t u]
      exact h2_shift
    convert h2_shift'.comp (h := fun x : ℝ ↦ x - t) t ((hasDerivAt_id' t).sub_const t) using 1
    · ext s; simp [sub_add_cancel]
    · ring
  have hw_norm : ‖w‖ = dist x y := by
    have hvel_eq : TotalSpace.mk' E ((η ∘ fun u : ℝ ↦ u + t) 0)
        (TauCeti.Manifold.curveVelocity I (η ∘ fun u ↦ u + t) 0) =
        TotalSpace.mk' E (η t) (TauCeti.Manifold.curveVelocity I η t) := by
      have hi := hshift.initial_eq
      rwa [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds] at hi
    have h0_eq : TotalSpace.mk' E (η 0) (TauCeti.Manifold.curveVelocity I η 0) =
        TotalSpace.mk' E x (Manifold.hadamardLog I x y) :=
      TotalSpace.ext (by simp [η, TauCeti.Manifold.riemannianExp_zero]) (heq_of_eq
        (TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero x (Manifold.hadamardLog I x y)))
    have aux : ∀ {q₁ q₂ : M} (h : q₁ = q₂) (v : TangentSpace I q₁),
        ‖(h ▸ v : TangentSpace I q₂)‖ = ‖v‖ := by rintro q₁ _ rfl v; rfl
    rw [aux hη0 _, norm_eq_of_totalSpace_mk_eq hvel_eq, hη_curve.norm_curveVelocity_eq t 0,
      norm_eq_of_totalSpace_mk_eq h0_eq, Manifold.norm_hadamardLog]
  have hhess := TauCeti.Manifold.hessian_radialPotentialOnNormalBall_ge hU hr
    (fun _ _ _ _ _ hli ↦ hK _ _ _ hli) (hball t (Ioo_subset_Icc_self ht)) w
  rw [hw_norm] at hhess; exact ⟨_, h2_at_t, hhess⟩

/-- **Riemannian `CAT(κ)` comparison theorem**: for `κ ≤ 0`, every complete, simply connected,
smooth boundaryless Riemannian manifold with sectional curvature bounded above by `κ` is a
`CAT(κ)` space. Stated as a theorem rather than a global instance. -/
theorem isCATSpace_of_sectionalCurvature_le {κ : ℝ} (hκ : κ ≤ 0)
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ κ) : Metric.IsCATSpace κ M := by
  have hK0 : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0 := fun x u z hl ↦ (hK x u z hl).trans hκ
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK0
  let _ : TauCeti.IsCATZeroSpace M := Manifold.isCATZeroSpace_of_isHadamardManifold I M
  rcases hκ.eq_or_lt with rfl | hκ_lt
  · exact Metric.isCATSpace_zero_iff_isCATZeroSpace.mpr inferInstance
  · refine (Metric.isCATSpace_neg_iff_cosh_mul_dist_le hκ_lt).mpr ⟨inferInstance, ?_⟩
    intro x y m hx hy z
    set k : ℝ := Real.sqrt (-κ); have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hκ_lt)
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hxy0 | hxy
    · have hxm : x = m := dist_eq_zero.mp (by rw [hx, ← hxy0, zero_div])
      have hmy : m = y := dist_eq_zero.mp (by rw [hy, ← hxy0, zero_div])
      subst hxm; subst hmy; rw [← hxy0, zero_div, mul_zero, Real.cosh_zero, mul_one]; linarith
    · have hm_eq : m = TauCeti.Manifold.riemannianExp I M x
          ((1 / 2 : ℝ) • Manifold.hadamardLog I x y) := by
        have hcat := (Manifold.isGeodesicSegment_riemannianExp_hadamardLog I x y).dist_sq_le m
          (t := 1 / 2) ⟨by norm_num, by norm_num⟩
        rw [dist_comm m x, hx, hy] at hcat
        exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      obtain ⟨hf_eq, hf_cont, hf_d1, hf_d2⟩ := radialPotential_comp_ode_bounds hκ hK z x y
      let f : ℝ → ℝ := fun t ↦ TauCeti.Manifold.radialPotentialOnNormalBall I M κ z
        (dist z x + dist x y + 1)
        (TauCeti.Manifold.riemannianExp I M x (t • Manifold.hadamardLog I x y))
      have hf_d2' : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ f2 : ℝ,
          HasDerivAt (deriv f) f2 t ∧ (k * dist x y) ^ 2 * f t ≤ f2 := fun t ht ↦ by
        obtain ⟨f2, hf2, hle⟩ := hf_d2 t ht; refine ⟨f2, hf2, ?_⟩
        have hft := hf_eq t (Ioo_subset_Icc_self ht)
        dsimp only at hft
        dsimp only [f]
        rw [hft, TauCeti.radialDistancePotential_of_neg hκ_lt]
        rw [TauCeti.radialDistancePotentialSecondDeriv_of_neg hκ_lt] at hle
        rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hκ_lt).le]; nlinarith [hle]
      have hcosh := two_mul_cosh_half_mul_le_of_deriv_deriv_ge (mul_pos hk hxy) hf_cont hf_d1 hf_d2'
      have h0 := hf_eq 0 (left_mem_Icc.mpr zero_le_one)
      have h12 := hf_eq (1 / 2) ⟨by norm_num, by norm_num⟩
      have h1 := hf_eq 1 (right_mem_Icc.mpr zero_le_one)
      dsimp only at h0 h12 h1
      rw [h12, h0, h1] at hcosh
      simp only [TauCeti.radialDistancePotential_of_neg hκ_lt, zero_smul,
        TauCeti.Manifold.riemannianExp_zero, one_smul,
        Manifold.riemannianExp_hadamardLog, ← hm_eq] at hcosh
      rwa [show k * dist x y / 2 = k * (dist x y / 2) by ring] at hcosh

end CATComparison

/-! ### 3. Riemannian tangent angle equals metric Alexandrov angle -/

section RiemannianAngle

private lemma norm_smul_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ℝ} (hs : 0 < s) {u : V} (hu : ‖u‖ = 1) : ‖s • u‖ = s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu, mul_one]

private lemma norm_sq_add_smul_of_inner_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x y : V} (hxy : ⟪x, y⟫_ℝ = 0) (a : ℝ) :
    ‖a • x + y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hxy, hyx]; ring

private lemma norm_sq_smul_sub_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (s t : ℝ) :
    ‖t • v - s • u‖ ^ 2 = s ^ 2 + t ^ 2 - 2 * s * t * ⟪u, v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, hu, hv, real_inner_comm v u]
  ring

private lemma norm_sq_segment_smul_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (s t τ : ℝ) :
    ‖(1 - τ) • (s • u) + τ • (t • v)‖ ^ 2 * ‖t • v - s • u‖ ^ 2 -
        ⟪(1 - τ) • (s • u) + τ • (t • v), t • v - s • u⟫_ℝ ^ 2 =
      s ^ 2 * t ^ 2 * (1 - ⟪u, v⟫_ℝ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (t • v - s • u)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, hu, hv, real_inner_comm v u]
  ring

private lemma hasDerivAt_of_contDiffOn_Icc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → W} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt g (derivWithin g (Icc 0 1) τ) τ :=
  (((hg.differentiableOn one_ne_zero) τ (Ioo_subset_Icc_self hτ)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

private lemma tendsto_arccos_one_sub_mul (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.arccos ((1 - ε) * c)) (𝓝 0) (𝓝 (Real.arccos c)) := by
  have h : Tendsto (fun ε : ℝ ↦ (1 - ε) * c) (𝓝 (0 : ℝ)) (𝓝 ((1 - 0) * c)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const c
  rw [sub_zero, one_mul] at h; exact Real.continuous_arccos.continuousAt.tendsto.comp h

private lemma tendsto_fst_nhdsGT_zero :
    Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)

private lemma tendsto_snd_nhdsGT_zero :
    Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem exists_abs_inner_curvatureTensor_le (p : M) :
    ∃ M_R > 0, ∀ a b c d : TangentSpace I p,
      |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d| ≤
        M_R * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  let T₁ (a b : TangentSpace I p) :=
    ((leviCivitaConnection I M).curvatureTensor p a b).toContinuousLinearMap
  let T₃ : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ]
      TangentSpace I p →L[ℝ] TangentSpace I p :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ LinearMap.toContinuousLinearMap
          { toFun := T₁ a, map_add' := fun _ _ ↦ by ext c; simp [T₁],
            map_smul' := fun _ _ ↦ by ext c; simp [T₁] },
        map_add' := fun _ _ ↦ by ext b c; simp [T₁],
        map_smul' := fun _ _ ↦ by ext b c; simp [T₁] }
  refine ⟨‖T₃‖ + 1, by positivity, fun a b c d ↦ ?_⟩
  calc |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d|
      ≤ ‖T₃ a b c‖ * ‖d‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T₃ a b‖ * ‖c‖ * ‖d‖ := by gcongr; exact (T₃ a b).le_opNorm c
    _ ≤ ‖T₃ a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by gcongr; exact (T₃ a).le_opNorm b
    _ ≤ ‖T₃‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by gcongr; exact T₃.le_opNorm a
    _ ≤ (‖T₃‖ + 1) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
        nlinarith [show 0 ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ by positivity]

omit [IsRiemannianManifold I M] in
private theorem exists_abs_norm_sq_mfderiv_riemannianExp_sub_norm_sq_le (p : M) :
    ∃ r > 0, ∃ C > 0, Metric.ball (0 : TangentSpace I p) r ⊆ TauCeti.Manifold.expDomain I M p ∧
      ∀ z ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w : TangentSpace I p,
        |‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) z w‖ ^ 2 -
            ‖w‖ ^ 2| ≤ C * (‖z‖ ^ 2 * ‖w‖ ^ 2 - ⟪z, w⟫_ℝ ^ 2) := by
  obtain ⟨r, hr, C₀, hC₀, hdom, hexp⟩ :=
    TauCeti.Manifold.exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) p
  obtain ⟨M_R, hMR_pos, hMR⟩ := exists_abs_inner_curvatureTensor_le (I := I) p
  refine ⟨r, hr, M_R / 3 + C₀ * r, by positivity, hdom, fun z hz w ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [norm_eq_of_totalSpace_mk_eq (TotalSpace.ext (TauCeti.Manifold.riemannianExp_zero p)
      (heq_of_eq (TauCeti.Manifold.mfderiv_riemannianExp_apply_zero p w)))]; simp
  · let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) z
    have hzn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz0).ne'
    let a : ℝ := ⟪z, w⟫_ℝ / ‖z‖ ^ 2; let wp : TangentSpace I p := w - a • z
    have hzw : ⟪z, wp⟫_ℝ = 0 := by
      simp only [wp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, a]
      field_simp [hzn]; ring
    have hw_eq : w = a • z + wp := by simp [wp]
    have hzw_sq : ‖z‖ ^ 2 * ‖wp‖ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2 - ⟪z, w⟫_ℝ ^ 2 := by
      have hw_sq : ‖w‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 + ‖wp‖ ^ 2 := by
        rw [hw_eq, norm_sq_add_smul_of_inner_eq_zero hzw a]
      rw [hw_sq]; simp only [a]; field_simp [hzn]; ring
    have hLz_rad : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,
        TauCeti.Manifold.inner_mfderiv_riemannianExp_radial (hdom hz), real_inner_self_eq_norm_sq]
    have hLz_perp : ⟪L z, L wp⟫_ℝ = 0 := by
      rw [TauCeti.Manifold.inner_mfderiv_riemannianExp_radial (hdom hz), hzw]
    have hLw : L w = a • L z + L wp := (congrArg L hw_eq).trans
      ((L.map_add (a • z) wp).trans (congrArg (· + L wp) (L.map_smul a z)))
    have hdiff : ‖L w‖ ^ 2 - ‖w‖ ^ 2 = ‖L wp‖ ^ 2 - ‖wp‖ ^ 2 := by
      rw [hLw, norm_sq_add_smul_of_inner_eq_zero hLz_perp a, hLz_rad, hw_eq,
        norm_sq_add_smul_of_inner_eq_zero hzw a]; ring
    have he := hexp z hz wp wp
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    have hc := hMR wp z z wp
    have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    obtain ⟨h1, h2⟩ := abs_le.mp he; obtain ⟨h3, h4⟩ := abs_le.mp hc
    have hbound1 : |‖L wp‖ ^ 2 - ‖wp‖ ^ 2| ≤
        (M_R / 3) * (‖z‖ ^ 2 * ‖wp‖ ^ 2) + C₀ * ‖z‖ ^ 3 * ‖wp‖ ^ 2 := by
      rw [show (M_R / 3) * (‖z‖ ^ 2 * ‖wp‖ ^ 2) + C₀ * ‖z‖ ^ 3 * ‖wp‖ ^ 2 =
        C₀ * ‖z‖ ^ 3 * ‖wp‖ * ‖wp‖ + (1 / 3 : ℝ) * (M_R * ‖wp‖ * ‖z‖ * ‖z‖ * ‖wp‖) by ring]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnn : 0 ≤ C₀ * ‖z‖ ^ 2 * ‖wp‖ ^ 2 := by positivity
    have hC0z : C₀ * ‖z‖ ^ 3 * ‖wp‖ ^ 2 ≤ C₀ * r * (‖z‖ ^ 2 * ‖wp‖ ^ 2) := by nlinarith
    rw [hdiff, ← hzw_sq]; nlinarith [hbound1, hC0z]

private theorem inner_derivWithin_eq_zero_of_norm_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {θ : ℝ → V} (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
    (hunit : ∀ τ ∈ Icc (0 : ℝ) 1, ‖θ τ‖ = 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ⟪θ τ, derivWithin θ (Icc 0 1) τ⟫_ℝ = 0 := by
  have hdw := ((hθ.differentiableOn one_ne_zero) τ hτ).hasDerivWithinAt
  have heq := UniqueDiffWithinAt.eq_deriv (Icc 0 1) (uniqueDiffOn_Icc zero_lt_one τ hτ)
    (hdw.inner ℝ hdw) ((hasDerivWithinAt_const τ (Icc 0 1) (1 : ℝ)).congr
      (fun s hs ↦ by rw [real_inner_self_eq_norm_sq, hunit s hs, one_pow])
      (by rw [real_inner_self_eq_norm_sq, hunit τ hτ, one_pow]))
  linarith [heq, real_inner_comm (θ τ) (derivWithin θ (Icc 0 1) τ)]

private theorem arccos_inner_le_integral_norm_deriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {θ : ℝ → V} (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
    (hunit : ∀ τ ∈ Icc (0 : ℝ) 1, ‖θ τ‖ = 1) :
    Real.arccos ⟪θ 0, θ 1⟫_ℝ ≤ ∫ τ in (0 : ℝ)..1, ‖derivWithin θ (Icc 0 1) τ‖ := by
  let u := θ 0; let θ' := derivWithin θ (Icc 0 1)
  have hu : ‖u‖ = 1 := hunit 0 (left_mem_Icc.mpr zero_le_one)
  have hθ'_cont := hθ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint_norm : IntervalIntegrable (fun τ ↦ ‖θ' τ‖) MeasureTheory.volume 0 1 :=
    hθ'_cont.norm.intervalIntegrable_of_Icc zero_le_one
  have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) 1,
      Real.arccos ((1 - ε) * ⟪u, θ 1⟫_ℝ) - Real.arccos ((1 - ε) * ⟪u, u⟫_ℝ) ≤
        ∫ τ in (0 : ℝ)..1, ‖θ' τ‖ := fun ε hε ↦ by
    let a : ℝ := 1 - ε; have ha0 : 0 < a := sub_pos.mpr hε.2
    let φ : ℝ → ℝ := fun τ ↦ Real.arccos (a * ⟪u, θ τ⟫_ℝ)
    let φ' : ℝ → ℝ := fun τ ↦ -(a * ⟪u, θ' τ⟫_ℝ) / Real.sqrt (1 - (a * ⟪u, θ τ⟫_ℝ) ^ 2)
    have hinner_le : ∀ τ ∈ Icc (0 : ℝ) 1, |⟪u, θ τ⟫_ℝ| ≤ 1 := fun τ hτ ↦ by
      simpa only [hu, hunit τ hτ, mul_one] using abs_real_inner_le_norm u (θ τ)
    have hden_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < 1 - (a * ⟪u, θ τ⟫_ℝ) ^ 2 := fun τ hτ ↦ by
      have hab : |a * ⟪u, θ τ⟫_ℝ| ≤ a := by rw [abs_mul, abs_of_pos ha0]; nlinarith [hinner_le τ hτ]
      have hsq : (a * ⟪u, θ τ⟫_ℝ) ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      nlinarith [sq_nonneg a, sub_lt_self (1 : ℝ) hε.1]
    have hφ_cont : ContinuousOn φ (Icc 0 1) := Real.continuous_arccos.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.inner hθ.continuousOn))
    have hφ'_int : IntervalIntegrable φ' MeasureTheory.volume 0 1 :=
      ((ContinuousOn.neg (continuousOn_const.mul (continuousOn_const.inner hθ'_cont))).div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuousOn_const.mul
          (continuousOn_const.inner hθ.continuousOn)).pow 2)))
        fun τ hτ ↦ (Real.sqrt_pos.mpr (hden_pos τ hτ)).ne').intervalIntegrable_of_Icc zero_le_one
    have hφ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := fun τ hτ ↦ by
      have h1 : HasDerivAt (fun s ↦ a * ⟪u, θ s⟫_ℝ) (a * ⟪u, θ' τ⟫_ℝ) τ := by
        simpa only [inner_zero_left, add_zero] using
          ((hasDerivAt_const τ u).inner ℝ (hasDerivAt_of_contDiffOn_Icc hθ hτ)).const_mul a
      have hlt : |a * ⟪u, θ τ⟫_ℝ| < 1 := by
        rw [abs_mul, abs_of_pos ha0]
        nlinarith [hinner_le τ (Ioo_subset_Icc_self hτ), sub_lt_self (1 : ℝ) hε.1]
      convert (Real.hasDerivAt_arccos (fun he ↦ by rw [he, abs_neg, abs_one] at hlt; linarith)
        (fun he ↦ by rw [he, abs_one] at hlt; linarith)).comp τ h1 using 1
      · rfl
      · dsimp only [φ']; ring
    have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, φ' τ ≤ ‖θ' τ‖ := fun τ hτ ↦ by
      have hu_inner : ⟪u, θ' τ⟫_ℝ = ⟪u - ⟪u, θ τ⟫_ℝ • θ τ, θ' τ⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left]
        change _ = _ - _ * ⟪θ τ, derivWithin θ (Icc 0 1) τ⟫_ℝ
        rw [inner_derivWithin_eq_zero_of_norm_eq_one hθ hunit hτ, mul_zero, sub_zero]
      have hnorm_up : ‖u - ⟪u, θ τ⟫_ℝ • θ τ‖ = Real.sqrt (1 - ⟪u, θ τ⟫_ℝ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq (θ τ), hu, hunit τ hτ,
          real_inner_comm (θ τ) u]; congr 1; ring
      have hcs : |⟪u, θ' τ⟫_ℝ| ≤ Real.sqrt (1 - ⟪u, θ τ⟫_ℝ ^ 2) * ‖θ' τ‖ := by
        rw [hu_inner, ← hnorm_up]; exact abs_real_inner_le_norm _ _
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [hε.1]
      have hsq_le : Real.sqrt (1 - ⟪u, θ τ⟫_ℝ ^ 2) ≤ Real.sqrt (1 - (a * ⟪u, θ τ⟫_ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ⟪u, θ τ⟫_ℝ])
      have hsqrt_pos := Real.sqrt_pos.mpr (hden_pos τ hτ)
      have hnum : |-(a * ⟪u, θ' τ⟫_ℝ)| ≤ Real.sqrt (1 - (a * ⟪u, θ τ⟫_ℝ) ^ 2) * ‖θ' τ‖ := by
        rw [abs_neg, abs_mul, abs_of_pos ha0]
        calc a * |⟪u, θ' τ⟫_ℝ| ≤ 1 * |⟪u, θ' τ⟫_ℝ| := by gcongr; linarith [hε.1]
          _ ≤ Real.sqrt (1 - ⟪u, θ τ⟫_ℝ ^ 2) * ‖θ' τ‖ := by simpa only [one_mul] using hcs
          _ ≤ Real.sqrt (1 - (a * ⟪u, θ τ⟫_ℝ) ^ 2) * ‖θ' τ‖ := by gcongr
      exact (le_abs_self _).trans <| by
        simpa only [φ', abs_div, abs_of_pos hsqrt_pos] using
          (div_le_iff₀ hsqrt_pos).mpr (by linarith)
    calc Real.arccos ((1 - ε) * ⟪u, θ 1⟫_ℝ) - Real.arccos ((1 - ε) * ⟪u, u⟫_ℝ) = φ 1 - φ 0 := rfl
      _ = ∫ τ in (0 : ℝ)..1, φ' τ := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          zero_le_one hφ_cont hφ_deriv hφ'_int).symm
      _ ≤ ∫ τ in (0 : ℝ)..1, ‖θ' τ‖ :=
          intervalIntegral.integral_mono_on zero_le_one hφ'_int hint_norm hpt
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.arccos ((1 - ε) * ⟪u, θ 1⟫_ℝ) - Real.arccos ((1 - ε) * ⟪u, u⟫_ℝ))
      (𝓝[>] 0) (𝓝 (Real.arccos ⟪u, θ 1⟫_ℝ - 0)) := by
    have h2 := tendsto_arccos_one_sub_mul ⟪u, u⟫_ℝ
    rw [show Real.arccos ⟪u, u⟫_ℝ = 0 by
      rw [real_inner_self_eq_norm_sq, hu, one_pow, Real.arccos_one]] at h2
    exact ((tendsto_arccos_one_sub_mul ⟪u, θ 1⟫_ℝ).sub h2).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  simpa only [sub_zero] using le_of_tendsto htend
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using hε_bound ε hε)

private theorem dist_sq_riemannianExp_le (p : M) {u v : TangentSpace I p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r C : ℝ} (hC : 0 ≤ C)
    (hdom : Metric.ball (0 : TangentSpace I p) r ⊆ TauCeti.Manifold.expDomain I M p)
    (hexp : ∀ z ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w : TangentSpace I p,
      |‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) z w‖ ^ 2 -
          ‖w‖ ^ 2| ≤ C * (‖z‖ ^ 2 * ‖w‖ ^ 2 - ⟪z, w⟫_ℝ ^ 2))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hsr : s < r) (htr : t < r) :
    dist (TauCeti.Manifold.riemannianExp I M p (s • u))
        (TauCeti.Manifold.riemannianExp I M p (t • v)) ^ 2 ≤
      s ^ 2 + t ^ 2 - 2 * s * t * ⟪u, v⟫_ℝ + C * s ^ 2 * t ^ 2 := by
  let a : TangentSpace I p := s • u; let b : TangentSpace I p := t • v
  let w : TangentSpace I p := b - a
  have hseg : ∀ z ∈ segment ℝ a b, z ∈ Metric.ball (0 : TangentSpace I p) r := fun z hz ↦ by
    rw [segment_eq_image] at hz; obtain ⟨τ, hτ, rfl⟩ := hz; rw [Metric.mem_ball, dist_zero_right]
    calc ‖(1 - τ) • a + τ • b‖ ≤ ‖(1 - τ) • a‖ + ‖τ • b‖ := norm_add_le _ _
      _ = (1 - τ) * s + τ * t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.2),
            norm_smul_unit hs hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1,
            norm_smul_unit ht hv]
      _ < (1 - τ) * r + τ * r := by
          rcases eq_or_lt_of_le hτ.1 with rfl | _; · simpa using hsr
          · nlinarith [hτ.2, hsr, htr]
      _ = r := by ring
  let B2 : ℝ := ‖w‖ ^ 2 + C * s ^ 2 * t ^ 2; let B : ℝ := Real.sqrt B2
  have hed : edist (TauCeti.Manifold.riemannianExp I M p a)
      (TauCeti.Manifold.riemannianExp I M p b) ≤ ENNReal.ofReal B := by
    refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (fun z hz ↦ (TauCeti.Manifold.contMDiffAt_riemannianExp (hdom (hseg z hz))).of_le (by simp))
      fun z hz ↦ ?_
    have hz_ball := hseg z hz; rw [segment_eq_image] at hz; obtain ⟨τ, _, rfl⟩ := hz
    have horth := norm_sq_segment_smul_sub hu hv s t τ
    change ‖(1 - τ) • a + τ • b‖ ^ 2 * ‖w‖ ^ 2 - ⟪(1 - τ) • a + τ • b, w⟫_ℝ ^ 2 = _ at horth
    have h1_le : 1 - ⟪u, v⟫_ℝ ^ 2 ≤ 1 := by linarith [sq_nonneg ⟪u, v⟫_ℝ]
    have hexp_z := (abs_le.mp (hexp _ hz_ball w)).2; rw [horth] at hexp_z
    have hst_nn : 0 ≤ C * (s ^ 2 * t ^ 2) := by positivity
    have hst : C * (s ^ 2 * t ^ 2 * (1 - ⟪u, v⟫_ℝ ^ 2)) ≤ C * s ^ 2 * t ^ 2 := by nlinarith
    exact Real.le_sqrt_of_sq_le (by dsimp only [w, B2]; linarith)
  rw [edist_dist] at hed
  have hsq : dist (TauCeti.Manifold.riemannianExp I M p a)
      (TauCeti.Manifold.riemannianExp I M p b) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed) 2
  rw [Real.sq_sqrt (by positivity)] at hsq; dsimp only [B2, w, a, b] at hsq
  rwa [norm_sq_smul_sub_smul hu hv s t] at hsq

omit [IsRiemannianManifold I M] in
private theorem continuousOn_norm_mfderiv_riemannianExp_comp {p : M} {c : ℝ → TangentSpace I p}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hdom : MapsTo c (Icc 0 1) (TauCeti.Manifold.expDomain I M p)) :
    ContinuousOn (fun τ ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I
      (TauCeti.Manifold.riemannianExp I M p) (c τ) (derivWithin c (Icc 0 1) τ)‖) (Icc 0 1) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact ((TauCeti.Manifold.contMDiffOn_riemannianExp (I := I) (M := M) p)
    |>.continuousOn_norm_mfderiv_apply (by simp) (TauCeti.Manifold.isOpen_expDomain p)).comp
    (hc.continuousOn.prodMk (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
    fun τ hτ ↦ ⟨hdom hτ, mem_univ _⟩

omit [IsRiemannianManifold I M] in
private theorem pathELength_riemannianExp_comp_eq {p : M} {c : ℝ → TangentSpace I p}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hdom : MapsTo c (Icc 0 1) (TauCeti.Manifold.expDomain I M p)) :
    pathELength I (TauCeti.Manifold.riemannianExp I M p ∘ c) 0 1 =
      ENNReal.ofReal (∫ τ in (0 : ℝ)..1,
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) (c τ)
          (derivWithin c (Icc 0 1) τ)‖) := by
  let g : ℝ → ℝ := fun τ ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I
    (TauCeti.Manifold.riemannianExp I M p) (c τ) (derivWithin c (Icc 0 1) τ)‖
  calc pathELength I (TauCeti.Manifold.riemannianExp I M p ∘ c) 0 1
      = ∫⁻ t in Ioo (0 : ℝ) 1,
          ‖mfderiv 𝓘(ℝ, ℝ) I (TauCeti.Manifold.riemannianExp I M p ∘ c) t (1 : ℝ)‖ₑ :=
        pathELength_eq_lintegral_mfderiv_Ioo
    _ = ∫⁻ τ in Ioo (0 : ℝ) 1, ENNReal.ofReal (g τ) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [← TauCeti.Manifold.curveVelocity_apply,
            TauCeti.Manifold.curveVelocity_riemannianExp_comp
              (hasDerivAt_of_contDiffOn_Icc hc hτ) (hdom (Ioo_subset_Icc_self hτ)),
            ofReal_norm]; rfl
    _ = ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (g τ) :=
        MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc
    _ = ENNReal.ofReal (∫ τ in Ioc (0 : ℝ) 1, g τ) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((continuousOn_norm_mfderiv_riemannianExp_comp hc hdom).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self) (MeasureTheory.ae_of_all _ fun _ ↦ norm_nonneg _)).symm
    _ = ENNReal.ofReal (∫ τ in (0 : ℝ)..1, g τ) :=
        congrArg ENNReal.ofReal (intervalIntegral.integral_of_le zero_le_one).symm

omit [IsRiemannianManifold I M] in
private theorem le_integral_norm_mfderiv_riemannianExp (p : M) {u v : TangentSpace I p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r₂ C : ℝ}
    (hdom : Metric.ball (0 : TangentSpace I p) r₂ ⊆ TauCeti.Manifold.expDomain I M p)
    (hexp : ∀ z ∈ Metric.ball (0 : TangentSpace I p) r₂, ∀ w : TangentSpace I p,
      |‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) z w‖ ^ 2 -
          ‖w‖ ^ 2| ≤ C * (‖z‖ ^ 2 * ‖w‖ ^ 2 - ⟪z, w⟫_ℝ ^ 2))
    (hC : 0 < C) {s t R : ℝ} (hs : 0 < s) (ht : 0 < t) (hR2 : R < r₂)
    (hCR : C * R ^ 2 < 1 / 2) {c : ℝ → TangentSpace I p} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hc0 : c 0 = s • u) (hc1 : c 1 = t • v)
    (hc_ball : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ Metric.ball (0 : TangentSpace I p) R)
    (hzero : ∀ τ₀ ∈ Icc (0 : ℝ) 1, c τ₀ ≠ 0) :
    let α : ℝ := Real.sqrt (1 - C * R ^ 2)
    Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (α * Real.arccos ⟪u, v⟫_ℝ)) ≤
      ∫ τ in (0 : ℝ)..1, ‖mfderiv 𝓘(ℝ, TangentSpace I p) I
        (TauCeti.Manifold.riemannianExp I M p) (c τ) (derivWithin c (Icc 0 1) τ)‖ := by
  intro α
  set β : ℝ := Real.arccos ⟪u, v⟫_ℝ
  set B : ℝ := Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (α * β))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hst_nn : 0 ≤ s * t := mul_nonneg hs.le ht.le
  have hB_le_add : B ≤ s + t := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.neg_one_le_cos (α * β), hst_nn]⟩
  have hdom_c : MapsTo c (Icc 0 1) (TauCeti.Manifold.expDomain I M p) := fun τ hτ ↦
    hdom (Metric.ball_subset_ball hR2.le (hc_ball τ hτ))
  let c' := derivWithin c (Icc 0 1); let r_fn : ℝ → ℝ := fun τ ↦ ‖c τ‖
  let θ : ℝ → TangentSpace I p := fun τ ↦ (r_fn τ)⁻¹ • c τ
  let r' := derivWithin r_fn (Icc 0 1); let θ' := derivWithin θ (Icc 0 1)
  let φ : ℝ → ℝ := fun τ ↦ α * ∫ ξ in (0 : ℝ)..τ, ‖θ' ξ‖
  let q : ℝ → ℂ := fun τ ↦ (r_fn τ : ℂ) * Complex.exp (Complex.I * (φ τ : ℂ))
  let q' : ℝ → ℂ := fun τ ↦ ((r' τ : ℂ) + Complex.I *
    ((r_fn τ * (α * ‖θ' τ‖) : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ τ : ℂ))
  have hr_c1 : ContDiffOn ℝ 1 r_fn (Icc 0 1) := hc.norm ℝ hzero
  have hr_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r_fn τ := fun τ hτ ↦ norm_pos_iff.mpr (hzero τ hτ)
  have hθ_c1 : ContDiffOn ℝ 1 θ (Icc 0 1) :=
    (hr_c1.inv fun τ hτ ↦ (hr_pos τ hτ).ne').smul hc
  have hθ_unit : ∀ τ ∈ Icc (0 : ℝ) 1, ‖θ τ‖ = 1 := fun τ hτ ↦ by
    simp only [θ, r_fn, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr_pos τ hτ),
      inv_mul_cancel₀ (hr_pos τ hτ).ne']
  have hr0 : r_fn 0 = s := by simp only [r_fn, hc0, norm_smul_unit hs hu]
  have hr1_val : r_fn 1 = t := by simp only [r_fn, hc1, norm_smul_unit ht hv]
  have hθ0 : θ 0 = u := by simp [θ, hr0, hc0, smul_smul, inv_mul_cancel₀ hs.ne']
  have hθ1 : θ 1 = v := by simp [θ, hr1_val, hc1, smul_smul, inv_mul_cancel₀ ht.ne']
  have hr'_cont := hr_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hθ'_cont := hθ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hφ_cont : ContinuousOn φ (Icc 0 1) := continuousOn_const.mul <| by
    simpa [Set.uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval
      ((hθ'_cont.norm.integrableOn_Icc (μ := MeasureTheory.volume)).mono_set
        (Set.uIcc_of_le zero_le_one).subset)
  have hexp_cont : ContinuousOn (fun τ ↦ Complex.exp (Complex.I * (φ τ : ℂ))) (Icc 0 1) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
  have hq_cont : ContinuousOn q (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hr_c1.continuousOn).mul hexp_cont
  have hq'_int : IntervalIntegrable q' MeasureTheory.volume 0 1 :=
    (((Complex.continuous_ofReal.comp_continuousOn hr'_cont).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hr_c1.continuousOn.mul (continuousOn_const.mul hθ'_cont.norm))))).mul
      hexp_cont).intervalIntegrable_of_Icc zero_le_one
  have hnL_int : IntervalIntegrable (fun τ ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I
      (TauCeti.Manifold.riemannianExp I M p) (c τ) (c' τ)‖) MeasureTheory.volume 0 1 :=
    (continuousOn_norm_mfderiv_riemannianExp_comp hc hdom_c).intervalIntegrable_of_Icc
      zero_le_one
  have hq_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt q (q' τ) τ := fun τ hτ ↦ by
    have hθ'_at := hθ'_cont.norm.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
    have hφ_d := (intervalIntegral.integral_hasDerivAt_right ((hθ'_cont.norm.mono
      (Icc_subset_Icc le_rfl hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun x hx ↦ hθ'_cont.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)) τ hτ)
      hθ'_at).const_mul α
    convert (hasDerivAt_of_contDiffOn_Icc hr_c1 hτ).ofReal_comp.mul
      ((hφ_d.ofReal_comp).const_mul Complex.I).cexp using 1
    dsimp only [q', φ, r', θ']; simp only [Complex.ofReal_mul]; ring
  have hq'_le : ∀ τ ∈ Ioo (0 : ℝ) 1, ‖q' τ‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I
      (TauCeti.Manifold.riemannianExp I M p) (c τ) (c' τ)‖ := fun τ hτ ↦ by
    have hτIcc := Ioo_subset_Icc_self hτ
    have hc_eq : (fun s ↦ r_fn s • θ s) =ᶠ[𝓝 τ] c :=
      Filter.eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun s hs_mem ↦ by
        simp [θ, r_fn, smul_smul, mul_inv_cancel₀ (hr_pos s hs_mem).ne']
    have hc'_eq : c' τ = r' τ • θ τ + r_fn τ • θ' τ := by
      have hd := ((hasDerivAt_of_contDiffOn_Icc hr_c1 hτ).smul
        (hasDerivAt_of_contDiffOn_Icc hθ_c1 hτ)).congr_of_eventuallyEq hc_eq.symm
      rw [add_comm] at hd; dsimp only [c', r', θ']
      exact (hasDerivAt_of_contDiffOn_Icc hc hτ).unique hd
    have hperp_smul : ⟪θ τ, r_fn τ • θ' τ⟫_ℝ = 0 := by
      rw [real_inner_smul_right, inner_derivWithin_eq_zero_of_norm_eq_one hθ_c1 hθ_unit hτIcc,
        mul_zero]
    have hc'sq : ‖c' τ‖ ^ 2 = r' τ ^ 2 + r_fn τ ^ 2 * ‖θ' τ‖ ^ 2 := by
      rw [hc'_eq, norm_sq_add_smul_of_inner_eq_zero hperp_smul (r' τ), hθ_unit τ hτIcc,
        one_pow, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos τ hτIcc), mul_pow]
    have hcc' : ⟪c τ, c' τ⟫_ℝ = r_fn τ * r' τ := by
      rw [show c τ = r_fn τ • θ τ by
        simp [θ, r_fn, smul_smul, mul_inv_cancel₀ (hr_pos τ hτIcc).ne'], hc'_eq,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hθ_unit τ hτIcc, real_inner_smul_left, hperp_smul]; ring
    have horth : ‖c τ‖ ^ 2 * ‖c' τ‖ ^ 2 - ⟪c τ, c' τ⟫_ℝ ^ 2 = r_fn τ ^ 4 * ‖θ' τ‖ ^ 2 := by
      change r_fn τ ^ 2 * ‖c' τ‖ ^ 2 - ⟪c τ, c' τ⟫_ℝ ^ 2 = _; rw [hc'sq, hcc']; ring
    have hexp_lo := (abs_le.mp (hexp (c τ)
      (Metric.ball_subset_ball hR2.le (hc_ball τ hτIcc)) (c' τ))).1
    rw [horth, hc'sq] at hexp_lo
    have hr_lt : r_fn τ < R := by simpa [r_fn] using hc_ball τ hτIcc
    have h1_sub : α ^ 2 ≤ 1 - C * r_fn τ ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      nlinarith [pow_le_pow_left₀ (hr_pos τ hτIcc).le hr_lt.le 2]
    have hq'sq : ‖q' τ‖ ^ 2 = r' τ ^ 2 + r_fn τ ^ 2 * α ^ 2 * ‖θ' τ‖ ^ 2 := by
      simp only [q', Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.mul_im]; ring
    have hnn : 0 ≤ r_fn τ ^ 2 * ‖θ' τ‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (q' τ), norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I p) I
      (TauCeti.Manifold.riemannianExp I M p) (c τ) (c' τ))]
  have hαβ_le : α * β ≤ φ 1 := mul_le_mul_of_nonneg_left
    (by simpa [hθ0, hθ1] using arccos_inner_le_integral_norm_deriv hθ_c1 hθ_unit) hα_pos.le
  have hq0 : q 0 = (s : ℂ) := by simp [q, φ, hr0]
  have hnorm_q1 : ‖q 1‖ = t := by
    simp [q, Complex.norm_exp_I_mul_ofReal, hr1_val, abs_of_pos ht]
  have hint_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ‖q b - q a‖ ≤ ∫ τ in a..b, ‖q' τ‖ := fun {a b} ha hab hb ↦ by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hq_cont.mono (Icc_subset_Icc ha hb))
      (fun τ hτ ↦ hq_deriv τ ⟨lt_of_le_of_lt ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩)
      (hq'_int.mono_set (Set.uIcc_subset_uIcc (by simp [ha, hab.trans hb])
        (by simp [ha.trans hab, hb])))]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hq_int_le : ∫ τ in (0 : ℝ)..1, ‖q' τ‖ ≤ ∫ τ in (0 : ℝ)..1, ‖mfderiv
      𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) (c τ) (c' τ)‖ :=
    intervalIntegral.integral_mono_ae_restrict zero_le_one hq'_int.norm hnL_int <|
      (MeasureTheory.restrict_Ioo_eq_restrict_Icc
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)).symm ▸
        (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
          (MeasureTheory.ae_of_all _ hq'_le)
  by_cases hφ_pi : φ 1 ≤ Real.pi
  · have hcos_le : Real.cos (φ 1) ≤ Real.cos (α * β) := Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hα_pos.le (Real.arccos_nonneg _), hαβ_le.trans hφ_pi⟩
      ⟨(mul_nonneg hα_pos.le (Real.arccos_nonneg _)).trans hαβ_le, hφ_pi⟩ hαβ_le
    have hsq_q : ‖q 1 - q 0‖ ^ 2 = s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (φ 1) := by
      rw [show q 1 = (t : ℂ) * Complex.exp (Complex.I * (φ 1 : ℂ)) by simp [q, hr1_val],
        hq0, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I _,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq (φ 1)]
    exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by rw [hsq_q]; nlinarith⟩).trans
      ((hint_le le_rfl zero_le_one le_rfl).trans hq_int_le)
  · push Not at hφ_pi
    have hφ0 : φ 0 = 0 := by simp [φ]
    obtain ⟨τs, hτs, hφτs⟩ := intermediate_value_Icc zero_le_one hφ_cont
      ⟨by linarith [Real.pi_pos], hφ_pi.le⟩
    have hqτs : q τs = -((r_fn τs : ℂ)) := by
      simp [q, hφτs, mul_comm Complex.I _, Complex.exp_pi_mul_I]
    have hd1 : s + r_fn τs ≤ ‖q τs - q 0‖ := by
      rw [hqτs, hq0, show -(r_fn τs : ℂ) - (s : ℂ) = -((s + r_fn τs : ℝ) : ℂ) by
        push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    have hd2 : t - r_fn τs ≤ ‖q 1 - q τs‖ := by
      have htri := norm_sub_norm_le (q 1) (q τs)
      have hnq : ‖q τs‖ = r_fn τs := by
        simp [hqτs, Complex.norm_real, (hr_pos τs hτs).le]
      rwa [hnorm_q1, hnq] at htri
    have hτs_u : τs ∈ Set.uIcc (0 : ℝ) 1 := by simp [hτs.1, hτs.2]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun τ ↦ ‖q' τ‖) (a := 0) (b := τs) (c := 1)
      (hq'_int.norm.mono_set (Set.uIcc_subset_uIcc (by simp) hτs_u))
      (hq'_int.norm.mono_set (Set.uIcc_subset_uIcc hτs_u (by simp)))
    calc B ≤ s + t := hB_le_add
      _ ≤ (s + r_fn τs) + (t - r_fn τs) := by linarith
      _ ≤ ‖q τs - q 0‖ + ‖q 1 - q τs‖ := add_le_add hd1 hd2
      _ ≤ (∫ τ in (0 : ℝ)..τs, ‖q' τ‖) + ∫ τ in τs..1, ‖q' τ‖ :=
          add_le_add (hint_le le_rfl hτs.1 hτs.2) (hint_le hτs.1 hτs.2 le_rfl)
      _ = ∫ τ in (0 : ℝ)..1, ‖q' τ‖ := hsplit
      _ ≤ _ := hq_int_le

private theorem le_dist_sq_riemannianExp (p : M) {u v : TangentSpace I p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r₁ r₂ C : ℝ}
    (hU : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r₁))
    (hdom : Metric.ball (0 : TangentSpace I p) r₂ ⊆ TauCeti.Manifold.expDomain I M p)
    (hexp : ∀ z ∈ Metric.ball (0 : TangentSpace I p) r₂, ∀ w : TangentSpace I p,
      |‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) z w‖ ^ 2 -
          ‖w‖ ^ 2| ≤ C * (‖z‖ ^ 2 * ‖w‖ ^ 2 - ⟪z, w⟫_ℝ ^ 2))
    (hC : 0 < C) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hR1 : 3 * max s t < r₁) (hR2 : 3 * max s t < r₂) (hCR : C * (3 * max s t) ^ 2 < 1 / 2) :
    let α : ℝ := Real.sqrt (1 - C * (3 * max s t) ^ 2)
    s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (α * Real.arccos ⟪u, v⟫_ℝ) ≤
      dist (TauCeti.Manifold.riemannianExp I M p (s • u))
        (TauCeti.Manifold.riemannianExp I M p (t • v)) ^ 2 := by
  intro α
  set M₀ : ℝ := max s t; set R : ℝ := 3 * M₀; set β : ℝ := Real.arccos ⟪u, v⟫_ℝ
  have hst_nn : 0 ≤ s * t := mul_nonneg hs.le ht.le
  have hB2_nn : 0 ≤ s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (α * β) := by
    have := mul_le_of_le_one_right hst_nn (Real.cos_le_one (α * β)); nlinarith [sq_nonneg (s - t)]
  set B : ℝ := Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (α * β))
  have hB_le_add : B ≤ s + t := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.neg_one_le_cos (α * β), hst_nn]⟩
  have hsu_ball : s • u ∈ Metric.ball (0 : TangentSpace I p) r₁ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul_unit hs hu]; linarith [le_max_left s t]
  have htv_ball : t • v ∈ Metric.ball (0 : TangentSpace I p) r₁ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul_unit ht hv]; linarith [le_max_right s t]
  have hed : ENNReal.ofReal B ≤
      edist (TauCeti.Manifold.riemannianExp I M p (s • u))
        (TauCeti.Manifold.riemannianExp I M p (t • v)) := by
    rw [IsRiemannianManifold.out (I := I)]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    have hed_p0 : edist p (γ 0) = ENNReal.ofReal s := by
      rw [hγ0, hU.edist_riemannianExp_eq_of_mem_ball subset_rfl hsu_ball, ← ofReal_norm,
        norm_smul_unit hs hu]
    have hed_p1 : edist p (γ 1) = ENNReal.ofReal t := by
      rw [hγ1, hU.edist_riemannianExp_eq_of_mem_ball subset_rfl htv_ball, ← ofReal_norm,
        norm_smul_unit ht hv]
    by_cases hmaps : MapsTo γ (Icc 0 1) (TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 R)
    · have hsubU : Metric.ball (0 : TangentSpace I p) R ⊆ Metric.ball 0 r₁ :=
        Metric.ball_subset_ball hR1.le
      have hmapsU := hmaps.mono_right (image_mono hsubU)
      let c := TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r₁) ∘ γ
      have hc : ContDiffOn ℝ 1 c (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp <|
        (hU.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hmapsU
      have hc0 : c 0 = s • u := by simp [c, hγ0, hU.riemannianLog_riemannianExp hsu_ball]
      have hc1 : c 1 = t • v := by simp [c, hγ1, hU.riemannianLog_riemannianExp htv_ball]
      have hc_ball : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ Metric.ball (0 : TangentSpace I p) R :=
        fun τ hτ ↦ by
          obtain ⟨w, hw, hws⟩ := hmaps hτ
          simpa [c, ← hws, hU.riemannianLog_riemannianExp (hsubU hw)] using hw
      have hdom_c : MapsTo c (Icc 0 1) (TauCeti.Manifold.expDomain I M p) := fun τ hτ ↦
        hdom (Metric.ball_subset_ball hR2.le (hc_ball τ hτ))
      have hcongr : pathELength I γ 0 1 =
          pathELength I (TauCeti.Manifold.riemannianExp I M p ∘ c) 0 1 := pathELength_congr
        fun τ hτ ↦ (TauCeti.Manifold.riemannianExp_riemannianLog (hmapsU hτ)).symm
      by_cases hzero : ∃ τ₀ ∈ Icc (0 : ℝ) 1, c τ₀ = 0
      · obtain ⟨τ₀, hτ₀, hcτ₀⟩ := hzero
        have hγτ₀ : γ τ₀ = p := by
          have he : TauCeti.Manifold.riemannianExp I M p (c τ₀) = γ τ₀ :=
            TauCeti.Manifold.riemannianExp_riemannianLog (hmapsU hτ₀)
          rwa [hcτ₀, TauCeti.Manifold.riemannianExp_zero, eq_comm] at he
        refine (ENNReal.ofReal_le_ofReal hB_le_add).trans ?_
        rw [ENNReal.ofReal_add hs.le ht.le, ← hed_p0, ← hed_p1, edist_comm p (γ 0), ← hγτ₀,
          ← pathELength_add hτ₀.1 hτ₀.2]
        exact add_le_add (TauCeti.IsRiemannianManifold.edist_le_pathELength
            (hγ.mono (Icc_subset_Icc le_rfl hτ₀.2)) hτ₀.1)
          (TauCeti.IsRiemannianManifold.edist_le_pathELength
            (hγ.mono (Icc_subset_Icc hτ₀.1 le_rfl)) hτ₀.2)
      · push Not at hzero
        rw [hcongr, pathELength_riemannianExp_comp_eq hc hdom_c]
        exact ENNReal.ofReal_le_ofReal (le_integral_norm_mfderiv_riemannianExp p hu hv hdom hexp
          hC hs ht hR2 hCR hc hc0 hc1 hc_ball hzero)
    · simp only [MapsTo, not_forall] at hmaps; obtain ⟨τ₀, hτ₀, hγτ₀⟩ := hmaps
      rw [hU.image_riemannianExp_ball (Metric.ball_subset_ball hR1.le), Metric.mem_eball',
        not_lt] at hγτ₀
      have hed_seg : ENNReal.ofReal (s + t) ≤ edist (γ 0) (γ τ₀) :=
        (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp <| by
          rw [← ENNReal.ofReal_add hs.le (by positivity), ← hed_p0]
          exact (ENNReal.ofReal_le_ofReal (by linarith [le_max_left s t, le_max_right s t])).trans
            (hγτ₀.trans (edist_triangle p (γ 0) (γ τ₀)))
      exact (ENNReal.ofReal_le_ofReal hB_le_add).trans <| hed_seg.trans <|
        (TauCeti.IsRiemannianManifold.edist_le_pathELength
          (hγ.mono (Icc_subset_Icc le_rfl hτ₀.2)) hτ₀.1).trans (pathELength_mono le_rfl hτ₀.2)
  rw [edist_dist] at hed
  have hsq : B ^ 2 ≤ dist (TauCeti.Manifold.riemannianExp I M p (s • u))
      (TauCeti.Manifold.riemannianExp I M p (t • v)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed) 2
  rwa [Real.sq_sqrt hB2_nn] at hsq

private theorem tendsto_comparisonAngle_riemannianExp (p : M) {u v : TangentSpace I p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Tendsto (fun q : ℝ × ℝ ↦ Metric.comparisonAngle p
        (TauCeti.Manifold.riemannianExp I M p (q.1 • u))
        (TauCeti.Manifold.riemannianExp I M p (q.2 • v)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.arccos ⟪u, v⟫_ℝ)) := by
  obtain ⟨r₁, hr₁, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p
  obtain ⟨r₂, hr₂, C, hC, hdom, hexp⟩ :=
    exists_abs_norm_sq_mfderiv_riemannianExp_sub_norm_sq_le (I := I) p
  let r₀ : ℝ := min (r₁ / 3) (min (r₂ / 3) (1 / (3 * Real.sqrt (2 * C))))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_1 : 3 * r₀ ≤ r₁ := by linarith [show r₀ ≤ r₁ / 3 from min_le_left _ _]
  have hr₀_2 : 3 * r₀ ≤ r₂ := by
    linarith [show r₀ ≤ r₂ / 3 from (min_le_right _ _).trans (min_le_left _ _)]
  have hr₀_3 : r₀ ≤ 1 / (3 * Real.sqrt (2 * C)) := (min_le_right _ _).trans (min_le_right _ _)
  have hcos_tendsto : Tendsto (fun q : ℝ × ℝ ↦ Metric.comparisonCos p
      (TauCeti.Manifold.riemannianExp I M p (q.1 • u))
      (TauCeti.Manifold.riemannianExp I M p (q.2 • v)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ⟪u, v⟫_ℝ) := by
    have hlo_t : Tendsto (fun q : ℝ × ℝ ↦ ⟪u, v⟫_ℝ - (C / 2) * (q.1 * q.2))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ⟪u, v⟫_ℝ) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_fst_nhdsGT_zero.mul tendsto_snd_nhdsGT_zero))
    have hhi_t : Tendsto (fun q : ℝ × ℝ ↦ ⟪u, v⟫_ℝ + 9 * C * (max q.1 q.2) ^ 2 * Real.pi)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ⟪u, v⟫_ℝ) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul
        ((tendsto_fst_nhdsGT_zero.max tendsto_snd_nhdsGT_zero).pow 2)).mul tendsto_const_nhds)
    have hdist_unit : ∀ {w : TangentSpace I p} {s : ℝ}, ‖w‖ = 1 → 0 < s → s < r₁ →
        dist p (TauCeti.Manifold.riemannianExp I M p (s • w)) = s := fun {w s} hw hs0 hsr ↦ by
      have hm : s • w ∈ Metric.ball (0 : TangentSpace I p) r₁ := by
        rwa [Metric.mem_ball, dist_zero_right, norm_smul_unit hs0 hw]
      rw [hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hm, norm_smul_unit hs0 hw]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hr₀) (Ioo_mem_nhdsGT hr₀)] with q hq
      rcases hq with ⟨⟨hq1, hq1r⟩, ⟨hq2, hq2r⟩⟩
      have hup := dist_sq_riemannianExp_le p hu hv hC.le hdom hexp hq1 hq2
        (by linarith) (by linarith)
      rw [Metric.comparisonCos_def, hdist_unit hu hq1 (by linarith),
        hdist_unit hv hq2 (by linarith), le_div_iff₀ (by positivity : 0 < 2 * q.1 * q.2)]
      nlinarith
    · filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hr₀) (Ioo_mem_nhdsGT hr₀)] with q hq
      rcases hq with ⟨⟨hq1, hq1r⟩, ⟨hq2, hq2r⟩⟩
      have hM : max q.1 q.2 < r₀ := max_lt hq1r hq2r
      have hCR : C * (3 * max q.1 q.2) ^ 2 < 1 / 2 := by
        have h3m : 3 * max q.1 q.2 < 1 / Real.sqrt (2 * C) := by
          have hm : max q.1 q.2 < 1 / (3 * Real.sqrt (2 * C)) := hM.trans_le hr₀_3
          rw [lt_div_iff₀ (by positivity)] at hm ⊢; linarith
        have h3m_sq : (3 * max q.1 q.2) ^ 2 < 1 / (2 * C) := by
          have hlt := pow_lt_pow_left₀ h3m (by positivity) two_ne_zero
          rwa [one_div, inv_pow, Real.sq_sqrt (by positivity), ← one_div] at hlt
        exact (mul_lt_mul_of_pos_left h3m_sq hC).trans_eq (by field_simp [hC.ne'])
      have hlo := le_dist_sq_riemannianExp p hu hv hU hdom hexp hC hq1 hq2
        (by linarith) (by linarith) hCR
      let α : ℝ := Real.sqrt (1 - C * (3 * max q.1 q.2) ^ 2); let β : ℝ := Real.arccos ⟪u, v⟫_ℝ
      have hα_le : α ≤ 1 := Real.sqrt_le_iff.mpr
        ⟨zero_le_one, by nlinarith [sq_nonneg (max q.1 q.2)]⟩
      have h1_sub_α : 1 - α ≤ 9 * C * (max q.1 q.2) ^ 2 := by
        have hsq : 1 - α ^ 2 = C * (3 * max q.1 q.2) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]; ring
        nlinarith [Real.sqrt_nonneg (1 - C * (3 * max q.1 q.2) ^ 2)]
      have hcos_eq : Real.cos β = ⟪u, v⟫_ℝ :=
        have hcs := abs_le.mp (by simpa [hu, hv] using abs_real_inner_le_norm u v)
        Real.cos_arccos hcs.1 hcs.2
      have hcos_diff : Real.cos (α * β) - ⟪u, v⟫_ℝ ≤ 9 * C * (max q.1 q.2) ^ 2 * Real.pi := by
        have h1 := (abs_le.mp (Real.abs_cos_sub_cos_le (α * β) β)).2; rw [hcos_eq] at h1
        have hβ_nn : 0 ≤ β := Real.arccos_nonneg _
        have habs : |α * β - β| = (1 - α) * β := by
          rw [show α * β - β = -((1 - α) * β) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) hβ_nn)]
        rw [habs] at h1
        exact h1.trans (mul_le_mul h1_sub_α (Real.arccos_le_pi _) hβ_nn (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hcos_diff (by positivity : 0 ≤ 2 * q.1 * q.2)
      rw [Metric.comparisonCos_def, hdist_unit hu hq1 (by linarith),
        hdist_unit hv hq2 (by linarith), div_le_iff₀ (by positivity : 0 < 2 * q.1 * q.2)]
      linarith [hlo, hmul]
  exact (Real.continuous_arccos.continuousAt.tendsto.comp hcos_tendsto).congr fun q ↦ by
    simp [Metric.comparisonAngle_def]

/-- Two unit-speed radial geodesics from `p` with initial velocities `u, v ∈ T_p M` have a
well-defined Alexandrov angle. -/
theorem hasAlexandrovAngle_riemannianExp (p : M) {u v : TangentSpace I p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Metric.HasAlexandrovAngle (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (s • u))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (t • v)) :=
  Metric.hasAlexandrovAngle_iff.mpr ⟨Real.arccos ⟪u, v⟫_ℝ, by simpa only [zero_smul,
    TauCeti.Manifold.riemannianExp_zero] using tendsto_comparisonAngle_riemannianExp p hu hv⟩

/-- **Riemannian tangent angle equals metric Alexandrov angle**: for unit tangent vectors
`u, v ∈ T_p M`, the Alexandrov angle between `s ↦ exp_p (s • u)` and `t ↦ exp_p (t • v)` equals
`arccos ⟪u, v⟫`. -/
theorem alexandrovAngle_riemannianExp_eq_arccos (p : M) {u v : TangentSpace I p}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Metric.alexandrovAngle (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (s • u))
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p (t • v)) =
      Real.arccos ⟪u, v⟫_ℝ :=
  Metric.alexandrovAngle_eq_of_tendsto <| by simpa only [zero_smul,
    TauCeti.Manifold.riemannianExp_zero] using tendsto_comparisonAngle_riemannianExp p hu hv

section HadamardAngles

variable [CompleteSpace M] [SimplyConnectedSpace M]

private theorem tendsto_comparisonAngle_log [Manifold.IsHadamardManifold I M]
    {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Tendsto (fun q : ℝ × ℝ ↦ Metric.comparisonAngle p
        (TauCeti.Manifold.riemannianExp I M p (q.1 • Manifold.hadamardLog I p x))
        (TauCeti.Manifold.riemannianExp I M p (q.2 • Manifold.hadamardLog I p y)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (Real.arccos (⟪Manifold.hadamardLog I p x, Manifold.hadamardLog I p y⟫_ℝ /
        (dist p x * dist p y)))) := by
  have ha : 0 < dist p x := dist_pos.mpr hx.symm; have hb : 0 < dist p y := dist_pos.mpr hy.symm
  let u := (dist p x)⁻¹ • Manifold.hadamardLog I p x
  let v := (dist p y)⁻¹ • Manifold.hadamardLog I p y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      Manifold.norm_hadamardLog, inv_mul_cancel₀ ha.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb),
      Manifold.norm_hadamardLog, inv_mul_cancel₀ hb.ne']
  have huv : ⟪u, v⟫_ℝ =
      ⟪Manifold.hadamardLog I p x, Manifold.hadamardLog I p y⟫_ℝ / (dist p x * dist p y) := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right]; ring
  have hmap : Tendsto (fun q : ℝ × ℝ ↦ (q.1 * dist p x, q.2 * dist p y))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Tendsto.prodMk (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [zero_mul] using tendsto_fst_nhdsGT_zero.mul tendsto_const_nhds,
        by filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with q
            hq; exact mul_pos hq.1 ha⟩)
      (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [zero_mul] using tendsto_snd_nhdsGT_zero.mul tendsto_const_nhds,
        by filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with q
            hq; exact mul_pos hq.2 hb⟩)
  have ht := (tendsto_comparisonAngle_riemannianExp p hu hv).comp hmap
  rw [huv] at ht
  refine ht.congr fun q ↦ ?_
  simp only [Function.comp_apply, u, v, smul_smul, mul_assoc, mul_inv_cancel₀ ha.ne',
    mul_inv_cancel₀ hb.ne', mul_one]

/-- On a Cartan–Hadamard manifold, the minimizing geodesics from `p` to distinct points `x` and
`y` admit an Alexandrov angle. -/
theorem hasAlexandrovAngle_log
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0) {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Metric.HasAlexandrovAngle
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
        (s • TauCeti.Manifold.riemannianLog I M p Set.univ x))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
        (t • TauCeti.Manifold.riemannianLog I M p Set.univ y)) := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  simp only [← Manifold.hadamardLog_eq_riemannianLog]
  exact Metric.hasAlexandrovAngle_iff.mpr ⟨_, by simpa only [zero_smul,
    TauCeti.Manifold.riemannianExp_zero] using tendsto_comparisonAngle_log hx hy⟩

/-- On a Cartan–Hadamard manifold, the Alexandrov angle between the radial geodesics from `p` to
`x` and `y` equals `arccos (⟪riemannianLog I M p Set.univ x, ...⟫ / (dist p x * dist p y))`. -/
theorem alexandrovAngle_log_eq_arccos
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0) {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Metric.alexandrovAngle
        (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
          (s • TauCeti.Manifold.riemannianLog I M p Set.univ x))
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
          (t • TauCeti.Manifold.riemannianLog I M p Set.univ y)) =
      Real.arccos (⟪TauCeti.Manifold.riemannianLog I M p Set.univ x,
          TauCeti.Manifold.riemannianLog I M p Set.univ y⟫_ℝ /
        (dist p x * dist p y)) := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  simp only [← Manifold.hadamardLog_eq_riemannianLog]
  exact Metric.alexandrovAngle_eq_of_tendsto <| by simpa only [zero_smul,
    TauCeti.Manifold.riemannianExp_zero] using tendsto_comparisonAngle_log hx hy

/-- On a Cartan–Hadamard manifold, the Alexandrov angle between the geodesics from `p` to `x`
and `y` equals `π / 2` if and only if `⟪riemannianLog I M p Set.univ x, ...⟫ = 0`. -/
theorem alexandrovAngle_log_eq_pi_div_two_iff
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0) {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Metric.alexandrovAngle
        (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
          (s • TauCeti.Manifold.riemannianLog I M p Set.univ x))
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
          (t • TauCeti.Manifold.riemannianLog I M p Set.univ y)) =
        Real.pi / 2 ↔
      ⟪TauCeti.Manifold.riemannianLog I M p Set.univ x,
          TauCeti.Manifold.riemannianLog I M p Set.univ y⟫_ℝ = 0 := by
  rw [alexandrovAngle_log_eq_arccos hK hx hy, Real.arccos_eq_pi_div_two, div_eq_zero_iff]
  simp [(mul_pos (dist_pos.mpr hx.symm) (dist_pos.mpr hy.symm)).ne']

/-- On a Cartan–Hadamard manifold, the Alexandrov angle between the geodesics from `p` to `x`
and `y` is at most `π / 2` if and only if `0 ≤ ⟪riemannianLog I M p Set.univ x, ...⟫`. -/
theorem alexandrovAngle_log_le_pi_div_two_iff
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0) {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Metric.alexandrovAngle
        (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
          (s • TauCeti.Manifold.riemannianLog I M p Set.univ x))
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M p
          (t • TauCeti.Manifold.riemannianLog I M p Set.univ y)) ≤
        Real.pi / 2 ↔
      0 ≤ ⟪TauCeti.Manifold.riemannianLog I M p Set.univ x,
          TauCeti.Manifold.riemannianLog I M p Set.univ y⟫_ℝ := by
  rw [alexandrovAngle_log_eq_arccos hK hx hy, Real.arccos_le_pi_div_two,
    le_div_iff₀ (mul_pos (dist_pos.mpr hx.symm) (dist_pos.mpr hy.symm)), zero_mul]

end HadamardAngles

end RiemannianAngle

/-! ### 4. Hyperbolic triangle comparison and negative-curvature angle sum -/

section HyperbolicTriangleComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

/-- **Hyperbolic comparison inequality for Riemannian angles**: if sectional curvature is bounded
above by `κ < 0` with scale `k = √(-κ)`, then the tangent angle at `p` between geodesics to
`x` and `y` is at most the `κ`-hyperbolic comparison angle. -/
theorem alexandrovAngle_le_hypComparisonAngle_scaled {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ κ) {p x y : M} (hx : x ≠ p) (hy : y ≠ p) :
    Real.arccos (⟪TauCeti.Manifold.riemannianLog I M p Set.univ x,
          TauCeti.Manifold.riemannianLog I M p Set.univ y⟫_ℝ /
        (dist p x * dist p y)) ≤
      Real.arccos ((Real.cosh (Real.sqrt (-κ) * dist p x) *
          Real.cosh (Real.sqrt (-κ) * dist p y) - Real.cosh (Real.sqrt (-κ) * dist x y)) /
        (Real.sinh (Real.sqrt (-κ) * dist p x) * Real.sinh (Real.sqrt (-κ) * dist p y))) := by
  set k : ℝ := Real.sqrt (-κ); have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
  have hK0 : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0 := fun x u z hl ↦ (hK x u z hl).trans hκ.le
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK0
  simp only [← Manifold.hadamardLog_eq_riemannianLog]
  let _ : Metric.IsCATNegOneSpace (Metric.Rescaled k hk M) :=
    (Metric.isCATSpace_neg_iff_isCATNegOneSpace_rescaled hκ).mp
      (isCATSpace_of_sectionalCurvature_le hκ.le hK)
  set γ : ℝ → M := fun s ↦ TauCeti.Manifold.riemannianExp I M p (s • Manifold.hadamardLog I p x)
  set σ : ℝ → M := fun t ↦ TauCeti.Manifold.riemannianExp I M p (t • Manifold.hadamardLog I p y)
  have hγ' : TauCeti.IsGeodesicSegment (Metric.Rescaled.toRescaled k hk ∘ γ)
      (Metric.Rescaled.toRescaled k hk p) (Metric.Rescaled.toRescaled k hk x) :=
    Metric.Rescaled.isGeodesicSegment_iff.mpr
      (Manifold.isGeodesicSegment_riemannianExp_hadamardLog I p x)
  have hσ' : TauCeti.IsGeodesicSegment (Metric.Rescaled.toRescaled k hk ∘ σ)
      (Metric.Rescaled.toRescaled k hk p) (Metric.Rescaled.toRescaled k hk y) :=
    Metric.Rescaled.isGeodesicSegment_iff.mpr
      (Manifold.isGeodesicSegment_riemannianExp_hadamardLog I p y)
  have hle := Metric.alexandrovAngle_le_hypComparisonAngle_endpoints_of_isCATNegOneSpace
    (fun h ↦ hx (Metric.Rescaled.toRescaled_injective k hk M h))
    (fun h ↦ hy (Metric.Rescaled.toRescaled_injective k hk M h)) hγ' hσ'
  have ht_res : Tendsto (fun q : ℝ × ℝ ↦ Metric.comparisonAngle
      ((Metric.Rescaled.toRescaled k hk ∘ γ) 0) ((Metric.Rescaled.toRescaled k hk ∘ γ) q.1)
      ((Metric.Rescaled.toRescaled k hk ∘ σ) q.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (Real.arccos (⟪Manifold.hadamardLog I p x, Manifold.hadamardLog I p y⟫_ℝ /
        (dist p x * dist p y)))) := by
    have hγ0 : γ 0 = p := by simp [γ, TauCeti.Manifold.riemannianExp_zero]
    refine (tendsto_comparisonAngle_log hx hy).congr fun q ↦ ?_
    simp only [Function.comp_apply, hγ0, Metric.comparisonAngle_def, Metric.comparisonCos_def,
      Metric.Rescaled.dist_toRescaled]
    congr 1
    set a := dist p (γ q.1); set b := dist p (σ q.2); set c := dist (γ q.1) (σ q.2)
    rw [show ((k * a) ^ 2 + (k * b) ^ 2 - (k * c) ^ 2) / (2 * (k * a) * (k * b)) =
      (k ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2)) / (k ^ 2 * (2 * a * b)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hk.ne')]
  simpa only [Metric.alexandrovAngle_eq_of_tendsto ht_res, Metric.hypComparisonAngle_def,
    Metric.hypComparisonCos_def, Metric.Rescaled.dist_toRescaled] using hle

/-- **Hyperbolic obtuse-angle comparison**: under `sectionalCurvature ≤ -k²` (`k > 0`), if
`⟪riemannianLog I M p Set.univ x, riemannianLog I M p Set.univ y⟫ ≤ 0` for `x ≠ p` and `y ≠ p`,
then `cosh (k * dist p x) * cosh (k * dist p y) ≤ cosh (k * dist x y)`. -/
theorem cosh_mul_cosh_le_of_inner_le_zero {k : ℝ} (hk : 0 < k)
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ -(k ^ 2)) {p x y : M} (hx : x ≠ p) (hy : y ≠ p)
    (hinner : ⟪TauCeti.Manifold.riemannianLog I M p Set.univ x,
      TauCeti.Manifold.riemannianLog I M p Set.univ y⟫_ℝ ≤ 0) :
    Real.cosh (k * dist p x) * Real.cosh (k * dist p y) ≤ Real.cosh (k * dist x y) := by
  have hle := alexandrovAngle_le_hypComparisonAngle_scaled (neg_lt_zero.mpr (sq_pos_of_pos hk))
    hK hx hy
  rw [neg_neg, Real.sqrt_sq hk.le] at hle
  have hpi := (Real.pi_div_two_le_arccos.mpr
    (div_nonpos_of_nonpos_of_nonneg hinner (by positivity))).trans hle
  have hden : 0 < Real.sinh (k * dist p x) * Real.sinh (k * dist p y) :=
    mul_pos (Real.sinh_pos_iff.mpr (mul_pos hk (dist_pos.mpr hx.symm)))
      (Real.sinh_pos_iff.mpr (mul_pos hk (dist_pos.mpr hy.symm)))
  rw [Real.pi_div_two_le_arccos, div_le_iff₀ hden, zero_mul] at hpi; linarith

private theorem exists_hyperboloid_triple_of_strict_triangle {a b c : ℝ}
    (habc : a < b + c) (hbac : b < a + c) (hcab : c < a + b) :
    ∃ p q r : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)),
      TauCeti.Hyperboloid.IsNoncollinearTriple p q r ∧
        TauCeti.Hyperboloid.hyperboloidDist q r = a ∧
        TauCeti.Hyperboloid.hyperboloidDist p r = b ∧
        TauCeti.Hyperboloid.hyperboloidDist p q = c := by
  have ⟨ha, hb, hc⟩ : 0 < a ∧ 0 < b ∧ 0 < c := ⟨by linarith, by linarith, by linarith⟩
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  let C₀ : ℝ := (Real.cosh b * Real.cosh c - Real.cosh a) / (Real.sinh b * Real.sinh c)
  have hcosh_lo : Real.cosh b * Real.cosh c - Real.sinh b * Real.sinh c < Real.cosh a := by
    rw [← Real.cosh_sub, Real.cosh_lt_cosh, abs_of_pos ha]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcosh_hi : Real.cosh a < Real.cosh b * Real.cosh c + Real.sinh b * Real.sinh c := by
    rw [← Real.cosh_add, Real.cosh_lt_cosh, abs_of_pos ha, abs_of_pos (add_pos hb hc)]; exact habc
  have hC_lt : C₀ < 1 := (div_lt_one (mul_pos hsb hsc)).mpr (by linarith)
  have hC_gt : -1 < C₀ := (lt_div_iff₀ (mul_pos hsb hsc)).mpr (by linarith)
  have hC_sq : 0 < 1 - C₀ ^ 2 := by nlinarith
  let E2 := EuclideanSpace ℝ (Fin 2)
  let xq : E2 := WithLp.toLp 2 ![Real.sinh c, 0]
  let xr : E2 := WithLp.toLp 2 ![Real.sinh b * C₀, Real.sinh b * Real.sqrt (1 - C₀ ^ 2)]
  let p := TauCeti.Hyperboloid.parametrization (0 : E2)
  let q := TauCeti.Hyperboloid.parametrization xq
  let r := TauCeti.Hyperboloid.parametrization xr
  have hsq_q : Real.sqrt (1 + ‖xq‖ ^ 2) = Real.cosh c := by
    have hnq : 1 + ‖xq‖ ^ 2 = Real.cosh c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xq, Fin.sum_univ_two]
      linarith [Real.cosh_sq_sub_sinh_sq c]
    rw [hnq, Real.sqrt_sq (Real.cosh_pos c).le]
  have hsq_r : Real.sqrt (1 + ‖xr‖ ^ 2) = Real.cosh b := by
    have hnr : 1 + ‖xr‖ ^ 2 = Real.cosh b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [xr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have h1 : (Real.sinh b * C₀) ^ 2 + (Real.sinh b * Real.sqrt (1 - C₀ ^ 2)) ^ 2 =
          Real.sinh b ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hC_sq.le]; ring
      linarith [Real.cosh_sq_sub_sinh_sq b]
    rw [hnr, Real.sqrt_sq (Real.cosh_pos b).le]
  have hd_or : ∀ (x : E2) (l : ℝ), 0 ≤ l → Real.sqrt (1 + ‖x‖ ^ 2) = Real.cosh l →
      TauCeti.Hyperboloid.hyperboloidDist p (TauCeti.Hyperboloid.parametrization x) = l := by
    intro x l hl hx
    rw [TauCeti.Hyperboloid.hyperboloidDist_def, TauCeti.lorentzForm_apply,
      TauCeti.Hyperboloid.coe_parametrization, TauCeti.Hyperboloid.coe_parametrization, hx]
    simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_one, one_mul, zero_sub, neg_neg]
    rw [Real.arcosh_cosh hl]
  have h_in : ⟪xq, xr⟫_ℝ = Real.sinh c * (Real.sinh b * C₀) := by
    rw [PiLp.inner_apply]; simp [xq, xr, Fin.sum_univ_two]; ring
  have hd_qr : TauCeti.Hyperboloid.hyperboloidDist q r = a := by
    rw [TauCeti.Hyperboloid.hyperboloidDist_def, TauCeti.lorentzForm_apply,
      TauCeti.Hyperboloid.coe_parametrization, TauCeti.Hyperboloid.coe_parametrization,
      hsq_q, hsq_r, h_in]
    have heq : -(Real.sinh c * (Real.sinh b * C₀) - Real.cosh c * Real.cosh b) = Real.cosh a := by
      dsimp only [C₀]; field_simp [hsb.ne', hsc.ne']; ring
    rw [heq, Real.arcosh_cosh ha.le]
  have hd_pr : TauCeti.Hyperboloid.hyperboloidDist p r = b := hd_or xr b hb.le hsq_r
  have hd_pq : TauCeti.Hyperboloid.hyperboloidDist p q = c := hd_or xq c hc.le hsq_q
  exact ⟨p, q, r, TauCeti.Hyperboloid.isNoncollinearTriple_iff.mpr
    ⟨by linarith [hd_qr, hd_pr, hd_pq], by linarith [hd_qr, hd_pr, hd_pq],
      by linarith [hd_qr, hd_pr, hd_pq]⟩, hd_qr, hd_pr, hd_pq⟩

/-- **Strict angle-sum inequality in negative curvature**: if `sectionalCurvature ≤ κ < 0` on a
complete, simply connected, smooth boundaryless Riemannian manifold `M`, then any non-degenerate
triangle `(x, y, z)` (satisfying strict triangle inequalities) has Riemannian angle sum strictly
less than `π`. By `alexandrovAngle_log_eq_arccos`, each summand equals the Alexandrov angle at
that vertex. -/
theorem riemannian_angle_sum_lt_pi {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ κ) {x y z : M}
    (h1 : dist y z < dist x y + dist x z) (h2 : dist x z < dist x y + dist y z)
    (h3 : dist x y < dist x z + dist y z) :
    Real.arccos (⟪TauCeti.Manifold.riemannianLog I M x Set.univ y,
          TauCeti.Manifold.riemannianLog I M x Set.univ z⟫_ℝ /
        (dist x y * dist x z)) +
      Real.arccos (⟪TauCeti.Manifold.riemannianLog I M y Set.univ z,
          TauCeti.Manifold.riemannianLog I M y Set.univ x⟫_ℝ /
        (dist y z * dist y x)) +
      Real.arccos (⟪TauCeti.Manifold.riemannianLog I M z Set.univ x,
          TauCeti.Manifold.riemannianLog I M z Set.univ y⟫_ℝ /
        (dist z x * dist z y)) < Real.pi := by
  set k : ℝ := Real.sqrt (-κ); have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
  have hyx : y ≠ x := dist_pos.mp (by linarith [h1, h2]) |>.symm
  have hzx : z ≠ x := dist_pos.mp (by linarith [h1, h3]) |>.symm
  have hzy : z ≠ y := dist_pos.mp (by linarith [h2, h3]) |>.symm
  obtain ⟨p, q, r, htri, hd_qr, hd_pr, hd_pq⟩ := exists_hyperboloid_triple_of_strict_triangle
    (a := k * dist y z) (b := k * dist x z) (c := k * dist x y)
    (by nlinarith) (by nlinarith) (by nlinarith)
  have hx := alexandrovAngle_le_hypComparisonAngle_scaled hκ hK hyx hzx
  have hy := alexandrovAngle_le_hypComparisonAngle_scaled hκ hK hzy hyx.symm
  have hz := alexandrovAngle_le_hypComparisonAngle_scaled hκ hK hzx.symm hzy.symm
  have h_ang : ∀ {a' b' c' : ℝ} {u v w : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))},
      TauCeti.Hyperboloid.hyperboloidDist u v = a' →
      TauCeti.Hyperboloid.hyperboloidDist u w = b' →
      TauCeti.Hyperboloid.hyperboloidDist v w = c' →
      Real.arccos ((Real.cosh a' * Real.cosh b' - Real.cosh c') /
        (Real.sinh a' * Real.sinh b')) = TauCeti.Hyperboloid.hyperboloidAngle u v w :=
    fun huv huw hvw ↦ by rw [TauCeti.Hyperboloid.hyperboloidAngle_def,
      TauCeti.Hyperboloid.hyperboloidCosAngle_eq_cosh, huv, huw, hvw]
  rw [h_ang hd_pq hd_pr hd_qr] at hx
  rw [dist_comm y x, dist_comm z x, h_ang hd_qr (by rwa [TauCeti.Hyperboloid.hyperboloidDist_comm])
    (by rwa [TauCeti.Hyperboloid.hyperboloidDist_comm])] at hy
  rw [dist_comm z x, dist_comm z y, h_ang (by rwa [TauCeti.Hyperboloid.hyperboloidDist_comm])
    (by rwa [TauCeti.Hyperboloid.hyperboloidDist_comm]) hd_pq] at hz
  rw [dist_comm y x, dist_comm z x, dist_comm z y]
  linarith [TauCeti.Hyperboloid.hyperboloidAngle_sum_lt_pi htri]

/-- In negative sectional curvature (`≤ κ < 0`), no triangle with pairwise distinct vertices can
have two Alexandrov angles at least `π / 2`. -/
theorem not_two_angles_ge_pi_div_two_of_sectionalCurvature_lt_zero {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ κ)
    {x y z : M} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hx : Real.pi / 2 ≤ Metric.alexandrovAngle
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
        (s • TauCeti.Manifold.riemannianLog I M x Set.univ y))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
        (t • TauCeti.Manifold.riemannianLog I M x Set.univ z)))
    (hy : Real.pi / 2 ≤ Metric.alexandrovAngle
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M y
        (s • TauCeti.Manifold.riemannianLog I M y Set.univ x))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M y
        (t • TauCeti.Manifold.riemannianLog I M y Set.univ z))) :
    False := by
  set k : ℝ := Real.sqrt (-κ); have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
  have hk2 : -(k ^ 2) = κ := by rw [Real.sq_sqrt (neg_pos.mpr hκ).le, neg_neg]
  have hK' : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ -(k ^ 2) := fun x u z hl ↦ (hK x u z hl).trans hk2.symm.le
  have hK0 : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ 0 := fun x u z hl ↦ (hK x u z hl).trans hκ.le
  rw [alexandrovAngle_log_eq_arccos hK0 hxy.symm hzx, Real.pi_div_two_le_arccos,
    div_le_iff₀ (mul_pos (dist_pos.mpr hxy) (dist_pos.mpr hzx.symm)), zero_mul] at hx
  rw [alexandrovAngle_log_eq_arccos hK0 hxy hyz.symm, Real.pi_div_two_le_arccos,
    div_le_iff₀ (mul_pos (dist_pos.mpr hxy.symm) (dist_pos.mpr hyz)), zero_mul] at hy
  have hc1 := cosh_mul_cosh_le_of_inner_le_zero hk hK' hxy.symm hzx hx
  have hc2 := cosh_mul_cosh_le_of_inner_le_zero hk hK' hxy hyz.symm hy
  have h1_xy := Real.one_lt_cosh.mpr (mul_pos hk (dist_pos.mpr hxy)).ne'
  have h1_yx := Real.one_lt_cosh.mpr (mul_pos hk (dist_pos.mpr hxy.symm)).ne'
  nlinarith [Real.one_le_cosh (k * dist x z), Real.one_le_cosh (k * dist y z)]

/-- In negative sectional curvature (`≤ κ < 0`), no triangle with pairwise distinct vertices can
have two right angles (`π / 2`). -/
theorem not_two_right_angles_in_triangle {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u z ≤ κ)
    {x y z : M} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hx : Metric.alexandrovAngle
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
        (s • TauCeti.Manifold.riemannianLog I M x Set.univ y))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M x
        (t • TauCeti.Manifold.riemannianLog I M x Set.univ z)) =
      Real.pi / 2)
    (hy : Metric.alexandrovAngle
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp I M y
        (s • TauCeti.Manifold.riemannianLog I M y Set.univ x))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M y
        (t • TauCeti.Manifold.riemannianLog I M y Set.univ z)) =
      Real.pi / 2) : False :=
  not_two_angles_ge_pi_div_two_of_sectionalCurvature_lt_zero hκ hK hxy hyz hzx hx.ge hy.ge

end HyperbolicTriangleComparison

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- **Concrete Euclidean plane `CAT(0)` and angle witness**: `EuclideanSpace ℝ (Fin 2)` is a
`CAT(0)` space, and the Alexandrov angle at `0` between rays to `(1, 0)` and `(0, 1)` equals
`π / 2`. -/
theorem euclideanPlane_catZero_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let p : E2 := 0; let x : E2 := EuclideanSpace.single 0 1
    let y : E2 := EuclideanSpace.single 1 1
    TauCeti.IsCATZeroSpace E2 ∧
      Metric.alexandrovAngle
        (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, E2) E2 p
          (s • TauCeti.Manifold.riemannianLog 𝓘(ℝ, E2) E2 p Set.univ x))
        (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, E2) E2 p
          (t • TauCeti.Manifold.riemannianLog 𝓘(ℝ, E2) E2 p Set.univ y)) = Real.pi / 2 := by
  intro E2 p x y
  let _ : Manifold.IsHadamardManifold 𝓘(ℝ, E2) E2 := inferInstance
  have hK : ∀ (z : E2) (u w : TangentSpace 𝓘(ℝ, E2) z), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection 𝓘(ℝ, E2) E2).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E2)) z u w ≤ 0 := fun z u w huw ↦
    Manifold.IsHadamardManifold.sectionalCurvature_nonpos 𝓘(ℝ, E2) z u w huw
  refine ⟨Manifold.isCATZeroSpace_of_isHadamardManifold 𝓘(ℝ, E2) E2, ?_⟩
  have hx : x ≠ p := fun h ↦ by have := congrArg (fun v : E2 ↦ v 0) h; simp [x, p] at this
  have hy : y ≠ p := fun h ↦ by have := congrArg (fun v : E2 ↦ v 1) h; simp [y, p] at this
  rw [alexandrovAngle_log_eq_pi_div_two_iff hK hx hy]
  let u : TangentSpace 𝓘(ℝ, E2) p := (NormedSpace.fromTangentSpace p).symm x
  let v : TangentSpace 𝓘(ℝ, E2) p := (NormedSpace.fromTangentSpace p).symm y
  have hlog : ∀ w : E2, TauCeti.Manifold.riemannianLog 𝓘(ℝ, E2) E2 p Set.univ w =
      (NormedSpace.fromTangentSpace p).symm w := fun w ↦ by
    rw [← Manifold.hadamardLog_eq_riemannianLog]
    simpa [p, TauCeti.Manifold.riemannianExp_model_space] using
      Manifold.hadamardLog_riemannianExp 𝓘(ℝ, E2) p ((NormedSpace.fromTangentSpace p).symm w)
  have hnuv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    simp only [u, v, ← map_add, norm_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [norm_add_sq_real,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).inner_eq_zero (by decide)]
    ring
  rw [hlog x, hlog y]; linarith [norm_add_sq_real u v]

/-- **Concrete hyperbolic plane `CAT(-1)` and triangle witness**: `UpperHalfSpace` in dimension 2
is a `CAT(-1)` space, and a geodesic triangle at `(0, 1)` with a right angle at `(0, 1)` has a
strictly acute angle (`< π / 2`) at its second vertex. -/
theorem hyperbolicPlane_hadamardComparison_witness :
    let E := EuclideanSpace ℝ (Fin 1); let P := WithLp 2 (E × ℝ)
    let H2 := TauCeti.UpperHalfSpace E
    let _ : MetricSpace H2 := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, P) H2
    let _ : CompleteSpace H2 := TauCeti.UpperHalfSpace.completeSpace_of_riemannianMetric
    let _ : SimplyConnectedSpace H2 := simplyConnectedSpace_upperHalfSpace
    let p₀ := TauCeti.upperHalfSpaceOrigin E
    Metric.IsCATSpace (-1) H2 ∧
      ∃ x y : H2, x ≠ p₀ ∧ y ≠ p₀ ∧ x ≠ y ∧
        Metric.alexandrovAngle
          (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀
            (s • TauCeti.Manifold.riemannianLog 𝓘(ℝ, P) H2 p₀ Set.univ x))
          (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀
            (t • TauCeti.Manifold.riemannianLog 𝓘(ℝ, P) H2 p₀ Set.univ y)) = Real.pi / 2 ∧
        Metric.alexandrovAngle
          (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 x
            (s • TauCeti.Manifold.riemannianLog 𝓘(ℝ, P) H2 x Set.univ p₀))
          (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 x
            (t • TauCeti.Manifold.riemannianLog 𝓘(ℝ, P) H2 x Set.univ y)) < Real.pi / 2 := by
  intro E P H2 _ _ _ p₀
  let _ : Manifold.IsHadamardManifold 𝓘(ℝ, P) H2 := Manifold.isHadamardManifold_upperHalfSpace
  have hK1 : ∀ (z : H2) (u w : TangentSpace 𝓘(ℝ, P) z), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection 𝓘(ℝ, P) H2).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, P)) z u w ≤ -1 := fun z u w huw ↦ by
    rw [(TauCeti.UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt
      z).sectionalCurvature_eq u w huw]
  have hK0 : ∀ (z : H2) (u w : TangentSpace 𝓘(ℝ, P) z), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection 𝓘(ℝ, P) H2).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, P)) z u w ≤ 0 :=
    fun z u w huw ↦ (hK1 z u w huw).trans (by norm_num)
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, P) p₀) = 2 := by
    rw [TauCeti.finrank_tangentSpace]
    simpa [P] using (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq.trans
      (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self])
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, P) p₀)).reindex (finCongr hfin)
  let u := b 0; let v := b 1
  let x := TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀ u
  let y := TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀ v
  have hne_p0 : ∀ w : TangentSpace 𝓘(ℝ, P) p₀, ‖w‖ = 1 →
      TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀ w ≠ p₀ := fun w hw he ↦ by
    have h1 := congrArg (fun q ↦ ‖Manifold.hadamardLog 𝓘(ℝ, P) p₀ q‖) he
    rw [Manifold.hadamardLog_riemannianExp, Manifold.hadamardLog_self, norm_zero, hw] at h1
    norm_num at h1
  have hx0 : x ≠ p₀ := hne_p0 u (b.orthonormal.norm_eq_one 0)
  have hy0 : y ≠ p₀ := hne_p0 v (b.orthonormal.norm_eq_one 1)
  have hxy : x ≠ y := fun he ↦ by
    have h1 := congrArg (fun z ↦ ⟪u, Manifold.hadamardLog 𝓘(ℝ, P) p₀ z⟫_ℝ) he
    rw [Manifold.hadamardLog_riemannianExp, Manifold.hadamardLog_riemannianExp,
      real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0,
      b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)] at h1; norm_num at h1
  have hright : Metric.alexandrovAngle
      (fun s : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀
        (s • TauCeti.Manifold.riemannianLog 𝓘(ℝ, P) H2 p₀ Set.univ x))
      (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, P) H2 p₀
        (t • TauCeti.Manifold.riemannianLog 𝓘(ℝ, P) H2 p₀ Set.univ y)) = Real.pi / 2 :=
    (alexandrovAngle_log_eq_pi_div_two_iff hK0 hx0 hy0).mpr <| by
      rw [← Manifold.hadamardLog_eq_riemannianLog, ← Manifold.hadamardLog_eq_riemannianLog,
        Manifold.hadamardLog_riemannianExp, Manifold.hadamardLog_riemannianExp]
      exact b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨isCATSpace_of_sectionalCurvature_le (by norm_num) hK1, x, y, hx0, hy0, hxy, hright,
    lt_of_not_ge fun hge ↦ not_two_angles_ge_pi_div_two_of_sectionalCurvature_lt_zero
      (by norm_num) hK1 hx0.symm hxy hy0 hright.ge hge⟩

end Witnesses

end Geometry.Riemannian

end
