/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.MumfordShah.CurveNetwork
public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcDecay
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcGeometry
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# $C^{1, 1/2}$ Regularity of Interior $C^1$ Regular Arcs

This module proves that any interior $C^1$ regular arc of a planar Dirichlet Mumford–Shah minimizer
is locally a $C^{1, 1/2}$ graph.

Starting from the two-sided Morrey gradient energy decay established in
`PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcDecay`, we perform compactly
supported vertical domain variations `T_t(s, y) = (s, y + t ψ(s) η(y))` of the minimizer `(u, K)`.
Minimality yields a weak mean-curvature bound for `g(s) = φ'(s) / √(1 + φ'(s)²)` at every center
and scale. Testing this bound against dyadic scale-change and center-shift mollifier test functions
yields a $C^{0, 1/2}$ bound for `g`, and hence for `φ'`.

We also export two reusable building blocks for
`PaperLib.Analysis.CalculusOfVariations.MumfordShah.TwoSidedExtension`:
* `exists_global_c1_inverse_of_contraction`: global $C^1$ invertibility of contraction
  perturbations of the identity on a Banach space.
* `exists_normalized_smooth_mollifier`: a nonnegative $C^\infty$ mollifier on `ℝ` supported inside
  `(-1/2, 1/2)` with unit integral.

## References

* C. De Lellis and M. Focardi, *Higher integrability of the gradient for minimizers of the 2d
  Mumford–Shah energy*, J. Math. Pures Appl. (9) **100** (2013), 391–409.
* C. De Lellis and M. Focardi, *The Mumford–Shah Conjecture in Dimension Two*, EMS Tracts in
  Mathematics, Vol. 39, European Mathematical Society, Berlin, 2025, Chapter 3, Section 3.1.
* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford Mathematical Monographs, Clarendon Press, Oxford, 2000, Chapter 7.
-/

public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MumfordShah

/-! ### Global $C^1$ inverse of a contraction perturbation of the identity -/

/-- If `F : E → E` is $C^1$ on a real Banach space `E` and `F - id` is `K`-Lipschitz with `K < 1`,
then `F` admits a global $C^1$ two-sided inverse `G : E → E`. -/
theorem exists_global_c1_inverse_of_contraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF : ContDiff ℝ 1 F) {K : ℝ≥0} (hK : K < 1)
    (hlip : LipschitzWith K (fun x ↦ F x - x)) :
    ∃ G : E → E, ContDiff ℝ 1 G ∧ (∀ x, G (F x) = x) ∧ (∀ y, F (G y) = y) := by
  have hK_real : (K : ℝ) < 1 := hK
  have hlip_neg : LipschitzWith K (fun x ↦ x - F x) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      have h := hlip.dist_le_mul x₁ x₂
      simpa only [dist_eq_norm, show x₁ - F x₁ - (x₂ - F x₂) = -((F x₁ - x₁) - (F x₂ - x₂)) by abel,
        norm_neg] using h
  -- Existence of a right inverse `G` via Banach's fixed-point theorem.
  have hsurj : ∀ y : E, ∃ x : E, F x = y := by
    intro y
    let T : E → E := fun x ↦ y + (x - F x)
    have hT : ContractingWith K T :=
      ⟨hK, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        simpa [T, dist_add_left] using hlip_neg.dist_le_mul x₁ x₂⟩
    obtain ⟨x, hx, -, -⟩ := hT.exists_fixedPoint (0 : E) (edist_ne_top _ _)
    refine ⟨x, ?_⟩
    have hx' : y + (x - F x) = x := hx
    have hsub : y - F x = 0 := by
      have h1 := congrArg (fun w : E ↦ w - x) hx'
      simpa only [sub_self, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg] using h1
    exact (eq_of_sub_eq_zero hsub).symm
  -- Injectivity of `F`.
  have hinj : Function.Injective F := by
    intro x₁ x₂ hEq
    have h1 : dist (F x₁ - x₁) (F x₂ - x₂) ≤ K * dist x₁ x₂ := hlip.dist_le_mul x₁ x₂
    rw [hEq, dist_sub_left] at h1
    exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x₁) (y := x₂)])
  choose G hFG using hsurj
  have hGF : ∀ x, G (F x) = x := fun x ↦ hinj (hFG (F x))
  refine ⟨G, ?_, hGF, hFG⟩
  -- Prove `ContDiff ℝ 1 G` pointwise via the inverse function theorem and `Units.oneSub`.
  rw [contDiff_iff_contDiffAt]
  intro y
  set x : E := G y
  have hFx : F x = y := hFG y
  have hF_diff : DifferentiableAt ℝ F x := (hF.differentiable one_ne_zero) x
  have hsub_fd : HasFDerivAt (fun z ↦ z - F z) (ContinuousLinearMap.id ℝ E - fderiv ℝ F x) x :=
    (hasFDerivAt_id x).sub hF_diff.hasFDerivAt
  have hnorm_sub : ‖(1 : E →L[ℝ] E) - fderiv ℝ F x‖ < 1 := by
    have hle : ‖fderiv ℝ (fun z ↦ z - F z) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hlip_neg
    rw [hsub_fd.fderiv] at hle
    exact hle.trans_lt hK_real
  let u : (E →L[ℝ] E)ˣ := Units.oneSub ((1 : E →L[ℝ] E) - fderiv ℝ F x) hnorm_sub
  have hu_val : (u : E →L[ℝ] E) = fderiv ℝ F x := by
    change (1 : E →L[ℝ] E) - ((1 : E →L[ℝ] E) - fderiv ℝ F x) = fderiv ℝ F x
    exact sub_sub_cancel _ _
  let e : E ≃L[ℝ] E :=
    { (u : E →L[ℝ] E) with
      invFun := u.inv
      left_inv := fun v ↦ by
        change (u.inv * u.val) v = v; rw [u.inv_val]; rfl
      right_inv := fun v ↦ by
        change (u.val * u.inv) v = v; rw [u.val_inv]; rfl
      continuous_toFun := u.val.continuous
      continuous_invFun := u.inv.continuous }
  have he_coe : (e : E →L[ℝ] E) = fderiv ℝ F x := by
    ext v; exact congrArg (fun L : E →L[ℝ] E ↦ L v) hu_val
  have hF_fd : HasFDerivAt F (e : E →L[ℝ] E) x := by rw [he_coe]; exact hF_diff.hasFDerivAt
  have hcd_x : ContDiffAt ℝ 1 F x := hF.contDiffAt
  have hloc_cd : ContDiffAt ℝ 1 (hcd_x.localInverse hF_fd one_ne_zero) (F x) :=
    hcd_x.to_localInverse hF_fd one_ne_zero
  have heq : G =ᶠ[𝓝 (F x)] hcd_x.localInverse hF_fd one_ne_zero :=
    (hcd_x.hasStrictFDerivAt hF_fd one_ne_zero).localInverse_unique (Eventually.of_forall hGF)
  rw [← hFx]
  exact hloc_cd.congr_of_eventuallyEq heq

/-! ### Normalized smooth mollifier on `ℝ` -/

/-- Existence of a nonnegative $C^\infty$ mollifier `θ : ℝ → ℝ` supported in `[-1/2, 1/2]`
with unit integral and standard first-order derivative moment identities. -/
theorem exists_normalized_smooth_mollifier :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ u : ℝ, 0 ≤ θ u) ∧
      (∀ u : ℝ, (1 / 2 : ℝ) ≤ |u| → θ u = 0) ∧ (∫ u : ℝ, θ u = 1) ∧
      (∫ u : ℝ, deriv θ u = 0) ∧ (∫ u : ℝ, u * deriv θ u = -1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let θ : ℝ → ℝ := b.normed volume
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ := b.contDiff_normed
  have hθ_nn : ∀ u : ℝ, 0 ≤ θ u := fun u ↦ b.nonneg_normed u
  have hθ_zero : ∀ u : ℝ, (1 / 2 : ℝ) ≤ |u| → θ u = 0 := fun u hu ↦ by
    have hb0 : b u = 0 :=
      b.zero_of_le_dist (by simpa [b, dist_zero_right, Real.norm_eq_abs] using hu)
    simp [θ, ContDiffBump.normed, hb0]
  have hθ_int : ∫ u : ℝ, θ u = 1 := b.integral_normed
  have hderiv_zero : ∀ u : ℝ, (1 / 2 : ℝ) < |u| → deriv θ u = 0 := fun u hu ↦ by
    have hev : θ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with t ht
      exact hθ_zero t ht.le
    rw [hev.deriv_eq, deriv_const]
  have hout : ∀ u : ℝ, u ∉ Ioc (-1 : ℝ) 1 → (1 / 2 : ℝ) < |u| := fun u hu ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hdθ_cont : Continuous (deriv θ) := hθ_cd.continuous_deriv (by simp)
  have h_int_dθ : ∫ u : ℝ, deriv θ u = 0 := by
    have h1 : ∫ u : ℝ, deriv θ u = ∫ u in Ioc (-1 : ℝ) 1, deriv θ u := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (Eventually.of_forall fun u hu ↦ hderiv_zero u (hout u hu.2))
    rw [h1, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ ((hθ_cd.differentiable (by simp)) u).hasDerivAt)
        (hdθ_cont.intervalIntegrable _ _),
      hθ_zero 1 (by norm_num), hθ_zero (-1) (by norm_num), sub_self]
  have h_int_udθ : ∫ u : ℝ, u * deriv θ u = -1 := by
    have hprod_deriv : ∀ u : ℝ, HasDerivAt (fun t ↦ t * θ t) (θ u + u * deriv θ u) u := fun u ↦ by
      have h := (hasDerivAt_id u).mul (((hθ_cd.differentiable (by simp)) u).hasDerivAt)
      simpa [Pi.mul_def] using h
    have h1 : ∫ u : ℝ, (θ u + u * deriv θ u) = 0 := by
      have heq : ∫ u : ℝ, (θ u + u * deriv θ u) =
          ∫ u in Ioc (-1 : ℝ) 1, (θ u + u * deriv θ u) := by
        rw [← setIntegral_univ]
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
          (subset_univ _) (Eventually.of_forall fun u hu ↦ by
            have hgt := hout u hu.2
            rw [hθ_zero u hgt.le, hderiv_zero u hgt, mul_zero, add_zero])
      rw [heq, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hprod_deriv u)
          ((hθ_cd.continuous.add (continuous_id.mul hdθ_cont)).intervalIntegrable _ _),
        hθ_zero 1 (by norm_num), hθ_zero (-1) (by norm_num)]
      ring
    have hudθ_cs : HasCompactSupport (fun u : ℝ ↦ u * deriv θ u) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu ↦ by
        by_contra hnot
        have hgt : (1 / 2 : ℝ) < |u| := hout u fun h ↦ hnot ⟨h.1.le, h.2⟩
        exact hu (by simp [hderiv_zero u hgt])
    have hsplit : ∫ u : ℝ, (θ u + u * deriv θ u) = (∫ u : ℝ, θ u) + ∫ u : ℝ, u * deriv θ u :=
      integral_add (hθ_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed)
        ((continuous_id.mul hdθ_cont).integrable_of_hasCompactSupport hudθ_cs)
    rw [hsplit, hθ_int] at h1
    linarith
  exact ⟨θ, hθ_cd, hθ_nn, hθ_zero, hθ_int, h_int_dθ, h_int_udθ⟩

/-! ### 1D graph Hausdorff measure and algebraic length inequality -/

/-- Linear isometry equivalence `WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] ℂ` sending `(y, s)` to `⟨s, y⟩`. -/
private noncomputable def normalGraphToComplex : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] ℂ :=
  { toFun := fun p ↦ ⟨(WithLp.ofLp p).2, (WithLp.ofLp p).1⟩
    invFun := fun z ↦ WithLp.toLp 2 (z.im, z.re)
    map_add' := fun _ _ ↦ by apply Complex.ext <;> simp
    map_smul' := fun _ _ ↦ by apply Complex.ext <;> simp
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ by apply Complex.ext <;> simp
    norm_map' := fun p ↦ by
      rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [Real.norm_eq_abs, sq_abs]; ring }

/-- The 1D Hausdorff measure of a $C^1$ graph `{⟨s, φ s⟩ | s ∈ S}` in `ℂ` equals
`∫⁻ s in S, ENNReal.ofReal (Real.sqrt (1 + (deriv φ s) ^ 2))`. -/
private theorem hausdorffMeasure_graph_eq_lintegral {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    μH[1] ((fun s : ℝ ↦ (⟨s, φ s⟩ : ℂ)) '' S) =
      ∫⁻ s in S, ENNReal.ofReal (Real.sqrt (1 + (deriv φ s) ^ 2)) := by
  have himg : (fun s : ℝ ↦ (⟨s, φ s⟩ : ℂ)) '' S =
      normalGraphToComplex.toIsometryEquiv '' (TauCeti.normalGraphEmbedding φ '' S) := by
    ext z
    simp [normalGraphToComplex, TauCeti.normalGraphEmbedding_apply]
  rw [himg, normalGraphToComplex.toIsometryEquiv.hausdorffMeasure_image,
    ← Measure.euclideanHausdorffMeasure_one]
  have hgr := open TauCeti in
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      (φ := φ) hS (fun s _ ↦ (hφ.differentiable one_ne_zero) s)
  rw [Module.finrank_self ℝ] at hgr
  rw [hgr]
  refine setLIntegral_congr_fun hS fun s _ ↦ ?_
  congr 2
  have hnorm : ‖fderiv ℝ φ s‖ = |deriv φ s| := by
    rw [← Real.norm_eq_abs]
    have h1 : fderiv ℝ φ s = (1 : ℝ →L[ℝ] ℝ).smulRight (deriv φ s) :=
      ((hφ.differentiable one_ne_zero s).hasDerivAt.hasFDerivAt).fderiv
    rw [h1, ContinuousLinearMap.norm_smulRight_apply]
    simp
  rw [hnorm, sq_abs]

/-- Elementary algebraic quadratic upper bound for the arc-length integrand `√(1 + (a + b)²)`. -/
private theorem sqrt_one_add_sq_le_linear_quad (a b : ℝ) :
    Real.sqrt (1 + (a + b) ^ 2) ≤
      Real.sqrt (1 + a ^ 2) + (a / Real.sqrt (1 + a ^ 2)) * b + b ^ 2 / 2 := by
  set R : ℝ := Real.sqrt (1 + a ^ 2)
  have hR_sq : R ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hR_ge : 1 ≤ R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have hR_ne : R ≠ 0 := (show 0 < R by linarith).ne'
  have hrhs_nn : 0 ≤ R + a / R * b + b ^ 2 / 2 := by
    have hident : R + a / R * b + b ^ 2 / 2 =
        (1 / 2 : ℝ) * (b + a / R) ^ 2 + (R - a ^ 2 / (2 * R ^ 2)) := by
      field_simp [hR_ne]; ring
    rw [hident]
    have hdiv : a ^ 2 / (2 * R ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [sq_nonneg (b + a / R)]
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  have hdiff : (R + a / R * b + b ^ 2 / 2) ^ 2 - (1 + (a + b) ^ 2) =
      (R - 1) * b ^ 2 + (a / R * b + b ^ 2 / 2) ^ 2 := by
    field_simp [hR_ne]; nlinarith [hR_sq]
  nlinarith [sq_nonneg b, sq_nonneg (a / R * b + b ^ 2 / 2)]

/-! ### Inner variation of the Mumford–Shah functional on a $C^1$ graph -/

/-- Elementary Jacobian-norm bound for a vertical shear-stretch variation `T(x, y) = (x, y + ...)`:
`(1 + β) ‖(v.re, (v.im - α v.re) / (1 + β))‖² ≤ (1 + 3 M) ‖v‖²` whenever `|α| + |β| ≤ M ≤ 1/4`. -/
private theorem vertical_variation_jacobian_bound {M α β : ℝ} (hM : M ≤ 1 / 4)
    (hαβ : |α| + |β| ≤ M) (v : ℂ) :
    (1 + β) * ‖(⟨v.re, (v.im - α * v.re) / (1 + β)⟩ : ℂ)‖ ^ 2 ≤ (1 + 3 * M) * ‖v‖ ^ 2 := by
  have hα_le : |α| ≤ M := by linarith [abs_nonneg β]
  have hβ_le : |β| ≤ M := by linarith [abs_nonneg α]
  have h1β_ge : 3 / 4 ≤ 1 + β := by linarith [(abs_le.1 hβ_le).1]
  have h1β_pos : 0 < 1 + β := by linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only
  have h2v : -2 * α * v.re * v.im ≤ |α| * (v.re ^ 2 + v.im ^ 2) := by
    have h2 : 2 * |v.re| * |v.im| ≤ v.re ^ 2 + v.im ^ 2 := by
      nlinarith [sq_nonneg (|v.re| - |v.im|), sq_abs v.re, sq_abs v.im]
    have h1 : |2 * α * v.re * v.im| ≤ |α| * (v.re ^ 2 + v.im ^ 2) := by
      calc |2 * α * v.re * v.im| = |α| * (2 * |v.re| * |v.im|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ |α| * (v.re ^ 2 + v.im ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg α)
    linarith [(abs_le.1 h1).1]
  have hα2 : α ^ 2 ≤ (1 / 4 : ℝ) * |α| := by nlinarith [sq_abs α, abs_nonneg α, hα_le.trans hM]
  have hβsq : β ^ 2 ≤ (1 / 4 : ℝ) * |β| := by nlinarith [sq_abs β, abs_nonneg β, hβ_le.trans hM]
  have hstep : (1 + β) * (v.re * v.re + (v.im - α * v.re) / (1 + β) *
      ((v.im - α * v.re) / (1 + β))) * (1 + β) ≤
      (1 + 3 * M) * (v.re * v.re + v.im * v.im) * (1 + β) := by
    have hlhs : (1 + β) * (v.re * v.re + (v.im - α * v.re) / (1 + β) *
        ((v.im - α * v.re) / (1 + β))) * (1 + β) =
        (1 + β) ^ 2 * v.re ^ 2 + (v.im - α * v.re) ^ 2 := by field_simp [h1β_pos.ne']
    rw [hlhs]
    have h1 : (1 + β) ^ 2 * v.re ^ 2 + (v.im - α * v.re) ^ 2 -
        (1 + β) * (v.re ^ 2 + v.im ^ 2) =
        (β + β ^ 2 + α ^ 2) * v.re ^ 2 - β * v.im ^ 2 - 2 * α * v.re * v.im := by ring
    have h2 : (β + β ^ 2 + α ^ 2) * v.re ^ 2 - β * v.im ^ 2 - 2 * α * v.re * v.im ≤
        (2 * |α| + (5 / 4 : ℝ) * |β|) * (v.re ^ 2 + v.im ^ 2) := by
      nlinarith [sq_nonneg v.re, sq_nonneg v.im, h2v, hα2, hβsq, le_abs_self β, neg_le_abs β]
    have h3 : (2 * |α| + (5 / 4 : ℝ) * |β|) ≤ 3 * M * (1 + β) := by
      nlinarith [abs_nonneg α, abs_nonneg β]
    nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  exact le_of_mul_le_mul_right hstep h1β_pos

/-- **Weak mean-curvature bound on a $C^1$ graph via vertical domain variations.** -/
private theorem abs_integral_curvature_le_of_c1_graph
    {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K)
    {R₀ : ℝ} {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_lip : ∀ s : ℝ, |deriv φ s| ≤ 1 / 4)
    (hballB : ball (0 : ℂ) R₀ ⊆ B)
    (hK_eq : K ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re})
    {Du : ℂ → ℂ →L[ℝ] ℝ}
    (hDu : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
      (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) Du)
    (hDu_L2 : MemLp Du 2 (volume.restrict (B \ K)))
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_bd : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (hχ_one : ∀ t ∈ Icc (-1 : ℝ) 1, χ t = 1) (hχ_zero : ∀ t : ℝ, 2 ≤ |t| → χ t = 0)
    {M_χ : ℝ} (hM_χ : 0 < M_χ) (hχ_deriv : ∀ t : ℝ, |deriv χ t| ≤ M_χ)
    {s₀ ρ : ℝ} (hρ : 0 < ρ) (hball_2ρ : ball (⟨s₀, φ s₀⟩ : ℂ) (2 * ρ) ⊆ ball (0 : ℂ) R₀)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : ∀ s : ℝ, ρ ≤ |s - s₀| → ψ s = 0)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hψ_bd : ∀ s : ℝ, |ψ s| ≤ M₀) (hψ'_bd : ∀ s : ℝ, |deriv ψ s| ≤ M₁) :
    |∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
        (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)) * deriv ψ s| ≤
      3 * (M₁ + 2 * M_χ / ρ * M₀) *
        ∫ z in ball (⟨s₀, φ s₀⟩ : ℂ) (2 * ρ) \ K, ‖Du z‖ ^ 2 := by
  suffices hone : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → (∀ s : ℝ, ρ ≤ |s - s₀| → ψ s = 0) →
      (∀ s : ℝ, |ψ s| ≤ M₀) → (∀ s : ℝ, |deriv ψ s| ≤ M₁) →
      -(∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
          (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)) * deriv ψ s) ≤
        3 * (M₁ + 2 * M_χ / ρ * M₀) *
          ∫ z in ball (⟨s₀, φ s₀⟩ : ℂ) (2 * ρ) \ K, ‖Du z‖ ^ 2 by
    rw [abs_le]
    refine ⟨by linarith [hone ψ hψ_cd hψ_supp hψ_bd hψ'_bd], ?_⟩
    have hneg := hone (-ψ) hψ_cd.neg (fun s hs ↦ by simp [hψ_supp s hs])
      (fun s ↦ by simpa using hψ_bd s) (fun s ↦ by simpa [deriv.neg] using hψ'_bd s)
    have heq : (∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
        (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)) * deriv (-ψ) s) =
        -(∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
          (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)) * deriv ψ s) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [deriv.neg]
    linarith
  intro ψ hψ_cd hψ_supp hψ_bd hψ'_bd
  classical
  let w : ℂ → ℝ := @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))
  let W : Set ℂ := ball (⟨s₀, φ s₀⟩ : ℂ) (2 * ρ)
  let N : ℝ := M₁ + 2 * M_χ / ρ * M₀
  have hN_nn : 0 ≤ N := by positivity
  let η : ℝ → ℝ := fun y ↦ χ ((y - φ s₀) / (ρ / 2))
  have hη_cd : ContDiff ℝ 1 η :=
    (hχ_cd.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).div_const (ρ / 2))
  have hη_bd : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := fun y ↦ hχ_bd _
  have hη'_bd : ∀ y, |deriv η y| ≤ 2 * M_χ / ρ := fun y ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y - φ s₀) / (ρ / 2)) (1 / (ρ / 2)) y :=
      ((hasDerivAt_id y).sub_const (φ s₀)).div_const (ρ / 2)
    have hd := (((hχ_cd.differentiable (by simp)) _).hasDerivAt.comp y hd1).deriv
    rw [show (1 : ℝ) / (ρ / 2) = 2 / ρ by field_simp] at hd
    change |deriv (χ ∘ fun y : ℝ ↦ (y - φ s₀) / (ρ / 2)) y| ≤ 2 * M_χ / ρ
    rw [hd, abs_mul, abs_of_pos (by positivity : 0 < 2 / ρ)]
    calc |deriv χ ((y - φ s₀) / (ρ / 2))| * (2 / ρ)
        ≤ M_χ * (2 / ρ) := mul_le_mul_of_nonneg_right (hχ_deriv _) (by positivity)
      _ = 2 * M_χ / ρ := by ring
  have hη_zero : ∀ y, ρ ≤ |y - φ s₀| → η y = 0 := fun y hy ↦
    hχ_zero _ (by rw [abs_div, abs_of_pos (half_pos hρ), le_div_iff₀ (half_pos hρ)]; linarith)
  have hφ_mvt : ∀ s₁ s₂ : ℝ, |φ s₁ - φ s₂| ≤ (1 / 4 : ℝ) * |s₁ - s₂| := fun s₁ s₂ ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := univ)
      (C := 1 / 4) (fun t _ ↦ (hφ_cd.differentiable one_ne_zero) t)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hφ_lip t) convex_univ (mem_univ s₂) (mem_univ s₁)
  have hη_graph : ∀ s, |s - s₀| < ρ → η (φ s) = 1 := fun s hs ↦
    hχ_one _ (by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos (half_pos hρ), div_le_one (half_pos hρ)]
      linarith [hφ_mvt s s₀])
  have hadm0 := hmin.isMSDirichletAdmissible
  rw [isMSDirichletAdmissible_def] at hadm0
  obtain ⟨hKcl, hKsub, hw_wkp, hE_fin⟩ := hadm0
  have hDir_fin : dirichletEnergyOn (Opens.interior Kᶜ) w (B \ K) < ∞ := by
    rw [msDirichletEnergy_def] at hE_fin
    exact lt_of_le_of_lt le_self_add hE_fin
  have hLen_fin : μH[1] K < ∞ := by
    rw [msDirichletEnergy_def] at hE_fin
    exact lt_of_le_of_lt le_add_self hE_fin
  have hDu_int_BK : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) (B \ K) volume :=
    hDu_L2.integrable_norm_pow two_ne_zero
  set I_curv : ℝ := ∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
    (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)) * deriv ψ s
  set I_quad : ℝ := ∫ s in Ioo (s₀ - ρ) (s₀ + ρ), (deriv ψ s) ^ 2 / 2
  set E_W : ℝ := ∫ z in W \ K, ‖Du z‖ ^ 2
  have hI_quad_nn : 0 ≤ I_quad := integral_nonneg fun _ ↦ by positivity
  have hbox_sub_W : ∀ z : ℂ, |z.re - s₀| ≤ ρ → |z.im - φ s₀| ≤ ρ → z ∈ W := fun z h1 h2 ↦ by
    rw [mem_ball, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
    have hsq : (z.re - s₀) * (z.re - s₀) + (z.im - φ s₀) * (z.im - φ s₀) < (2 * ρ) ^ 2 := by
      have ha : (z.re - s₀) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_abs (z.re - s₀), abs_nonneg (z.re - s₀)]
      have hb : (z.im - φ s₀) ^ 2 ≤ ρ ^ 2 := by
        nlinarith [sq_abs (z.im - φ s₀), abs_nonneg (z.im - φ s₀)]
      nlinarith
    exact Real.sqrt_lt' (by positivity) |>.2 (by simpa [Complex.sub_re, Complex.sub_im] using hsq)
  -- Key one-parameter inequality for every `t > 0` with `t * N ≤ 1/4`.
  have hvar : ∀ t : ℝ, 0 < t → t * N ≤ 1 / 4 →
      0 ≤ 3 * t * N * E_W + t * I_curv + t ^ 2 * I_quad := by
    intro t ht htN
    let T : ℂ → ℂ := fun z ↦ ⟨z.re, z.im + t * ψ z.re * η z.im⟩
    have hT_cd : ContDiff ℝ 1 T := by
      have hpert : ContDiff ℝ 1 (fun z : ℂ ↦ t * ψ z.re * η z.im) :=
        (contDiff_const.mul (hψ_cd.comp Complex.reCLM.contDiff)).mul
          (hη_cd.comp Complex.imCLM.contDiff)
      have heq : T = fun z ↦ z + ((t * ψ z.re * η z.im : ℝ) : ℂ) * Complex.I := by
        funext z; apply Complex.ext <;> simp [T]
      rw [heq]
      exact contDiff_id.add ((Complex.ofRealCLM.contDiff.comp hpert).mul contDiff_const)
    have hT_fderiv : ∀ z v : ℂ, fderiv ℝ T z v =
        ⟨v.re, v.im + (t * deriv ψ z.re * η z.im) * v.re +
          (t * ψ z.re * deriv η z.im) * v.im⟩ := by
      intro z v
      have hψz : HasFDerivAt (fun w : ℂ ↦ ψ w.re) ((deriv ψ z.re) • Complex.reCLM) z :=
        ((hψ_cd.differentiable one_ne_zero z.re).hasDerivAt).comp_hasFDerivAt z
          Complex.reCLM.hasFDerivAt
      have hηz : HasFDerivAt (fun w : ℂ ↦ η w.im) ((deriv η z.im) • Complex.imCLM) z :=
        ((hη_cd.differentiable one_ne_zero z.im).hasDerivAt).comp_hasFDerivAt z
          Complex.imCLM.hasFDerivAt
      have hpert : HasFDerivAt (fun w : ℂ ↦ ((t * ψ w.re * η w.im : ℝ) : ℂ) * Complex.I)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
            ((t * ψ z.re) • ((deriv η z.im) • Complex.imCLM) +
              (η z.im) • (t • ((deriv ψ z.re) • Complex.reCLM)))) z := by
        have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z
          ((hψz.const_mul t).mul hηz)).mul_const Complex.I
        have hfun : (fun w : ℂ ↦ ((t * ψ w.re * η w.im : ℝ) : ℂ) * Complex.I) =
            (fun y ↦ (Complex.ofRealCLM ∘ ((fun w ↦ t * ψ w.re) * fun w ↦ η w.im)) y *
              Complex.I) := funext fun _ ↦ rfl
        rw [hfun]
        convert h1 using 1
        apply ContinuousLinearMap.ext; intro w
        apply Complex.ext
        · simp [mul_assoc, mul_comm]
        · simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smulₛₗ,
            RingHom.id_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            Complex.imCLM_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
            Complex.real_smul, Complex.ofReal_mul, Complex.reCLM_apply, Complex.add_im,
            Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero, Complex.I_im, mul_one, Complex.I_re, add_zero, sub_self, zero_mul,
            smul_add, Complex.ofRealCLM_apply, smul_eq_mul, one_mul, zero_add]
      have hT_eq : T = id + fun w ↦ ((t * ψ w.re * η w.im : ℝ) : ℂ) * Complex.I := by
        funext w; apply Complex.ext <;> simp [T]
      have hfd := (hasFDerivAt_id z).add hpert
      rw [← hT_eq] at hfd
      rw [hfd.fderiv]
      apply Complex.ext
      · simp
      · simp; ring
    have hαβ_sum : ∀ x : ℂ, |t * deriv ψ x.re * η x.im| + |t * ψ x.re * deriv η x.im| ≤
        t * N := fun x ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (hη_bd x.im).1]
      have h1 : t * |deriv ψ x.re| * η x.im ≤ t * M₁ := by
        calc t * |deriv ψ x.re| * η x.im ≤ t * M₁ * η x.im :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hψ'_bd x.re) ht.le) (hη_bd x.im).1
          _ ≤ t * M₁ * 1 := mul_le_mul_of_nonneg_left (hη_bd x.im).2 (by positivity)
          _ = t * M₁ := mul_one _
      have h2 : t * |ψ x.re| * |deriv η x.im| ≤ t * (2 * M_χ / ρ * M₀) := by
        calc t * |ψ x.re| * |deriv η x.im| ≤ t * M₀ * |deriv η x.im| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hψ_bd x.re) ht.le) (abs_nonneg _)
          _ ≤ t * M₀ * (2 * M_χ / ρ) := mul_le_mul_of_nonneg_left (hη'_bd x.im) (by positivity)
          _ = t * (2 * M_χ / ρ * M₀) := by ring
      calc t * |deriv ψ x.re| * η x.im + t * |ψ x.re| * |deriv η x.im|
          ≤ t * M₁ + t * (2 * M_χ / ρ * M₀) := add_le_add h1 h2
        _ = t * N := by simp only [N]; ring
    have hT_sub_lip : LipschitzWith ⟨t * N, by positivity⟩ (fun z : ℂ ↦ T z - z) := by
      refine lipschitzWith_of_nnNorm_fderiv_le
        ((hT_cd.sub contDiff_id).differentiable one_ne_zero) fun z ↦ ?_
      change ‖fderiv ℝ (fun w ↦ T w - w) z‖ ≤ t * N
      have hfd_sub : HasFDerivAt (fun w ↦ T w - w)
          (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ) z :=
        (hT_cd.differentiable one_ne_zero z).hasFDerivAt.sub (hasFDerivAt_id z)
      rw [hfd_sub.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv : (fderiv ℝ T z - ContinuousLinearMap.id ℝ ℂ) v =
          ((t * deriv ψ z.re * η z.im * v.re + t * ψ z.re * deriv η z.im * v.im : ℝ) : ℂ) *
            Complex.I := by
        simp only [sub_apply, ContinuousLinearMap.id_apply]
        apply Complex.ext <;> simp [hT_fderiv]; ring
      rw [hv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc |t * deriv ψ z.re * η z.im * v.re + t * ψ z.re * deriv η z.im * v.im|
          ≤ |t * deriv ψ z.re * η z.im| * |v.re| + |t * ψ z.re * deriv η z.im| * |v.im| := by
            simpa [abs_mul] using
              abs_add_le (t * deriv ψ z.re * η z.im * v.re) (t * ψ z.re * deriv η z.im * v.im)
        _ ≤ (|t * deriv ψ z.re * η z.im| + |t * ψ z.re * deriv η z.im|) * ‖v‖ := by
            have := Complex.abs_re_le_norm v; have := Complex.abs_im_le_norm v
            nlinarith [abs_nonneg (t * deriv ψ z.re * η z.im),
              abs_nonneg (t * ψ z.re * deriv η z.im)]
        _ ≤ t * N * ‖v‖ := mul_le_mul_of_nonneg_right (hαβ_sum z) (norm_nonneg v)
    obtain ⟨S, hS_cd, hST, hTS⟩ := exists_global_c1_inverse_of_contraction hT_cd
      (show (⟨t * N, by positivity⟩ : ℝ≥0) < 1 by exact_mod_cast (by linarith : t * N < 1))
      hT_sub_lip
    have hT_id_out : ∀ z : ℂ, ρ ≤ |z.re - s₀| ∨ ρ ≤ |z.im - φ s₀| → T z = z := fun z hz ↦ by
      apply Complex.ext
      · rfl
      · rcases hz with h | h <;> simp [T, hψ_supp, hη_zero, h]
    have hT_id_W : ∀ z : ℂ, z ∉ W → T z = z := fun z hz ↦ hT_id_out z <| by
      by_contra hnot; push Not at hnot; exact hz (hbox_sub_W z hnot.1.le hnot.2.le)
    have hS_id_W : ∀ z : ℂ, z ∉ W → S z = z := fun z hz ↦
      (congrArg S (hT_id_W z hz)).symm.trans (hST z)
    have hT_mem_W : ∀ z : ℂ, T z ∈ W ↔ z ∈ W := fun z ↦
      ⟨fun hTz ↦ by by_contra hz; rw [hT_id_W z hz] at hTz; exact hz hTz,
       fun hz ↦ by by_contra hTz; have h1 := congrArg S (hT_id_W (T z) hTz); rw [hST, hST] at h1
                   exact hTz (h1.symm ▸ hz)⟩
    have hS_mem_W : ∀ z : ℂ, S z ∈ W ↔ z ∈ W := fun z ↦ by
      have := (hT_mem_W (S z)).symm; rwa [hTS] at this
    have hW_sub_B : W ⊆ B := hball_2ρ.trans hballB
    have hS_mem_B : ∀ z : ℂ, S z ∈ B ↔ z ∈ B := fun z ↦ by
      by_cases hz : z ∈ W
      · exact ⟨fun _ ↦ hW_sub_B hz, fun _ ↦ hW_sub_B ((hS_mem_W z).2 hz)⟩
      · rw [hS_id_W z hz]
    have hT_mem_B : ∀ z : ℂ, T z ∈ B ↔ z ∈ B := fun z ↦ by
      have := (hS_mem_B (T z)).symm; rwa [hST] at this
    have hS_fderiv_out : ∀ z : ℂ, z ∉ W → fderiv ℝ S z = ContinuousLinearMap.id ℝ ℂ := by
      intro z hz
      have hopen : IsOpen {w : ℂ | ρ < |w.re - s₀| ∨ ρ < |w.im - φ s₀|} :=
        (isOpen_lt continuous_const (Complex.continuous_re.sub continuous_const).abs).union
          (isOpen_lt continuous_const (Complex.continuous_im.sub continuous_const).abs)
      have hmem : z ∈ {w : ℂ | ρ < |w.re - s₀| ∨ ρ < |w.im - φ s₀|} := by
        by_contra hnot; simp only [Set.mem_ofPred, not_or, not_lt] at hnot
        exact hz (hbox_sub_W z hnot.1 hnot.2)
      have hev : S =ᶠ[𝓝 z] id := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        change S w = w
        exact (congrArg S (hT_id_out w (hw.imp le_of_lt le_of_lt))).symm.trans (hST w)
      rw [hev.fderiv_eq, fderiv_id]
    have hT_det : ∀ x : ℂ, (fderiv ℝ T x).det = 1 + t * ψ x.re * deriv η x.im := by
      intro x
      set α : ℝ := t * deriv ψ x.re * η x.im
      set β : ℝ := t * ψ x.re * deriv η x.im
      let M_clm : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; α, 1 + β]
      let e : E2 ≃ₗ[ℝ] ℂ := complexToE2.symm.toLinearEquiv
      have hM_apply : ∀ v : ℂ, M_clm (complexToE2 v) =
          WithLp.toLp 2 ![v.re, α * v.re + (1 + β) * v.im] := fun v ↦ by
        ext i; fin_cases i <;>
          simp [M_clm, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hconj : (fderiv ℝ T x).toLinearMap =
          e.toLinearMap ∘ₗ M_clm.toLinearMap ∘ₗ e.symm.toLinearMap := by
        apply LinearMap.ext; intro v; apply Complex.ext
        · change (fderiv ℝ T x v).re = (complexToE2.symm (M_clm (complexToE2 v))).re
          rw [hT_fderiv, hM_apply]; simp [complexToE2_symm_re]
        · change (fderiv ℝ T x v).im = (complexToE2.symm (M_clm (complexToE2 v))).im
          rw [hT_fderiv, hM_apply]; simp [complexToE2_symm_im]; ring
      change LinearMap.det (fderiv ℝ T x).toLinearMap = 1 + β
      rw [hconj, LinearMap.det_conj, ← ContinuousLinearMap.det, Matrix.det_toEuclideanCLM,
        Matrix.det_fin_two]
      simp
    have hT_det_pos : ∀ x : ℂ, 3 / 4 ≤ (fderiv ℝ T x).det := fun x ↦ by
      rw [hT_det x]
      have hβ : |t * ψ x.re * deriv η x.im| ≤ t * N := by
        linarith [hαβ_sum x, abs_nonneg (t * deriv ψ x.re * η x.im)]
      linarith [(abs_le.1 hβ).1]
    have hS_fderiv_inv : ∀ x : ℂ, (fderiv ℝ S (T x)).comp (fderiv ℝ T x) =
        ContinuousLinearMap.id ℝ ℂ := fun x ↦ by
      have h1 := ((hS_cd.differentiable one_ne_zero (T x)).hasFDerivAt.comp x
        (hT_cd.differentiable one_ne_zero x).hasFDerivAt)
      rw [show S ∘ T = id from funext hST] at h1
      exact h1.unique (hasFDerivAt_id x)
    have hS_fderiv_apply : ∀ x v : ℂ, fderiv ℝ S (T x) v =
        ⟨v.re, (v.im - (t * deriv ψ x.re * η x.im) * v.re) /
          (1 + t * ψ x.re * deriv η x.im)⟩ := by
      intro x v
      set α : ℝ := t * deriv ψ x.re * η x.im
      set β : ℝ := t * ψ x.re * deriv η x.im
      have h1β : 1 + β ≠ 0 := by linarith [hT_det x, hT_det_pos x]
      let w₀ : ℂ := ⟨v.re, (v.im - α * v.re) / (1 + β)⟩
      have hTw₀ : fderiv ℝ T x w₀ = v := by
        rw [hT_fderiv x w₀]; apply Complex.ext
        · rfl
        · simp only [w₀]; field_simp [h1β]; ring
      have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w₀) (hS_fderiv_inv x)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hTw₀] using h
    have hjac_dir : ∀ x : ℂ,
        |(fderiv ℝ T x).det| * ‖(Du x).comp (fderiv ℝ S (T x))‖ ^ 2 ≤
          (1 + 3 * t * N) * ‖Du x‖ ^ 2 := by
      intro x
      set α : ℝ := t * deriv ψ x.re * η x.im
      set β : ℝ := t * ψ x.re * deriv η x.im
      have h1β_ge : 3 / 4 ≤ 1 + β := by rw [← hT_det x]; exact hT_det_pos x
      have h1β_pos : 0 < 1 + β := by linarith
      rw [hT_det x, abs_of_pos h1β_pos]
      have hv_bd : ∀ v : ℂ, (1 + β) * ‖fderiv ℝ S (T x) v‖ ^ 2 ≤ (1 + 3 * t * N) * ‖v‖ ^ 2 :=
        fun v ↦ by
          rw [hS_fderiv_apply x v]
          simpa only [α, β, mul_assoc] using
            vertical_variation_jacobian_bound (α := α) (β := β) htN (hαβ_sum x) v
      have hop : ‖fderiv ℝ S (T x)‖ ≤ Real.sqrt ((1 + 3 * t * N) / (1 + β)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
        have hsq : ‖fderiv ℝ S (T x) v‖ ^ 2 ≤
            (Real.sqrt ((1 + 3 * t * N) / (1 + β)) * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ h1β_pos]
          linarith [hv_bd v]
        exact le_of_sq_le_sq hsq (by positivity)
      have hsq := pow_le_pow_left₀ (norm_nonneg ((Du x).comp (fderiv ℝ S (T x))))
        ((ContinuousLinearMap.opNorm_comp_le (Du x) (fderiv ℝ S (T x))).trans
          (mul_le_mul_of_nonneg_left hop (norm_nonneg (Du x)))) 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      calc (1 + β) * ‖(Du x).comp (fderiv ℝ S (T x))‖ ^ 2
          ≤ (1 + β) * (‖Du x‖ ^ 2 * ((1 + 3 * t * N) / (1 + β))) :=
            mul_le_mul_of_nonneg_left hsq h1β_pos.le
        _ = (1 + 3 * t * N) * ‖Du x‖ ^ 2 := by field_simp [h1β_pos.ne']
    -- Competitor `(u_t, K_t) = (u ∘ S, T '' K)`.
    let K_t : Set ℂ := T '' K
    let u_t : ℂ → ℝ := u ∘ S
    have hK_t_eq_pre : K_t = S ⁻¹' K := by
      ext z; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [hST] using hx, fun hz ↦ ⟨S z, hz, hTS z⟩⟩
    have hK_t_cl : IsClosed K_t := hK_t_eq_pre ▸ hKcl.preimage hS_cd.continuous
    have hK_t_sub : K_t ⊆ closure B := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxW : x ∈ W
      · exact subset_closure (hW_sub_B ((hT_mem_W x).2 hxW))
      · rw [hT_id_W x hxW]; exact hKsub hx
    have hpiece : (@Set.piecewise ℂ (fun _ ↦ ℝ) B u_t g (Classical.decPred (· ∈ B))) = w ∘ S := by
      funext z
      by_cases hz : z ∈ B
      · simp [w, u_t, Set.piecewise, hz, (hS_mem_B z).2 hz]
      · simp [w, u_t, Set.piecewise, hz, hS_id_W z (fun h ↦ hz (hW_sub_B h))]
    let Du_t : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ (Du (S z)).comp (fderiv ℝ S z)
    have hS_det_ne : ∀ z : ℂ, (fderiv ℝ S z).det ≠ 0 := fun z ↦ by
      have h1 := hS_fderiv_inv (S z); rw [hTS] at h1
      have hdet : (fderiv ℝ S z).det * (fderiv ℝ T (S z)).det = 1 := by
        rw [← map_mul]; change ((fderiv ℝ S z).comp (fderiv ℝ T (S z))).det = 1
        rw [h1]; exact LinearMap.det_id
      exact left_ne_zero_of_mul_eq_one hdet
    have hS_inj : Function.Injective S := fun z₁ z₂ h ↦ by
      have := congrArg T h; simpa [hTS] using this
    have hDu_t : TauCeti.HasWeakFDerivOn volume (Opens.interior K_tᶜ) (w ∘ S) Du_t := by
      have hS_maps_int : MapsTo S (Opens.interior K_tᶜ) (Opens.interior Kᶜ) := fun z hz ↦ by
        simp only [Opens.coe_interior, hKcl.isOpen_compl.interior_eq]
        simp only [Opens.coe_interior, hK_t_cl.isOpen_compl.interior_eq] at hz
        rwa [hK_t_eq_pre] at hz
      exact hDu.comp_contDiffOn_diffeo (U := Opens.interior K_tᶜ) hS_cd.contDiffOn
        hS_inj.injOn (fun z _ ↦ hS_det_ne z) hS_maps_int
    have hS_maps_compl : MapsTo S K_tᶜ Kᶜ := fun z hz ↦ by rwa [hK_t_eq_pre] at hz
    have hu_t_wkp : TauCeti.MemWkpLoc 2 K_tᶜ 1
        (@Set.piecewise ℂ (fun _ ↦ ℝ) B u_t g (Classical.decPred (· ∈ B))) := by
      rw [hpiece]
      change TauCeti.MemWkpLoc 2 K_tᶜ 1 (fun z ↦ w (S z))
      exact hw_wkp.comp_contDiffOn_diffeo (Φ := S) le_rfl isOpen_univ hS_cd.contDiffOn
        hS_inj.injOn (fun z _ ↦ hS_det_ne z) (subset_univ _) hS_maps_compl
    -- Dirichlet energy bound.
    have hDir_t_le : dirichletEnergyOn (Opens.interior K_tᶜ)
        (@Set.piecewise ℂ (fun _ ↦ ℝ) B u_t g (Classical.decPred (· ∈ B))) (B \ K_t) ≤
        dirichletEnergyOn (Opens.interior Kᶜ) w (B \ K) + ENNReal.ofReal (3 * t * N * E_W) := by
      have hsub_t : B \ K_t ⊆ (Opens.interior K_tᶜ : Set ℂ) := fun z hz ↦ by
        rw [Opens.coe_interior, hK_t_cl.isOpen_compl.interior_eq]; exact hz.2
      have hsub_0 : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := fun z hz ↦ by
        rw [Opens.coe_interior, hKcl.isOpen_compl.interior_eq]; exact hz.2
      rw [hpiece, dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu_t hsub_t,
        dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsub_0]
      have hBK_split : B \ K = ((B \ K) \ W) ∪ (W \ K) := by
        ext z; by_cases hzW : z ∈ W
        · simp [hzW, hW_sub_B hzW]
        · simp [hzW]
      have hBKt_split : B \ K_t = ((B \ K) \ W) ∪ (W \ K_t) := by
        ext z; by_cases hzW : z ∈ W
        · simp [hzW, hW_sub_B hzW]
        · simp [hzW, show z ∈ K_t ↔ z ∈ K by rw [hK_t_eq_pre, mem_preimage, hS_id_W z hzW]]
      have hm_WK : MeasurableSet (W \ K) := isOpen_ball.measurableSet.diff hKcl.measurableSet
      have hm_WKt : MeasurableSet (W \ K_t) := isOpen_ball.measurableSet.diff hK_t_cl.measurableSet
      have hdisj_BKt : Disjoint ((B \ K) \ W) (W \ K_t) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1
      have hdisj_BK : Disjoint ((B \ K) \ W) (W \ K) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1
      conv_lhs => rw [hBKt_split, lintegral_union hm_WKt hdisj_BKt]
      conv_rhs => rw [hBK_split, lintegral_union hm_WK hdisj_BK]
      have hout_eq : (∫⁻ z in (B \ K) \ W, ENNReal.ofReal (‖Du_t z‖ ^ 2)) =
          ∫⁻ z in (B \ K) \ W, ENNReal.ofReal (‖Du z‖ ^ 2) :=
        setLIntegral_congr_fun
          ((hBo.measurableSet.diff hKcl.measurableSet).diff isOpen_ball.measurableSet) fun z hz ↦ by
            simp [Du_t, hS_id_W z hz.2, hS_fderiv_out z hz.2]
      have hWKt_eq : W \ K_t = T '' (W \ K) := by
        ext z
        exact ⟨fun ⟨hzW, hzKt⟩ ↦ ⟨S z, ⟨(hS_mem_W z).2 hzW, fun h ↦ hzKt (by rwa [hK_t_eq_pre])⟩,
                hTS z⟩,
          by rintro ⟨x, ⟨hxW, hxK⟩, rfl⟩
             exact ⟨(hT_mem_W x).2 hxW, fun h ↦ hxK (by simpa [hK_t_eq_pre, hST] using h)⟩⟩
      have hin_le : (∫⁻ z in W \ K_t, ENNReal.ofReal (‖Du_t z‖ ^ 2)) ≤
          (∫⁻ x in W \ K, ENNReal.ofReal (‖Du x‖ ^ 2)) + ENNReal.ofReal (3 * t * N * E_W) := by
        rw [hWKt_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm_WK
          (fun x _ ↦ ((hT_cd.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
          (fun x₁ _ x₂ _ h ↦ by have := congrArg S h; simpa [hST] using this)]
        have hstep : (∫⁻ x in W \ K,
            ENNReal.ofReal |(fderiv ℝ T x).det| * ENNReal.ofReal (‖Du_t (T x)‖ ^ 2)) ≤
            ∫⁻ x in W \ K, (ENNReal.ofReal (‖Du x‖ ^ 2) +
              ENNReal.ofReal (3 * t * N * ‖Du x‖ ^ 2)) :=
          setLIntegral_mono_ae' hm_WK (Eventually.of_forall fun x _ ↦ by
            rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _)
              (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hDu_t_T : Du_t (T x) = (Du x).comp (fderiv ℝ S (T x)) := by simp [Du_t, hST]
            rw [hDu_t_T]; linarith [hjac_dir x])
        refine hstep.trans ?_
        have hDu_int_W : IntegrableOn (fun x ↦ ‖Du x‖ ^ 2) (W \ K) volume :=
          hDu_int_BK.mono_set (sdiff_subset_sdiff_left hW_sub_B)
        rw [lintegral_add_left' hDu_int_W.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
        refine add_le_add le_rfl ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hDu_int_W.const_mul (3 * t * N))
          (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
      rw [hout_eq, add_assoc]
      exact add_le_add le_rfl hin_le
    -- Hausdorff length decomposition and single real-valued inequality.
    let K₁ : Set ℂ := (fun s : ℝ ↦ (⟨s, φ s⟩ : ℂ)) '' Ioo (s₀ - ρ) (s₀ + ρ)
    let K₂ : Set ℂ := K \ K₁
    have hK₁_sub_K : K₁ ⊆ K := by
      rintro _ ⟨s, hs, rfl⟩
      have hs_abs : |s - s₀| ≤ ρ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hW : (⟨s, φ s⟩ : ℂ) ∈ W := hbox_sub_W ⟨s, φ s⟩ hs_abs (by linarith [hφ_mvt s s₀])
      have hmem : (⟨s, φ s⟩ : ℂ) ∈ K ∩ ball (0 : ℂ) R₀ := by rw [hK_eq]; exact ⟨hball_2ρ hW, rfl⟩
      exact hmem.1
    have hT_K₁ : T '' K₁ = (fun s : ℝ ↦ (⟨s, φ s + t * ψ s⟩ : ℂ)) '' Ioo (s₀ - ρ) (s₀ + ρ) := by
      ext z
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        have hs_abs : |s - s₀| < ρ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨s, hs, Complex.ext rfl (by simp [T, hη_graph s hs_abs])⟩
      · rintro ⟨s, hs, rfl⟩
        have hs_abs : |s - s₀| < ρ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨⟨s, φ s⟩, ⟨s, hs, rfl⟩, Complex.ext rfl (by simp [T, hη_graph s hs_abs])⟩
    have hT_id_K₂ : ∀ z ∈ K₂, T z = z := fun z hz ↦ by
      by_cases hzW : z ∈ W
      · have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := ⟨hz.1, hball_2ρ hzW⟩
        rw [hK_eq] at hmem
        have hnot : z.re ∉ Ioo (s₀ - ρ) (s₀ + ρ) := fun hs ↦
          hz.2 ⟨z.re, hs, Complex.ext rfl hmem.2.symm⟩
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
        refine hT_id_out z (Or.inl ?_)
        rcases hnot with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      · exact hT_id_W z hzW
    have hK_split : K = K₁ ∪ K₂ := (union_sdiff_cancel hK₁_sub_K).symm
    have hKt_split : K_t = (T '' K₁) ∪ K₂ := by
      change T '' K = (T '' K₁) ∪ K₂
      rw [hK_split, image_union]
      congr 1; ext z
      exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hT_id_K₂ x hx], fun hz ↦ ⟨z, hz, hT_id_K₂ z hz⟩⟩
    have hdisj_K : Disjoint K₁ K₂ := disjoint_sdiff_self_right
    have hdisj_Kt : Disjoint (T '' K₁) K₂ := Set.disjoint_left.2 fun z h1 h2 ↦ by
      obtain ⟨x, hx₁, rfl⟩ := h1
      have hx_eq : x = T x := by
        have := congrArg S (hT_id_K₂ (T x) h2).symm; simpa [hST] using this
      exact hdisj_K.le_bot ⟨hx₁, hx_eq.symm ▸ h2⟩
    have hm_K₁ : MeasurableSet K₁ := by
      have heq : K₁ = {z : ℂ | z.re ∈ Ioo (s₀ - ρ) (s₀ + ρ)} ∩ {z : ℂ | z.im = φ z.re} := by
        ext z
        exact ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl⟩,
          fun ⟨h1, h2⟩ ↦ ⟨z.re, h1, Complex.ext rfl h2.symm⟩⟩
      rw [heq]
      exact (measurableSet_Ioo.preimage Complex.continuous_re.measurable).inter
        (isClosed_eq Complex.continuous_im
          (hφ_cd.continuous.comp Complex.continuous_re)).measurableSet
    have hm_K₂ : MeasurableSet K₂ := hKcl.measurableSet.diff hm_K₁
    have hint_pert : IntegrableOn (fun s ↦
        Real.sqrt (1 + (deriv (fun r ↦ φ r + t * ψ r) s) ^ 2)) (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
      (((continuous_const.add (((hφ_cd.add (contDiff_const.mul hψ_cd)).continuous_deriv le_rfl).pow
        2)).sqrt).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_base : IntegrableOn (fun s ↦ Real.sqrt (1 + (deriv φ s) ^ 2))
        (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
      (((continuous_const.add ((hφ_cd.continuous_deriv le_rfl).pow
        2)).sqrt).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_lin : IntegrableOn (fun s ↦
        (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)) * deriv ψ s)
        (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
      ((((hφ_cd.continuous_deriv le_rfl).div
        ((continuous_const.add ((hφ_cd.continuous_deriv le_rfl).pow 2)).sqrt)
        (fun s ↦ (Real.sqrt_pos.2 (by dsimp; linarith [sq_nonneg (deriv φ s)])).ne')).mul
        (hψ_cd.continuous_deriv le_rfl)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hint_quad : IntegrableOn (fun s ↦ (deriv ψ s) ^ 2 / 2)
        (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
      ((((hψ_cd.continuous_deriv le_rfl).pow 2).div_const 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hTK₁_eq : μH[1] (T '' K₁) = ENNReal.ofReal (∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
        Real.sqrt (1 + (deriv (fun r ↦ φ r + t * ψ r) s) ^ 2)) := by
      rw [hT_K₁, hausdorffMeasure_graph_eq_lintegral (hφ_cd.add (contDiff_const.mul hψ_cd))
        measurableSet_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_pert
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
    have hK₁_eq : μH[1] K₁ = ENNReal.ofReal (∫ s in Ioo (s₀ - ρ) (s₀ + ρ),
        Real.sqrt (1 + (deriv φ s) ^ 2)) := by
      rw [hausdorffMeasure_graph_eq_lintegral hφ_cd measurableSet_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_base
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
    have hK₂_fin : μH[1] K₂ < ∞ := lt_of_le_of_lt (measure_mono sdiff_subset) hLen_fin
    have hLen_t_fin : μH[1] K_t < ∞ := by
      rw [hKt_split, measure_union hdisj_Kt hm_K₂, hTK₁_eq]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hK₂_fin⟩
    have hDir_t_fin : dirichletEnergyOn (Opens.interior K_tᶜ)
        (@Set.piecewise ℂ (fun _ ↦ ℝ) B u_t g (Classical.decPred (· ∈ B))) (B \ K_t) < ∞ :=
      hDir_t_le.trans_lt (ENNReal.add_lt_top.2 ⟨hDir_fin, ENNReal.ofReal_lt_top⟩)
    have hE_t_fin : msDirichletEnergy B g u_t K_t < ∞ := by
      rw [msDirichletEnergy_def]; exact ENNReal.add_lt_top.2 ⟨hDir_t_fin, hLen_t_fin⟩
    have hadm_t : IsMSDirichletAdmissible B g u_t K_t := by
      rw [isMSDirichletAdmissible_def]; exact ⟨hK_t_cl, hK_t_sub, hu_t_wkp, hE_t_fin⟩
    have hmin_toReal : (msDirichletEnergy B g u K).toReal ≤
        (msDirichletEnergy B g u_t K_t).toReal :=
      ENNReal.toReal_mono hE_t_fin.ne ((isMSDirichletMinimizer_iff.1 hmin).2 u_t K_t hadm_t)
    rw [msDirichletEnergy_def, msDirichletEnergy_def,
      ENNReal.toReal_add hDir_fin.ne hLen_fin.ne,
      ENNReal.toReal_add hDir_t_fin.ne hLen_t_fin.ne] at hmin_toReal
    have hDir_toReal : (dirichletEnergyOn (Opens.interior K_tᶜ)
        (@Set.piecewise ℂ (fun _ ↦ ℝ) B u_t g (Classical.decPred (· ∈ B))) (B \ K_t)).toReal ≤
        (dirichletEnergyOn (Opens.interior Kᶜ) w (B \ K)).toReal + 3 * t * N * E_W := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hDir_fin.ne, ENNReal.ofReal_ne_top⟩)
        hDir_t_le
      rwa [ENNReal.toReal_add hDir_fin.ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h1
    have hLen_toReal : (μH[1] K_t).toReal ≤
        (μH[1] K).toReal + (t * I_curv + t ^ 2 * I_quad) := by
      rw [hKt_split, measure_union hdisj_Kt hm_K₂, hK_split, measure_union hdisj_K hm_K₂,
        hTK₁_eq, hK₁_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hK₂_fin.ne,
        ENNReal.toReal_add ENNReal.ofReal_ne_top hK₂_fin.ne,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
      have hbl : IntegrableOn (fun s : ℝ ↦
          Real.sqrt (1 + (deriv φ s) ^ 2) +
            t * (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2) * deriv ψ s))
          (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
        hint_base.add (hint_lin.const_mul t)
      have hsum_int : IntegrableOn (fun s : ℝ ↦
          (Real.sqrt (1 + (deriv φ s) ^ 2) +
            t * (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2) * deriv ψ s)) +
          t ^ 2 * ((deriv ψ s) ^ 2 / 2)) (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
        hbl.add (hint_quad.const_mul (t ^ 2))
      have hle_int := integral_mono hint_pert hsum_int fun s ↦ by
        have hd : deriv (fun r ↦ φ r + t * ψ r) s = deriv φ s + t * deriv ψ s :=
          ((hφ_cd.differentiable one_ne_zero s).hasDerivAt.add
            (((hψ_cd.differentiable one_ne_zero s).hasDerivAt).const_mul t)).deriv
        rw [hd]
        have h := sqrt_one_add_sq_le_linear_quad (deriv φ s) (t * deriv ψ s)
        linarith [show (t * deriv ψ s) ^ 2 / 2 = t ^ 2 * ((deriv ψ s) ^ 2 / 2) by ring,
          show deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2) * (t * deriv ψ s) =
            t * (deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2) * deriv ψ s) by ring]
      rw [integral_add hbl (hint_quad.const_mul (t ^ 2)),
        integral_add hint_base (hint_lin.const_mul t), integral_const_mul, integral_const_mul]
        at hle_int
      linarith
    linarith
  -- Divide by `t > 0` and let `t → 0⁺` via `le_of_forall_pos_le_add`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := min (1 / (4 * (N + 1))) (ε / (I_quad + 1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htN : t * N ≤ 1 / 4 := by
    calc t * N ≤ (1 / (4 * (N + 1))) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN_nn
      _ ≤ (1 / (4 * (N + 1))) * (N + 1) := by gcongr; linarith
      _ = 1 / 4 := by field_simp
  have htQ : t * I_quad ≤ ε := by
    calc t * I_quad ≤ (ε / (I_quad + 1)) * I_quad :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hI_quad_nn
      _ ≤ (ε / (I_quad + 1)) * (I_quad + 1) := by gcongr; linarith
      _ = ε := by field_simp
  have h2 : 0 ≤ 3 * N * E_W + I_curv + t * I_quad :=
    nonneg_of_mul_nonneg_right (by linarith [hvar t ht htN]) ht
  linarith

/-! ### Weak-curvature-to-$C^{0, 1/2}$ Campanato lemma -/

/-- If a continuous function `g : ℝ → ℝ` satisfies the scale-invariant weak mean-curvature bound
`|∫_{Ioo (s₀ - ρ) (s₀ + ρ)} g(s) ψ'(s)| ≤ C_curv * (M₁ + C_m / ρ * M₀) * ρ^(3/2)` on `[-δ, δ]`,
then `g` is $(1/2)$-Hölder continuous on `[-(δ/8), δ/8]`. -/
private theorem holderOnWith_of_weak_curvature_bound
    {g : ℝ → ℝ} (hg : Continuous g) {δ C_curv C_m : ℝ} (_hδ : 0 < δ)
    (hC_curv : 0 ≤ C_curv) (hC_m : 0 ≤ C_m)
    (hbound : ∀ s₀ ∈ Icc (-δ) δ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → (∀ s : ℝ, ρ ≤ |s - s₀| → ψ s = 0) →
        ∀ M₀ M₁ : ℝ, 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ s : ℝ, |ψ s| ≤ M₀) → (∀ s : ℝ, |deriv ψ s| ≤ M₁) →
          |∫ s in Ioo (s₀ - ρ) (s₀ + ρ), g s * deriv ψ s| ≤
            C_curv * (M₁ + C_m / ρ * M₀) * ρ ^ (3 / 2 : ℝ)) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) g (Icc (-(δ / 8)) (δ / 8)) := by
  obtain ⟨θ, hθ_cd, hθ_nn, hθ_zero, hθ_int, -, -⟩ := exists_normalized_smooth_mollifier
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1).exists_isMaxOn
    (nonempty_Icc.2 (by norm_num)) hθ_cd.continuous.continuousOn
  set B_θ : ℝ := θ u₀ + 1
  have hB_θ_pos : 0 < B_θ := by linarith [hθ_nn u₀]
  have hθ_le : ∀ u : ℝ, θ u ≤ B_θ := fun u ↦ by
    by_cases hu : |u| ≤ 1
    · have hle : θ u ≤ θ u₀ := hu₀ (abs_le.1 hu)
      simp only [B_θ]; linarith
    · rw [hθ_zero u (by linarith)]; exact hB_θ_pos.le
  let A : ℝ → ℝ → ℝ := fun s₀ r ↦ ∫ u : ℝ, g (s₀ + r * u) * θ u
  -- General affine rescaling of a mollifier integral on `Ioo a b`.
  have hmol_setInt : ∀ (f : ℝ → ℝ) (c r a b : ℝ), 0 < r → a ≤ c - r / 2 → c + r / 2 ≤ b →
      (∫ u : ℝ, f (c + r * u) * θ u) = ∫ t in Ioo a b, f t * ((1 / r) * θ ((t - c) / r)) := by
    intro f c r a b hr ha hb
    have htr : (∫ u : ℝ, f (c + r * u) * θ u) = ∫ t : ℝ, f t * ((1 / r) * θ ((t - c) / r)) := by
      have h2 := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ f (t + c) * ((1 / r) * θ (t / r))) r
      have hshift : (∫ y : ℝ, f (y + c) * ((1 / r) * θ (y / r))) =
          ∫ t : ℝ, f t * ((1 / r) * θ ((t - c) / r)) := by
        simpa [add_sub_cancel_right] using
          integral_add_right_eq_self (fun t : ℝ ↦ f t * ((1 / r) * θ ((t - c) / r))) c
      rw [hshift, smul_eq_mul, abs_inv, abs_of_pos hr] at h2
      have hlhs : (∫ u : ℝ, f (r * u + c) * ((1 / r) * θ (r * u / r))) =
          r⁻¹ * ∫ u : ℝ, f (c + r * u) * θ u := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [mul_div_cancel_left₀ u hr.ne', add_comm (r * u) c]; ring
      rw [hlhs] at h2
      exact mul_left_cancel₀ (inv_ne_zero hr.ne') h2
    rw [htr, ← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (Eventually.of_forall fun t ht ↦ ?_)
    have hge : (1 / 2 : ℝ) ≤ |(t - c) / r| := by
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
      have hnot : ¬ (a < t ∧ t < b) := ht.2
      rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [hθ_zero _ hge, mul_zero, mul_zero]
  have hθ_scaled_int : ∀ (c r a b : ℝ), 0 < r → a ≤ c - r / 2 → c + r / 2 ≤ b →
      ∫ t in a..b, (1 / r) * θ ((t - c) / r) = 1 := fun c r a b hr ha hb ↦ by
    have h1 := hmol_setInt (fun _ ↦ 1) c r a b hr ha hb
    simp only [one_mul, hθ_int] at h1
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ b), integral_Ioc_eq_integral_Ioo, ← h1]
  have hdiff_bound : ∀ (s₀ ρ c₁ r₁ c₂ r₂ : ℝ), s₀ ∈ Icc (-δ) δ → 0 < ρ → ρ ≤ δ →
      0 < r₁ → 0 < r₂ →
      s₀ - ρ < c₁ - r₁ / 2 → c₁ + r₁ / 2 < s₀ + ρ →
      s₀ - ρ < c₂ - r₂ / 2 → c₂ + r₂ / 2 < s₀ + ρ →
      |A c₁ r₁ - A c₂ r₂| ≤
        C_curv * (((1 / r₁ + 1 / r₂) * B_θ) + C_m / ρ * 2) * ρ ^ (3 / 2 : ℝ) := by
    intro s₀ ρ c₁ r₁ c₂ r₂ hs₀ hρ hρ_le hr₁ hr₂ ha₁ hb₁ ha₂ hb₂
    let f₁ : ℝ → ℝ := fun t ↦ (1 / r₁) * θ ((t - c₁) / r₁)
    let f₂ : ℝ → ℝ := fun t ↦ (1 / r₂) * θ ((t - c₂) / r₂)
    let h : ℝ → ℝ := fun t ↦ f₁ t - f₂ t
    have hf₁_cd : ContDiff ℝ 1 f₁ :=
      contDiff_const.mul
        ((hθ_cd.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).div_const r₁))
    have hf₂_cd : ContDiff ℝ 1 f₂ :=
      contDiff_const.mul
        ((hθ_cd.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).div_const r₂))
    have hh_cont : Continuous h := hf₁_cd.continuous.sub hf₂_cd.continuous
    let ψ : ℝ → ℝ := fun s ↦ ∫ t in (s₀ - ρ)..s, h t
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (h s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
        (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
    have hψ_cd : ContDiff ℝ 1 ψ := by
      rw [contDiff_one_iff_deriv]
      exact ⟨fun s ↦ (hψ_deriv s).differentiableAt,
        by simpa [funext fun s ↦ (hψ_deriv s).deriv] using hh_cont⟩
    have hf_zero : ∀ t, t ≤ s₀ - ρ ∨ s₀ + ρ ≤ t → h t = 0 := fun t ht ↦ by
      have h1 : (1 / 2 : ℝ) ≤ |(t - c₁) / r₁| := by
        rw [abs_div, abs_of_pos hr₁, le_div_iff₀ hr₁]
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have h2 : (1 / 2 : ℝ) ≤ |(t - c₂) / r₂| := by
        rw [abs_div, abs_of_pos hr₂, le_div_iff₀ hr₂]
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      simp [h, f₁, f₂, hθ_zero _ h1, hθ_zero _ h2]
    have hψ_supp : ∀ s : ℝ, ρ ≤ |s - s₀| → ψ s = 0 := by
      intro s hs
      rcases le_or_gt s s₀ with hle | hgt
      · have hs_le : s ≤ s₀ - ρ := by rw [abs_of_nonpos (by linarith)] at hs; linarith
        dsimp only [ψ]
        rw [intervalIntegral.integral_symm, neg_eq_zero]
        exact (intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hs_le] at ht; exact hf_zero t (Or.inl ht.2)).trans
          intervalIntegral.integral_zero
      · have hs_ge : s₀ + ρ ≤ s := by rw [abs_of_pos (by linarith)] at hs; linarith
        dsimp only [ψ]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (s₀ - ρ) (s₀ + ρ))
          (hh_cont.intervalIntegrable (s₀ + ρ) s),
          intervalIntegral.integral_sub (hf₁_cd.continuous.intervalIntegrable _ _)
            (hf₂_cd.continuous.intervalIntegrable _ _),
          hθ_scaled_int c₁ r₁ (s₀ - ρ) (s₀ + ρ) hr₁ ha₁.le hb₁.le,
          hθ_scaled_int c₂ r₂ (s₀ - ρ) (s₀ + ρ) hr₂ ha₂.le hb₂.le, sub_self, zero_add]
        exact (intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hs_ge] at ht; exact hf_zero t (Or.inr ht.1)).trans
          intervalIntegral.integral_zero
    have hψ_bd : ∀ s : ℝ, |ψ s| ≤ 2 := by
      intro s
      by_cases hs : ρ ≤ |s - s₀|
      · rw [hψ_supp s hs, abs_zero]; norm_num
      · push Not at hs
        have h1 : s₀ - ρ ≤ s := by linarith [(abs_lt.1 hs).1]
        have h2 : s ≤ s₀ + ρ := by linarith [(abs_lt.1 hs).2]
        dsimp only [ψ]
        rw [intervalIntegral.integral_sub (hf₁_cd.continuous.intervalIntegrable _ _)
          (hf₂_cd.continuous.intervalIntegrable _ _)]
        have hi₁_nn : 0 ≤ ∫ t in (s₀ - ρ)..s, f₁ t :=
          intervalIntegral.integral_nonneg h1 fun t _ ↦ mul_nonneg (by positivity) (hθ_nn _)
        have hi₂_nn : 0 ≤ ∫ t in (s₀ - ρ)..s, f₂ t :=
          intervalIntegral.integral_nonneg h1 fun t _ ↦ mul_nonneg (by positivity) (hθ_nn _)
        have htail₁ : 0 ≤ ∫ t in s..(s₀ + ρ), f₁ t :=
          intervalIntegral.integral_nonneg h2 fun t _ ↦ mul_nonneg (by positivity) (hθ_nn _)
        have htail₂ : 0 ≤ ∫ t in s..(s₀ + ρ), f₂ t :=
          intervalIntegral.integral_nonneg h2 fun t _ ↦ mul_nonneg (by positivity) (hθ_nn _)
        have hi₁_le : ∫ t in (s₀ - ρ)..s, f₁ t ≤ 1 := by
          have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hf₁_cd.continuous.intervalIntegrable (s₀ - ρ) s)
            (hf₁_cd.continuous.intervalIntegrable s (s₀ + ρ))
          have htot := hθ_scaled_int c₁ r₁ (s₀ - ρ) (s₀ + ρ) hr₁ ha₁.le hb₁.le
          change ∫ t in (s₀ - ρ)..(s₀ + ρ), f₁ t = 1 at htot
          linarith
        have hi₂_le : ∫ t in (s₀ - ρ)..s, f₂ t ≤ 1 := by
          have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hf₂_cd.continuous.intervalIntegrable (s₀ - ρ) s)
            (hf₂_cd.continuous.intervalIntegrable s (s₀ + ρ))
          have htot := hθ_scaled_int c₂ r₂ (s₀ - ρ) (s₀ + ρ) hr₂ ha₂.le hb₂.le
          change ∫ t in (s₀ - ρ)..(s₀ + ρ), f₂ t = 1 at htot
          linarith
        rw [abs_le]; constructor <;> linarith
    have hψ'_bd : ∀ s : ℝ, |deriv ψ s| ≤ (1 / r₁ + 1 / r₂) * B_θ := by
      intro s
      rw [(hψ_deriv s).deriv]
      have h1 : |f₁ s| ≤ (1 / r₁) * B_θ := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (hθ_nn _))]
        exact mul_le_mul_of_nonneg_left (hθ_le _) (by positivity)
      have h2 : |f₂ s| ≤ (1 / r₂) * B_θ := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (hθ_nn _))]
        exact mul_le_mul_of_nonneg_left (hθ_le _) (by positivity)
      linarith [abs_sub (f₁ s) (f₂ s)]
    have hint_eq : A c₁ r₁ - A c₂ r₂ = ∫ s in Ioo (s₀ - ρ) (s₀ + ρ), g s * deriv ψ s := by
      dsimp only [A]
      rw [hmol_setInt g c₁ r₁ (s₀ - ρ) (s₀ + ρ) hr₁ ha₁.le hb₁.le,
        hmol_setInt g c₂ r₂ (s₀ - ρ) (s₀ + ρ) hr₂ ha₂.le hb₂.le]
      have hi₁ : IntegrableOn (fun t ↦ g t * f₁ t) (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
        ((hg.mul hf₁_cd.continuous).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      have hi₂ : IntegrableOn (fun t ↦ g t * f₂ t) (Ioo (s₀ - ρ) (s₀ + ρ)) volume :=
        ((hg.mul hf₂_cd.continuous).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      change (∫ t in Ioo (s₀ - ρ) (s₀ + ρ), g t * f₁ t) -
        (∫ t in Ioo (s₀ - ρ) (s₀ + ρ), g t * f₂ t) = _
      rw [← integral_sub hi₁ hi₂]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [(hψ_deriv s).deriv]; simp only [h, f₁, f₂]; ring
    rw [hint_eq]
    exact hbound s₀ hs₀ ρ hρ hρ_le ψ hψ_cd hψ_supp 2 ((1 / r₁ + 1 / r₂) * B_θ)
      (by norm_num) (by positivity) hψ_bd hψ'_bd
  set C_step : ℝ := C_curv * (3 * B_θ + 2 * C_m)
  have hdyadic : ∀ s₀ ∈ Icc (-δ) δ, ∀ r : ℝ, 0 < r → r ≤ δ →
      |A s₀ (r / 2) - A s₀ r| ≤ C_step * r ^ (1 / 2 : ℝ) := fun s₀ hs₀ r hr hr_le ↦ by
    have h := hdiff_bound s₀ r s₀ (r / 2) s₀ r hs₀ hr hr_le (half_pos hr) hr
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine h.trans_eq ?_
    rw [show r ^ (3 / 2 : ℝ) = r * r ^ (1 / 2 : ℝ) by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]; simp only [C_step]; ring
  have hA_tendsto : ∀ s₀ : ℝ, ∀ r : ℝ, 0 < r →
      Tendsto (fun n : ℕ ↦ A s₀ (r / 2 ^ n)) atTop (𝓝 (g s₀)) := by
    intro s₀ r hr
    have hθ_cs : HasCompactSupport θ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun u hu ↦ by
          by_contra hnot
          apply hu; apply hθ_zero
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hg_cont⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (half_pos hε)
    have htend : Tendsto (fun n : ℕ ↦ r / 2 ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, one_div, inv_pow, mul_zero] using
        (tendsto_const_nhds (x := r)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htend) η hη
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hrn_pos : 0 < r / 2 ^ n := by positivity
    have hrn_lt : r / 2 ^ n < η := by
      have h := hN₀ n hn; rwa [Real.dist_eq, sub_zero, abs_of_pos hrn_pos] at h
    rw [Real.dist_eq]
    have hsub : A s₀ (r / 2 ^ n) - g s₀ = ∫ u : ℝ, (g (s₀ + r / 2 ^ n * u) - g s₀) * θ u := by
      have hint1 : Integrable (fun u : ℝ ↦ g (s₀ + r / 2 ^ n * u) * θ u) volume :=
        ((hg.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
          hθ_cd.continuous).integrable_of_hasCompactSupport hθ_cs.mul_left
      have hint2 : Integrable (fun u : ℝ ↦ g s₀ * θ u) volume :=
        (continuous_const.mul hθ_cd.continuous).integrable_of_hasCompactSupport hθ_cs.mul_left
      have heq : g s₀ = ∫ u : ℝ, g s₀ * θ u := by rw [integral_const_mul, hθ_int, mul_one]
      conv_lhs => rw [heq]
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
    rw [hsub, ← Real.norm_eq_abs]
    have hint_ε : Integrable (fun u : ℝ ↦ (ε / 2) * θ u) volume :=
      (continuous_const.mul hθ_cd.continuous).integrable_of_hasCompactSupport hθ_cs.mul_left
    have hint_n : Integrable (fun u : ℝ ↦ ‖(g (s₀ + r / 2 ^ n * u) - g s₀) * θ u‖) volume :=
      (((hg.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const).mul hθ_cd.continuous).norm.integrable_of_hasCompactSupport
        hθ_cs.mul_left.norm
    have hle : ‖∫ u : ℝ, (g (s₀ + r / 2 ^ n * u) - g s₀) * θ u‖ ≤ ∫ u : ℝ, (ε / 2) * θ u :=
      (norm_integral_le_integral_norm _).trans (integral_mono hint_n hint_ε fun u ↦ by
        by_cases hu : (1 / 2 : ℝ) ≤ |u|
        · simp [hθ_zero u hu]
        · push Not at hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_nn u)]
          have hdist : dist (s₀ + r / 2 ^ n * u) s₀ < η := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hrn_pos]
            nlinarith [abs_nonneg u]
          have hg_lt := hg_cont hdist; rw [Real.dist_eq] at hg_lt
          exact mul_le_mul_of_nonneg_right hg_lt.le (hθ_nn u))
    rw [integral_const_mul, hθ_int, mul_one] at hle
    linarith
  have hgeom_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / Real.sqrt 2) ^ k ≤ 4 := fun n ↦ by
    have hsqrt_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hq_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 hsqrt_gt
    rw [geom_sum_eq hq_lt.ne n]
    have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by linarith
    have hsqrt_ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hden_ge : 1 / 4 ≤ 1 - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 ≤ 3 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
      linarith
    rw [show ((1 / Real.sqrt 2) ^ n - 1) / (1 / Real.sqrt 2 - 1) =
        (1 - (1 / Real.sqrt 2) ^ n) / (1 - 1 / Real.sqrt 2) by
          rw [← neg_div_neg_eq]; ring_nf,
      div_le_iff₀ hden_pos]
    have hpow_nn : 0 ≤ (1 / Real.sqrt 2) ^ n := by positivity
    linarith
  have hg_sub_A : ∀ s₀ ∈ Icc (-δ) δ, ∀ r : ℝ, 0 < r → r ≤ δ →
      |g s₀ - A s₀ r| ≤ 4 * C_step * r ^ (1 / 2 : ℝ) := by
    intro s₀ hs₀ r hr hr_le
    have hstep_n : ∀ n : ℕ, |A s₀ (r / 2 ^ n) - A s₀ r| ≤
        C_step * r ^ (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / Real.sqrt 2) ^ k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hrn_le : r / 2 ^ n ≤ δ := (div_le_self hr.le (one_le_pow₀ (by norm_num))).trans hr_le
        have hstep := hdyadic s₀ hs₀ (r / 2 ^ n) (by positivity) hrn_le
        have hpow_eq : (r / 2 ^ n) ^ (1 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * (1 / Real.sqrt 2) ^ n := by
          rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm (n : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_natCast, ← inv_pow, ← one_div, Real.sqrt_eq_rpow]
        rw [show r / 2 ^ (n + 1) = (r / 2 ^ n) / 2 by rw [pow_succ]; ring,
          Finset.sum_range_succ, mul_add]
        have htri := abs_add_le (A s₀ ((r / 2 ^ n) / 2) - A s₀ (r / 2 ^ n))
          (A s₀ (r / 2 ^ n) - A s₀ r)
        rw [sub_add_sub_cancel] at htri
        rw [hpow_eq] at hstep
        linarith
    exact le_of_tendsto (((hA_tendsto s₀ r hr).sub_const (A s₀ r)).abs)
      (Eventually.of_forall fun n ↦
        (hstep_n n).trans (by
          calc C_step * r ^ (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / Real.sqrt 2) ^ k
              ≤ C_step * r ^ (1 / 2 : ℝ) * 4 :=
                mul_le_mul_of_nonneg_left (hgeom_sum n) (by positivity)
            _ = 4 * C_step * r ^ (1 / 2 : ℝ) := by ring))
  -- Step 3: Center shift + triangle inequality on `Icc (-(δ / 8)) (δ / 8)`.
  set C_shift : ℝ := C_curv * (4 * B_θ + 2 * C_m) * Real.sqrt 2
  set C_tot : ℝ := 8 * C_step + C_shift
  refine ⟨⟨C_tot, by positivity⟩, HolderOnWith.of_dist_le fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  by_cases hEq : s₁ = s₂
  · subst hEq; simp
  set r : ℝ := |s₁ - s₂|
  have hr_pos : 0 < r := abs_pos.2 (sub_ne_zero.2 hEq)
  have hr_le_q : r ≤ δ / 4 := abs_le.2 ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
  have hs₁_in : s₁ ∈ Icc (-δ) δ := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hs₂_in : s₂ ∈ Icc (-δ) δ := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  set s_mid : ℝ := (s₁ + s₂) / 2
  have hs_mid_in : s_mid ∈ Icc (-δ) δ :=
    ⟨by simp only [s_mid]; linarith [hs₁.1, hs₂.1], by simp only [s_mid]; linarith [hs₁.2, hs₂.2]⟩
  have h1_mid : |s₁ - s_mid| = r / 2 := by
    rw [show s₁ - s_mid = (s₁ - s₂) / 2 by simp only [s_mid]; ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2_mid : |s₂ - s_mid| = r / 2 := by
    rw [show s₂ - s_mid = -(s₁ - s₂) / 2 by simp only [s_mid]; ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hshift : |A s₁ r - A s₂ r| ≤ C_shift * r ^ (1 / 2 : ℝ) := by
    have h := hdiff_bound s_mid (2 * r) s₁ r s₂ r hs_mid_in (by positivity) (by linarith)
      hr_pos hr_pos
      (by linarith [(abs_le.1 h1_mid.le).1, hr_pos]) (by linarith [(abs_le.1 h1_mid.le).2, hr_pos])
      (by linarith [(abs_le.1 h2_mid.le).1, hr_pos]) (by linarith [(abs_le.1 h2_mid.le).2, hr_pos])
    refine h.trans_eq ?_
    rw [show (2 * r) ^ (3 / 2 : ℝ) = (2 * r) * (Real.sqrt 2 * r ^ (1 / 2 : ℝ)) by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr_pos.le, Real.sqrt_eq_rpow]]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]; simp only [C_shift]; ring
  have htri : |g s₁ - g s₂| ≤ C_tot * r ^ (1 / 2 : ℝ) := by
    have h1 := hg_sub_A s₁ hs₁_in r hr_pos (by linarith)
    have h2 := hg_sub_A s₂ hs₂_in r hr_pos (by linarith)
    have ht1 := abs_add_le (g s₁ - A s₁ r) (A s₁ r - A s₂ r)
    have ht2 := abs_add_le (g s₁ - A s₂ r) (A s₂ r - g s₂)
    rw [sub_add_sub_cancel] at ht1 ht2
    rw [abs_sub_comm (A s₂ r) (g s₂)] at ht2
    simp only [C_tot]; linarith
  rw [Real.dist_eq, Real.dist_eq]
  change |g s₁ - g s₂| ≤ C_tot * r ^ ((1 / 2 : ℝ≥0) : ℝ)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using htri

/-! ### Inverting `g(s) = φ'(s) / √(1 + φ'(s)²)` and main $C^{1, 1/2}$ graph theorem -/

/-- On `[-(1/4), 1/4]`, the inverse map `t ↦ t / √(1 - t²)` is `2`-Lipschitz. -/
private theorem abs_div_sqrt_one_sub_sq_sub_le {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    |a / Real.sqrt (1 - a ^ 2) - b / Real.sqrt (1 - b ^ 2)| ≤ 2 * |a - b| := by
  let f : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 - t ^ 2)
  have hderiv : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      HasDerivAt f (1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 4 := abs_le.2 ht
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs t, abs_nonneg t]
    have hpos : 0 < 1 - t ^ 2 := by linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.2 hpos
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
        (-(2 * t ^ (2 - 1)) / (2 * Real.sqrt (1 - t ^ 2))) t := h1.sqrt hpos.ne'
    have h3 := (hasDerivAt_id t).div h2 hsqrt_pos.ne'
    have hfun : f = (id : ℝ → ℝ) / (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) := rfl
    rw [hfun]
    convert h3 using 1
    have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_pos.ne']
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, id_eq]
    nlinarith [hsq]
  have hbound : ∀ t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), ‖deriv f t‖ ≤ 2 := by
    intro t ht
    rw [(hderiv t ht).deriv, Real.norm_eq_abs]
    have ht_abs : |t| ≤ 1 / 4 := abs_le.2 ht
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs t, abs_nonneg t]
    have hpos : 0 < 1 - t ^ 2 := by linarith
    have hsqrt_ge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - t ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hden_pos : 0 < (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) :=
      mul_pos hpos (Real.sqrt_pos.2 hpos)
    rw [abs_of_pos (by positivity), div_le_iff₀ hden_pos]
    nlinarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc (-(1 / 4 : ℝ)) (1 / 4))
    (C := 2) (fun t ht ↦ (hderiv t ht).differentiableAt) hbound (convex_Icc _ _)
    (abs_le.1 hb) (abs_le.1 ha)
  simpa [f, Real.norm_eq_abs] using h

/-- **Local $C^{1, 1/2}$ graph regularity of an interior $C^1$ regular arc.**
Near any interior $C^1$ regular arc point `x ∈ B` of a Dirichlet Mumford–Shah minimizer `(u, K)`,
there exist an affine isometry `e : ℂ ≃ᵃⁱ[ℝ] ℂ` with `e 0 = x`, a radius `R₀ > 0`, a global $C^1$
function `φ : ℝ → ℝ` with `φ 0 = 0`, `deriv φ 0 = 0`, and small slope, and a radius `δ₂ > 0`
such that `e ⁻¹' K` is the graph of `φ` inside `ball 0 R₀ ⊆ e ⁻¹' B` and `deriv φ` is
`(1 / 2)`-Hölder continuous on `Icc (-δ₂) δ₂`. -/
theorem exists_c1Half_graph_of_isC1RegularArcPoint
    {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K)
    {x : ℂ} (hxB : x ∈ B) (hreg : IsC1RegularArcPoint K x) :
    ∃ (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (R₀ : ℝ) (φ : ℝ → ℝ) (δ₂ : ℝ) (Kφ : ℝ≥0),
      e 0 = x ∧ 0 < R₀ ∧ ball (0 : ℂ) R₀ ⊆ e ⁻¹' B ∧
      ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧ (∀ s : ℝ, |deriv φ s| ≤ 1 / 4) ∧
      (e ⁻¹' K) ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re} ∧
      0 < δ₂ ∧ δ₂ ≤ R₀ / 4 ∧
      HolderOnWith Kφ (1 / 2 : ℝ≥0) (deriv φ) (Icc (-δ₂) δ₂) := by
  obtain ⟨ε_slope, hε_slope, hmorrey⟩ := exists_morrey_gradient_decay_of_c1_graph
  set ε : ℝ := min (1 / 4 : ℝ) ε_slope
  have hε : 0 < ε := lt_min (by norm_num) hε_slope
  obtain ⟨e, R₀, φ, he0, hR₀, hballB, hφ_cd, hφ0, hφ'0, hφ_lip, -, hK_eq⟩ :=
    exists_c1_graph_of_isC1RegularArcPoint hBo hxB hreg hε
  have hφ_quarter : ∀ s : ℝ, |deriv φ s| ≤ 1 / 4 := fun s ↦ (hφ_lip s).trans (min_le_left _ _)
  have hφ_eps : ∀ s : ℝ, |deriv φ s| ≤ ε_slope := fun s ↦ (hφ_lip s).trans (min_le_right _ _)
  have hmin' : IsMSDirichletMinimizer (e ⁻¹' B) (g ∘ e) (u ∘ e) (e ⁻¹' K) :=
    isMSDirichletMinimizer_comp_affineIsometryEquiv e hmin
  have hBo' : IsOpen (e ⁻¹' B) := hBo.preimage e.continuous
  obtain ⟨Du, hDu, hDu_L2⟩ := exists_weakFDeriv_of_isMSDirichletMinimizer hmin'
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hdecay⟩ :=
    hmorrey hBo' hmin' hR₀ hφ_cd hφ0 hφ_eps hballB hK_eq hDu hDu_L2
  obtain ⟨χ, hχ_cd, hχ_bd, hχ_one, hχ_zero, M_χ, hM_χ, hχ_deriv⟩ := exists_smooth_bump_unit
  set δ : ℝ := min (δ₁ / 2) (R₀ / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (by positivity)
  let curv : ℝ → ℝ := fun s ↦ deriv φ s / Real.sqrt (1 + (deriv φ s) ^ 2)
  have hcurv_cont : Continuous curv :=
    (hφ_cd.continuous_deriv le_rfl).div
      ((continuous_const.add ((hφ_cd.continuous_deriv le_rfl).pow 2)).sqrt)
      (fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  have hcurv_bd : ∀ s₀ ∈ Icc (-δ) δ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → (∀ s : ℝ, ρ ≤ |s - s₀| → ψ s = 0) →
        ∀ M₀ M₁ : ℝ, 0 ≤ M₀ → 0 ≤ M₁ →
          (∀ s : ℝ, |ψ s| ≤ M₀) → (∀ s : ℝ, |deriv ψ s| ≤ M₁) →
          |∫ s in Ioo (s₀ - ρ) (s₀ + ρ), curv s * deriv ψ s| ≤
            (3 * C₁ * (2 : ℝ) ^ (3 / 2 : ℝ)) * (M₁ + (2 * M_χ) / ρ * M₀) * ρ ^ (3 / 2 : ℝ) := by
    intro s₀ hs₀ ρ hρ hρ_le ψ hψ_cd hψ_supp M₀ M₁ hM₀ hM₁ hψ_bd hψ'_bd
    have hs₀_in : s₀ ∈ Icc (-δ₁) δ₁ :=
      ⟨by linarith [hs₀.1, min_le_left (δ₁ / 2) (R₀ / 4)],
       by linarith [hs₀.2, min_le_left (δ₁ / 2) (R₀ / 4)]⟩
    have hdec_2ρ := hdecay s₀ hs₀_in (2 * ρ) (by positivity)
      (by linarith [min_le_left (δ₁ / 2) (R₀ / 4)])
    have hball_2ρ : ball (⟨s₀, φ s₀⟩ : ℂ) (2 * ρ) ⊆ ball (0 : ℂ) R₀ :=
      (ball_subset_ball (by linarith)).trans hdec_2ρ.1
    have h1 := abs_integral_curvature_le_of_c1_graph hBo' hmin' hφ_cd hφ_quarter hballB hK_eq
      hDu hDu_L2 hχ_cd hχ_bd hχ_one hχ_zero hM_χ hχ_deriv hρ hball_2ρ hψ_cd hψ_supp
      hM₀ hM₁ hψ_bd hψ'_bd
    have hmul_pow : (2 * ρ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hρ.le
    calc |∫ s in Ioo (s₀ - ρ) (s₀ + ρ), curv s * deriv ψ s|
        ≤ 3 * (M₁ + 2 * M_χ / ρ * M₀) *
            ∫ z in ball (⟨s₀, φ s₀⟩ : ℂ) (2 * ρ) \ (e ⁻¹' K), ‖Du z‖ ^ 2 := h1
      _ ≤ 3 * (M₁ + 2 * M_χ / ρ * M₀) * (C₁ * (2 * ρ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdec_2ρ.2 (by positivity)
      _ = (3 * C₁ * (2 : ℝ) ^ (3 / 2 : ℝ)) * (M₁ + (2 * M_χ) / ρ * M₀) * ρ ^ (3 / 2 : ℝ) := by
          rw [hmul_pow]; ring
  obtain ⟨K_c, hK_c⟩ := holderOnWith_of_weak_curvature_bound hcurv_cont hδ_pos
    (by positivity) (by positivity) hcurv_bd
  have hcurv_abs : ∀ s : ℝ, |curv s| ≤ 1 / 4 := fun s ↦ by
    dsimp only [curv]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
    have hge : 1 ≤ Real.sqrt (1 + (deriv φ s) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (deriv φ s) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (deriv φ s)])
    exact (div_le_self (abs_nonneg _) hge).trans (hφ_quarter s)
  have hinv_eq : ∀ s : ℝ, deriv φ s = curv s / Real.sqrt (1 - (curv s) ^ 2) := fun s ↦ by
    dsimp only [curv]
    set d : ℝ := deriv φ s
    set R : ℝ := Real.sqrt (1 + d ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
    have hsub : 1 - (d / R) ^ 2 = (1 / R) ^ 2 := by
      field_simp [hR_pos.ne']; linarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + d ^ 2)]
    rw [hsub, Real.sqrt_sq (by positivity)]
    field_simp [hR_pos.ne']
  refine ⟨e, R₀, φ, δ / 8, 2 * K_c, he0, hR₀, hballB, hφ_cd, hφ0, hφ'0, hφ_quarter, hK_eq,
    by positivity, by linarith [min_le_right (δ₁ / 2) (R₀ / 4)], ?_⟩
  refine HolderOnWith.of_dist_le fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Real.dist_eq, hinv_eq s₁, hinv_eq s₂]
  have h2 := hK_c.dist_le hs₁ hs₂; rw [Real.dist_eq] at h2
  calc |curv s₁ / Real.sqrt (1 - curv s₁ ^ 2) - curv s₂ / Real.sqrt (1 - curv s₂ ^ 2)|
      ≤ 2 * |curv s₁ - curv s₂| := abs_div_sqrt_one_sub_sq_sub_le (hcurv_abs s₁) (hcurv_abs s₂)
    _ ≤ 2 * ((K_c : ℝ) * dist s₁ s₂ ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = ((2 * K_c : ℝ≥0) : ℝ) * dist s₁ s₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := by push_cast; ring

end PaperLib.MumfordShah
