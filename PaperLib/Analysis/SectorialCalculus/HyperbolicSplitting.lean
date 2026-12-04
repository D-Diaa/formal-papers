/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.RealAnalyticSemigroup
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
public import TauCeti.Analysis.Contour.Curve.Rectangle

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-!
# Hyperbolic Spectral Splitting for Real Sectorial Operators

Develops conjugation symmetry of rectangle Riesz projections, real spectral projections, and
automatic exponential dichotomy (hyperbolic spectral splitting) for real sectorial operators
(Henry [1981, §1.5]).

## Main declarations

* `LinearPMap.conj_cycleIntegral_symmRect`, `LinearPMap.rieszProjection_symmRect_comm_conj`:
  conjugation symmetry of rectangle contour integrals and complexified Riesz projections.
* `LinearPMap.realRieszProjection`, `LinearPMap.complexify_realRieszProjection`,
  `LinearPMap.isInvariantIdempotent_realRieszProjection`,
  `LinearPMap.range_realRieszProjection_le_domain`: real Riesz projection on symmetric
  rectangles and invariant-idempotent reduction.
* `LinearPMap.realPartOnRange`, `LinearPMap.complexify_partKer_spectrum`,
  `LinearPMap.hasCompactResolvent_partKer`: bounded range restriction, complementary spectrum,
  and compact-resolvent / finite-dimensionality transfer.

## Source correspondence

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981, §1.5.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval NNReal Real

namespace LinearPMap

open TauCeti TauCeti.Complexification

/-! ### 1. Conjugation symmetry and real rectangle Riesz projections -/

section RealRieszProjection

private def conjRealCLE (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Complexification Y ≃L[ℝ] Complexification Y where
  toFun := conj Y
  invFun := conj Y
  map_add' u v := (conj Y).map_add u v
  map_smul' r z := by apply Complexification.ext <;> simp
  left_inv := conj_conj
  right_inv := conj_conj
  continuous_toFun := by simpa only [coe_conjCLE] using (conjCLE Y).continuous
  continuous_invFun := by simpa only [coe_conjCLE] using (conjCLE Y).continuous

private lemma coe_conjRealCLM {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : Complexification Y) : (conjRealCLE Y).toContinuousLinearMap z = conj Y z :=
  rfl

private lemma trace_rectPolygon_contourCycle (z w : ℂ) :
    Cycle.trace (Complex.rectPolygon z w).contourCycle = frontier (Complex.Rectangle z w) := by
  rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]

private lemma cycle_integral_rectPolygon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z w : ℂ} {f : ℂ → E} (hf : ContinuousOn f (frontier (Complex.Rectangle z w))) :
    Cycle.integral f (Complex.rectPolygon z w).contourCycle =
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I)) := by
  rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.integral_of_raw,
    Nat.cast_ofNat, ← Complex.rectBoundary_def]
  exact Complex.integral_rectBoundary hf

private lemma symmRect_frontier_eq (r₁ r₂ h : ℝ) :
    frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
        ((r₂ : ℂ) + (h : ℂ) * Complex.I)) =
      [[r₁, r₂]] ×ℂ {-h, h} ∪ {r₁, r₂} ×ℂ [[-h, h]] := by
  rw [Complex.frontier_rectangle]
  have h1 : ((r₁ : ℂ) - (h : ℂ) * Complex.I).re = r₁ := by simp
  have h2 : ((r₁ : ℂ) - (h : ℂ) * Complex.I).im = -h := by simp
  have h3 : ((r₂ : ℂ) + (h : ℂ) * Complex.I).re = r₂ := by simp
  have h4 : ((r₂ : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
  rw [h1, h2, h3, h4]

private lemma frontier_symmRect_mem_of_horiz {r₁ r₂ h x : ℝ} (hx : x ∈ [[r₁, r₂]]) :
    (x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I ∈
        frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ∧
      (x : ℂ) + (h : ℂ) * Complex.I ∈
        frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)) := by
  rw [symmRect_frontier_eq]
  exact ⟨Or.inl ⟨by simpa using hx, by simp⟩, Or.inl ⟨by simpa using hx, by simp⟩⟩

private lemma frontier_symmRect_mem_of_vert {r₁ r₂ h y : ℝ} (hy : y ∈ [[-h, h]]) :
    (r₂ : ℂ) + (y : ℂ) * Complex.I ∈
        frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ∧
      (r₁ : ℂ) + (y : ℂ) * Complex.I ∈
        frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)) := by
  rw [symmRect_frontier_eq]
  exact ⟨Or.inr ⟨by simp, by simpa using hy⟩, Or.inr ⟨by simp, by simpa using hy⟩⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Conjugation symmetry of symmetric rectangle contour integrals**: if `f` is continuous on
`frontier (Complex.Rectangle (r₁ - h * I) (r₂ + h * I))` and satisfies `f (star s) = conj X (f s)`
along the boundary, then `conj X` negates the contour integral of `f` around the rectangle. -/
theorem conj_cycleIntegral_symmRect {r₁ r₂ h : ℝ} {f : ℂ → Complexification X}
    (hf : ContinuousOn f (frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I))))
    (hsym : ∀ s ∈ frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)), f (star s) = conj X (f s)) :
    conj X (Cycle.integral f
      (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
        ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle) =
      -Cycle.integral f
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  have hzr : z.re = r₁ := by simp [z]
  have hzi : z.im = -h := by simp [z]
  have hwr : w.re = r₂ := by simp [w]
  have hwi : w.im = h := by simp [w]
  have hbot_int : IntervalIntegrable
      (fun x : ℝ ↦ f ((x : ℂ) + (z.im : ℂ) * Complex.I)) volume z.re w.re := by
    rw [hzr, hwr, hzi]; exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) fun x hx ↦
        (frontier_symmRect_mem_of_horiz (by simpa using hx)).1)
  have htop_int : IntervalIntegrable
      (fun x : ℝ ↦ f ((x : ℂ) + (w.im : ℂ) * Complex.I)) volume z.re w.re := by
    rw [hzr, hwr, hwi]; exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) fun x hx ↦
        (frontier_symmRect_mem_of_horiz (by simpa using hx)).2)
  have hright_int : IntervalIntegrable
      (fun y : ℝ ↦ f ((w.re : ℂ) + (y : ℂ) * Complex.I)) volume z.im w.im := by
    rw [hwr, hzi, hwi]; exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦
        (frontier_symmRect_mem_of_vert (by simpa using hy)).1)
  have hleft_int : IntervalIntegrable
      (fun y : ℝ ↦ f ((z.re : ℂ) + (y : ℂ) * Complex.I)) volume z.im w.im := by
    rw [hzr, hzi, hwi]; exact ContinuousOn.intervalIntegrable
      (hf.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦
        (frontier_symmRect_mem_of_vert (by simpa using hy)).2)
  let B := ∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I)
  let T := ∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I)
  let R := ∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)
  let L := ∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I)
  have hconj_I (v : Complexification X) : conj X (Complex.I • v) = -(Complex.I • conj X v) := by
    rw [LinearMap.map_smulₛₗ, Complex.conj_I, neg_smul]
  have hconj_B : conj X B = T := by
    change (conjRealCLE X).toContinuousLinearMap B = T; dsimp only [B]
    rw [← (conjRealCLE X).toContinuousLinearMap.intervalIntegral_comp_comm hbot_int]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hzr, hwr] at hx
    have hmem : (x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I ∈ frontier (Complex.Rectangle z w) :=
      (frontier_symmRect_mem_of_horiz (by simpa using hx)).1
    have hstar : star ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
        (x : ℂ) + (h : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [coe_conjRealCLM, hzi, hwi]
    simpa [hstar] using (hsym _ hmem).symm
  have hconj_T : conj X T = B := by
    change (conjRealCLE X).toContinuousLinearMap T = B; dsimp only [T]
    rw [← (conjRealCLE X).toContinuousLinearMap.intervalIntegral_comp_comm htop_int]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hzr, hwr] at hx
    have hmem : (x : ℂ) + (h : ℂ) * Complex.I ∈ frontier (Complex.Rectangle z w) :=
      (frontier_symmRect_mem_of_horiz (by simpa using hx)).2
    have hstar : star ((x : ℂ) + (h : ℂ) * Complex.I) =
        (x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [coe_conjRealCLM, hzi, hwi]
    simpa [hstar] using (hsym _ hmem).symm
  have hconj_R : conj X R = R := by
    change (conjRealCLE X).toContinuousLinearMap R = R; dsimp only [R]
    rw [← (conjRealCLE X).toContinuousLinearMap.intervalIntegral_comp_comm hright_int]
    have hcongr : (∫ y : ℝ in z.im..w.im,
        (conjRealCLE X).toContinuousLinearMap (f ((w.re : ℂ) + (y : ℂ) * Complex.I))) =
        ∫ y : ℝ in (-h)..h, f ((r₂ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
      rw [hzi, hwi]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hmem : (r₂ : ℂ) + (y : ℂ) * Complex.I ∈ frontier (Complex.Rectangle z w) :=
        (frontier_symmRect_mem_of_vert (by simpa using hy)).1
      have hstar : star ((r₂ : ℂ) + (y : ℂ) * Complex.I) =
          (r₂ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [coe_conjRealCLM, hwr]
      simpa [hstar] using (hsym _ hmem).symm
    rw [hcongr,
      intervalIntegral.integral_comp_neg (fun y : ℝ ↦ f ((r₂ : ℂ) + (y : ℂ) * Complex.I))]
    simp [hzi, hwi, hwr]
  have hconj_L : conj X L = L := by
    change (conjRealCLE X).toContinuousLinearMap L = L; dsimp only [L]
    rw [← (conjRealCLE X).toContinuousLinearMap.intervalIntegral_comp_comm hleft_int]
    have hcongr : (∫ y : ℝ in z.im..w.im,
        (conjRealCLE X).toContinuousLinearMap (f ((z.re : ℂ) + (y : ℂ) * Complex.I))) =
        ∫ y : ℝ in (-h)..h, f ((r₁ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
      rw [hzi, hwi]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hmem : (r₁ : ℂ) + (y : ℂ) * Complex.I ∈ frontier (Complex.Rectangle z w) :=
        (frontier_symmRect_mem_of_vert (by simpa using hy)).2
      have hstar : star ((r₁ : ℂ) + (y : ℂ) * Complex.I) =
          (r₁ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [coe_conjRealCLM, hzr]
      simpa [hstar] using (hsym _ hmem).symm
    rw [hcongr,
      intervalIntegral.integral_comp_neg (fun y : ℝ ↦ f ((r₁ : ℂ) + (y : ℂ) * Complex.I))]
    simp [hzi, hwi, hzr]
  rw [cycle_integral_rectPolygon hf]
  change conj X (B - T + Complex.I • R - Complex.I • L) =
    -(B - T + Complex.I • R - Complex.I • L)
  rw [(conj X).map_sub, (conj X).map_add, (conj X).map_sub, hconj_B, hconj_T, hconj_I, hconj_I,
    hconj_R, hconj_L]
  abel

/-- On a rectangle symmetric about the real axis whose frontier lies in `A.complexify.resolventSet`,
the complexified Riesz projection commutes with complex conjugation `conj X`. -/
theorem rieszProjection_symmRect_comm_conj {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (v : Complexification X) :
    A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle (conj X v) =
      conj X (A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle v) := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  let C : Cycle := (Complex.rectPolygon z w).contourCycle
  let P : Complexification X →L[ℂ] Complexification X := A.complexify.rieszProjection C
  have hC : C.IsIn A.complexify.resolventSet := by
    rwa [Cycle.isIn_iff, trace_rectPolygon_contourCycle]
  have hreal : ∀ x : X, conj X (P (ofReal x)) = P (ofReal x) := fun x ↦ by
    let f : ℂ → Complexification X := fun s ↦ A.complexify.resolvent s (ofReal x)
    have hf_cont : ContinuousOn f (frontier (Complex.Rectangle z w)) :=
      (ContinuousLinearMap.apply ℂ (Complexification X) (ofReal x)).continuous.comp_continuousOn
        (A.complexify.analyticOnNhd_resolvent.continuousOn.mono hfr)
    have hfsym : ∀ s ∈ frontier (Complex.Rectangle z w), f (star s) = conj X (f s) :=
      fun s hs ↦ by
        dsimp only [f]
        simpa only [Complexification.conj_ofReal] using
          resolvent_complexify_conj (hfr hs) (ofReal x)
    have hP_eval : P (ofReal x) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral f C := by
      dsimp only [P]
      rw [rieszProjection_def, rieszIntegral_apply hC continuousOn_const]
      simp only [one_smul, f]
    have h2pi_star :
        starRingEnd ℂ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) =
          -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
      rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, inv_neg]
    rw [hP_eval, LinearMap.map_smulₛₗ, h2pi_star, conj_cycleIntegral_symmRect hf_cont hfsym,
      neg_smul, smul_neg, neg_neg]
  have hv : v = ofReal v.re + Complex.I • ofReal v.im := (re_add_I_smul_im v).symm
  have hcv : conj X v = ofReal v.re - Complex.I • ofReal v.im := by
    conv_lhs => rw [hv]
    rw [_root_.map_add, LinearMap.map_smulₛₗ, Complexification.conj_ofReal,
      Complexification.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  change P (conj X v) = conj X (P v)
  rw [hcv]
  conv_rhs => rw [hv]
  rw [P.map_sub, P.map_smul, P.map_add, P.map_smul, _root_.map_add, LinearMap.map_smulₛₗ,
    Complex.conj_I, neg_smul, ← sub_eq_add_neg, hreal v.re, hreal v.im]

/-- The **real Riesz spectral projection** associated with the symmetric rectangle
`[r₁, r₂] × [-h, h]` around the real axis, obtained by restricting `A.complexify.rieszProjection`
to real vectors. -/
def realRieszProjection (A : X →ₗ.[ℝ] X) (r₁ r₂ h : ℝ) : X →L[ℝ] X :=
  (Complexification.reCLM X).comp
    (((A.complexify.rieszProjection
      (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
        ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle).restrictScalars ℝ).comp
      (ofRealLI X).toContinuousLinearMap)

omit [CompleteSpace X] in
/-- Unfolding lemma for `LinearPMap.realRieszProjection`. -/
theorem realRieszProjection_def (A : X →ₗ.[ℝ] X) (r₁ r₂ h : ℝ) :
    A.realRieszProjection r₁ r₂ h =
      (Complexification.reCLM X).comp
        (((A.complexify.rieszProjection
          (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
            ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle).restrictScalars ℝ).comp
          (ofRealLI X).toContinuousLinearMap) := by
  rw [realRieszProjection]

omit [CompleteSpace X] in
/-- Pointwise evaluation of `LinearPMap.realRieszProjection`. -/
@[simp]
theorem realRieszProjection_apply (A : X →ₗ.[ℝ] X) (r₁ r₂ h : ℝ) (x : X) :
    A.realRieszProjection r₁ r₂ h x =
      (A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle (ofReal x)).re := by
  rw [realRieszProjection_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearIsometry.coe_toContinuousLinearMap, Complexification.ofRealLI_apply,
    Complexification.reCLM_apply]

/-- Complexifying `A.realRieszProjection r₁ r₂ h` recovers the complex Riesz projection on the
symmetric rectangle `[r₁, r₂] × [-h, h]`. -/
theorem complexify_realRieszProjection {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    (A.realRieszProjection r₁ r₂ h).complexify =
      A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle := by
  refine ((ContinuousLinearMap.eq_complexify_iff (A.realRieszProjection r₁ r₂ h) _).mpr ?_).symm
  intro x
  have hcomm := rieszProjection_symmRect_comm_conj hfr (ofReal x)
  rw [Complexification.conj_ofReal] at hcomm
  have him :
      (A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle (ofReal x)).im = 0 := by
    have hcongr := congrArg Complexification.im hcomm
    rw [Complexification.conj_im] at hcongr
    have h2 : (2 : ℝ) • (A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle (ofReal x)).im = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hcongr
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  apply Complexification.ext
  · simp [realRieszProjection_apply]
  · simp [him]

/-- For `r₁ < r₂` and `0 < h` with the rectangle boundary in `A.complexify.resolventSet`, the real
Riesz projection `A.realRieszProjection r₁ r₂ h` is an invariant idempotent for `A`. -/
theorem isInvariantIdempotent_realRieszProjection {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    A.IsInvariantIdempotent (A.realRieszProjection r₁ r₂ h) := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  let C : Cycle := (Complex.rectPolygon z w).contourCycle
  let P₁ := A.realRieszProjection r₁ r₂ h
  let P := A.complexify.rieszProjection C
  have hre : z.re < w.re := by simpa [z, w] using hr
  have him : z.im < w.im := by
    simp only [z, w, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, zero_add,
      add_zero]
    linarith
  have hsc := A.complexify.isSpectralCycle_rectPolygon_contourCycle hre him hfr
  have hPC : P₁.complexify = P := complexify_realRieszProjection hfr
  refine (A.isInvariantIdempotent_def _).mpr ⟨?_, fun x ↦ ?_⟩
  · apply (ContinuousLinearMap.complexifyₗᵢ X X).injective
    simp only [ContinuousLinearMap.complexifyₗᵢ_apply, ContinuousLinearMap.complexify_comp]
    rw [hPC, ← ContinuousLinearMap.mul_def]
    exact rieszProjection_mul_self hsc
  · have hmemC : P (ofReal (x : X)) ∈ A.complexify.domain :=
      A.complexify.rieszProjection_mem_domain hsc.isIn_resolventSet (ofReal (x : X))
    have hP_ofReal : P (ofReal (x : X)) = ofReal (P₁ (x : X)) := by
      rw [← hPC, ContinuousLinearMap.complexify_ofReal]
    have hmem : P₁ (x : X) ∈ A.domain := by
      have h1 : ofReal (P₁ (x : X)) ∈ A.complexify.domain := hP_ofReal ▸ hmemC
      have h1' := ((A.mem_domain_complexify_iff _).mp h1).1
      rwa [Complexification.ofReal_re] at h1'
    refine ⟨hmem, ?_⟩
    have hxC : ofReal (x : X) ∈ A.complexify.domain :=
      (A.mem_domain_complexify_iff _).mpr
        ⟨by rw [Complexification.ofReal_re]; exact x.2,
         by rw [Complexification.ofReal_im]; exact A.domain.zero_mem⟩
    have hcommC := A.complexify.rieszProjection_apply_comm hsc.isIn_resolventSet
      ⟨ofReal (x : X), hxC⟩
    have hLHS : P (A.complexify ⟨ofReal (x : X), hxC⟩) = ofReal (P₁ (A x)) := by
      rw [A.complexify_ofReal, ← hPC, ContinuousLinearMap.complexify_ofReal]
    have hRHS : A.complexify ⟨P (ofReal (x : X)), hmemC⟩ = ofReal (A ⟨P₁ (x : X), hmem⟩) := by
      have hsub : (⟨P (ofReal (x : X)), hmemC⟩ : A.complexify.domain) =
          ⟨ofReal (P₁ (x : X)), (A.mem_domain_complexify_iff _).mpr
            ⟨by rw [Complexification.ofReal_re]; exact hmem,
             by rw [Complexification.ofReal_im]; exact A.domain.zero_mem⟩⟩ :=
        Subtype.ext hP_ofReal
      rw [hsub, A.complexify_ofReal ⟨P₁ (x : X), hmem⟩]
    rw [hLHS, hRHS] at hcommC
    have hre_comm := congrArg Complexification.re hcommC
    rw [Complexification.ofReal_re, Complexification.ofReal_re] at hre_comm
    exact hre_comm.symm

/-- Every vector in the range of `A.realRieszProjection r₁ r₂ h` lies in `A.domain`. -/
theorem range_realRieszProjection_le_domain {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap ≤ A.domain := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  let C : Cycle := (Complex.rectPolygon z w).contourCycle
  have hC : C.IsIn A.complexify.resolventSet := by
    rwa [Cycle.isIn_iff, trace_rectPolygon_contourCycle]
  have hPC : (A.realRieszProjection r₁ r₂ h).complexify = A.complexify.rieszProjection C :=
    complexify_realRieszProjection hfr
  rintro _ ⟨y, rfl⟩
  have hmemC : A.complexify.rieszProjection C (ofReal y) ∈ A.complexify.domain :=
    A.complexify.rieszProjection_mem_domain hC (ofReal y)
  have hP_ofReal : A.complexify.rieszProjection C (ofReal y) =
      ofReal (A.realRieszProjection r₁ r₂ h y) := by
    rw [← hPC, ContinuousLinearMap.complexify_ofReal]
  have h1 : ofReal (A.realRieszProjection r₁ r₂ h y) ∈ A.complexify.domain := hP_ofReal ▸ hmemC
  have h1' := ((A.mem_domain_complexify_iff _).mp h1).1
  rw [Complexification.ofReal_re] at h1'
  exact h1'

private lemma isClosed_range_realRieszProjection {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    _root_.IsClosed (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap : Set X) := by
  have hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  have heq : (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap : Set X) =
      {x : X | A.realRieszProjection r₁ r₂ h x = x} := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ by
      have hy' : A.realRieszProjection r₁ r₂ h y = x := hy
      rw [← hy']
      exact hP.apply_idempotent y, fun hx ↦ ⟨x, hx⟩⟩
  rw [heq]
  exact isClosed_eq (A.realRieszProjection r₁ r₂ h).continuous continuous_id

private lemma rieszIntegral_id_symmRect_ofReal {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (y : LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    (Complexification.reCLM X)
        (A.complexify.rieszIntegral id
          (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
            ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle (ofReal (y : X))) =
      A ⟨(y : X), range_realRieszProjection_le_domain hfr y.2⟩ := by
  let C : Cycle := (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
    ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle
  have hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  let hdom := range_realRieszProjection_le_domain hfr y.2
  have hC : C.IsIn A.complexify.resolventSet := by
    rwa [Cycle.isIn_iff, trace_rectPolygon_contourCycle]
  have hPC := complexify_realRieszProjection hfr
  have hy_idem : A.realRieszProjection r₁ r₂ h (y : X) = (y : X) := by
    obtain ⟨u, hu⟩ := y.2
    have hu' : A.realRieszProjection r₁ r₂ h u = (y : X) := hu
    rw [← hu']
    exact hP.apply_idempotent u
  have hy_ofReal : A.complexify.rieszProjection C (ofReal (y : X)) = ofReal (y : X) := by
    rw [← hPC, ContinuousLinearMap.complexify_ofReal, hy_idem]
  have hsub :
      (⟨A.complexify.rieszProjection C (ofReal (y : X)),
          A.complexify.rieszProjection_mem_domain hC (ofReal (y : X))⟩ :
        A.complexify.domain) =
        ⟨ofReal (y : X), (A.mem_domain_complexify_iff _).mpr
          ⟨by rw [Complexification.ofReal_re]; exact hdom,
           by rw [Complexification.ofReal_im]; exact A.domain.zero_mem⟩⟩ :=
    Subtype.ext hy_ofReal
  have happ := A.complexify.apply_rieszProjection hC (ofReal (y : X))
  rw [hsub, A.complexify_ofReal ⟨(y : X), hdom⟩] at happ
  rw [Complexification.reCLM_apply, ← happ, Complexification.ofReal_re]

/-- The bounded real part of `A` on the spectral subspace
`LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap`. -/
def realPartOnRange {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap →L[ℝ]
      LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap :=
  let C : Cycle := (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
    ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle
  let T : X →L[ℝ] X :=
    (Complexification.reCLM X).comp (((A.complexify.rieszIntegral id C).restrictScalars ℝ).comp
      (ofRealLI X).toContinuousLinearMap)
  (T.comp (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap).subtypeL).codRestrict
    (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) fun y ↦ by
      have hP := isInvariantIdempotent_realRieszProjection hr hh hfr
      have hTeq : T (y : X) = A ⟨(y : X), range_realRieszProjection_le_domain hfr y.2⟩ := by
        dsimp only [T]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          LinearIsometry.coe_toContinuousLinearMap, Complexification.ofRealLI_apply]
        exact rieszIntegral_id_symmRect_ofReal hr hh hfr y
      rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, hTeq]
      exact hP.isInvariant_range.apply_mem ⟨(y : X), range_realRieszProjection_le_domain hfr y.2⟩
        y.2

/-- Action of `LinearPMap.realPartOnRange` in the ambient space `X`. -/
@[simp]
theorem coe_realPartOnRange_apply {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (y : LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    (realPartOnRange hr hh hfr y : X) =
      A ⟨(y : X), range_realRieszProjection_le_domain hfr y.2⟩ := by
  rw [realPartOnRange]
  simp only [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.coe_restrictScalars',
    LinearIsometry.coe_toContinuousLinearMap, Complexification.ofRealLI_apply]
  exact rieszIntegral_id_symmRect_ofReal hr hh hfr y

/-- `realPartOnRange` viewed as an everywhere-defined `LinearPMap` coincides with `partRange`. -/
theorem toPMap_top_realPartOnRange {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    (realPartOnRange hr hh hfr).toLinearMap.toPMap ⊤ =
      (isInvariantIdempotent_realRieszProjection hr hh hfr).partRange := by
  have hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  refine LinearPMap.ext ?_ fun y hy1 hy2 ↦ ?_
  · ext y
    simp [hP.mem_domain_partRange, range_realRieszProjection_le_domain hfr y.2]
  · apply Subtype.ext
    change (realPartOnRange hr hh hfr y : X) = (hP.partRange ⟨y, hy2⟩ : X)
    rw [coe_realPartOnRange_apply, hP.coe_partRange_apply]

private def complexifySubmoduleRangeCLE {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    Complexification (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) ≃L[ℂ]
      LinearMap.range (A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle).toLinearMap :=
  let P₁ := A.realRieszProjection r₁ r₂ h
  let P := A.complexify.rieszProjection
    (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle
  let hPC := complexify_realRieszProjection hfr
  let hP₁ := isInvariantIdempotent_realRieszProjection hr hh hfr
  { toFun := fun w ↦
      ⟨⟨(w.re : X), (w.im : X)⟩, by
        refine ⟨⟨(w.re : X), (w.im : X)⟩, ?_⟩
        change P ⟨(w.re : X), (w.im : X)⟩ = ⟨(w.re : X), (w.im : X)⟩
        dsimp only [P]
        rw [← hPC]
        have h1 : P₁ (w.re : X) = (w.re : X) := by
          obtain ⟨u, hu⟩ := w.re.2
          have hu' : P₁ u = (w.re : X) := hu
          rw [← hu']
          exact hP₁.apply_idempotent u
        have h2 : P₁ (w.im : X) = (w.im : X) := by
          obtain ⟨u, hu⟩ := w.im.2
          have hu' : P₁ u = (w.im : X) := hu
          rw [← hu']
          exact hP₁.apply_idempotent u
        apply Complexification.ext
        · rw [ContinuousLinearMap.complexify_apply_re]; exact h1
        · rw [ContinuousLinearMap.complexify_apply_im]; exact h2⟩
    invFun := fun z ↦
      ⟨⟨(z : Complexification X).re, by
          obtain ⟨v, hv⟩ := z.2
          refine ⟨v.re, ?_⟩
          have hv' : P v = (z : Complexification X) := hv
          change P₁ v.re = (z : Complexification X).re
          dsimp only [P₁]
          rw [← hv']
          dsimp only [P]
          rw [← hPC, ContinuousLinearMap.complexify_apply_re]⟩,
       ⟨(z : Complexification X).im, by
          obtain ⟨v, hv⟩ := z.2
          refine ⟨v.im, ?_⟩
          have hv' : P v = (z : Complexification X) := hv
          change P₁ v.im = (z : Complexification X).im
          dsimp only [P₁]
          rw [← hv']
          dsimp only [P]
          rw [← hPC, ContinuousLinearMap.complexify_apply_im]⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (Complexification.ext rfl rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (Complexification.ext rfl rfl)
    left_inv := fun _ ↦ Complexification.ext (Subtype.ext rfl) (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext (Complexification.ext rfl rfl)
    continuous_toFun := by
      have hre : Continuous fun w : Complexification (LinearMap.range P₁.toLinearMap) ↦ w.re :=
        (Complexification.reCLM _).continuous.congr fun _ ↦ Complexification.reCLM_apply _
      have him : Continuous fun w : Complexification (LinearMap.range P₁.toLinearMap) ↦ w.im :=
        (Complexification.imCLM _).continuous.congr fun _ ↦ Complexification.imCLM_apply _
      have hc : Continuous fun w : Complexification (LinearMap.range P₁.toLinearMap) ↦
          (⟨(w.re : X), (w.im : X)⟩ : Complexification X) :=
        ((equivProd X).symm.continuous.comp
          ((continuous_subtype_val.comp hre).prodMk (continuous_subtype_val.comp him))).congr
          fun _ ↦ equivProd_symm_apply _
      exact hc.subtype_mk _
    continuous_invFun := by
      have hre : Continuous fun z : LinearMap.range P.toLinearMap ↦
          (z : Complexification X).re :=
        ((Complexification.reCLM X).continuous.comp continuous_subtype_val).congr
          fun _ ↦ Complexification.reCLM_apply _
      have him : Continuous fun z : LinearMap.range P.toLinearMap ↦
          (z : Complexification X).im :=
        ((Complexification.imCLM X).continuous.comp continuous_subtype_val).congr
          fun _ ↦ Complexification.imCLM_apply _
      exact ((equivProd _).symm.continuous.comp
        ((hre.subtype_mk _).prodMk (him.subtype_mk _))).congr fun _ ↦ equivProd_symm_apply _ }

private lemma coe_complexifySubmoduleRangeCLE_re {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (w : Complexification (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap)) :
    ((complexifySubmoduleRangeCLE hr hh hfr w : Complexification X)).re = (w.re : X) :=
  rfl

private lemma coe_complexifySubmoduleRangeCLE_im {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (w : Complexification (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap)) :
    ((complexifySubmoduleRangeCLE hr hh hfr w : Complexification X)).im = (w.im : X) :=
  rfl

/-- The complexification of `realPartOnRange` has spectrum equal to
`A.complexify.spectrum ∩ Complex.Rectangle (r₁ - h * I) (r₂ + h * I)`. -/
theorem spectrum_complexify_realPartOnRange {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    _root_.spectrum ℂ (realPartOnRange hr hh hfr).complexify =
      A.complexify.spectrum ∩
        Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I) := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  have hre : z.re < w.re := by simpa [z, w] using hr
  have him : z.im < w.im := by
    simp only [z, w, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, zero_add,
      add_zero]
    linarith
  have hsc := A.complexify.isSpectralCycle_rectPolygon_contourCycle hre him hfr
  let e := complexifySubmoduleRangeCLE hr hh hfr
  have hinter :
      e.toContinuousLinearMap.comp ((realPartOnRange hr hh hfr).complexify.comp
        e.symm.toContinuousLinearMap) = A.complexify.spectralPartOnRange hsc := by
    ext u : 1
    apply Subtype.ext
    have hmem : ((u : Complexification X)) ∈ A.complexify.domain :=
      A.complexify.range_rieszProjection_le_domain hsc u.2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      A.complexify.coe_spectralPartOnRange_apply hsc u]
    apply Complexification.ext
    · dsimp only [e]
      simp only [ContinuousLinearEquiv.coe_coe]
      rw [coe_complexifySubmoduleRangeCLE_re, ContinuousLinearMap.complexify_apply_re,
        coe_realPartOnRange_apply, A.complexify_apply_re]
      have hre_eq : ((e.symm u).re : X) = (u : Complexification X).re := by
        dsimp only [e]
        rw [← coe_complexifySubmoduleRangeCLE_re hr hh hfr (e.symm u), e.apply_symm_apply]
      exact congrArg A (Subtype.ext hre_eq)
    · dsimp only [e]
      simp only [ContinuousLinearEquiv.coe_coe]
      rw [coe_complexifySubmoduleRangeCLE_im, ContinuousLinearMap.complexify_apply_im,
        coe_realPartOnRange_apply, A.complexify_apply_im]
      have him_eq : ((e.symm u).im : X) = (u : Complexification X).im := by
        dsimp only [e]
        rw [← coe_complexifySubmoduleRangeCLE_im hr hh hfr (e.symm u), e.apply_symm_apply]
      exact congrArg A (Subtype.ext him_eq)
  let φ : (_ →L[ℂ] _) ≃ₐ[ℂ] (_ →L[ℂ] _) :=
    { toFun := fun T ↦ e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)
      invFun := fun S ↦ e.symm.toContinuousLinearMap.comp (S.comp e.toContinuousLinearMap)
      left_inv := fun T ↦ by ext x : 1; simp
      right_inv := fun S ↦ by ext y : 1; simp
      map_mul' := fun T₁ T₂ ↦ by ext y : 1; simp
      map_add' := fun T₁ T₂ ↦ by ext y : 1; simp
      commutes' := fun c ↦ by ext y : 1; simp [Algebra.algebraMap_eq_smul_one] }
  have hspec_eq :
      _root_.spectrum ℂ (realPartOnRange hr hh hfr).complexify =
        _root_.spectrum ℂ (A.complexify.spectralPartOnRange hsc) := by
    rw [← hinter]
    exact (AlgEquiv.spectrum_eq φ (realPartOnRange hr hh hfr).complexify).symm
  rw [hspec_eq, A.complexify.spectrum_spectralPartOnRange hsc]

private def complexifySubmoduleKerCLE {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    Complexification (LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap) ≃L[ℂ]
      LinearMap.ker (A.complexify.rieszProjection
        (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
          ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle).toLinearMap :=
  let P₁ := A.realRieszProjection r₁ r₂ h
  let P := A.complexify.rieszProjection
    (Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle
  let hPC := complexify_realRieszProjection hfr
  { toFun := fun w ↦
      ⟨⟨(w.re : X), (w.im : X)⟩, by
        change P ⟨(w.re : X), (w.im : X)⟩ = 0
        dsimp only [P]
        rw [← hPC]
        apply Complexification.ext
        · rw [ContinuousLinearMap.complexify_apply_re, Complexification.zero_re]; exact w.re.2
        · rw [ContinuousLinearMap.complexify_apply_im, Complexification.zero_im]; exact w.im.2⟩
    invFun := fun z ↦
      ⟨⟨(z : Complexification X).re, by
          have hz : P (z : Complexification X) = 0 := z.2
          change P₁ (z : Complexification X).re = 0
          dsimp only [P₁]
          rw [← ContinuousLinearMap.complexify_apply_re (A.realRieszProjection r₁ r₂ h)
            (z : Complexification X)]
          dsimp only [P] at hz
          rw [hPC, hz, Complexification.zero_re]⟩,
       ⟨(z : Complexification X).im, by
          have hz : P (z : Complexification X) = 0 := z.2
          change P₁ (z : Complexification X).im = 0
          dsimp only [P₁]
          rw [← ContinuousLinearMap.complexify_apply_im (A.realRieszProjection r₁ r₂ h)
            (z : Complexification X)]
          dsimp only [P] at hz
          rw [hPC, hz, Complexification.zero_im]⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (Complexification.ext rfl rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (Complexification.ext rfl rfl)
    left_inv := fun _ ↦ Complexification.ext (Subtype.ext rfl) (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext (Complexification.ext rfl rfl)
    continuous_toFun := by
      have hre : Continuous fun w : Complexification (LinearMap.ker P₁.toLinearMap) ↦ w.re :=
        (Complexification.reCLM _).continuous.congr fun _ ↦ Complexification.reCLM_apply _
      have him : Continuous fun w : Complexification (LinearMap.ker P₁.toLinearMap) ↦ w.im :=
        (Complexification.imCLM _).continuous.congr fun _ ↦ Complexification.imCLM_apply _
      have hc : Continuous fun w : Complexification (LinearMap.ker P₁.toLinearMap) ↦
          (⟨(w.re : X), (w.im : X)⟩ : Complexification X) :=
        ((equivProd X).symm.continuous.comp
          ((continuous_subtype_val.comp hre).prodMk (continuous_subtype_val.comp him))).congr
          fun _ ↦ equivProd_symm_apply _
      exact hc.subtype_mk _
    continuous_invFun := by
      have hre : Continuous fun z : LinearMap.ker P.toLinearMap ↦
          (z : Complexification X).re :=
        ((Complexification.reCLM X).continuous.comp continuous_subtype_val).congr
          fun _ ↦ Complexification.reCLM_apply _
      have him : Continuous fun z : LinearMap.ker P.toLinearMap ↦
          (z : Complexification X).im :=
        ((Complexification.imCLM X).continuous.comp continuous_subtype_val).congr
          fun _ ↦ Complexification.imCLM_apply _
      exact ((equivProd _).symm.continuous.comp
        ((hre.subtype_mk _).prodMk (him.subtype_mk _))).congr fun _ ↦ equivProd_symm_apply _ }

private lemma coe_complexifySubmoduleKerCLE_re {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (w : Complexification (LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap)) :
    ((complexifySubmoduleKerCLE hfr w : Complexification X)).re = (w.re : X) :=
  rfl

private lemma coe_complexifySubmoduleKerCLE_im {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (w : Complexification (LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap)) :
    ((complexifySubmoduleKerCLE hfr w : Complexification X)).im = (w.im : X) :=
  rfl

private lemma norm_complexifySubmoduleKerCLE {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (w : Complexification (LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap)) :
    ‖complexifySubmoduleKerCLE hfr w‖ = ‖w‖ := by
  change ‖((complexifySubmoduleKerCLE hfr w :
    LinearMap.ker (A.complexify.rieszProjection _).toLinearMap) : Complexification X)‖ = ‖w‖
  rw [TauCeti.Complexification.norm_def, TauCeti.Complexification.norm_def]
  refine iSup_congr fun c ↦ ?_
  have hc : (c : ℂ) • (complexifySubmoduleKerCLE hfr w : Complexification X) =
      (complexifySubmoduleKerCLE hfr ((c : ℂ) • w) : Complexification X) := by
    rw [(complexifySubmoduleKerCLE hfr).map_smul (c : ℂ) w, SetLike.val_smul]
  have hre : ((c : ℂ) • (complexifySubmoduleKerCLE hfr w : Complexification X)).re =
      (((c : ℂ) • w).re : X) := by
    rw [hc, coe_complexifySubmoduleKerCLE_re]
  rw [hre]
  rfl

private lemma isResolventAt_equiv_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (e : E₁ ≃L[ℂ] E₂) (B₁ : E₁ →ₗ.[ℂ] E₁) (B₂ : E₂ →ₗ.[ℂ] E₂)
    (hdom : ∀ w : E₁, w ∈ B₁.domain ↔ e w ∈ B₂.domain)
    (happ : ∀ (w : E₁) (hw1 : w ∈ B₁.domain) (hw2 : e w ∈ B₂.domain),
      e (B₁ ⟨w, hw1⟩) = B₂ ⟨e w, hw2⟩)
    (μ : ℂ) (R : E₁ →L[ℂ] E₁) :
    IsResolventAt B₁ μ R ↔
      IsResolventAt B₂ μ (e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) := by
  constructor
  · intro hR
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
        (hdom _).mp (hR.mem_domain (e.symm y))
    · have h1 := congrArg e (hR.smul_sub_apply (e.symm y))
      rw [e.map_sub, e.map_smul, happ _ (hR.mem_domain (e.symm y))
        ((hdom _).mp (hR.mem_domain (e.symm y))), e.apply_symm_apply] at h1
      have hR' : (e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) y =
          e (R (e.symm y)) := by simp [ContinuousLinearMap.comp_apply]
      have hsub : (⟨(e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) y,
          by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
            (hdom _).mp (hR.mem_domain (e.symm y))⟩ : B₂.domain) =
          ⟨e (R (e.symm y)), (hdom _).mp (hR.mem_domain (e.symm y))⟩ := Subtype.ext hR'
      change μ • (e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) y -
        B₂ ⟨_, _⟩ = y
      rw [hsub, hR']
      exact h1
    · have hx1 : e.symm (x : E₂) ∈ B₁.domain :=
        (hdom _).mpr (by simpa only [e.apply_symm_apply] using x.2)
      have h1 := congrArg e (hR.apply_smul_sub ⟨e.symm (x : E₂), hx1⟩)
      have happ' := happ (e.symm (x : E₂)) hx1 (by simpa only [e.apply_symm_apply] using x.2)
      have hsub : (⟨e (e.symm (x : E₂)), by simpa only [e.apply_symm_apply] using x.2⟩ :
          B₂.domain) = x := Subtype.ext (e.apply_symm_apply _)
      rw [hsub] at happ'
      dsimp only at h1
      rw [e.apply_symm_apply] at h1
      have harg : e.symm (μ • (x : E₂) - B₂ x) =
          μ • e.symm (x : E₂) - B₁ ⟨e.symm (x : E₂), hx1⟩ := by
        rw [e.symm.map_sub, e.symm.map_smul, ← happ', e.symm_apply_apply]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, harg]
      exact h1
  · intro hR'
    have hmem : ∀ y : E₁, R y ∈ B₁.domain := fun y ↦ (hdom _).mpr <| by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply] using hR'.mem_domain (e y)
    refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
    · have h1 := congrArg e.symm (hR'.smul_sub_apply (e y))
      have heq : (e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) (e y) =
          e (R y) := by simp [ContinuousLinearMap.comp_apply]
      have hsub : (⟨(e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) (e y),
          hR'.mem_domain (e y)⟩ : B₂.domain) = ⟨e (R y), (hdom (R y)).mp (hmem y)⟩ :=
        Subtype.ext heq
      rw [hsub, heq] at h1
      rw [← happ (R y) (hmem y) ((hdom (R y)).mp (hmem y)), ← e.map_smul, ← e.map_sub,
        e.symm_apply_apply, e.symm_apply_apply] at h1
      exact h1
    · have hx2 : e (x : E₁) ∈ B₂.domain := (hdom (x : E₁)).mp x.2
      have h1 := congrArg e.symm (hR'.apply_smul_sub ⟨e (x : E₁), hx2⟩)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
      dsimp only at h1
      rw [← happ (x : E₁) x.2 hx2, ← e.map_smul, ← e.map_sub, e.symm_apply_apply,
        e.symm_apply_apply] at h1
      simpa only [Subtype.coe_eta] using h1

private lemma isResolventAt_partKer_complexify_iff {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (hC : ((Complex.rectPolygon ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)).contourCycle).IsIn A.complexify.resolventSet)
    {μ : ℂ} (R : _ →L[ℂ] _) :
    IsResolventAt (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify μ R ↔
      IsResolventAt (A.complexify.spectralPartOnKer hC) μ
        ((complexifySubmoduleKerCLE hfr).toContinuousLinearMap.comp
          (R.comp (complexifySubmoduleKerCLE hfr).symm.toContinuousLinearMap)) := by
  let hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  let e := complexifySubmoduleKerCLE hfr
  let A₂ := hP.partKer
  let S := A.complexify.spectralPartOnKer hC
  refine isResolventAt_equiv_iff e A₂.complexify S ?_ ?_ μ R
  · intro w
    rw [A₂.mem_domain_complexify_iff, A.complexify.mem_spectralPartOnKer_domain hC,
      hP.mem_domain_partKer, hP.mem_domain_partKer, A.mem_domain_complexify_iff]
    dsimp only [e]; rw [coe_complexifySubmoduleKerCLE_re, coe_complexifySubmoduleKerCLE_im]
  · intro w hw1 hw2
    apply Subtype.ext; apply Complexification.ext
    · dsimp only [e]
      rw [coe_complexifySubmoduleKerCLE_re, A₂.complexify_apply_re, hP.coe_partKer_apply,
        A.complexify.coe_spectralPartOnKer_apply, A.complexify_apply_re]
      exact congrArg A (Subtype.ext (coe_complexifySubmoduleKerCLE_re hfr w).symm)
    · dsimp only [e]
      rw [coe_complexifySubmoduleKerCLE_im, A₂.complexify_apply_im, hP.coe_partKer_apply,
        A.complexify.coe_spectralPartOnKer_apply, A.complexify_apply_im]
      exact congrArg A (Subtype.ext (coe_complexifySubmoduleKerCLE_im hfr w).symm)

/-- The spectrum of the complexified complementary part `partKer` equals the part of
`A.complexify.spectrum` outside `Complex.Rectangle (r₁ - h * I) (r₂ + h * I)`. -/
theorem complexify_partKer_spectrum {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify.spectrum =
      A.complexify.spectrum \
        (A.complexify.spectrum ∩
          Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
            ((r₂ : ℂ) + (h : ℂ) * Complex.I)) := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  have hre : z.re < w.re := by simpa [z, w] using hr
  have him : z.im < w.im := by simp [z, w]; linarith
  have hsc := A.complexify.isSpectralCycle_rectPolygon_contourCycle hre him hfr
  let e := complexifySubmoduleKerCLE hfr
  rw [← A.complexify.spectrum_spectralPartOnKer hsc]
  ext μ; simp only [mem_spectrum_iff, mem_resolventSet_iff]
  refine not_congr ⟨fun ⟨R, hR⟩ ↦
      ⟨_, (isResolventAt_partKer_complexify_iff hr hh hfr hsc.isIn_resolventSet R).mp hR⟩,
    fun ⟨R', hR'⟩ ↦ ⟨e.symm.toContinuousLinearMap.comp (R'.comp e.toContinuousLinearMap), ?_⟩⟩
  rw [isResolventAt_partKer_complexify_iff hr hh hfr hsc.isIn_resolventSet]
  convert hR' using 1; ext v : 1; dsimp only [e]; simp [ContinuousLinearMap.comp_apply]

/-- For `μ ∈ A.complexify.resolventSet`, the resolvent of `partKer.complexify` is bounded in
operator norm by `‖A.complexify.resolvent μ‖`. -/
theorem norm_resolvent_complexify_partKer_le {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {μ : ℂ} (hμ : μ ∈ A.complexify.resolventSet) :
    ‖(isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify.resolvent μ‖ ≤
      ‖A.complexify.resolvent μ‖ := by
  let z : ℂ := (r₁ : ℂ) - (h : ℂ) * Complex.I
  let w : ℂ := (r₂ : ℂ) + (h : ℂ) * Complex.I
  let C : Cycle := (Complex.rectPolygon z w).contourCycle
  have hC : C.IsIn A.complexify.resolventSet := by
    rwa [Cycle.isIn_iff, trace_rectPolygon_contourCycle]
  let e := complexifySubmoduleKerCLE hfr
  let hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  have hμ_ker : μ ∈ hP.partKer.complexify.resolventSet := by
    by_contra hnot
    have hsp : μ ∈ hP.partKer.complexify.spectrum :=
      (hP.partKer.complexify.mem_spectrum_iff μ).mpr hnot
    rw [complexify_partKer_spectrum hr hh hfr] at hsp
    exact (A.complexify.mem_spectrum_iff μ).mp hsp.1 hμ
  have hR_eq :
      (A.complexify.spectralPartOnKer hC).resolvent μ =
        e.toContinuousLinearMap.comp
          ((hP.partKer.complexify.resolvent μ).comp e.symm.toContinuousLinearMap) :=
    resolvent_eq_of_isResolventAt <|
      (isResolventAt_partKer_complexify_iff hr hh hfr hC
        (hP.partKer.complexify.resolvent μ)).mp (isResolventAt_resolvent hμ_ker)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  calc ‖hP.partKer.complexify.resolvent μ v‖
      = ‖e (hP.partKer.complexify.resolvent μ v)‖ := (norm_complexifySubmoduleKerCLE hfr _).symm
    _ = ‖(A.complexify.spectralPartOnKer hC).resolvent μ (e v)‖ := by
        rw [hR_eq]; simp [ContinuousLinearMap.comp_apply]
    _ = ‖A.complexify.resolvent μ ((e v : LinearMap.ker _).1)‖ := by
        change ‖((A.complexify.spectralPartOnKer hC).resolvent μ (e v) : Complexification X)‖ = _
        rw [A.complexify.coe_resolvent_spectralPartOnKer_apply hC hμ]
    _ ≤ ‖A.complexify.resolvent μ‖ * ‖((e v : LinearMap.ker _).1)‖ :=
        (A.complexify.resolvent μ).le_opNorm _
    _ = ‖A.complexify.resolvent μ‖ * ‖v‖ := by
        have hnorm : ‖((e v : LinearMap.ker _).1)‖ = ‖e v‖ := rfl
        rw [hnorm, norm_complexifySubmoduleKerCLE hfr]

/-- If `A` has compact resolvent, then `partKer` has compact resolvent and the spectral subspace
`LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap` is finite-dimensional over `ℝ`. -/
theorem hasCompactResolvent_partKer {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (hres : A.HasCompactResolvent) :
    (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.HasCompactResolvent ∧
      FiniteDimensional ℝ (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) := by
  let P₁ := A.realRieszProjection r₁ r₂ h
  let hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  obtain ⟨μ, hμ, hcomp⟩ := hasCompactResolvent_def.mp hres
  have hcomp_ker : IsCompactOperator (hP.partKer.resolvent μ) := by
    have heq : ⇑(hP.partKer.resolvent μ) =
        ⇑((A.resolvent μ).toLinearMap.restrict fun v hv ↦ hP.resolvent_mem_ker hμ hv) := by
      ext y; exact hP.coe_resolvent_partKer_apply hμ y
    change IsCompactOperator (⇑(hP.partKer.resolvent μ))
    rw [heq]; exact hcomp.restrict _ P₁.isClosed_ker
  have hres_ker : hP.partKer.HasCompactResolvent :=
    HasCompactResolvent.of_isCompactOperator_resolvent
      (hP.mem_resolventSet_partKer_of_mem hμ) hcomp_ker
  have hcomp_range : IsCompactOperator (hP.partRange.resolvent μ) := by
    have heq : ⇑(hP.partRange.resolvent μ) =
        ⇑((A.resolvent μ).toLinearMap.restrict fun v hv ↦ hP.resolvent_mem_range hμ hv) := by
      ext y; exact hP.coe_resolvent_partRange_apply hμ y
    change IsCompactOperator (⇑(hP.partRange.resolvent μ))
    rw [heq]; exact hcomp.restrict _ (isClosed_range_realRieszProjection hr hh hfr)
  have hμ_rng : μ ∈ hP.partRange.resolventSet := hP.mem_resolventSet_partRange_of_mem hμ
  have hid :
      ContinuousLinearMap.id ℝ (LinearMap.range P₁.toLinearMap) =
        (hP.partRange.resolvent μ).comp
          (μ • ContinuousLinearMap.id ℝ (LinearMap.range P₁.toLinearMap) -
            realPartOnRange hr hh hfr) := by
    ext y
    have hmem : y ∈ hP.partRange.domain :=
      hP.mem_domain_partRange.mpr (range_realRieszProjection_le_domain hfr y.2)
    have hleft := hP.partRange.resolvent_smul_sub_apply hμ_rng ⟨y, hmem⟩
    have hsub' : hP.partRange ⟨y, hmem⟩ = realPartOnRange hr hh hfr y :=
      Subtype.ext (by rw [hP.coe_partRange_apply, coe_realPartOnRange_apply])
    change (y : X) = _
    rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, ← hsub']
    exact congrArg Subtype.val hleft.symm
  have hcomp_id : IsCompactOperator (_root_.id : LinearMap.range P₁.toLinearMap →
      LinearMap.range P₁.toLinearMap) := by
    change IsCompactOperator (⇑(ContinuousLinearMap.id ℝ (LinearMap.range P₁.toLinearMap)))
    rw [hid, ContinuousLinearMap.coe_comp]; exact hcomp_range.comp_clm _
  exact ⟨hres_ker, FiniteDimensional.of_isCompactOperator_id hcomp_id⟩

end RealRieszProjection

end LinearPMap
