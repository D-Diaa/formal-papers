/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_2.Basic
public import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
public import TauCeti.Analysis.Contour.HomologyCauchy

import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.Morera
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Weak Holomorphy Characterizations via Pettis Contour Integrals

This module proves the equivalence between weak holomorphy, vanishing of Pettis contour integrals
over positively oriented Jordan contours, and the Pettis Cauchy integral formula for functions
`f : ℂ → E` taking values in a Hausdorff locally convex complex topological vector space `E` on
an open subset `Ω ⊆ ℂ` (without requiring quasi-completeness of `E`).

## Main declarations

- `LocallyConvex.isWeaklyHolomorphicOn_tfae`: `List.TFAE` equivalence between
  1. weak holomorphy of `f` on `Ω`,
  2. weak continuity of `f` on `Ω` plus vanishing of the Pettis contour integral over every
     positively oriented Jordan contour in `Ω`,
  3. weak continuity of `f` on `Ω` plus the Pettis Cauchy integral formula over every positively
     oriented Jordan contour in `Ω` at every enclosed point `z₀`.
- `LocallyConvex.pettisContourIntegral_eq_zero_of_isWeaklyHolomorphicOn`: Cauchy's theorem in
  `(E')*` for weakly holomorphic functions.
- `LocallyConvex.pettisCauchyIntegral_eq_weakIteratedDeriv`: Cauchy's integral formula in `(E')*`
  for all derivatives `k : ℕ` of a weakly holomorphic function.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Topology
open scoped Interval Real

namespace LocallyConvex

section WeakHolomorphyEquivalence

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- **Pettis Cauchy theorem**: if `f : ℂ → E` is weakly holomorphic on an open set `Ω ⊆ ℂ`, then
its Pettis contour integral vanishes over every positively oriented Jordan contour `γ` in `Ω`. -/
theorem pettisContourIntegral_eq_zero_of_isWeaklyHolomorphicOn {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPositivelyOrientedJordanContour γ a b Ω) :
    pettisContourIntegral f γ a b hf.isWeaklyContinuousOn hγ.piecewiseC1
      (fun _ ht ↦ hγ.mem_domain ht) = 0 := by
  ext φ
  simp only [pettisContourIntegral_apply, LinearMap.zero_apply]
  exact TauCeti.Contour.homologyCauchyTheorem hΩ γ a b hγ.piecewiseC1
    (fun _ ht ↦ hγ.mem_domain ht) hγ.closed (hf φ) hγ.isNullHomologous

/-- **Pettis Cauchy integral formula for all derivatives**: if `f : ℂ → E` is weakly holomorphic on
an open set `Ω ⊆ ℂ`, then for every positively oriented Jordan contour `γ` in `Ω`, every interior
point `z₀` of `γ`, and every `k : ℕ`, the Pettis Cauchy integral of order `k` equals
`weakIteratedDeriv k f z₀` in `(E')*`. -/
theorem pettisCauchyIntegral_eq_weakIteratedDeriv {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPositivelyOrientedJordanContour γ a b Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ IsPositivelyOrientedJordanContour.interiorSet γ a b) (k : ℕ) :
    pettisCauchyIntegral k f γ a b z₀ hf.isWeaklyContinuousOn hγ.piecewiseC1
      (fun _ ht ↦ hγ.mem_domain ht)
      (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
      weakIteratedDeriv k f z₀ hΩ hf (hγ.filledHull_subset hz₀.1) := by
  ext φ
  simp only [pettisCauchyIntegral_apply, weakIteratedDeriv_apply]
  have hcif := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous hΩ (hf φ)
    hγ.piecewiseC1 (fun _ ht ↦ hγ.mem_domain ht) hγ.closed hγ.isNullHomologous
    (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) k
  rw [hcif, hγ.windingNumber_eq_one hz₀]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have h1 : (2 : ℂ) ≠ 0 := by norm_num
    have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hpi, hfac]

/-- **Pettis Cauchy integral formula (order `0`)**: for a weakly holomorphic function `f : ℂ → E`
on an open set `Ω ⊆ ℂ`, every positively oriented Jordan contour `γ` in `Ω`, and every interior
point `z₀`, `(2πi)⁻¹ ∫_γ f(ξ)/(ξ - z₀) dξ = ι_E(f(z₀))` in `(E')*`. -/
theorem pettisCauchyIntegral_zero_eq_evalDual {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsWeaklyHolomorphicOn f Ω) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPositivelyOrientedJordanContour γ a b Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ IsPositivelyOrientedJordanContour.interiorSet γ a b) :
    pettisCauchyIntegral 0 f γ a b z₀ hf.isWeaklyContinuousOn hγ.piecewiseC1
      (fun _ ht ↦ hγ.mem_domain ht)
      (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
      evalDual E (f z₀) := by
  have h := pettisCauchyIntegral_eq_weakIteratedDeriv hΩ hf hγ hz₀ 0
  ext φ
  have hφ := congrArg (fun L : StrongDual ℂ E →ₗ[ℂ] ℂ ↦ L φ) h
  simpa [weakIteratedDeriv_apply, evalDual_apply] using hφ

/-- A non-degenerate axis-parallel rectangle boundary `Complex.rectBoundary z w` (`z.re < w.re`,
`z.im < w.im`) contained in `Ω` is a positively oriented Jordan contour in `Ω`. -/
private lemma isPositivelyOrientedJordanContour_rectBoundary {z w : ℂ} {Ω : Set ℂ}
    (hre : z.re < w.re) (him : z.im < w.im) (hsub : Complex.Rectangle z w ⊆ Ω) :
    IsPositivelyOrientedJordanContour (Complex.rectBoundary z w) 0 4 Ω := by
  have himg : Complex.rectBoundary z w '' uIcc (0 : ℝ) 4 = frontier (Complex.Rectangle z w) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Complex.image_rectBoundary z w
  have hfill_sub : TauCeti.filledHull (Complex.rectBoundary z w '' uIcc (0 : ℝ) 4) ⊆
      Complex.Rectangle z w := by
    rw [himg]
    have hrect_closed : IsClosed (Complex.Rectangle z w) := Complex.isClosed_rectangle z w
    have hrect_conv : Convex ℝ (Complex.Rectangle z w) := Complex.convex_rectangle z w
    have hne : (frontier (Complex.Rectangle z w)).Nonempty :=
      ⟨Complex.rectBoundary z w 0, Complex.rectBoundary_mem_frontier 0⟩
    have h1 :=
      TauCeti.filledHull_subset_closedConvexHull (K := frontier (Complex.Rectangle z w)) hne
    refine h1.trans ?_
    exact closedConvexHull_min (hrect_closed.frontier_subset) hrect_conv hrect_closed
  have hpc1 : TauCeti.IsPiecewiseC1On (Complex.rectBoundary z w) 0 4 :=
    Complex.isPiecewiseC1On_rectBoundary z w
  have hinj : InjOn (Complex.rectBoundary z w) (Ico (0 : ℝ) 4) := by
    intro s hs t ht hst
    have hs4 : s < 4 := hs.2
    have ht4 : t < 4 := ht.2
    -- Split into the four edges `[0,1)`, `[1,2)`, `[2,3)`, `[3,4)`.
    have edge_eq : ∀ u ∈ Ico (0 : ℝ) 4,
        (u < 1 ∧ Complex.rectBoundary z w u = (z.re + u * (w.re - z.re) : ℝ) + z.im * I) ∨
        (1 ≤ u ∧ u < 2 ∧
          Complex.rectBoundary z w u = w.re + (z.im + (u - 1) * (w.im - z.im) : ℝ) * I) ∨
        (2 ≤ u ∧ u < 3 ∧
          Complex.rectBoundary z w u = (w.re + (u - 2) * (z.re - w.re) : ℝ) + w.im * I) ∨
        (3 ≤ u ∧ u < 4 ∧
          Complex.rectBoundary z w u = z.re + (w.im + (u - 3) * (z.im - w.im) : ℝ) * I) := by
      intro u hu
      by_cases h1 : u < 1
      · exact Or.inl ⟨h1, Complex.rectBoundary_of_mem_Icc_zero_one ⟨hu.1, h1.le⟩⟩
      · push Not at h1
        by_cases h2 : u < 2
        · exact Or.inr (Or.inl ⟨h1, h2, Complex.rectBoundary_of_mem_Icc_one_two ⟨h1, h2.le⟩⟩)
        · push Not at h2
          by_cases h3 : u < 3
          · exact Or.inr (Or.inr (Or.inl ⟨h2, h3,
              Complex.rectBoundary_of_mem_Icc_two_three ⟨h2, h3.le⟩⟩))
          · push Not at h3
            exact Or.inr (Or.inr (Or.inr ⟨h3, hu.2,
              Complex.rectBoundary_of_mem_Icc_three_four ⟨h3, hu.2.le⟩⟩))
    have hre_eq := congrArg Complex.re hst
    have him_eq := congrArg Complex.im hst
    rcases edge_eq s hs with ⟨hs1, hse⟩ | ⟨hs1, hs2, hse⟩ | ⟨hs2, hs3, hse⟩ | ⟨hs3, hs4', hse⟩ <;>
    rcases edge_eq t ht with ⟨ht1, hte⟩ | ⟨ht1, ht2, hte⟩ | ⟨ht2, ht3, hte⟩ | ⟨ht3, ht4', hte⟩ <;>
    (rw [hse, hte] at hre_eq him_eq;
     simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
       add_zero, add_im, mul_im, zero_add] at hre_eq him_eq;
     nlinarith [hs.1, ht.1])
  have hmid_open : ((z.re + w.re) / 2 + ((z.im + w.im) / 2) * I) ∈
      Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    refine ⟨?_, ?_⟩ <;> simp <;> constructor <;> linarith
  have hmid_not_fr : ((z.re + w.re) / 2 + ((z.im + w.im) / 2) * I) ∉
      frontier (Complex.Rectangle z w) := by
    have hint := hmid_open
    rw [← Complex.interior_rectangle hre.le him.le] at hint
    exact disjoint_left.mp disjoint_interior_frontier hint
  have hmid_fill : ((z.re + w.re) / 2 + ((z.im + w.im) / 2) * I) ∈
      TauCeti.filledHull (Complex.rectBoundary z w '' uIcc (0 : ℝ) 4) := by
    by_contra hnot
    have h0 := hpc1.absolutelyContinuousOnInterval.windingNumber_eq_zero_of_notMem_filledHull
      (by simp) hnot
    have h1 := TauCeti.Contour.windingNumber_rectBoundary_eq_one hmid_open
    rw [h1] at h0
    exact one_ne_zero h0
  have hsign : TauCeti.Contour.jordanSign (Complex.rectBoundary z w) 0 4 = 1 := by
    have heq :=
      hpc1.absolutelyContinuousOnInterval.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
        (by norm_num : (0 : ℝ) < 4) (by simp) hinj ⟨hmid_fill, by rwa [himg]⟩
    have h1 := TauCeti.Contour.windingNumber_rectBoundary_eq_one hmid_open
    rw [h1, ← Int.cast_one] at heq
    exact Int.cast_inj.mp heq.symm
  exact
    { lt := by norm_num
      piecewiseC1 := hpc1
      closed := by simp
      simple := hinj
      positiveOrientation := hsign
      filledHull_subset := hfill_sub.trans hsub }

/-- **Morera implication**: if `f : ℂ → E` is weakly continuous on an open set `Ω ⊆ ℂ` and its
Pettis contour integral vanishes over every positively oriented Jordan contour in `Ω`, then `f` is
weakly holomorphic on `Ω`. -/
theorem isWeaklyHolomorphicOn_of_pettisContourIntegral_eq_zero {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hcont : IsWeaklyContinuousOn f Ω)
    (hzero : ∀ (γ : ℝ → ℂ) (a b : ℝ) (hγ : IsPositivelyOrientedJordanContour γ a b Ω),
      pettisContourIntegral f γ a b hcont hγ.piecewiseC1 (fun _ ht ↦ hγ.mem_domain ht) = 0) :
    IsWeaklyHolomorphicOn f Ω := by
  intro φ
  refine TauCeti.morera hΩ (hcont φ) ?_
  intro z w hrect
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  by_cases hre_eq : z.re = w.re
  · simp [hre_eq]
  by_cases him_eq : z.im = w.im
  · simp [him_eq]
  -- Normalize to lower-left corner `(z', w')` with `z'.re < w'.re`, `z'.im < w'.im`.
  let z' : ℂ := min z.re w.re + min z.im w.im * I
  let w' : ℂ := max z.re w.re + max z.im w.im * I
  have hz're : z'.re < w'.re := by
    simp only [z', w', add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    exact min_lt_max.mpr hre_eq
  have hz'im : z'.im < w'.im := by
    simp only [z', w', add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    exact min_lt_max.mpr him_eq
  have hrect_eq : Complex.Rectangle z' w' = Complex.Rectangle z w := by
    ext p
    simp only [Complex.Rectangle, mem_reProdIm, z', w', add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, Set.uIcc,
      min_eq_left (min_le_max : min _ _ ≤ max _ _), max_eq_right (min_le_max : min _ _ ≤ max _ _)]
  have hγ := isPositivelyOrientedJordanContour_rectBoundary hz're hz'im (hrect_eq ▸ hrect)
  have hφ0 : ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z' w') t •
      φ (f (Complex.rectBoundary z' w' t)) = 0 := by
    have h0 := hzero _ 0 4 hγ
    simpa [pettisContourIntegral_apply] using congrArg (fun L : StrongDual ℂ E →ₗ[ℂ] ℂ ↦ L φ) h0
  have hfr_sub : frontier (Complex.Rectangle z' w') ⊆ Ω :=
    (Complex.isClosed_rectangle z' w').frontier_subset.trans (hrect_eq ▸ hrect)
  have hbd := Complex.integral_rectBoundary (z := z') (w := w') (f := fun u ↦ φ (f u))
    ((hcont φ).mono hfr_sub)
  rw [hφ0] at hbd
  -- Match the four edge integrals of `(z, w)` with those of `(z', w')` up to overall sign.
  have hfour :
      (∫ x : ℝ in z'.re..w'.re, φ (f (x + z'.im * I))) -
        (∫ x : ℝ in z'.re..w'.re, φ (f (x + w'.im * I))) +
        I • (∫ y : ℝ in z'.im..w'.im, φ (f (w'.re + y * I))) -
        I • (∫ y : ℝ in z'.im..w'.im, φ (f (z'.re + y * I))) = 0 := hbd.symm
  simp only [z', w', add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add] at hfour
  rcases lt_or_gt_of_ne hre_eq with hre | hre <;> rcases lt_or_gt_of_ne him_eq with him | him
  · simp only [min_eq_left hre.le, max_eq_right hre.le, min_eq_left him.le,
      max_eq_right him.le] at hfour
    exact hfour
  · simp only [min_eq_left hre.le, max_eq_right hre.le, min_eq_right him.le,
      max_eq_left him.le] at hfour
    simp only [intervalIntegral.integral_symm z.im w.im] at hfour
    have : ∀ a b c d : ℂ, b - a + I • (-c) - I • (-d) = 0 → a - b + I • c - I • d = 0 := by
      intro a b c d h; linear_combination -h
    exact this _ _ _ _ hfour
  · simp only [min_eq_right hre.le, max_eq_left hre.le, min_eq_left him.le,
      max_eq_right him.le] at hfour
    simp only [intervalIntegral.integral_symm z.re w.re] at hfour
    have : ∀ a b c d : ℂ, (-a) - (-b) + I • d - I • c = 0 → a - b + I • c - I • d = 0 := by
      intro a b c d h; linear_combination -h
    exact this _ _ _ _ hfour
  · simp only [min_eq_right hre.le, max_eq_left hre.le, min_eq_right him.le,
      max_eq_left him.le] at hfour
    simp only [intervalIntegral.integral_symm z.re w.re,
      intervalIntegral.integral_symm z.im w.im] at hfour
    have : ∀ a b c d : ℂ, (-b) - (-a) + I • (-d) - I • (-c) = 0 →
        a - b + I • c - I • d = 0 := by
      intro a b c d h; linear_combination h
    exact this _ _ _ _ hfour

/-- **Cauchy formula implies weak holomorphy**: if `f : ℂ → E` is weakly continuous on an open
set `Ω ⊆ ℂ` and satisfies the Pettis Cauchy integral formula on every positively oriented Jordan
contour in `Ω`, then `f` is weakly holomorphic on `Ω`. -/
theorem isWeaklyHolomorphicOn_of_pettisCauchyIntegral {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hcont : IsWeaklyContinuousOn f Ω)
    (hcif : ∀ (γ : ℝ → ℂ) (a b : ℝ) (hγ : IsPositivelyOrientedJordanContour γ a b Ω)
      (z₀ : ℂ) (hz₀ : z₀ ∈ IsPositivelyOrientedJordanContour.interiorSet γ a b),
      pettisCauchyIntegral 0 f γ a b z₀ hcont hγ.piecewiseC1 (fun _ ht ↦ hγ.mem_domain ht)
        (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
          evalDual E (f z₀)) :
    IsWeaklyHolomorphicOn f Ω := by
  intro φ c hc
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ c hc
  obtain ⟨R, hR, hRε⟩ : ∃ R : NNReal, 0 < R ∧ (R : ℝ) < ε :=
    ⟨(ε / 2).toNNReal, by simpa using hε,
      by rw [Real.coe_toNNReal _ (by positivity)]; linarith⟩
  have hRU : closedBall c (R : ℝ) ⊆ Ω := (closedBall_subset_ball hRε).trans hεΩ
  have hsphere : sphere c (R : ℝ) ⊆ Ω := sphere_subset_closedBall.trans hRU
  have hγ := IsPositivelyOrientedJordanContour.circleMap (NNReal.coe_pos.mpr hR) hRU
  have heq : ∀ z ∈ ball c (R : ℝ),
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(c, (R : ℝ)), (w - z)⁻¹ • φ (f w) = φ (f z) := by
    intro z hz
    have hz_int : z ∈ IsPositivelyOrientedJordanContour.interiorSet (_root_.circleMap c R) 0
        (2 * Real.pi) := by
      rwa [IsPositivelyOrientedJordanContour.interiorSet_circleMap (NNReal.coe_pos.mpr hR)]
    have h0 := congrArg (fun L : StrongDual ℂ E →ₗ[ℂ] ℂ ↦ L φ) (hcif _ 0 (2 * Real.pi) hγ z hz_int)
    simp only [pettisCauchyIntegral_apply, evalDual_apply, Nat.factorial_zero, Nat.cast_one,
      zero_add, pow_one, one_div] at h0
    have hci : (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(c, (R : ℝ)), (w - z)⁻¹ • φ (f w) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t in (0 : ℝ)..2 * Real.pi,
            deriv (_root_.circleMap c R) t • (φ (f (_root_.circleMap c R t)) /
              (_root_.circleMap c R t - z)) := by
      rw [circleIntegral, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hci]
    exact h0
  have hps := hasFPowerSeriesOn_cauchy_integral
    (((hcont φ).mono hsphere).circleIntegrable R.coe_nonneg) hR
  refine (hps.analyticAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (NNReal.coe_pos.mpr hR))] with z hz
  exact (heq z hz).symm

/-- **Weak holomorphy equivalences**: let `E` be a topological `ℂ`-vector space (in particular a
Hausdorff locally convex complex TVS) and `Ω ⊆ ℂ` open. For `f : ℂ → E`, the following three
conditions are equivalent (`List.TFAE`):
1. `f` is weakly holomorphic on `Ω`;
2. `f` is weakly continuous on `Ω` and its Pettis contour integral vanishes over every positively
   oriented Jordan contour in `Ω`;
3. `f` is weakly continuous on `Ω` and satisfies the Pettis Cauchy integral formula over every
   positively oriented Jordan contour in `Ω` at every enclosed interior point. -/
theorem isWeaklyHolomorphicOn_tfae {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    List.TFAE
      [ IsWeaklyHolomorphicOn f Ω,
        ∃ hcont : IsWeaklyContinuousOn f Ω,
          ∀ (γ : ℝ → ℂ) (a b : ℝ) (hγ : IsPositivelyOrientedJordanContour γ a b Ω),
            pettisContourIntegral f γ a b hcont hγ.piecewiseC1
              (fun _ ht ↦ hγ.mem_domain ht) = 0,
        ∃ hcont : IsWeaklyContinuousOn f Ω,
          ∀ (γ : ℝ → ℂ) (a b : ℝ) (hγ : IsPositivelyOrientedJordanContour γ a b Ω)
            (z₀ : ℂ) (hz₀ : z₀ ∈ IsPositivelyOrientedJordanContour.interiorSet γ a b),
            pettisCauchyIntegral 0 f γ a b z₀ hcont hγ.piecewiseC1
              (fun _ ht ↦ hγ.mem_domain ht)
              (fun _ ht ↦ IsPositivelyOrientedJordanContour.ne_of_mem_interiorSet hz₀ ht) =
                evalDual E (f z₀) ] := by
  tfae_have 1 → 2 := fun hf ↦
    ⟨hf.isWeaklyContinuousOn,
      fun γ a b hγ ↦ pettisContourIntegral_eq_zero_of_isWeaklyHolomorphicOn hΩ hf hγ⟩
  tfae_have 2 → 1 := fun ⟨hcont, hzero⟩ ↦
    isWeaklyHolomorphicOn_of_pettisContourIntegral_eq_zero hΩ hcont hzero
  tfae_have 1 → 3 := fun hf ↦
    ⟨hf.isWeaklyContinuousOn,
      fun γ a b hγ z₀ hz₀ ↦ pettisCauchyIntegral_zero_eq_evalDual hΩ hf hγ hz₀⟩
  tfae_have 3 → 1 := fun ⟨hcont, hcif⟩ ↦
    isWeaklyHolomorphicOn_of_pettisCauchyIntegral hΩ hcont hcif
  tfae_finish

end WeakHolomorphyEquivalence

end LocallyConvex
