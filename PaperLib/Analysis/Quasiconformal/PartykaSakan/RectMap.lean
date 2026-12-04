/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Contributors
-/
module

public import PaperLib.Analysis.Quasiconformal.PartykaSakan.EllipticModulus
public import PaperLib.Analysis.Quasiconformal.PartykaSakan.SqrtLift

import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.ClosedEdge
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.ClosingSide
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.Rectangle
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.SphericalExtension
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.UnboundedEdge
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Conformal Schwarz--Christoffel Map from the Unit Disk to a Symmetric Rectangle

This module constructs the conformal map `diskToRect a` from `Metric.ball (0 : ℂ) 1` onto the
open rectangle `(-K(k), K(k)) × (0, K'(k))` with `k = Real.tan (a / 2) ^ 2` for
`a ∈ (0, π / 2)` (proved under standard Lean axioms), establishes its continuous extension and
mapping into `[-K(k), K(k)] × [0, K'(k)]` on `Metric.closedBall (0 : ℂ) 1`, proves that it is a
`1`-quasiconformal diffeomorphism on the open disk, and characterizes all four boundary sides:

* bottom side `[-K(k), K(k)] × {0}`: `θ ∈ [-a, a]` (open-side preimages lie in `(-a, a)`);
* right side `{K(k)} × [0, K'(k)]`: `θ ∈ [a, π - a]` (open-side preimages lie in `(a, π - a)`);
* left side `{-K(k)} × [0, K'(k)]`: `θ ∈ [-(π - a), -a]`
  (open-side preimages lie in `(-(π - a), -a)`);
* top side `[-K(k), K(k)] × {K'(k)}`: `θ ∈ [π - a, π + a]`
  (open-side preimages lie in `(π - a, π + a)`).

## Main definitions

* `PaperLib.diskToRect`: explicit Schwarz--Christoffel conformal map on `Metric.closedBall 0 1`.

## Main results

* `PaperLib.continuousOn_diskToRect`: continuity on `Metric.closedBall (0 : ℂ) 1`.
* `PaperLib.isQuasiconformalDiffeoOn_diskToRect`: `1`-quasiconformal diffeomorphism onto
  `(-K(k), K(k)) × (0, K'(k))`.
* `PaperLib.mapsTo_closedBall_diskToRect`: mapping `Metric.closedBall (0 : ℂ) 1` into
  `[-K(k), K(k)] × [0, K'(k)]`.
* `PaperLib.re_diskToRect_exp_eq_completeEllipticK`,
  `PaperLib.re_diskToRect_exp_eq_neg_completeEllipticK`,
  `PaperLib.im_diskToRect_exp_eq_zero`,
  `PaperLib.im_diskToRect_exp_eq_completeEllipticK'`: forward boundary side formulas.
* `PaperLib.exists_exp_of_re_diskToRect_eq_completeEllipticK`,
  `PaperLib.exists_exp_of_re_diskToRect_eq_neg_completeEllipticK`,
  `PaperLib.exists_exp_of_im_diskToRect_eq_zero`,
  `PaperLib.exists_exp_of_im_diskToRect_eq_completeEllipticK'`:
  open-side preimage characterizations.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS, 2006, Ch. III.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II, §3.
-/

public section

noncomputable section

namespace PaperLib

open Bornology Complex Filter Metric Real Set Topology
open scoped ContDiff OnePoint

/-! ### Conformal Schwarz--Christoffel map from the unit disk to a rectangle -/

private def rectPrevertex (k : ℝ) : Fin 4 → ℝ := ![-k⁻¹, -1, 1, k⁻¹]

private def rectExponent : Fin 4 → ℝ := fun _ ↦ -(1 / 2)

private def rectBase : UpperHalfPlane := ⟨I, by simp⟩

private def rectMidpoint (k : ℝ) : ℂ :=
  (TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase 1 +
    TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase 2) / 2

private def rectFromHalf (k : ℝ) (u : ℂ) : ℂ :=
  (rectMidpoint k - u) / (k : ℂ)

private def cayleyHalf (t : ℝ) (z : ℂ) : ℂ :=
  (I * (1 - z) / (1 + z)) / (t : ℂ)

private def cayleyHalfSphere (t : ℝ) (z : ℂ) : OnePoint ℂ :=
  if z = -1 then ∞ else (cayleyHalf t z : OnePoint ℂ)

private def diskToRectRaw (a : ℝ) (z : ℂ) : ℂ :=
  let t := Real.tan (a / 2)
  let k := t ^ 2
  if z = -1 then
    TauCeti.schwarzChristoffelVertexAtInfinity (rectPrevertex k) rectExponent rectBase
  else if ‖z‖ < 1 then
    TauCeti.schwarzChristoffelPrimitive (rectPrevertex k) rectExponent rectBase (cayleyHalf t z)
  else
    TauCeti.schwarzChristoffelBoundary (rectPrevertex k) rectExponent rectBase (cayleyHalf t z).re

/-- Conformal Schwarz--Christoffel map from `Metric.closedBall (0 : ℂ) 1` onto the closed
symmetric rectangle `[-K(k), K(k)] × [0, K'(k)]`, where `k = Real.tan (a / 2) ^ 2`. -/
def diskToRect (a : ℝ) (z : ℂ) : ℂ :=
  rectFromHalf (Real.tan (a / 2) ^ 2) (diskToRectRaw a z)

private lemma tan_half_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    Real.tan (a / 2) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma tan_half_sq_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    Real.tan (a / 2) ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  let ⟨ht0, ht1⟩ := tan_half_mem_Ioo ha0 ha1
  ⟨sq_pos_of_pos ht0, by nlinarith⟩

private lemma completeEllipticK_tan_half_sq_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    0 < completeEllipticK (Real.tan (a / 2) ^ 2) :=
  let ⟨hk0, hk1⟩ := tan_half_sq_mem_Ioo ha0 ha1
  completeEllipticK_pos hk0 hk1

private lemma completeEllipticK'_tan_half_sq_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    0 < completeEllipticK' (Real.tan (a / 2) ^ 2) :=
  let ⟨hk0, hk1⟩ := tan_half_sq_mem_Ioo ha0 ha1
  completeEllipticK'_pos hk0 hk1

private lemma strictMono_rectPrevertex {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMono (rectPrevertex k) := by
  have hk_inv : 1 < k⁻¹ := one_lt_inv₀ hk0 |>.mpr hk1
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rectPrevertex] <;> linarith

private lemma rectExponent_sum_filter {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (p : ℝ) :
    -(1 : ℝ) < ∑ i with rectPrevertex k i = p, rectExponent i := by
  have hinj := (strictMono_rectPrevertex hk0 hk1).injective
  by_cases h : ∃ j, rectPrevertex k j = p
  · obtain ⟨j, rfl⟩ := h
    have hfilt : (Finset.univ.filter fun i ↦ rectPrevertex k i = rectPrevertex k j) = {j} := by
      ext i
      simp [hinj.eq_iff]
    rw [hfilt, Finset.sum_singleton]
    norm_num [rectExponent]
  · have hfilt : (Finset.univ.filter fun i ↦ rectPrevertex k i = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact h ⟨i, hi⟩
    rw [hfilt, Finset.sum_empty]
    norm_num

private lemma rectExponent_sum : ∑ i : Fin 4, rectExponent i = -2 := by
  norm_num [rectExponent, Fin.sum_univ_four]

private lemma im_cayleyHalf {t : ℝ} (_ht : 0 < t) (z : ℂ) :
    (cayleyHalf t z).im = (1 - ‖z‖ ^ 2) / (t * ‖1 + z‖ ^ 2) := by
  simp only [cayleyHalf, Complex.div_ofReal_im, TauCeti.im_I_mul_sub_div_add,
    Complex.normSq_eq_norm_sq]
  rw [norm_one, one_pow]
  ring

private lemma cayleyHalf_exp {t θ : ℝ} (hθ1 : -π < θ) (hθ2 : θ < π) :
    cayleyHalf t (Complex.exp ((θ : ℂ) * I)) = ((Real.tan (θ / 2) / t : ℝ) : ℂ) := by
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_ne : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  set e := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hadd : (1 : ℂ) + Complex.exp ((θ : ℂ) * I) = e * (2 * (Real.cos (θ / 2) : ℂ)) := by
    have h1 : Complex.exp ((θ : ℂ) * I) = e * e := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have h2 : e⁻¹ = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I)) := (Complex.exp_neg _).symm
    have hcos : 2 * (Real.cos (θ / 2) : ℂ) = e + e⁻¹ := by
      rw [h2, Complex.ofReal_cos, Complex.cos]
      simp only [e, neg_mul]
      ring
    rw [hcos, mul_add, mul_inv_cancel₀ he_ne, h1, add_comm]
  have hsub : I * (1 - Complex.exp ((θ : ℂ) * I)) = e * (2 * (Real.sin (θ / 2) : ℂ)) := by
    have h1 : Complex.exp ((θ : ℂ) * I) = e * e := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have h2 : e⁻¹ = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I)) := (Complex.exp_neg _).symm
    have hsin : 2 * (Real.sin (θ / 2) : ℂ) = I * (e⁻¹ - e) := by
      rw [h2, Complex.ofReal_sin, Complex.sin]
      simp only [e, neg_mul]
      field_simp [Complex.I_ne_zero]
    rw [hsin, h1]
    field_simp [he_ne]
  simp only [cayleyHalf, hsub, hadd, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  field_simp [he_ne, hcos_ne, h2ne]

private lemma bijOn_cayleyHalf {t : ℝ} (ht : 0 < t) :
    Set.BijOn (cayleyHalf t) (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun w hw ↦ ?_⟩
  · have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have h1z : 1 + z ≠ 0 := fun h0 ↦ by
      have : z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hz1
      exact lt_irrefl 1 hz1
    change 0 < (cayleyHalf t z).im
    rw [im_cayleyHalf ht]
    refine div_pos (by nlinarith [norm_nonneg z])
      (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr h1z)))
  · have h1 : I * (1 - z₁) / (1 + z₁) = I * (1 - z₂) / (1 + z₂) := by
      have := congrArg (· * (t : ℂ)) h
      simpa only [cayleyHalf, div_mul_cancel₀ _ htC] using this
    have hz1 : 1 + z₁ ≠ 0 := fun h0 ↦ by
      have hlt : ‖z₁‖ < 1 := by simpa [mem_ball] using hz₁
      have : z₁ = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hz2 : 1 + z₂ ≠ 0 := fun h0 ↦ by
      have hlt : ‖z₂‖ < 1 := by simpa [mem_ball] using hz₂
      have : z₂ = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h2 := TauCeti.mul_I_sub_I_mul_sub_div_add_div_add_I one_ne_zero hz1
    have h3 := TauCeti.mul_I_sub_I_mul_sub_div_add_div_add_I one_ne_zero hz2
    rw [← h2, ← h3, h1]
  · set u : ℂ := (t : ℂ) * w
    have hu_im : 0 < u.im := by
      simp only [u, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos ht hw
    have huI : u + I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0
      simp at this; linarith
    refine ⟨(I - u) / (u + I), ?_, ?_⟩
    · simp only [mem_ball, dist_zero_right, norm_div]
      rw [div_lt_one (norm_pos_iff.mpr huI), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
      nlinarith
    · have hinv := TauCeti.I_mul_sub_mul_I_sub_div_add_I_div_add one_ne_zero huI
      simp only [one_mul] at hinv
      simp only [cayleyHalf, hinv, u]
      exact mul_div_cancel_left₀ w htC

private lemma hasDerivAt_cayleyHalf {t : ℝ} {z : ℂ} (hz : 1 + z ≠ 0) :
    HasDerivAt (cayleyHalf t) ((-2 * I / (1 + z) ^ 2) / (t : ℂ)) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ I * (1 - w)) (-I) z := by
    simpa using ((hasDerivAt_id z).const_sub (1 : ℂ)).const_mul I
  have hden : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℂ)
  have hq : HasDerivAt (cayleyHalf t)
      ((-I * (1 + z) - I * (1 - z) * 1) / (1 + z) ^ 2 / (t : ℂ)) z :=
    (hnum.div hden hz).div_const (t : ℂ)
  have heq : (-I * (1 + z) - I * (1 - z) * 1) / (1 + z) ^ 2 / (t : ℂ) =
      (-2 * I / (1 + z) ^ 2) / (t : ℂ) := by ring
  exact heq ▸ hq

/-- The rectangle map `diskToRect a` extends continuously to the closed unit disk. -/
theorem continuousOn_diskToRect {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    ContinuousOn (diskToRect a) (closedBall (0 : ℂ) 1) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk_mem : k ∈ Ioo (0 : ℝ) 1 := tan_half_sq_mem_Ioo ha0 ha1
  have hk0 : 0 < k := hk_mem.1
  have hk1 : k < 1 := hk_mem.2
  have hfinite : ∀ j : Fin 4,
      -(1 : ℝ) ≤ ∑ i with rectPrevertex k i = rectPrevertex k j, rectExponent i :=
    fun j ↦ (rectExponent_sum_filter hk0 hk1 (rectPrevertex k j)).le
  have hsc_cont := TauCeti.continuousOn_schwarzChristoffelSphereExtension
    (rectPrevertex k) rectExponent rectBase hfinite
  have hcay_cont : ContinuousOn (cayleyHalfSphere t) (closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases hz1 : z = -1
    · subst hz1
      have hnorm_tend : Tendsto (fun w : ℂ ↦ ‖cayleyHalf t w‖) (𝓝[≠] (-1 : ℂ)) atTop := by
        have hnum : Tendsto (fun w : ℂ ↦ ‖I * (1 - w)‖ / t) (𝓝[≠] (-1 : ℂ)) (𝓝 (2 / t)) := by
          have hc : Continuous (fun w : ℂ ↦ ‖I * (1 - w)‖ / t) := by fun_prop
          have hval : ‖I * (1 - (-1 : ℂ))‖ / t = 2 / t := by
            norm_num [norm_mul]
          exact (hval ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun w : ℂ ↦ ‖1 + w‖) (𝓝[≠] (-1 : ℂ)) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦ norm_pos_iff.mpr fun h0 ↦
            hw (eq_neg_of_add_eq_zero_right h0)⟩
          have hc : Continuous (fun w : ℂ ↦ ‖1 + w‖) := by fun_prop
          have hval : ‖(1 : ℂ) + (-1 : ℂ)‖ = 0 := by simp
          exact (hval ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hdiv : Tendsto (fun w : ℂ ↦ (‖I * (1 - w)‖ / t) * (‖1 + w‖)⁻¹)
            (𝓝[≠] (-1 : ℂ)) atTop :=
          Tendsto.pos_mul_atTop (div_pos two_pos ht0) hnum (tendsto_inv_nhdsGT_zero.comp hden)
        refine hdiv.congr' (eventually_nhdsWithin_of_forall fun w _ ↦ ?_)
        simp only [cayleyHalf, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht0]
        ring
      have hcocomp : Tendsto (cayleyHalf t) (𝓝[≠] (-1 : ℂ)) (coclosedCompact ℂ) :=
        (tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ)
          (by simpa only [dist_zero_right] using hnorm_tend)).mono_right
            Filter.cocompact_le_coclosedCompact
      have h1 : Tendsto (fun w ↦ (cayleyHalf t w : OnePoint ℂ)) (𝓝[≠] (-1 : ℂ))
          (𝓝 (∞ : OnePoint ℂ)) :=
        OnePoint.tendsto_coe_infty.comp hcocomp
      have h2 : Tendsto (cayleyHalfSphere t) (𝓝[≠] (-1 : ℂ)) (𝓝 (∞ : OnePoint ℂ)) := by
        refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
        have hwne : w ≠ -1 := hw
        simp [cayleyHalfSphere, hwne]
      have htend : Tendsto (cayleyHalfSphere t) (𝓝 (-1 : ℂ)) (𝓝 (∞ : OnePoint ℂ)) := by
        rw [← nhdsWithin_univ, ← Set.compl_union_self {(-1 : ℂ)}, nhdsWithin_union,
          nhdsWithin_singleton, tendsto_sup]
        exact ⟨h2, by simpa [cayleyHalfSphere] using tendsto_pure_nhds (cayleyHalfSphere t) (-1)⟩
      simpa [ContinuousWithinAt, cayleyHalfSphere] using htend.mono_left nhdsWithin_le_nhds
    · have h1z : 1 + z ≠ 0 := fun h0 ↦ hz1 (eq_neg_of_add_eq_zero_right h0)
      have hc1 : ContinuousAt (cayleyHalf t) z := (hasDerivAt_cayleyHalf h1z).continuousAt
      have hc2 : ContinuousAt (fun w ↦ (cayleyHalf t w : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp hc1
      have hev : cayleyHalfSphere t =ᶠ[𝓝 z] fun w ↦ (cayleyHalf t w : OnePoint ℂ) := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp [cayleyHalfSphere, hw]
      exact (hc2.congr hev.symm).continuousWithinAt
  have hcay_maps : Set.MapsTo (cayleyHalfSphere t) (closedBall (0 : ℂ) 1)
      (closure (((↑) : ℂ → OnePoint ℂ) '' UpperHalfPlane.upperHalfPlaneSet)) := by
    intro z hz
    rw [TauCeti.closure_coe_image_upperHalfPlaneSet]
    by_cases hz1 : z = -1
    · simp [cayleyHalfSphere, hz1]
    · simp only [cayleyHalfSphere, hz1, ↓reduceIte]
      refine mem_insert_of_mem _ ⟨cayleyHalf t z, ?_, rfl⟩
      rw [mem_ofPred_eq, im_cayleyHalf ht0]
      have hz_le : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
      exact div_nonneg (by nlinarith [norm_nonneg z]) (by positivity)
  have hcomp_cont : ContinuousOn
      (TauCeti.schwarzChristoffelSphereExtension (rectPrevertex k) rectExponent rectBase ∘
        cayleyHalfSphere t)
      (closedBall (0 : ℂ) 1) :=
    hsc_cont.comp hcay_cont hcay_maps
  have hraw_eq : Set.EqOn (fun z ↦ (diskToRectRaw a z : OnePoint ℂ))
      (TauCeti.schwarzChristoffelSphereExtension (rectPrevertex k) rectExponent rectBase ∘
        cayleyHalfSphere t)
      (closedBall (0 : ℂ) 1) := by
    intro z hz
    simp only [Function.comp_def, diskToRectRaw, cayleyHalfSphere]
    by_cases hz1 : z = -1
    · have hsum_lt : ∑ i : Fin 4, rectExponent i < -1 := by rw [rectExponent_sum]; norm_num
      simp only [hz1, ↓reduceIte, TauCeti.schwarzChristoffelSphereExtension_infty,
        hsum_lt, t, k]
    · simp only [hz1, ↓reduceIte]
      by_cases hlt : ‖z‖ < 1
      · simp only [hlt, ↓reduceIte]
        have him : 0 < (cayleyHalf t z).im := (bijOn_cayleyHalf ht0).mapsTo (by simpa [mem_ball])
        exact (TauCeti.schwarzChristoffelSphereExtension_coe_of_im_pos _ _ _ him).symm
      · simp only [hlt, ↓reduceIte]
        have hnorm1 : ‖z‖ = 1 := le_antisymm (by simpa [mem_closedBall] using hz) (not_lt.mp hlt)
        have him0 : (cayleyHalf t z).im = 0 := by rw [im_cayleyHalf ht0, hnorm1]; simp
        have hreal : ((cayleyHalf t z).re : ℂ) = cayleyHalf t z := Complex.ext rfl (by simp [him0])
        rw [← hreal]
        exact (TauCeti.schwarzChristoffelSphereExtension_coe_of_exponent_sum_gt_neg_one _ _ _ _
          (rectExponent_sum_filter hk0 hk1 _)).symm
  have hraw_sphere : ContinuousOn (fun z ↦ (diskToRectRaw a z : OnePoint ℂ))
      (closedBall (0 : ℂ) 1) :=
    hcomp_cont.congr hraw_eq
  have hraw_cont : ContinuousOn (diskToRectRaw a) (closedBall (0 : ℂ) 1) :=
    OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr hraw_sphere
  refine ContinuousOn.div_const (continuousOn_const.sub hraw_cont) (k : ℂ)

/-- The rectangle map `diskToRect a` is a conformal (`1`-quasiconformal) diffeomorphism from
`Metric.ball (0 : ℂ) 1` onto `Ioo (-K(k)) (K(k)) ×ℂ Ioo 0 (K'(k))` for `k = tan (a / 2) ^ 2`. -/
theorem isQuasiconformalDiffeoOn_diskToRect {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    IsQuasiconformalDiffeoOn 1 (diskToRect a) (ball (0 : ℂ) 1)
      (Ioo (-completeEllipticK (Real.tan (a / 2) ^ 2))
          (completeEllipticK (Real.tan (a / 2) ^ 2)) ×ℂ
        Ioo 0 (completeEllipticK' (Real.tan (a / 2) ^ 2))) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk0 : 0 < k := (tan_half_sq_mem_Ioo ha0 ha1).1
  have hk1 : k < 1 := (tan_half_sq_mem_Ioo ha0 ha1).2
  have heq_ball : Set.EqOn (diskToRect a)
      (fun z ↦ rectFromHalf k (TauCeti.schwarzChristoffelPrimitive
        (rectPrevertex k) rectExponent rectBase (cayleyHalf t z)))
      (ball (0 : ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have hne : z ≠ -1 := fun h0 ↦ by rw [h0, norm_neg, norm_one] at hz1; exact lt_irrefl 1 hz1
    simp [diskToRect, diskToRectRaw, hne, hz1, t, k]
  have hbij_sc := TauCeti.bijOn_sub_schwarzChristoffelPrimitive_div_rectangle hk0 hk1 rectBase
  rw [← completeEllipticK_def k, ← completeEllipticK'_def k] at hbij_sc
  have hbij_comp : Set.BijOn (diskToRect a) (ball (0 : ℂ) 1)
      (Ioo (-completeEllipticK k) (completeEllipticK k) ×ℂ Ioo 0 (completeEllipticK' k)) :=
    (hbij_sc.comp (bijOn_cayleyHalf ht0)).congr heq_ball.symm
  have hhd : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (diskToRect a)
        (-(TauCeti.schwarzChristoffelIntegrand (rectPrevertex k) rectExponent (cayleyHalf t z) *
          ((-2 * I / (1 + z) ^ 2) / (t : ℂ))) / (k : ℂ)) z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have h1z : 1 + z ≠ 0 := fun h0 ↦ by
      have : z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hz1; exact lt_irrefl 1 hz1
    have him : cayleyHalf t z ∈ UpperHalfPlane.upperHalfPlaneSet :=
      (bijOn_cayleyHalf ht0).mapsTo hz
    have hd1 := hasDerivAt_cayleyHalf (t := t) h1z
    have hd2 := TauCeti.hasDerivAt_schwarzChristoffelPrimitive
      (rectPrevertex k) rectExponent rectBase him
    have hd3 := hd2.comp z hd1
    have hd4 : HasDerivAt (fun w ↦ rectFromHalf k (TauCeti.schwarzChristoffelPrimitive
        (rectPrevertex k) rectExponent rectBase (cayleyHalf t w)))
        (-(TauCeti.schwarzChristoffelIntegrand (rectPrevertex k) rectExponent (cayleyHalf t z) *
          ((-2 * I / (1 + z) ^ 2) / (t : ℂ))) / (k : ℂ)) z := by
      have hsub := (hasDerivAt_const z (rectMidpoint k)).sub hd3
      simpa [rectFromHalf] using hsub.div_const (k : ℂ)
    exact hd4.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq_ball⟩)
  refine isQuasiconformalDiffeoOn_one_of_holomorphic isOpen_ball
    (isOpen_Ioo.reProdIm isOpen_Ioo) hbij_comp
    (fun z hz ↦ (hhd z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  rw [(hhd z hz).deriv]
  have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz
  have h1z : 1 + z ≠ 0 := fun h0 ↦ by
    have : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hz1; exact lt_irrefl 1 hz1
  have him : cayleyHalf t z ∈ UpperHalfPlane.upperHalfPlaneSet := (bijOn_cayleyHalf ht0).mapsTo hz
  have hint_ne := TauCeti.schwarzChristoffelIntegrand_ne_zero (rectPrevertex k) rectExponent him
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hnum_ne : (-2 * I / (1 + z) ^ 2) / (t : ℂ) ≠ 0 :=
    div_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero)
      (pow_ne_zero 2 h1z)) htC
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hint_ne hnum_ne)) hkC

/-- The rectangle map `diskToRect a` maps `Metric.closedBall (0 : ℂ) 1` into the closed rectangle
`[-K(k), K(k)] × [0, K'(k)]` for `k = Real.tan (a / 2) ^ 2`. -/
theorem mapsTo_closedBall_diskToRect {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    Set.MapsTo (diskToRect a) (closedBall (0 : ℂ) 1)
      (Icc (-completeEllipticK (Real.tan (a / 2) ^ 2))
          (completeEllipticK (Real.tan (a / 2) ^ 2)) ×ℂ
        Icc 0 (completeEllipticK' (Real.tan (a / 2) ^ 2))) := by
  set k := Real.tan (a / 2) ^ 2
  set Rbar : Set ℂ :=
    Icc (-completeEllipticK k) (completeEllipticK k) ×ℂ Icc 0 (completeEllipticK' k)
  obtain ⟨-, -, -, hbij, -⟩ := isQuasiconformalDiffeoOn_diskToRect ha0 ha1
  have hsub_img : diskToRect a '' ball (0 : ℂ) 1 ⊆ Rbar := by
    rintro _ ⟨z, hz, rfl⟩
    have hzR := hbij.mapsTo hz
    exact ⟨Ioo_subset_Icc_self hzR.1, Ioo_subset_Icc_self hzR.2⟩
  have hclosed : IsClosed Rbar := isClosed_Icc.reProdIm isClosed_Icc
  have hcont : ContinuousOn (diskToRect a) (closure (ball (0 : ℂ) 1)) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact continuousOn_diskToRect ha0 ha1
  intro z hz
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
  exact hclosed.closure_subset_iff.mpr hsub_img (hcont.image_closure ⟨z, hz, rfl⟩)

private lemma rectVertices_coords {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let w := TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase
    let v := TauCeti.schwarzChristoffelVertexAtInfinity (rectPrevertex k) rectExponent rectBase
    rectFromHalf k (w 0) = (-completeEllipticK k : ℂ) + (completeEllipticK' k : ℂ) * I ∧
    rectFromHalf k (w 1) = (-completeEllipticK k : ℂ) ∧
    rectFromHalf k (w 2) = (completeEllipticK k : ℂ) ∧
    rectFromHalf k (w 3) = (completeEllipticK k : ℂ) + (completeEllipticK' k : ℂ) * I ∧
    (rectFromHalf k v).im = completeEllipticK' k := by
  intro w v
  obtain ⟨h₀₁, h₁₂, h₂₃⟩ := TauCeti.schwarzChristoffelVertex_succ_sub_rectangle hk0 hk1 rectBase
  simp only [← completeEllipticK_def k, ← completeEllipticK'_def k] at h₀₁ h₁₂ h₂₃
  change w 1 - w 0 = ((k * completeEllipticK' k : ℝ) : ℂ) * I at h₀₁
  change w 2 - w 1 = -((2 * k * completeEllipticK k : ℝ) : ℂ) at h₁₂
  change w 3 - w 2 = -(((k * completeEllipticK' k : ℝ) : ℂ) * I) at h₂₃
  set K := completeEllipticK k
  set K' := completeEllipticK' k
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hm_eq : rectMidpoint k = w 2 + ((k * K : ℝ) : ℂ) := by
    dsimp only [rectMidpoint]
    push_cast at h₁₂ ⊢
    linear_combination -h₁₂ / 2
  have hw2 : rectFromHalf k (w 2) = (K : ℂ) := by
    dsimp only [rectFromHalf]
    rw [hm_eq, add_sub_cancel_left]
    push_cast; field_simp [hkC]
  have hw1 : rectFromHalf k (w 1) = (-K : ℂ) := by
    dsimp only [rectFromHalf]
    have : rectMidpoint k - w 1 = -((k * K : ℝ) : ℂ) := by
      rw [hm_eq]; push_cast at h₁₂ ⊢; linear_combination h₁₂
    rw [this]; push_cast; field_simp [hkC]
  have hw3 : rectFromHalf k (w 3) = (K : ℂ) + (K' : ℂ) * I := by
    dsimp only [rectFromHalf]
    have : rectMidpoint k - w 3 = ((k * K : ℝ) : ℂ) + ((k * K' : ℝ) : ℂ) * I := by
      rw [hm_eq]; push_cast at h₂₃ ⊢; linear_combination -h₂₃
    rw [this]; push_cast; field_simp [hkC]
  have hw0 : rectFromHalf k (w 0) = (-K : ℂ) + (K' : ℂ) * I := by
    dsimp only [rectFromHalf]
    have : rectMidpoint k - w 0 = -((k * K : ℝ) : ℂ) + ((k * K' : ℝ) : ℂ) * I := by
      rw [hm_eq]; push_cast at h₀₁ h₁₂ ⊢; linear_combination h₁₂ + h₀₁
    rw [this]; push_cast; field_simp [hkC]
  have hv_im : (rectFromHalf k v).im = K' := by
    have him := TauCeti.im_schwarzChristoffelVertexAtInfinity_eq_im_zero
      (rectPrevertex k) rectExponent rectBase (strictMono_rectPrevertex hk0 hk1)
      (fun _ ↦ by norm_num [rectExponent]) rectExponent_sum
    have h0im : (rectFromHalf k (w 0)).im = K' := by rw [hw0]; simp
    simp only [rectFromHalf, Complex.div_ofReal_im, Complex.sub_im] at h0im ⊢
    rw [him]
    exact h0im
  exact ⟨hw0, hw1, hw2, hw3, hv_im⟩

private lemma re_eq_of_mem_segment_re {a b z : ℂ} {c : ℝ}
    (ha : a.re = c) (hb : b.re = c) (hz : z ∈ segment ℝ a b) : z.re = c := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ha, hb]
  linear_combination c * hst

private lemma im_eq_of_mem_segment_im {a b z : ℂ} {c : ℝ}
    (ha : a.im = c) (hb : b.im = c) (hz : z ∈ segment ℝ a b) : z.im = c := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ha, hb]
  linear_combination c * hst

private lemma diskToRect_exp_eq_boundary {a θ : ℝ} (hθ1 : -π < θ) (hθ2 : θ < π) :
    diskToRect a (Complex.exp ((θ : ℂ) * I)) =
      rectFromHalf (Real.tan (a / 2) ^ 2)
        (TauCeti.schwarzChristoffelBoundary (rectPrevertex (Real.tan (a / 2) ^ 2))
          rectExponent rectBase (Real.tan (θ / 2) / Real.tan (a / 2))) := by
  have hne : Complex.exp ((θ : ℂ) * I) ≠ -1 := by
    intro h0
    have harg := Complex.arg_exp_mul_I θ
    have hmod : toIocMod Real.two_pi_pos (-π) θ = θ :=
      toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨hθ1, by linarith⟩
    rw [h0, Complex.arg_neg_one, hmod] at harg
    linarith
  have hnorm : ¬ ‖Complex.exp ((θ : ℂ) * I)‖ < 1 := by
    rw [Complex.norm_exp_ofReal_mul_I]
    exact lt_irrefl 1
  simp only [diskToRect, diskToRectRaw, hne, ↓reduceIte, hnorm, cayleyHalf_exp hθ1 hθ2,
    Complex.ofReal_re]

private lemma tan_pi_sub_div_two (a : ℝ) :
    Real.tan ((π - a) / 2) = (Real.tan (a / 2))⁻¹ := by
  have hsub : (π - a) / 2 = π / 2 - a / 2 := by ring
  rw [hsub, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.tan_eq_sin_div_cos, inv_div]

private lemma rectFromHalf_mem_segment {k : ℝ} (hk : k ≠ 0) {u₁ u₂ u : ℂ}
    (hu : u ∈ segment ℝ u₁ u₂) :
    rectFromHalf k u ∈ segment ℝ (rectFromHalf k u₁) (rectFromHalf k u₂) := by
  rcases hu with ⟨s, r, hs, hr, hsr, rfl⟩
  refine ⟨s, r, hs, hr, hsr, ?_⟩
  simp only [rectFromHalf, Complex.real_smul]
  have hsrC : (s : ℂ) + (r : ℂ) = 1 := by exact_mod_cast hsr
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  field_simp [hkC]
  linear_combination rectMidpoint k * hsrC

private lemma diskToRect_exp_mem_segment_Icc {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ1 : -π < θ) (hθ2 : θ < π) {j m : Fin 4} (hm : j.val + 1 = m.val)
    (hx : Real.tan (θ / 2) / Real.tan (a / 2) ∈
      Icc (rectPrevertex (Real.tan (a / 2) ^ 2) j)
        (rectPrevertex (Real.tan (a / 2) ^ 2) m)) :
    diskToRect a (Complex.exp ((θ : ℂ) * I)) ∈
      segment ℝ
        (rectFromHalf (Real.tan (a / 2) ^ 2)
          (TauCeti.schwarzChristoffelVertex (rectPrevertex (Real.tan (a / 2) ^ 2))
            rectExponent rectBase j))
        (rectFromHalf (Real.tan (a / 2) ^ 2)
          (TauCeti.schwarzChristoffelVertex (rectPrevertex (Real.tan (a / 2) ^ 2))
            rectExponent rectBase m)) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ⟨hk0, hk1⟩ := tan_half_sq_mem_Ioo ha0 ha1
  have hmono := strictMono_rectPrevertex hk0 hk1
  rw [diskToRect_exp_eq_boundary hθ1 hθ2]
  have himg := TauCeti.schwarzChristoffelBoundary_image_Icc_prevertex (rectPrevertex k)
    rectExponent rectBase (j := j) (k := m)
    (hmono.monotone (Fin.le_def.mpr (by omega)))
    (fun i _ hi ↦ by
      have hij : j.val < i.val := hmono.lt_iff_lt.mp hi.1
      have him : i.val < m.val := hmono.lt_iff_lt.mp hi.2
      omega)
    (rectExponent_sum_filter hk0 hk1 _) (rectExponent_sum_filter hk0 hk1 _)
  have hseg : TauCeti.schwarzChristoffelBoundary (rectPrevertex k) rectExponent rectBase
      (Real.tan (θ / 2) / t) ∈ segment ℝ
        (TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase j)
        (TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase m) := by
    rw [← himg]
    exact ⟨_, hx, rfl⟩
  exact rectFromHalf_mem_segment hk0.ne' hseg

/-- On the right boundary arc `θ ∈ [a, π - a]`, `diskToRect a (exp (θ * I))` lies on the right
vertical side `re = completeEllipticK (Real.tan (a / 2) ^ 2)`. -/
theorem re_diskToRect_exp_eq_completeEllipticK {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ : θ ∈ Icc a (π - a)) :
    (diskToRect a (Complex.exp ((θ : ℂ) * I))).re =
      completeEllipticK (Real.tan (a / 2) ^ 2) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk_mem : k ∈ Ioo (0 : ℝ) 1 := tan_half_sq_mem_Ioo ha0 ha1
  have hx_mem : Real.tan (θ / 2) / t ∈ Icc (rectPrevertex k 2) (rectPrevertex k 3) := by
    change Real.tan (θ / 2) / t ∈ Icc (1 : ℝ) k⁻¹
    have h1 : t ≤ Real.tan (θ / 2) := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])
    have h2 : Real.tan (θ / 2) ≤ t⁻¹ := by
      rw [← tan_pi_sub_div_two a]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [hθ.2])
    refine ⟨(one_le_div ht0).mpr h1, (div_le_iff₀ ht0).mpr ?_⟩
    calc Real.tan (θ / 2) ≤ t⁻¹ := h2
      _ = k⁻¹ * t := by dsimp only [k]; field_simp [ht0.ne']
  have hseg := diskToRect_exp_mem_segment_Icc ha0 ha1 (by linarith [hθ.1]) (by linarith [hθ.2])
    (j := 2) (m := 3) rfl hx_mem
  obtain ⟨-, -, hw2, hw3, -⟩ := rectVertices_coords hk_mem.1 hk_mem.2
  exact re_eq_of_mem_segment_re (by rw [hw2]; simp [k]) (by rw [hw3]; simp [k]) hseg

/-- On the left boundary arc `θ ∈ [-(π - a), -a]`, `diskToRect a (exp (θ * I))` lies on the left
vertical side `re = -completeEllipticK (Real.tan (a / 2) ^ 2)`. -/
theorem re_diskToRect_exp_eq_neg_completeEllipticK {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ : θ ∈ Icc (-(π - a)) (-a)) :
    (diskToRect a (Complex.exp ((θ : ℂ) * I))).re =
      -completeEllipticK (Real.tan (a / 2) ^ 2) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk_mem : k ∈ Ioo (0 : ℝ) 1 := tan_half_sq_mem_Ioo ha0 ha1
  have hx_mem : Real.tan (θ / 2) / t ∈ Icc (rectPrevertex k 0) (rectPrevertex k 1) := by
    change Real.tan (θ / 2) / t ∈ Icc (-k⁻¹) (-1 : ℝ)
    have hneg_mem : -θ ∈ Icc a (π - a) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h1 : t ≤ Real.tan ((-θ) / 2) := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hneg_mem.1], by linarith [hneg_mem.2]⟩
      (by linarith [hneg_mem.1])
    have h2 : Real.tan ((-θ) / 2) ≤ t⁻¹ := by
      rw [← tan_pi_sub_div_two a]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hneg_mem.1], by linarith [hneg_mem.2]⟩ ⟨by linarith, by linarith⟩
        (by linarith [hneg_mem.2])
    rw [neg_div, Real.tan_neg] at h1 h2
    refine ⟨(le_div_iff₀ ht0).mpr ?_, (div_le_iff₀ ht0).mpr (by linarith)⟩
    have hkt : -k⁻¹ * t = -t⁻¹ := by dsimp only [k]; field_simp [ht0.ne']
    linarith
  have hseg := diskToRect_exp_mem_segment_Icc ha0 ha1 (by linarith [hθ.1]) (by linarith [hθ.2])
    (j := 0) (m := 1) rfl hx_mem
  obtain ⟨hw0, hw1, -⟩ := rectVertices_coords hk_mem.1 hk_mem.2
  exact re_eq_of_mem_segment_re (by rw [hw0]; simp [k]) (by rw [hw1]; simp [k]) hseg

/-- On the bottom boundary arc `θ ∈ [-a, a]`, `diskToRect a (exp (θ * I))` lies on the bottom
side `im = 0`. -/
theorem im_diskToRect_exp_eq_zero {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ : θ ∈ Icc (-a) a) :
    (diskToRect a (Complex.exp ((θ : ℂ) * I))).im = 0 := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk_mem : k ∈ Ioo (0 : ℝ) 1 := tan_half_sq_mem_Ioo ha0 ha1
  have hx_mem : Real.tan (θ / 2) / t ∈ Icc (rectPrevertex k 1) (rectPrevertex k 2) := by
    change Real.tan (θ / 2) / t ∈ Icc (-1 : ℝ) 1
    have h1 : Real.tan (θ / 2) ≤ t := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ (by linarith [hθ.2])
    have h2 : -t ≤ Real.tan (θ / 2) := by
      have hle : Real.tan (-(a / 2)) ≤ Real.tan (θ / 2) := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])
      rwa [Real.tan_neg] at hle
    exact ⟨(le_div_iff₀ ht0).mpr (by linarith), (div_le_iff₀ ht0).mpr (by linarith)⟩
  have hseg := diskToRect_exp_mem_segment_Icc ha0 ha1 (by linarith [hθ.1]) (by linarith [hθ.2])
    (j := 1) (m := 2) rfl hx_mem
  obtain ⟨-, hw1, hw2, -⟩ := rectVertices_coords hk_mem.1 hk_mem.2
  exact im_eq_of_mem_segment_im (by rw [hw1]; simp) (by rw [hw2]; simp) hseg

private lemma im_diskToRect_exp_top_pos {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ : θ ∈ Ico (π - a) π) :
    (diskToRect a (Complex.exp ((θ : ℂ) * I))).im =
      completeEllipticK' (Real.tan (a / 2) ^ 2) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk_mem : k ∈ Ioo (0 : ℝ) 1 := tan_half_sq_mem_Ioo ha0 ha1
  rw [diskToRect_exp_eq_boundary (by linarith [hθ.1]) hθ.2]
  have hx_mem : Real.tan (θ / 2) / t ∈ Ici (rectPrevertex k 3) := by
    change k⁻¹ ≤ Real.tan (θ / 2) / t
    have h1 : t⁻¹ ≤ Real.tan (θ / 2) := by
      rw [← tan_pi_sub_div_two a]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by linarith [hθ.1])
    rw [le_div_iff₀ ht0]
    have hkt : k⁻¹ * t = t⁻¹ := by dsimp only [k]; field_simp [ht0.ne']
    linarith
  have himg := TauCeti.schwarzChristoffelBoundary_image_Ici_prevertex (rectPrevertex k)
    rectExponent rectBase 3 (rectExponent_sum_filter hk_mem.1 hk_mem.2 _)
    (fun i _ ↦ (strictMono_rectPrevertex hk_mem.1 hk_mem.2).monotone (Fin.le_last i))
    (by rw [rectExponent_sum]; norm_num)
  have hseg : TauCeti.schwarzChristoffelBoundary (rectPrevertex k) rectExponent rectBase
      (Real.tan (θ / 2) / t) ∈ segment ℝ
        (TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase 3)
        (TauCeti.schwarzChristoffelVertexAtInfinity (rectPrevertex k) rectExponent rectBase) := by
    have : TauCeti.schwarzChristoffelBoundary (rectPrevertex k) rectExponent rectBase
        (Real.tan (θ / 2) / t) ∈ _ '' Ici (rectPrevertex k 3) := ⟨_, hx_mem, rfl⟩
    rw [himg] at this
    exact this.1
  obtain ⟨-, -, -, hw3, hvim⟩ := rectVertices_coords hk_mem.1 hk_mem.2
  exact im_eq_of_mem_segment_im (by rw [hw3]; simp [k]) (by simpa only [k] using hvim)
    (rectFromHalf_mem_segment hk_mem.1.ne' hseg)

private lemma im_diskToRect_neg_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    (diskToRect a (-1)).im = completeEllipticK' (Real.tan (a / 2) ^ 2) := by
  have ⟨hk0, hk1⟩ := tan_half_sq_mem_Ioo ha0 ha1
  obtain ⟨-, -, -, -, hvim⟩ := rectVertices_coords hk0 hk1
  simpa only [diskToRect, diskToRectRaw, ↓reduceIte] using hvim

private lemma im_diskToRect_exp_top_neg {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ : θ ∈ Ioc (-π) (-(π - a))) :
    (diskToRect a (Complex.exp ((θ : ℂ) * I))).im =
      completeEllipticK' (Real.tan (a / 2) ^ 2) := by
  set t := Real.tan (a / 2)
  set k := t ^ 2
  have ht0 : 0 < t := (tan_half_mem_Ioo ha0 ha1).1
  have hk_mem : k ∈ Ioo (0 : ℝ) 1 := tan_half_sq_mem_Ioo ha0 ha1
  rw [diskToRect_exp_eq_boundary hθ.1 (by linarith [hθ.2])]
  have hx_mem : Real.tan (θ / 2) / t ∈ Iic (rectPrevertex k 0) := by
    change Real.tan (θ / 2) / t ≤ -k⁻¹
    have h1 : t⁻¹ ≤ Real.tan ((-θ) / 2) := by
      rw [← tan_pi_sub_div_two a]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (by linarith [hθ.2])
    rw [neg_div, Real.tan_neg] at h1
    rw [div_le_iff₀ ht0]
    have hkt : -k⁻¹ * t = -t⁻¹ := by dsimp only [k]; field_simp [ht0.ne']
    linarith
  have himg := TauCeti.schwarzChristoffelBoundary_image_Iic_prevertex (rectPrevertex k)
    rectExponent rectBase 0 (rectExponent_sum_filter hk_mem.1 hk_mem.2 _)
    (fun i _ ↦ (strictMono_rectPrevertex hk_mem.1 hk_mem.2).monotone (Fin.zero_le i))
    (by rw [rectExponent_sum]; norm_num)
  have hseg : TauCeti.schwarzChristoffelBoundary (rectPrevertex k) rectExponent rectBase
      (Real.tan (θ / 2) / t) ∈ segment ℝ
        (TauCeti.schwarzChristoffelVertex (rectPrevertex k) rectExponent rectBase 0)
        (TauCeti.schwarzChristoffelVertexAtInfinity (rectPrevertex k) rectExponent rectBase) := by
    have : TauCeti.schwarzChristoffelBoundary (rectPrevertex k) rectExponent rectBase
        (Real.tan (θ / 2) / t) ∈ _ '' Iic (rectPrevertex k 0) := ⟨_, hx_mem, rfl⟩
    rw [himg] at this
    exact this.1
  obtain ⟨hw0, -, -, -, hvim⟩ := rectVertices_coords hk_mem.1 hk_mem.2
  exact im_eq_of_mem_segment_im (by rw [hw0]; simp [k]) (by simpa only [k] using hvim)
    (rectFromHalf_mem_segment hk_mem.1.ne' hseg)

/-- On the top boundary arc `θ ∈ [π - a, π + a]`, `diskToRect a (exp (θ * I))` lies on the top
side `im = completeEllipticK' (Real.tan (a / 2) ^ 2)`. -/
theorem im_diskToRect_exp_eq_completeEllipticK' {a θ : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2)
    (hθ : θ ∈ Icc (π - a) (π + a)) :
    (diskToRect a (Complex.exp ((θ : ℂ) * I))).im =
      completeEllipticK' (Real.tan (a / 2) ^ 2) := by
  rcases lt_trichotomy θ π with hlt | rfl | hgt
  · exact im_diskToRect_exp_top_pos ha0 ha1 ⟨hθ.1, hlt⟩
  · rw [Complex.exp_pi_mul_I]
    exact im_diskToRect_neg_one ha0 ha1
  · have hshift : θ - 2 * π ∈ Ioc (-π) (-(π - a)) := ⟨by linarith, by linarith [hθ.2]⟩
    have hexp : Complex.exp ((θ : ℂ) * I) = Complex.exp (((θ - 2 * π : ℝ) : ℂ) * I) := by
      rw [show (θ : ℂ) * I = ((θ - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
    exact im_diskToRect_exp_top_neg ha0 ha1 hshift

private lemma diskToRect_boundary_arc_partition {a : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha1 : a < π / 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    (hnot : diskToRect a z ∉
      Ioo (-completeEllipticK (Real.tan (a / 2) ^ 2))
          (completeEllipticK (Real.tan (a / 2) ^ 2)) ×ℂ
        Ioo 0 (completeEllipticK' (Real.tan (a / 2) ^ 2))) :
    (∃ θ ∈ Ioo a (π - a), z = Complex.exp ((θ : ℂ) * I) ∧
      (diskToRect a z).re = completeEllipticK (Real.tan (a / 2) ^ 2)) ∨
    (∃ θ ∈ Ioo (-(π - a)) (-a), z = Complex.exp ((θ : ℂ) * I) ∧
      (diskToRect a z).re = -completeEllipticK (Real.tan (a / 2) ^ 2)) ∨
    (∃ θ ∈ Ioo (-a) a, z = Complex.exp ((θ : ℂ) * I) ∧
      (diskToRect a z).im = 0) ∨
    (∃ θ ∈ Ioo (π - a) (π + a), z = Complex.exp ((θ : ℂ) * I) ∧
      (diskToRect a z).im = completeEllipticK' (Real.tan (a / 2) ^ 2)) ∨
    (((diskToRect a z).re = completeEllipticK (Real.tan (a / 2) ^ 2) ∨
        (diskToRect a z).re = -completeEllipticK (Real.tan (a / 2) ^ 2)) ∧
      ((diskToRect a z).im = 0 ∨
        (diskToRect a z).im = completeEllipticK' (Real.tan (a / 2) ^ 2))) := by
  obtain ⟨-, -, -, hbij, -⟩ := isQuasiconformalDiffeoOn_diskToRect ha0 ha1
  have hz_not_ball : z ∉ ball (0 : ℂ) 1 := fun hz_ball ↦ hnot (hbij.mapsTo hz_ball)
  have hz_norm : ‖z‖ = 1 :=
    le_antisymm (by simpa [mem_closedBall] using hz) (by simpa [mem_ball] using hz_not_ball)
  set θ := z.arg
  have hze : z = Complex.exp ((θ : ℂ) * I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz_norm, ofReal_one, one_mul] at h1
    exact h1.symm
  have hθ_gt : -π < θ := Complex.neg_pi_lt_arg z
  have hθ_le : θ ≤ π := Complex.arg_le_pi z
  by_cases h1 : θ < -(π - a)
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨θ + 2 * π, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [show ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hze]
    · rw [hze]
      exact im_diskToRect_exp_top_neg ha0 ha1 ⟨hθ_gt, h1.le⟩
  have h1' : -(π - a) ≤ θ := not_lt.mp h1
  by_cases h2 : θ = -(π - a)
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [hze, h2]
      exact re_diskToRect_exp_eq_neg_completeEllipticK ha0 ha1 ⟨le_rfl, by linarith⟩
    · rw [hze, h2]
      exact im_diskToRect_exp_top_neg ha0 ha1 ⟨by linarith, le_rfl⟩
  have h1'' : -(π - a) < θ := lt_of_le_of_ne h1' (Ne.symm h2)
  by_cases h3 : θ < -a
  · exact Or.inr <| Or.inl ⟨θ, ⟨h1'', h3⟩, hze,
      by rw [hze]; exact re_diskToRect_exp_eq_neg_completeEllipticK ha0 ha1 ⟨h1''.le, h3.le⟩⟩
  have h3' : -a ≤ θ := not_lt.mp h3
  by_cases h4 : θ = -a
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨Or.inr ?_, Or.inl ?_⟩
    · rw [hze, h4]
      exact re_diskToRect_exp_eq_neg_completeEllipticK ha0 ha1 ⟨by linarith, le_rfl⟩
    · rw [hze, h4]
      exact im_diskToRect_exp_eq_zero ha0 ha1 ⟨le_rfl, by linarith⟩
  have h3'' : -a < θ := lt_of_le_of_ne h3' (Ne.symm h4)
  by_cases h5 : θ < a
  · exact Or.inr <| Or.inr <| Or.inl ⟨θ, ⟨h3'', h5⟩, hze,
      by rw [hze]; exact im_diskToRect_exp_eq_zero ha0 ha1 ⟨h3''.le, h5.le⟩⟩
  have h5' : a ≤ θ := not_lt.mp h5
  by_cases h6 : θ = a
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [hze, h6]
      exact re_diskToRect_exp_eq_completeEllipticK ha0 ha1 ⟨le_rfl, by linarith⟩
    · rw [hze, h6]
      exact im_diskToRect_exp_eq_zero ha0 ha1 ⟨by linarith, le_rfl⟩
  have h5'' : a < θ := lt_of_le_of_ne h5' (Ne.symm h6)
  by_cases h7 : θ < π - a
  · exact Or.inl ⟨θ, ⟨h5'', h7⟩, hze,
      by rw [hze]; exact re_diskToRect_exp_eq_completeEllipticK ha0 ha1 ⟨h5''.le, h7.le⟩⟩
  have h7' : π - a ≤ θ := not_lt.mp h7
  by_cases h8 : θ = π - a
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨Or.inl ?_, Or.inr ?_⟩
    · rw [hze, h8]
      exact re_diskToRect_exp_eq_completeEllipticK ha0 ha1 ⟨by linarith, le_rfl⟩
    · rw [hze, h8]
      exact im_diskToRect_exp_eq_completeEllipticK' ha0 ha1 ⟨le_rfl, by linarith⟩
  have h7'' : π - a < θ := lt_of_le_of_ne h7' (Ne.symm h8)
  refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨θ, ⟨h7'', by linarith⟩, hze, ?_⟩
  rw [hze]
  exact im_diskToRect_exp_eq_completeEllipticK' ha0 ha1 ⟨h7''.le, by linarith⟩

/-- Any point of `Metric.closedBall (0 : ℂ) 1` mapped by `diskToRect a` into the open right
vertical side `{K(k)} × (0, K'(k))` has the form `Complex.exp (θ * I)` for some
`θ ∈ (a, π - a)`. -/
theorem exists_exp_of_re_diskToRect_eq_completeEllipticK {a : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha1 : a < π / 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    (hre : (diskToRect a z).re = completeEllipticK (Real.tan (a / 2) ^ 2))
    (him : (diskToRect a z).im ∈ Ioo 0 (completeEllipticK' (Real.tan (a / 2) ^ 2))) :
    ∃ θ ∈ Ioo a (π - a), z = Complex.exp ((θ : ℂ) * I) := by
  have hKpos := completeEllipticK_tan_half_sq_pos ha0 ha1
  rcases diskToRect_boundary_arc_partition ha0 ha1 hz (fun h ↦ h.1.2.ne hre) with
    ⟨θ, hθ, hze, -⟩ | ⟨-, -, -, hreL⟩ | ⟨-, -, -, him0⟩ | ⟨-, -, -, himK'⟩ | ⟨-, himC⟩
  · exact ⟨θ, hθ, hze⟩
  · exfalso; linarith
  · exfalso; linarith [him.1]
  · exfalso; linarith [him.2]
  · exfalso; rcases himC with h0 | hK' <;> linarith [him.1, him.2]

/-- Any point of `Metric.closedBall (0 : ℂ) 1` mapped by `diskToRect a` into the open left
vertical side `{-K(k)} × (0, K'(k))` has the form `Complex.exp (θ * I)` for some
`θ ∈ (-(π - a), -a)`. -/
theorem exists_exp_of_re_diskToRect_eq_neg_completeEllipticK {a : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha1 : a < π / 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    (hre : (diskToRect a z).re = -completeEllipticK (Real.tan (a / 2) ^ 2))
    (him : (diskToRect a z).im ∈ Ioo 0 (completeEllipticK' (Real.tan (a / 2) ^ 2))) :
    ∃ θ ∈ Ioo (-(π - a)) (-a), z = Complex.exp ((θ : ℂ) * I) := by
  have hKpos := completeEllipticK_tan_half_sq_pos ha0 ha1
  rcases diskToRect_boundary_arc_partition ha0 ha1 hz (fun h ↦ h.1.1.ne hre.symm) with
    ⟨-, -, -, hreR⟩ | ⟨θ, hθ, hze, -⟩ | ⟨-, -, -, him0⟩ | ⟨-, -, -, himK'⟩ | ⟨-, himC⟩
  · exfalso; linarith
  · exact ⟨θ, hθ, hze⟩
  · exfalso; linarith [him.1]
  · exfalso; linarith [him.2]
  · exfalso; rcases himC with h0 | hK' <;> linarith [him.1, him.2]

/-- Any point of `Metric.closedBall (0 : ℂ) 1` mapped by `diskToRect a` into the open bottom
side `(-K(k), K(k)) × {0}` has the form `Complex.exp (θ * I)` for some `θ ∈ (-a, a)`. -/
theorem exists_exp_of_im_diskToRect_eq_zero {a : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha1 : a < π / 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    (him : (diskToRect a z).im = 0)
    (hre : (diskToRect a z).re ∈
      Ioo (-completeEllipticK (Real.tan (a / 2) ^ 2))
          (completeEllipticK (Real.tan (a / 2) ^ 2))) :
    ∃ θ ∈ Ioo (-a) a, z = Complex.exp ((θ : ℂ) * I) := by
  have hK'pos := completeEllipticK'_tan_half_sq_pos ha0 ha1
  rcases diskToRect_boundary_arc_partition ha0 ha1 hz (fun h ↦ h.2.1.ne him.symm) with
    ⟨-, -, -, hreR⟩ | ⟨-, -, -, hreL⟩ | ⟨θ, hθ, hze, -⟩ | ⟨-, -, -, himK'⟩ | ⟨hreC, -⟩
  · exfalso; linarith [hre.2]
  · exfalso; linarith [hre.1]
  · exact ⟨θ, hθ, hze⟩
  · exfalso; linarith
  · exfalso; rcases hreC with hK | hnegK <;> linarith [hre.1, hre.2]

/-- Any point of `Metric.closedBall (0 : ℂ) 1` mapped by `diskToRect a` into the open top
side `(-K(k), K(k)) × {K'(k)}` has the form `Complex.exp (θ * I)` for some
`θ ∈ (π - a, π + a)`. -/
theorem exists_exp_of_im_diskToRect_eq_completeEllipticK' {a : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha1 : a < π / 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    (him : (diskToRect a z).im = completeEllipticK' (Real.tan (a / 2) ^ 2))
    (hre : (diskToRect a z).re ∈
      Ioo (-completeEllipticK (Real.tan (a / 2) ^ 2))
          (completeEllipticK (Real.tan (a / 2) ^ 2))) :
    ∃ θ ∈ Ioo (π - a) (π + a), z = Complex.exp ((θ : ℂ) * I) := by
  have hK'pos := completeEllipticK'_tan_half_sq_pos ha0 ha1
  rcases diskToRect_boundary_arc_partition ha0 ha1 hz (fun h ↦ h.2.2.ne him) with
    ⟨-, -, -, hreR⟩ | ⟨-, -, -, hreL⟩ | ⟨-, -, -, him0⟩ | ⟨θ, hθ, hze, -⟩ | ⟨hreC, -⟩
  · exfalso; linarith [hre.2]
  · exfalso; linarith [hre.1]
  · exfalso; linarith
  · exact ⟨θ, hθ, hze⟩
  · exfalso; rcases hreC with hK | hnegK <;> linarith [hre.1, hre.2]

end PaperLib
