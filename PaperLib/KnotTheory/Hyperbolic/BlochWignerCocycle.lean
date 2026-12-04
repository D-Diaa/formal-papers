/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.KnotTheory.Hyperbolic.IdealTetrahedronVolume

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Bloch–Wigner Five-Term Cocycle Identity and 2–3 Pachner Move Invariance

This module proves Abel's five-term functional equation for the canonical Bloch–Wigner
dilogarithm `TauCeti.Polylog.blochWigner`, lifts it to the unconditional five-point cocycle
identity for the canonical projective ideal tetrahedron volume
`HyperbolicSurface.idealTetraVolume` on `OnePoint ℂ`, deduces volume invariance under 2–3
Pachner moves, and bridges `ThurstonIdealGluing` volume to `HyperbolicSurface.idealTetraVolume`.

All proofs use standard Lean axioms only.

## Main results

* `PaperLib.KnotTheory.Hyperbolic.gluingVolume_eq_sum_idealTetraVolume`:
  identifies the volume of a `ThurstonIdealGluing` with a sum of canonical
  `HyperbolicSurface.idealTetraVolume` values on `OnePoint ℂ`.
* `PaperLib.KnotTheory.Hyperbolic.blochWigner_fiveTerm`: Abel's five-term functional
  equation for `TauCeti.Polylog.blochWigner`.
* `PaperLib.KnotTheory.Hyperbolic.idealTetraVolume_fiveTerm`: unconditional five-point
  cocycle identity for `HyperbolicSurface.idealTetraVolume` on `OnePoint ℂ`.
* `PaperLib.KnotTheory.Hyperbolic.pachnerTwoThree_idealTetraVolume_eq`: 2–3 Pachner
  move volume invariance for `HyperbolicSurface.idealTetraVolume`.

## References

* Don Zagier, *The Dilogarithm Function*, in *Frontiers in Number Theory, Physics, and
  Geometry II*, Springer (2007), `doi:10.1007/978-3-540-30308-4_1`.
* Walter D. Neumann and Don Zagier, *Volumes of hyperbolic three-manifolds*, Topology (1985),
  `doi:10.1016/0040-9383(85)90004-7`.
* Walter D. Neumann and Jun Yang, *Bloch invariants of hyperbolic 3-manifolds*, Duke Math. J.
  (1999), `doi:10.1215/s0012-7094-99-09602-3`.
-/

public section

namespace PaperLib.KnotTheory.Hyperbolic

open scoped Real MatrixGroups
open OnePoint

/-! ## Section 1: Gluing Volume Bridge -/

/-- Total volume of a Thurston gluing system equals the sum of canonical projective ideal
tetrahedron volumes `HyperbolicSurface.idealTetraVolume` on `OnePoint ℂ`. -/
theorem gluingVolume_eq_sum_idealTetraVolume {m e : ℕ} (G : ThurstonIdealGluing m e) :
    gluingVolume G =
      ∑ i : Fin m,
        HyperbolicSurface.idealTetraVolume (G.z i : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
          ((1 : ℂ) : OnePoint ℂ) ∞ := by
  rw [gluingVolume_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (HyperbolicSurface.idealTetraVolume_coe_zero_one_infty (G.z i)).symm

/-! ## Section 2: Five-Term Functional Equation and 2–3 Pachner Move -/

private noncomputable def fiveTermFn (x y : ℂ) : ℝ :=
  TauCeti.Polylog.blochWigner x - TauCeti.Polylog.blochWigner y +
    TauCeti.Polylog.blochWigner (y / x) -
    TauCeti.Polylog.blochWigner ((1 - x⁻¹) / (1 - y⁻¹)) +
    TauCeti.Polylog.blochWigner ((1 - x) / (1 - y))

private lemma hasDerivAt_fiveTerm_ray {x y : ℂ} {t : ℝ} (ht : 0 < t)
    (hx_im : x.im ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hlin : x.re * y.im ≠ x.im * y.re) :
    HasDerivAt (fun s : ℝ ↦ fiveTermFn ((s : ℂ) * x) y) 0 t := by
  set z : ℂ := (t : ℂ) * x
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx_im
  have hz0 : z ≠ 0 := mul_ne_zero ht0 hx0
  have hz_im : z.im ≠ 0 := by
    simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero ht.ne' hx_im
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz_im
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hzy : z ≠ y := fun h ↦ by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [z, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hre him
    have hfact : t * (x.re * y.im - x.im * y.re) = 0 := by
      linear_combination y.im * hre - y.re * him
    exact hlin (sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left ht.ne'))
  have hzy' : z - y ≠ 0 := sub_ne_zero.mpr hzy
  have h1yinv : 1 - y⁻¹ ≠ 0 := fun h ↦ hy1 (inv_inj.mp (by simpa using (sub_eq_zero.mp h).symm))
  have h1zinv : 1 - z⁻¹ ≠ 0 := fun h ↦ hz1 (inv_inj.mp (by simpa using (sub_eq_zero.mp h).symm))
  have hu1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * x) x t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const x
  have hu3 : HasDerivAt (fun s : ℝ ↦ y / ((s : ℂ) * x)) (-(y * x) / z ^ 2) t :=
    ((hasDerivAt_const t y).div hu1 hz0).congr_deriv (by dsimp [z]; ring)
  have hu4 : HasDerivAt (fun s : ℝ ↦ (1 - ((s : ℂ) * x)⁻¹) / (1 - y⁻¹))
      ((x / z ^ 2) / (1 - y⁻¹)) t :=
    (((hasDerivAt_const t (1 : ℂ)).sub (hu1.inv hz0)).div_const (1 - y⁻¹)).congr_deriv
      (by dsimp [z]; ring)
  have hu5 : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ) * x) / (1 - y)) ((-x) / (1 - y)) t :=
    (((hasDerivAt_const t (1 : ℂ)).sub hu1).div_const (1 - y)).congr_deriv (by ring)
  have hu3_0 : y / z ≠ 0 := div_ne_zero hy0 hz0
  have hu3_1 : y / z ≠ 1 := fun h ↦ hzy ((div_eq_one_iff_eq hz0).mp h).symm
  have hu4_0 : (1 - z⁻¹) / (1 - y⁻¹) ≠ 0 := div_ne_zero h1zinv h1yinv
  have hu4_1 : (1 - z⁻¹) / (1 - y⁻¹) ≠ 1 := fun h ↦ by
    have heq := (div_eq_one_iff_eq h1yinv).mp h
    exact hzy (inv_inj.mp (by linear_combination -heq))
  have hu5_0 : (1 - z) / (1 - y) ≠ 0 := div_ne_zero h1z h1y
  have hu5_1 : (1 - z) / (1 - y) ≠ 1 := fun h ↦ by
    have heq := (div_eq_one_iff_eq h1y).mp h
    exact hzy (by linear_combination -heq)
  have hcomb := ((((TauCeti.Polylog.hasDerivAt_blochWigner_comp hu1 hz0 hz1).sub
    (hasDerivAt_const t (TauCeti.Polylog.blochWigner y))).add
    (TauCeti.Polylog.hasDerivAt_blochWigner_comp hu3 hu3_0 hu3_1)).sub
    (TauCeti.Polylog.hasDerivAt_blochWigner_comp hu4 hu4_0 hu4_1)).add
    (TauCeti.Polylog.hasDerivAt_blochWigner_comp hu5 hu5_0 hu5_1)
  refine hcomb.congr_deriv ?_
  have hxz_im : (x / z).im = 0 := by
    rw [show x / z = ((t⁻¹ : ℝ) : ℂ) by
        dsimp only [z]; rw [Complex.ofReal_inv]; field_simp [ht0, hx0],
      Complex.ofReal_im]
  have hu3_log_im : (-(y * x) / z ^ 2 / (y / z)).im = 0 := by
    rw [show -(y * x) / z ^ 2 / (y / z) = -(x / z) by field_simp [hz0, hy0],
      Complex.neg_im, hxz_im, neg_zero]
  have hu3_sub_im : (-(-(y * x) / z ^ 2 / (1 - y / z))).im = (x / (z - y)).im := by
    rw [show -(-(y * x) / z ^ 2 / (1 - y / z)) = x / (z - y) - x / z by
      rw [show 1 - y / z = (z - y) / z by field_simp [hz0]]; field_simp [hz0, hzy']; ring,
      Complex.sub_im, hxz_im, sub_zero]
  have hu4_log_im : ((x / z ^ 2) / (1 - y⁻¹) / ((1 - z⁻¹) / (1 - y⁻¹))).im =
      (-(x / (1 - z))).im := by
    rw [show (x / z ^ 2) / (1 - y⁻¹) / ((1 - z⁻¹) / (1 - y⁻¹)) = -(x / (1 - z)) - x / z by
      rw [show 1 - z⁻¹ = (z - 1) / z by field_simp [hz0]]
      field_simp [hz0, h1z, hzm1, h1yinv]; ring, Complex.sub_im, hxz_im, sub_zero]
  have hu4_sub_im : (-((x / z ^ 2) / (1 - y⁻¹) / (1 - (1 - z⁻¹) / (1 - y⁻¹)))).im =
      (x / (z - y)).im := by
    have h14_eq : 1 - (1 - z⁻¹) / (1 - y⁻¹) = (z - y) / (z * (1 - y)) := by
      field_simp [hz0, hy0, h1y, h1yinv]; ring
    rw [show -((x / z ^ 2) / (1 - y⁻¹) / (1 - (1 - z⁻¹) / (1 - y⁻¹))) = x / (z - y) - x / z by
      rw [h14_eq, show 1 - y⁻¹ = (y - 1) / y by field_simp [hy0]]
      have hym1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      field_simp [hz0, hy0, h1y, hym1, hzy']; ring, Complex.sub_im, hxz_im, sub_zero]
  have hu5_log_im : ((-x) / (1 - y) / ((1 - z) / (1 - y))).im = (-(x / (1 - z))).im := by
    rw [show (-x) / (1 - y) / ((1 - z) / (1 - y)) = -(x / (1 - z)) by field_simp [h1y, h1z]]
  have hu5_sub_im : (-((-x) / (1 - y) / (1 - (1 - z) / (1 - y)))).im = (x / (z - y)).im := by
    rw [show -((-x) / (1 - y) / (1 - (1 - z) / (1 - y))) = x / (z - y) by
      rw [show 1 - (1 - z) / (1 - y) = (z - y) / (1 - y) by field_simp [h1y]; ring]
      field_simp [h1y, hzy']]
  have hlog_u3 : Real.log ‖y / z‖ = Real.log ‖y‖ - Real.log ‖z‖ := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hy0) (norm_ne_zero_iff.mpr hz0)]
  have hlog_u4 : Real.log ‖(1 - z⁻¹) / (1 - y⁻¹)‖ =
      Real.log ‖y‖ + Real.log ‖1 - z‖ - Real.log ‖z‖ - Real.log ‖1 - y‖ := by
    rw [show (1 - z⁻¹) / (1 - y⁻¹) = (y * (1 - z)) / (z * (1 - y)) by
        field_simp [hz0, hy0, h1y, h1yinv]; ring, norm_div, norm_mul, norm_mul,
      Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hy0) (norm_ne_zero_iff.mpr h1z))
        (mul_ne_zero (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr h1y)),
      Real.log_mul (norm_ne_zero_iff.mpr hy0) (norm_ne_zero_iff.mpr h1z),
      Real.log_mul (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr h1y)]
    ring
  have hlog_1u4 : Real.log ‖1 - (1 - z⁻¹) / (1 - y⁻¹)‖ =
      Real.log ‖z - y‖ - Real.log ‖z‖ - Real.log ‖1 - y‖ := by
    rw [show 1 - (1 - z⁻¹) / (1 - y⁻¹) = (z - y) / (z * (1 - y)) by
        field_simp [hz0, hy0, h1y, h1yinv]; ring, norm_div, norm_mul,
      Real.log_div (norm_ne_zero_iff.mpr hzy')
        (mul_ne_zero (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr h1y)),
      Real.log_mul (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr h1y)]
    ring
  have hlog_u5 : Real.log ‖(1 - z) / (1 - y)‖ = Real.log ‖1 - z‖ - Real.log ‖1 - y‖ := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr h1z) (norm_ne_zero_iff.mpr h1y)]
  have hlog_1u5 : Real.log ‖1 - (1 - z) / (1 - y)‖ = Real.log ‖z - y‖ - Real.log ‖1 - y‖ := by
    rw [show 1 - (1 - z) / (1 - y) = (z - y) / (1 - y) by field_simp [h1y]; ring,
      norm_div, Real.log_div (norm_ne_zero_iff.mpr hzy') (norm_ne_zero_iff.mpr h1y)]
  rw [hxz_im, hu3_log_im, hu3_sub_im, hu4_log_im, hu4_sub_im, hu5_log_im, hu5_sub_im,
    hlog_u3, hlog_u4, hlog_1u4, hlog_u5, hlog_1u5]
  ring

private lemma tendsto_fiveTerm_ray_zero {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    Filter.Tendsto (fun s : ℝ ↦ fiveTermFn ((s : ℂ) * x) y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1yinv : 1 - y⁻¹ ≠ 0 := fun h ↦ hy1 (inv_inj.mp (by simpa using (sub_eq_zero.mp h).symm))
  have ht_id : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hV0 : ∀ {g : ℝ → ℂ}, Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.Tendsto (fun s : ℝ ↦ TauCeti.Polylog.blochWigner (g s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    fun {g} hg ↦ by
      have hc : Filter.Tendsto (fun s ↦ TauCeti.Polylog.blochWigner (g s))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.Polylog.blochWigner 0)) :=
        (TauCeti.Polylog.continuous_blochWigner.tendsto 0).comp hg
      rwa [TauCeti.Polylog.blochWigner_zero] at hc
  have h1 := hV0 (show Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) * x) _ (nhds 0) by
    simpa using ht_id.mul_const x)
  have h2 : Filter.Tendsto (fun _ : ℝ ↦ TauCeti.Polylog.blochWigner y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.Polylog.blochWigner y)) := tendsto_const_nhds
  have h3 : Filter.Tendsto (fun s : ℝ ↦ TauCeti.Polylog.blochWigner (y / ((s : ℂ) * x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [show (fun s : ℝ ↦ TauCeti.Polylog.blochWigner (y / ((s : ℂ) * x))) =
        fun s : ℝ ↦ -TauCeti.Polylog.blochWigner (((s : ℂ) * x) / y) from
      funext fun s ↦ by rw [← inv_div, TauCeti.Polylog.blochWigner_inv]]
    simpa using (hV0 (show Filter.Tendsto (fun s : ℝ ↦ ((s : ℂ) * x) / y) _ (nhds 0) by
      simpa using (ht_id.mul_const x).div_const y)).neg
  have h4 : Filter.Tendsto
      (fun s : ℝ ↦ TauCeti.Polylog.blochWigner ((1 - ((s : ℂ) * x)⁻¹) / (1 - y⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hev : (fun s : ℝ ↦ TauCeti.Polylog.blochWigner ((1 - ((s : ℂ) * x)⁻¹) / (1 - y⁻¹)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun s : ℝ ↦ -TauCeti.Polylog.blochWigner
          (((s : ℂ) * x * (1 - y⁻¹)) / ((s : ℂ) * x - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
      have heq : ((1 - ((s : ℂ) * x)⁻¹) / (1 - y⁻¹))⁻¹ =
          ((s : ℂ) * x * (1 - y⁻¹)) / ((s : ℂ) * x - 1) := by field_simp [hs0, hx0, h1yinv]
      rw [← heq, TauCeti.Polylog.blochWigner_inv, neg_neg]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hnum : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) * x * (1 - y⁻¹))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (ht_id.mul_const x).mul_const (1 - y⁻¹)
    have hden : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) * x - 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
      simpa using (ht_id.mul_const x).sub_const (1 : ℂ)
    have hquot : Filter.Tendsto (fun s : ℝ ↦ ((s : ℂ) * x * (1 - y⁻¹)) / ((s : ℂ) * x - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hd := hnum.div hden (by norm_num)
      rwa [zero_div] at hd
    simpa using (hV0 hquot).neg
  have h5 : Filter.Tendsto (fun s : ℝ ↦ TauCeti.Polylog.blochWigner ((1 - (s : ℂ) * x) / (1 - y)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.Polylog.blochWigner y)) := by
    have hquot : Filter.Tendsto (fun s : ℝ ↦ (1 - (s : ℂ) * x) / (1 - y))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - y)⁻¹)) := by
      have hd := (tendsto_const_nhds (x := (1 : ℂ)).sub (ht_id.mul_const x)).div_const (1 - y)
      rwa [zero_mul, sub_zero, one_div] at hd
    have hc : Filter.Tendsto (fun s : ℝ ↦ TauCeti.Polylog.blochWigner ((1 - (s : ℂ) * x) / (1 - y)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.Polylog.blochWigner (1 - y)⁻¹)) :=
      (TauCeti.Polylog.continuous_blochWigner.tendsto (1 - y)⁻¹).comp hquot
    rwa [TauCeti.Polylog.blochWigner_inv_one_sub] at hc
  simpa [fiveTermFn] using (((h1.sub h2).add h3).sub h4).add h5

private lemma fiveTermFn_eq_zero_of_generic {x y : ℂ} (hx_im : x.im ≠ 0) (hy1 : y ≠ 1)
    (hlin : x.re * y.im ≠ x.im * y.re) : fiveTermFn x y = 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx_im
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hlin
  have hconst : ∀ t ∈ Set.Ioi (0 : ℝ), fiveTermFn ((t : ℂ) * x) y = fiveTermFn x y := fun t ht ↦ by
    have heq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hasDerivAt_fiveTerm_ray hs hx_im hy0 hy1 hlin).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ (hasDerivAt_fiveTerm_ray hs hx_im hy0 hy1 hlin).deriv)
      ht one_pos
    simpa using heq
  have hlim_const : Filter.Tendsto (fun s : ℝ ↦ fiveTermFn ((s : ℂ) * x) y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fiveTermFn x y)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hconst s hs).symm)
  exact tendsto_nhds_unique hlim_const (tendsto_fiveTerm_ray_zero hx0 hy0 hy1)

/-- Abel's five-term functional equation for the canonical Bloch–Wigner dilogarithm
`TauCeti.Polylog.blochWigner`: for all $x, y \in \mathbb{C}$ with $x \neq 0$, $y \neq 0$, and
$y \neq 1$,
$$D(x) - D(y) + D(y/x) - D\bigl((1 - x^{-1})/(1 - y^{-1})\bigr) +
D\bigl((1 - x)/(1 - y)\bigr) = 0.$$
-/
theorem blochWigner_fiveTerm {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    TauCeti.Polylog.blochWigner x - TauCeti.Polylog.blochWigner y +
      TauCeti.Polylog.blochWigner (y / x) -
      TauCeti.Polylog.blochWigner ((1 - x⁻¹) / (1 - y⁻¹)) +
      TauCeti.Polylog.blochWigner ((1 - x) / (1 - y)) = 0 := by
  change fiveTermFn x y = 0
  have hdir : ∃ v : ℂ, v.im ≠ 0 ∧ v.re * y.im ≠ v.im * y.re := by
    by_cases hyim : y.im = 0
    · refine ⟨Complex.I, by simp, ?_⟩
      simpa [hyim] using (show y.re ≠ 0 from fun h ↦ hy0 (Complex.ext h hyim)).symm
    · refine ⟨y + 1, by simpa using hyim, fun h ↦ ?_⟩
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at h
      exact hyim (by linarith)
  obtain ⟨v, hv_im, hv_lin⟩ := hdir
  have hcont : ContinuousAt (fun w : ℂ ↦ fiveTermFn w y) x := by
    unfold fiveTermFn
    exact ((((TauCeti.Polylog.continuous_blochWigner.continuousAt.sub continuousAt_const).add
      (TauCeti.Polylog.continuous_blochWigner.continuousAt.comp
        (continuousAt_const.div continuousAt_id hx0))).sub
      (TauCeti.Polylog.continuous_blochWigner.continuousAt.comp
        ((continuousAt_const.sub (continuousAt_id.inv₀ hx0)).div_const (1 - y⁻¹)))).add
      (TauCeti.Polylog.continuous_blochWigner.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div_const (1 - y))))
  have hline : Filter.Tendsto (fun s : ℝ ↦ x + (s : ℂ) * v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    simpa using tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const v)
  have hlim_zero : Filter.Tendsto (fun s : ℝ ↦ fiveTermFn (x + (s : ℂ) * v) y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    have hev_ne : ∀ r : ℝ, ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s ≠ r := fun r ↦ by
      by_cases h0 : r = 0
      · filter_upwards [self_mem_nhdsWithin] with s hs; rw [h0]; exact ne_of_gt hs
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h0))
    set c : ℝ := -(x.re * y.im - x.im * y.re) / (v.re * y.im - v.im * y.re)
    filter_upwards [hev_ne (-x.im / v.im), hev_ne c] with s hs1 hs2
    refine (fiveTermFn_eq_zero_of_generic ?_ hy1 ?_).symm
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      intro him; apply hs1; rw [eq_div_iff hv_im]; linarith
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      intro hdet; apply hs2; dsimp only [c]; rw [eq_div_iff (sub_ne_zero.mpr hv_lin)]; linarith
  exact tendsto_nhds_unique (hcont.tendsto.comp hline) hlim_zero

private lemma idealTetraVolume_fiveTerm_distinct {p₀ p₁ p₂ p₃ p₄ : OnePoint ℂ}
    (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) (h04 : p₀ ≠ p₄)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    HyperbolicSurface.idealTetraVolume p₁ p₂ p₃ p₄ -
      HyperbolicSurface.idealTetraVolume p₀ p₂ p₃ p₄ +
      HyperbolicSurface.idealTetraVolume p₀ p₁ p₃ p₄ -
      HyperbolicSurface.idealTetraVolume p₀ p₁ p₂ p₄ +
      HyperbolicSurface.idealTetraVolume p₀ p₁ p₂ p₃ = 0 := by
  obtain ⟨g, hg2, hg3, hg4⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty h23 h24 h34
  rw [← HyperbolicSurface.idealTetraVolume_smul g p₁ p₂ p₃ p₄,
    ← HyperbolicSurface.idealTetraVolume_smul g p₀ p₂ p₃ p₄,
    ← HyperbolicSurface.idealTetraVolume_smul g p₀ p₁ p₃ p₄,
    ← HyperbolicSurface.idealTetraVolume_smul g p₀ p₁ p₂ p₄,
    ← HyperbolicSurface.idealTetraVolume_smul g p₀ p₁ p₂ p₃, hg2, hg3, hg4]
  cases hgp0 : g • p₀ with
  | infty => exact absurd hgp0 fun h ↦ h04 ((MulAction.injective g) (h.trans hg4.symm))
  | coe y =>
    cases hgp1 : g • p₁ with
    | infty => exact absurd hgp1 fun h ↦ h14 ((MulAction.injective g) (h.trans hg4.symm))
    | coe x =>
      have hx0 : x ≠ 0 := fun h ↦ h12 ((MulAction.injective g) (by dsimp only; rw [hgp1, h, hg2]))
      have hx1 : x ≠ 1 := fun h ↦ h13 ((MulAction.injective g) (by dsimp only; rw [hgp1, h, hg3]))
      have hy0 : y ≠ 0 := fun h ↦ h02 ((MulAction.injective g) (by dsimp only; rw [hgp0, h, hg2]))
      have hy1 : y ≠ 1 := fun h ↦ h03 ((MulAction.injective g) (by dsimp only; rw [hgp0, h, hg3]))
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
      have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
      have h1yinv : 1 - y⁻¹ ≠ 0 := fun h ↦ hy1 (inv_inj.mp (by simpa using (sub_eq_zero.mp h).symm))
      rw [HyperbolicSurface.idealTetraVolume_coe_zero_one_infty,
        HyperbolicSurface.idealTetraVolume_coe_zero_one_infty,
        HyperbolicSurface.idealTetraVolume_coe_coe_infty,
        HyperbolicSurface.idealTetraVolume_coe_coe_infty,
        HyperbolicSurface.idealTetraVolume_coe]
      have ht3 : TauCeti.Polylog.blochWigner ((y - x) / (1 - x)) =
          TauCeti.Polylog.blochWigner ((1 - x) / (1 - y)) := by
        rw [show (y - x) / (1 - x) = 1 - ((1 - x) / (1 - y))⁻¹ by field_simp [h1x, h1y]; ring,
          TauCeti.Polylog.blochWigner_one_sub_inv]
      have ht4 : TauCeti.Polylog.blochWigner ((y - x) / (0 - x)) =
          -TauCeti.Polylog.blochWigner (y / x) := by
        rw [show (y - x) / (0 - x) = 1 - y / x by field_simp [hx0]; ring,
          TauCeti.Polylog.blochWigner_one_sub]
      have ht5 : TauCeti.Polylog.blochWigner ((y - x) * (0 - 1) / ((x - 0) * (1 - y))) =
          -TauCeti.Polylog.blochWigner ((1 - x⁻¹) / (1 - y⁻¹)) := by
        rw [show (y - x) * (0 - 1) / ((x - 0) * (1 - y)) = 1 - (1 - x⁻¹) / (1 - y⁻¹) by
          field_simp [hx0, hy0, h1y, h1yinv]; ring, TauCeti.Polylog.blochWigner_one_sub]
      rw [ht3, ht4, ht5]
      linarith [blochWigner_fiveTerm hx0 hy0 hy1]

/-- Unconditional five-point cocycle identity for the canonical projective ideal tetrahedron
volume `HyperbolicSurface.idealTetraVolume` on `OnePoint ℂ`. -/
theorem idealTetraVolume_fiveTerm (p₀ p₁ p₂ p₃ p₄ : OnePoint ℂ) :
    HyperbolicSurface.idealTetraVolume p₁ p₂ p₃ p₄ -
      HyperbolicSurface.idealTetraVolume p₀ p₂ p₃ p₄ +
      HyperbolicSurface.idealTetraVolume p₀ p₁ p₃ p₄ -
      HyperbolicSurface.idealTetraVolume p₀ p₁ p₂ p₄ +
      HyperbolicSurface.idealTetraVolume p₀ p₁ p₂ p₃ = 0 := by
  by_cases h01 : p₀ = p₁
  · subst h01
    simp [HyperbolicSurface.idealTetraVolume_self_fst_snd]
  by_cases h02 : p₀ = p₂
  · subst h02
    simp only [HyperbolicSurface.idealTetraVolume_self_fst_snd,
      HyperbolicSurface.idealTetraVolume_self_fst_thd]
    rw [HyperbolicSurface.idealTetraVolume_swap₁₂ p₀ p₁ p₃ p₄]; ring
  by_cases h03 : p₀ = p₃
  · subst h03
    simp only [HyperbolicSurface.idealTetraVolume_self_fst_thd,
      HyperbolicSurface.idealTetraVolume_self_fst_fth]
    rw [HyperbolicSurface.idealTetraVolume_swap₂₃ p₁ p₀ p₂ p₄,
      HyperbolicSurface.idealTetraVolume_swap₁₂ p₀ p₁ p₂ p₄]; ring
  by_cases h04 : p₀ = p₄
  · subst h04
    simp only [HyperbolicSurface.idealTetraVolume_self_fst_fth]
    rw [HyperbolicSurface.idealTetraVolume_swap₃₄ p₁ p₂ p₀ p₃,
      HyperbolicSurface.idealTetraVolume_swap₂₃ p₁ p₀ p₂ p₃,
      HyperbolicSurface.idealTetraVolume_swap₁₂ p₀ p₁ p₂ p₃]; ring
  by_cases h12 : p₁ = p₂
  · subst h12
    simp [HyperbolicSurface.idealTetraVolume_self_fst_snd,
      HyperbolicSurface.idealTetraVolume_self_snd_thd]
  by_cases h13 : p₁ = p₃
  · subst h13
    simp only [HyperbolicSurface.idealTetraVolume_self_fst_thd,
      HyperbolicSurface.idealTetraVolume_self_snd_thd,
      HyperbolicSurface.idealTetraVolume_self_snd_fth]
    rw [HyperbolicSurface.idealTetraVolume_swap₂₃ p₀ p₁ p₂ p₄]; ring
  by_cases h14 : p₁ = p₄
  · subst h14
    simp only [HyperbolicSurface.idealTetraVolume_self_fst_fth,
      HyperbolicSurface.idealTetraVolume_self_snd_fth]
    rw [HyperbolicSurface.idealTetraVolume_swap₃₄ p₀ p₂ p₁ p₃,
      HyperbolicSurface.idealTetraVolume_swap₂₃ p₀ p₁ p₂ p₃]; ring
  by_cases h23 : p₂ = p₃
  · subst h23
    simp [HyperbolicSurface.idealTetraVolume_self_snd_thd,
      HyperbolicSurface.idealTetraVolume_self_thd_fth]
  by_cases h24 : p₂ = p₄
  · subst h24
    simp only [HyperbolicSurface.idealTetraVolume_self_snd_fth,
      HyperbolicSurface.idealTetraVolume_self_thd_fth]
    rw [HyperbolicSurface.idealTetraVolume_swap₃₄ p₀ p₁ p₂ p₃]; ring
  by_cases h34 : p₃ = p₄
  · subst h34
    simp [HyperbolicSurface.idealTetraVolume_self_thd_fth]
  exact idealTetraVolume_fiveTerm_distinct h02 h03 h04 h12 h13 h14 h23 h24 h34

/-- Volume invariance under the 2–3 Pachner move on a triangular bipyramid with poles `(a, b)`
and equatorial ideal triangle `(p₀, p₁, p₂)`, stated on the canonical
`HyperbolicSurface.idealTetraVolume`. -/
theorem pachnerTwoThree_idealTetraVolume_eq (a b p₀ p₁ p₂ : OnePoint ℂ) :
    HyperbolicSurface.idealTetraVolume p₀ p₁ p₂ a +
      HyperbolicSurface.idealTetraVolume b p₀ p₁ p₂ =
    HyperbolicSurface.idealTetraVolume b a p₀ p₁ +
      HyperbolicSurface.idealTetraVolume b a p₁ p₂ +
      HyperbolicSurface.idealTetraVolume b a p₂ p₀ := by
  have h5 := idealTetraVolume_fiveTerm b a p₀ p₁ p₂
  have ha : HyperbolicSurface.idealTetraVolume a p₀ p₁ p₂ =
      -HyperbolicSurface.idealTetraVolume p₀ p₁ p₂ a := by
    rw [HyperbolicSurface.idealTetraVolume_swap₁₂ p₀ a p₁ p₂,
      HyperbolicSurface.idealTetraVolume_swap₂₃ p₀ p₁ a p₂,
      HyperbolicSurface.idealTetraVolume_swap₃₄ p₀ p₁ p₂ a]; ring
  have hcyc := HyperbolicSurface.idealTetraVolume_swap₃₄ b a p₂ p₀
  linarith

end PaperLib.KnotTheory.Hyperbolic
