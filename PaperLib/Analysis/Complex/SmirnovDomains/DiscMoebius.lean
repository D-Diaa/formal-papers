/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Class

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Positive-Sign Unit Disc Möbius Automorphisms and Poisson Change of Variables

This module establishes the geometry, boundary-angle diffeomorphism, null-set preservation, and
Poisson-kernel change-of-variables calculus for positive-sign Möbius automorphisms
$m_w(z) = \frac{w + z}{1 + \overline{w} z}$ of the open unit disc $\mathbb{D}$ ($w \in \mathbb{D}$)
under standard Lean axioms:

1. **Disc automorphism properties**: `PaperLib.SmirnovDomains.unitDiscMoebiusPos` maps $\mathbb{D}$
   into
   $\mathbb{D}$, $\overline{\mathbb{D}}$ into $\overline{\mathbb{D}}$, and $\partial\mathbb{D}$
   into $\partial\mathbb{D}$, is holomorphic on $\mathbb{D}$ and continuous/injective on
   $\overline{\mathbb{D}}$, with derivative $(1 - \|w\|^2) / (1 + \overline{w} z)^2$ and inverse
   `PaperLib.SmirnovDomains.unitDiscMoebiusPos (-w)`.
2. **Smooth circle diffeomorphism and Poisson change of variables**:
   `PaperLib.SmirnovDomains.moebiusBoundaryAngle w t` parametrizes $m_w(e^{it}) = e^{i\theta_w(t)}$
   with
   $\theta_w'(t) = P(-w, t) > 0$, Jacobian relation $P(w, \theta_w(t)) \cdot P(-w, t) = 1$, exact
   Poisson integral change of variables
   $\int_0^{2\pi} P(w, \theta) \cdot h(\theta)\,d\theta = \int_0^{2\pi} h(\theta_w(t))\,dt$,
   and Lebesgue null-set pullback `PaperLib.SmirnovDomains.ae_comp_moebiusBoundaryAngle`.

## Main definitions

* `PaperLib.SmirnovDomains.unitDiscMoebiusPos`: positive-sign unit disc Möbius
  automorphism $m_w(z) = (w + z) / (1 + \overline{w} z)$.
* `PaperLib.SmirnovDomains.moebiusBoundaryAngle`: smooth boundary-angle lift
  $\theta_w(t)$ satisfying $e^{i\theta_w(t)} = m_w(e^{it})$.

## Main results

* `PaperLib.SmirnovDomains.integral_poissonKernel_smul_eq_moebiusBoundaryAngle`: Poisson
  integral change of variables along $m_w$.
* `PaperLib.SmirnovDomains.ae_comp_moebiusBoundaryAngle`: Lebesgue null-set pullback
  under $\theta_w$.

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 1–2.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Ch. 11.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Positive-Sign Unit Disc Möbius Automorphisms -/

section UnitDiscMoebiusPos

/-- Positive-sign Möbius automorphism $m_w(z) = \frac{w + z}{1 + \overline{w} z}$ sending
$0 \mapsto w$. -/
@[expose] noncomputable def unitDiscMoebiusPos (w z : ℂ) : ℂ :=
  (w + z) / (1 + starRingEnd ℂ w * z)

/-- Definitional unfolding of `PaperLib.SmirnovDomains.unitDiscMoebiusPos`. -/
theorem unitDiscMoebiusPos_def (w z : ℂ) :
    unitDiscMoebiusPos w z = (w + z) / (1 + starRingEnd ℂ w * z) := rfl

/-- Evaluation at the origin: `unitDiscMoebiusPos w 0 = w`. -/
@[simp]
theorem unitDiscMoebiusPos_zero_right (w : ℂ) : unitDiscMoebiusPos w 0 = w := by
  simp [unitDiscMoebiusPos]

private lemma re_one_add_conj_mul_pos {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 < (1 + starRingEnd ℂ w * z).re := by
  rw [mem_unitDisc_iff] at hw
  rw [mem_closedBall_zero_iff] at hz
  have hre : -(‖w‖ * ‖z‖) ≤ (starRingEnd ℂ w * z).re := by
    have h1 := (Complex.abs_re_le_norm (starRingEnd ℂ w * z))
    rw [norm_mul, Complex.norm_conj] at h1
    linarith [(abs_le.mp h1).1]
  have hmul : ‖w‖ * ‖z‖ < 1 := by
    calc ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg w)
      _ = ‖w‖ := mul_one _
      _ < 1 := hw
  rw [Complex.add_re, Complex.one_re]
  linarith

private lemma one_add_conj_mul_mem_slitPlane {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 + starRingEnd ℂ w * z ∈ slitPlane :=
  Or.inl (re_one_add_conj_mul_pos hw hz)

/-- Nonvanishing of the Möbius denominator $1 + \overline{w} z$ for $w \in \mathbb{D}$ and
$z \in \overline{\mathbb{D}}$. -/
theorem unitDiscMoebiusPos_denom_ne_zero {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 + starRingEnd ℂ w * z ≠ 0 :=
  slitPlane_ne_zero (one_add_conj_mul_mem_slitPlane hw hz)

private lemma normSq_denom_sub_normSq_num (w z : ℂ) :
    Complex.normSq (1 + starRingEnd ℂ w * z) - Complex.normSq (w + z) =
      (1 - Complex.normSq w) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `unitDiscMoebiusPos w` maps `closedBall 0 1` into `closedBall 0 1`. -/
theorem mapsTo_closedBall_unitDiscMoebiusPos {w : ℂ} (hw : w ∈ unitDisc) :
    MapsTo (unitDiscMoebiusPos w) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [unitDiscMoebiusPos_def, norm_div]
  have hv : 0 < ‖1 + starRingEnd ℂ w * z‖ :=
    norm_pos_iff.mpr (unitDiscMoebiusPos_denom_ne_zero hw (mem_closedBall_zero_iff.mpr hz))
  refine (div_le_one hv).mpr ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← sub_nonneg, normSq_denom_sub_normSq_num]
  have hw1 : 0 ≤ 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]
  have hz1 : 0 ≤ 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z, hz]
  exact mul_nonneg hw1 hz1

/-- `unitDiscMoebiusPos w` maps `unitDisc` into `unitDisc`. -/
theorem mapsTo_unitDisc_unitDiscMoebiusPos {w : ℂ} (hw : w ∈ unitDisc) :
    MapsTo (unitDiscMoebiusPos w) unitDisc unitDisc := by
  intro z hz
  rw [mem_unitDisc_iff] at hz ⊢
  rw [unitDiscMoebiusPos_def, norm_div]
  have hv : 0 < ‖1 + starRingEnd ℂ w * z‖ :=
    norm_pos_iff.mpr (unitDiscMoebiusPos_denom_ne_zero hw (mem_closedBall_zero_iff.mpr hz.le))
  refine (div_lt_one hv).mpr ?_
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← sub_pos, normSq_denom_sub_normSq_num]
  have hw1 : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]
  have hz1 : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z, hz]
  exact mul_pos hw1 hz1

/-- `unitDiscMoebiusPos w` maps `sphere 0 1` into `sphere 0 1`. -/
theorem mapsTo_sphere_unitDiscMoebiusPos {w : ℂ} (hw : w ∈ unitDisc) :
    MapsTo (unitDiscMoebiusPos w) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  rw [unitDiscMoebiusPos_def, norm_div]
  have hv : 0 < ‖1 + starRingEnd ℂ w * z‖ :=
    norm_pos_iff.mpr (unitDiscMoebiusPos_denom_ne_zero hw (mem_closedBall_zero_iff.mpr hz.le))
  refine (div_eq_one_iff_eq hv.ne').mpr ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← sub_eq_zero, ← neg_eq_zero, neg_sub,
    normSq_denom_sub_normSq_num, Complex.normSq_eq_norm_sq z, hz, one_pow, sub_self, mul_zero]

/-- Continuity of `unitDiscMoebiusPos w` on `closedBall 0 1`. -/
theorem continuousOn_unitDiscMoebiusPos {w : ℂ} (hw : w ∈ unitDisc) :
    ContinuousOn (unitDiscMoebiusPos w) (closedBall (0 : ℂ) 1) := by
  unfold unitDiscMoebiusPos
  exact (continuousOn_const.add continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun z hz ↦ unitDiscMoebiusPos_denom_ne_zero hw hz

/-- Complex derivative of `unitDiscMoebiusPos w` on `closedBall 0 1`. -/
theorem hasDerivAt_unitDiscMoebiusPos {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasDerivAt (unitDiscMoebiusPos w)
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ w * z) ^ 2) z := by
  have h1 : HasDerivAt (fun t : ℂ ↦ w + t) 1 z := (hasDerivAt_id z).const_add w
  have h2 : HasDerivAt (fun t : ℂ ↦ 1 + starRingEnd ℂ w * t) (starRingEnd ℂ w) z := by
    simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ w)).const_add 1
  have hdiv := h1.div h2 (unitDiscMoebiusPos_denom_ne_zero hw hz)
  refine hdiv.congr_deriv ?_
  have hconj : starRingEnd ℂ w * w = (‖w‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [one_mul, mul_comm (w + z) (starRingEnd ℂ w)]
  rw [show 1 + starRingEnd ℂ w * z - starRingEnd ℂ w * (w + z) =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) by
    push_cast; rw [← hconj]; ring]

/-- Holomorphy of `unitDiscMoebiusPos w` on `unitDisc`. -/
theorem differentiableOn_unitDiscMoebiusPos {w : ℂ} (hw : w ∈ unitDisc) :
    DifferentiableOn ℂ (unitDiscMoebiusPos w) unitDisc := fun _ hz ↦
  (hasDerivAt_unitDiscMoebiusPos hw
    (mem_closedBall_zero_iff.mpr (mem_unitDisc_iff.mp hz).le)).differentiableAt
    |>.differentiableWithinAt

/-- Left inverse relation `unitDiscMoebiusPos (-w) (unitDiscMoebiusPos w z) = z` on
`closedBall 0 1`. -/
theorem unitDiscMoebiusPos_neg_comp {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscMoebiusPos (-w) (unitDiscMoebiusPos w z) = z := by
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  have hd1 : 1 + starRingEnd ℂ w * z ≠ 0 := unitDiscMoebiusPos_denom_ne_zero hw hz
  have hd2 : 1 + starRingEnd ℂ (-w) * unitDiscMoebiusPos w z ≠ 0 :=
    unitDiscMoebiusPos_denom_ne_zero hnw (mapsTo_closedBall_unitDiscMoebiusPos hw hz)
  simp only [unitDiscMoebiusPos_def, map_neg] at hd2 ⊢
  rw [div_eq_iff hd2]
  apply mul_right_cancel₀ hd1
  calc (-w + (w + z) / (1 + starRingEnd ℂ w * z)) * (1 + starRingEnd ℂ w * z)
      = (-w) * (1 + starRingEnd ℂ w * z) + (w + z) := by rw [add_mul, div_mul_cancel₀ _ hd1]
    _ = z * ((1 + starRingEnd ℂ w * z) - starRingEnd ℂ w * (w + z)) := by ring
    _ = z * ((1 + -(starRingEnd ℂ w) * ((w + z) / (1 + starRingEnd ℂ w * z))) *
          (1 + starRingEnd ℂ w * z)) := by
        congr 1; field_simp [hd1]; ring
    _ = z * (1 + -(starRingEnd ℂ w) * ((w + z) / (1 + starRingEnd ℂ w * z))) *
          (1 + starRingEnd ℂ w * z) := by ring

/-- Right inverse relation `unitDiscMoebiusPos w (unitDiscMoebiusPos (-w) z) = z` on
`closedBall 0 1`. -/
theorem unitDiscMoebiusPos_comp_neg {w z : ℂ} (hw : w ∈ unitDisc)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscMoebiusPos w (unitDiscMoebiusPos (-w) z) = z := by
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  simpa using unitDiscMoebiusPos_neg_comp hnw hz

/-- Injectivity of `unitDiscMoebiusPos w` on `closedBall 0 1`. -/
theorem injOn_closedBall_unitDiscMoebiusPos {w : ℂ} (hw : w ∈ unitDisc) :
    InjOn (unitDiscMoebiusPos w) (closedBall (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ h ↦ by
  rw [← unitDiscMoebiusPos_neg_comp hw hz₁, ← unitDiscMoebiusPos_neg_comp hw hz₂, h]

end UnitDiscMoebiusPos

/-! ### 2. Boundary Angle Map, Poisson Change of Variables, and Null Pullback -/

section BoundaryAngleAndPoisson

/-- Smooth boundary angle correspondence
$\theta_w(t) = t - 2 \mathrm{Im}\log(1 + \overline{w} e^{it})$
parametrizing $m_w(e^{it}) = e^{i \theta_w(t)}$. -/
@[expose] noncomputable def moebiusBoundaryAngle (w : ℂ) (t : ℝ) : ℝ :=
  t - 2 * (Complex.log (1 + starRingEnd ℂ w * unitCircleCurve t)).im

/-- Definitional unfolding of `PaperLib.SmirnovDomains.moebiusBoundaryAngle`. -/
theorem moebiusBoundaryAngle_def (w : ℂ) (t : ℝ) :
    moebiusBoundaryAngle w t =
      t - 2 * (Complex.log (1 + starRingEnd ℂ w * unitCircleCurve t)).im := rfl

private lemma unitCircleCurve_add_two_pi_loc (t : ℝ) :
    unitCircleCurve (t + 2 * Real.pi) = unitCircleCurve t := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- $2\pi$-equivariance: $\theta_w(t + 2\pi) = \theta_w(t) + 2\pi$. -/
theorem moebiusBoundaryAngle_add_two_pi (w : ℂ) (t : ℝ) :
    moebiusBoundaryAngle w (t + 2 * Real.pi) = moebiusBoundaryAngle w t + 2 * Real.pi := by
  simp only [moebiusBoundaryAngle_def, unitCircleCurve_add_two_pi_loc]
  ring

/-- Boundary circle identity: $e^{i \theta_w(t)} = m_w(e^{it})$ for $w \in \mathbb{D}$. -/
theorem unitCircleCurve_moebiusBoundaryAngle {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    unitCircleCurve (moebiusBoundaryAngle w t) = unitDiscMoebiusPos w (unitCircleCurve t) := by
  set ζ : ℂ := unitCircleCurve t
  have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  set u : ℂ := 1 + starRingEnd ℂ w * ζ
  have hu_ne : u ≠ 0 := unitDiscMoebiusPos_denom_ne_zero hw hζ_cl
  have hre_diff : (-(2 * (Complex.log u).im : ℂ)) * Complex.I =
      starRingEnd ℂ (Complex.log u) - Complex.log u := by
    apply Complex.ext
    · simp
    · simp; ring
  have hexp_im : Complex.exp ((-(2 * (Complex.log u).im : ℂ)) * Complex.I) =
      starRingEnd ℂ u / u := by
    rw [hre_diff, Complex.exp_sub, Complex.exp_conj, Complex.exp_log hu_ne]
  have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
      Complex.ofReal_one]
  have hnum : ζ * starRingEnd ℂ u = w + ζ := by
    dsimp [u]
    simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc ζ * (1 + w * starRingEnd ℂ ζ)
        = ζ + w * (ζ * starRingEnd ℂ ζ) := by ring
      _ = w + ζ := by rw [hζ_conj, mul_one, add_comm]
  rw [unitCircleCurve_apply, moebiusBoundaryAngle_def]
  push_cast
  rw [sub_eq_add_neg, add_mul, Complex.exp_add, ← unitCircleCurve_apply,
    show (-(2 * ((Complex.log (1 + starRingEnd ℂ w * unitCircleCurve t)).im : ℂ))) * Complex.I =
      (-(2 * (Complex.log u).im : ℂ)) * Complex.I by ring,
    hexp_im, mul_div_assoc', hnum, unitDiscMoebiusPos_def]

/-- Derivative formula $\theta_w'(t) = P(-w, t)$ for $w \in \mathbb{D}$. -/
theorem hasDerivAt_moebiusBoundaryAngle {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    HasDerivAt (moebiusBoundaryAngle w) (poissonKernel (-w) t) t := by
  set ζ : ℂ := unitCircleCurve t
  have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  have huc : HasDerivAt unitCircleCurve (Complex.I * ζ) t := hasDerivAt_unitCircleCurve t
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + starRingEnd ℂ w * unitCircleCurve s)
      (starRingEnd ℂ w * (Complex.I * ζ)) t := by
    simpa using (huc.const_mul (starRingEnd ℂ w)).const_add 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Complex.log (1 + starRingEnd ℂ w * unitCircleCurve s))
      ((1 + starRingEnd ℂ w * ζ)⁻¹ * (starRingEnd ℂ w * (Complex.I * ζ))) t := by
    change HasDerivAt (Complex.log ∘ fun s : ℝ ↦ 1 + starRingEnd ℂ w * unitCircleCurve s) _ t
    exact ((Complex.hasDerivAt_log (one_add_conj_mul_mem_slitPlane hw hζ_cl)).scomp t
      hu).congr_deriv (by rw [smul_eq_mul, mul_comm])
  have him : HasDerivAt (fun s : ℝ ↦
      (Complex.log (1 + starRingEnd ℂ w * unitCircleCurve s)).im)
      (((1 + starRingEnd ℂ w * ζ)⁻¹ * (starRingEnd ℂ w * (Complex.I * ζ))).im) t := by
    have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
    simpa only [Function.comp_def, Complex.imCLM_apply] using hcomp
  have hcomb : HasDerivAt (moebiusBoundaryAngle w)
      (1 - 2 * (((1 + starRingEnd ℂ w * ζ)⁻¹ * (starRingEnd ℂ w * (Complex.I * ζ))).im)) t := by
    change HasDerivAt (fun s : ℝ ↦
      s - 2 * (Complex.log (1 + starRingEnd ℂ w * unitCircleCurve s)).im) _ t
    exact (hasDerivAt_id t).sub (him.const_mul 2)
  refine hcomb.congr_deriv ?_
  set z : ℂ := starRingEnd ℂ w * ζ
  have hz_norm : ‖z‖ = ‖w‖ := by
    dsimp [z]
    rw [norm_mul, Complex.norm_conj, norm_unitCircleCurve, mul_one]
  have hI_im : ((1 + z)⁻¹ * (Complex.I * z)).im = (z / (1 + z)).re := by
    rw [show (1 + z)⁻¹ * (Complex.I * z) = Complex.I * (z / (1 + z)) by ring, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [show (1 + z)⁻¹ * (starRingEnd ℂ w * (Complex.I * ζ)) = (1 + z)⁻¹ * (Complex.I * z) by
    dsimp [z]; ring, hI_im, Complex.div_re, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, zero_add]
  have hden_ne : Complex.normSq (1 + z) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp (unitDiscMoebiusPos_denom_ne_zero hw hζ_cl)
  have hnum_eq : Complex.normSq (1 + z) - 2 * (z.re * (1 + z.re) + z.im * z.im) =
      1 - ‖-w‖ ^ 2 := by
    rw [norm_neg, ← hz_norm, Complex.normSq_apply (1 + z), ← Complex.normSq_eq_norm_sq z,
      Complex.normSq_apply z]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hden_eq : Complex.normSq (1 + z) = ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 := by
    have hconj_eq : ‖ζ + w‖ = ‖1 + z‖ := by
      have hmul : ζ * (starRingEnd ℂ ζ + starRingEnd ℂ w) = 1 + z := by
        have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
            Complex.ofReal_one]
        calc ζ * (starRingEnd ℂ ζ + starRingEnd ℂ w)
            = ζ * starRingEnd ℂ ζ + starRingEnd ℂ w * ζ := by ring
          _ = 1 + z := by rw [hζ_conj]
      rw [← hmul, norm_mul, norm_unitCircleCurve, one_mul, ← map_add, Complex.norm_conj,
        add_comm]
    rw [← Complex.normSq_eq_norm_sq, sub_neg_eq_add, ← unitCircleCurve_apply,
      show Complex.normSq (ζ + w) = Complex.normSq (1 + z) by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hconj_eq]]
  have hfrac :
      1 - 2 * (z.re * (1 + z.re) / Complex.normSq (1 + z) +
          z.im * z.im / Complex.normSq (1 + z)) =
        (Complex.normSq (1 + z) - 2 * (z.re * (1 + z.re) + z.im * z.im)) /
          Complex.normSq (1 + z) := by
    field_simp [hden_ne]
  rw [poissonKernel_def, hfrac, hnum_eq, hden_eq]

private lemma poissonKernel_pos {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    0 < poissonKernel w t := by
  rw [poissonKernel_def]
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]
  have hne : Complex.exp ((t : ℂ) * Complex.I) - w ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [heq] at h1
    linarith [mem_unitDisc_iff.mp hw]
  exact div_pos hw1 (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Strict monotonicity of `moebiusBoundaryAngle w` for $w \in \mathbb{D}$. -/
theorem strictMono_moebiusBoundaryAngle {w : ℂ} (hw : w ∈ unitDisc) :
    StrictMono (moebiusBoundaryAngle w) :=
  strictMono_of_deriv_pos fun t ↦ by
    have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
    rw [(hasDerivAt_moebiusBoundaryAngle hw t).deriv]
    exact poissonKernel_pos hnw t

/-- Inverse Jacobian identity: $P(w, \theta_w(t)) \cdot P(-w, t) = 1$. -/
theorem poissonKernel_moebiusBoundaryAngle_mul {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    poissonKernel w (moebiusBoundaryAngle w t) * poissonKernel (-w) t = 1 := by
  set ζ : ℂ := unitCircleCurve t
  have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  have h1mw : 1 - ‖w‖ ^ 2 ≠ 0 := by
    nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]
  have hconj_w : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hu_ne : 1 + starRingEnd ℂ w * ζ ≠ 0 := unitDiscMoebiusPos_denom_ne_zero hw hζ_cl
  have hsub_eq : Complex.exp ((moebiusBoundaryAngle w t : ℂ) * Complex.I) - w =
      ζ * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ w * ζ) := by
    rw [← unitCircleCurve_apply, unitCircleCurve_moebiusBoundaryAngle hw t,
      unitDiscMoebiusPos_def]
    change (w + ζ) / (1 + starRingEnd ℂ w * ζ) - w = _
    calc (w + ζ) / (1 + starRingEnd ℂ w * ζ) - w
        = ((w + ζ) - w * (1 + starRingEnd ℂ w * ζ)) / (1 + starRingEnd ℂ w * ζ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hu_ne]
      _ = ζ * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ w * ζ) := by
          congr 1; push_cast; rw [← hconj_w]; ring
  have hnorm_sub : ‖Complex.exp ((moebiusBoundaryAngle w t : ℂ) * Complex.I) - w‖ ^ 2 =
      (1 - ‖w‖ ^ 2) ^ 2 / ‖1 + starRingEnd ℂ w * ζ‖ ^ 2 := by
    rw [hsub_eq, norm_div, norm_mul, norm_unitCircleCurve, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]),
      div_pow]
  have hden_eq : ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 =
      ‖1 + starRingEnd ℂ w * ζ‖ ^ 2 := by
    have hmul : ζ * (starRingEnd ℂ ζ + starRingEnd ℂ w) = 1 + starRingEnd ℂ w * ζ := by
      have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
          Complex.ofReal_one]
      calc ζ * (starRingEnd ℂ ζ + starRingEnd ℂ w)
          = ζ * starRingEnd ℂ ζ + starRingEnd ℂ w * ζ := by ring
        _ = 1 + starRingEnd ℂ w * ζ := by rw [hζ_conj]
    rw [sub_neg_eq_add, ← unitCircleCurve_apply, show ‖ζ + w‖ = ‖1 + starRingEnd ℂ w * ζ‖ by
      rw [← hmul, norm_mul, norm_unitCircleCurve, one_mul, ← map_add, Complex.norm_conj,
        add_comm]]
  rw [poissonKernel_def, poissonKernel_def, hnorm_sub, hden_eq, norm_neg]
  have hden_ne : ‖1 + starRingEnd ℂ w * ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  field_simp [h1mw, hden_ne]

private lemma periodic_poissonKernel (w : ℂ) :
    Function.Periodic (poissonKernel w) (2 * Real.pi) := fun θ ↦ by
  simp only [poissonKernel_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **Poisson integral change of variables**: for any $w \in \mathbb{D}$ and $2\pi$-periodic
function $h : \mathbb{R} \to E$,
$\int_0^{2\pi} P(w, \theta) \cdot h(\theta)\,d\theta = \int_0^{2\pi} h(\theta_w(t))\,dt$. -/
theorem integral_poissonKernel_smul_eq_moebiusBoundaryAngle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℂ} (hw : w ∈ unitDisc) {h : ℝ → E} (hh_per : Function.Periodic h (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • h θ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), h (moebiusBoundaryAngle w t) := by
  let f : ℝ → ℝ := moebiusBoundaryAngle w
  have hf_per : Function.Periodic (fun θ ↦ poissonKernel w θ • h θ) (2 * Real.pi) := fun θ ↦ by
    dsimp only
    rw [periodic_poissonKernel w θ, hh_per θ]
  have hf_sm : StrictMono f := strictMono_moebiusBoundaryAngle hw
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (hasDerivAt_moebiusBoundaryAngle hw t).continuousAt
  have hf_img : f '' Ioc (0 : ℝ) (2 * Real.pi) = Ioc (f 0) (f 0 + 2 * Real.pi) := by
    have h2pi : f (2 * Real.pi) = f 0 + 2 * Real.pi := by
      simpa using moebiusBoundaryAngle_add_two_pi w 0
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hf_sm ht.1, h2pi ▸ hf_sm.monotone ht.2⟩
    · intro hθ
      have hmem : θ ∈ Icc (f 0) (f (2 * Real.pi)) := ⟨hθ.1.le, h2pi.symm ▸ hθ.2⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le hf_cont.continuousOn hmem
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hθ.1.false
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ • h θ
      = ∫ θ in (f 0)..(f 0 + 2 * Real.pi), poissonKernel w θ • h θ := by
        simpa using hf_per.intervalIntegral_add_eq (0 : ℝ) (f 0)
    _ = ∫ θ in Ioc (f 0) (f 0 + 2 * Real.pi), poissonKernel w θ • h θ :=
        intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos] : f 0 ≤ f 0 + 2 * Real.pi)
    _ = ∫ θ in f '' Ioc (0 : ℝ) (2 * Real.pi), poissonKernel w θ • h θ := by rw [hf_img]
    _ = ∫ t in Ioc (0 : ℝ) (2 * Real.pi),
          |poissonKernel (-w) t| • (poissonKernel w (f t) • h (f t)) :=
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul
          (f := f) (f' := poissonKernel (-w)) measurableSet_Ioc
          (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
          hf_sm.injective.injOn (fun θ ↦ poissonKernel w θ • h θ)
    _ = ∫ t in Ioc (0 : ℝ) (2 * Real.pi), h (f t) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        rw [abs_of_nonneg (poissonKernel_nonneg hnw t), smul_smul,
          mul_comm (poissonKernel (-w) t), poissonKernel_moebiusBoundaryAngle_mul hw t, one_smul]
    _ = ∫ t in (0 : ℝ)..(2 * Real.pi), h (moebiusBoundaryAngle w t) :=
        (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm

private lemma poissonKernel_neg_ge_const {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    (1 - ‖w‖) / (1 + ‖w‖) ≤ poissonKernel (-w) t := by
  have hw1 : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
  have h1pw : 0 < 1 + ‖w‖ := by positivity
  have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hden_le : ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ≤ 1 + ‖w‖ := by
    calc ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖
        ≤ ‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖-w‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ := by rw [Complex.norm_exp_ofReal_mul_I, norm_neg]
  have hden_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - (-w))]) hden_le
  have hdiv := div_le_div_of_nonneg_left
    (by rw [norm_neg]; nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw] : 0 ≤ 1 - ‖-w‖ ^ 2)
    (sq_pos_of_pos (by
      have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
      have hne : Complex.exp ((t : ℂ) * Complex.I) - (-w) ≠ 0 := fun h ↦ by
        have heq := sub_eq_zero.mp h
        rw [heq, norm_neg] at h1
        linarith
      exact norm_pos_iff.mpr hne)) hden_sq
  rw [poissonKernel_def]
  refine le_trans ?_ hdiv
  rw [norm_neg]
  have hsq : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
  rw [hsq, sq, mul_div_mul_right _ _ h1pw.ne']

/-- Pullback of full Lebesgue measure along `moebiusBoundaryAngle w` for $w \in \mathbb{D}$. -/
theorem ae_comp_moebiusBoundaryAngle {w : ℂ} (hw : w ∈ unitDisc) {p : ℝ → Prop}
    (hp : ∀ᵐ θ ∂volume, p θ) :
    ∀ᵐ t ∂volume, p (moebiusBoundaryAngle w t) := by
  let f : ℝ → ℝ := moebiusBoundaryAngle w
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (hasDerivAt_moebiusBoundaryAngle hw t).continuousAt
  have hf_meas : Measurable f := hf_cont.measurable
  have hf_sm : StrictMono f := strictMono_moebiusBoundaryAngle hw
  have hnw : -w ∈ unitDisc := by simpa [mem_unitDisc_iff] using mem_unitDisc_iff.mp hw
  let c : ℝ := (1 - ‖w‖) / (1 + ‖w‖)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr (mem_unitDisc_iff.mp hw)) (by positivity)
  have h_pre_null : ∀ n : ℕ, volume (f ⁻¹' N ∩ Icc (-(n : ℝ)) (n : ℝ)) = 0 := fun n ↦ by
    let s : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)
    let g : ℝ → ℝ := N.indicator (fun _ ↦ 1)
    have hg_zero : g =ᵐ[volume] 0 :=
      indicator_ae_eq_zero.mpr (measure_mono_null Set.inter_subset_left hN_null)
    have hint_img : ∫ θ in f '' s, g θ = 0 := by
      rw [setIntegral_congr_ae (isCompact_Icc.image hf_cont).isClosed.measurableSet
        (hg_zero.mono fun _ h _ ↦ h)]
      simp only [Pi.zero_apply, integral_zero]
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := f) (f' := poissonKernel (-w)) (s := s) measurableSet_Icc
      (fun t _ ↦ (hasDerivAt_moebiusBoundaryAngle hw t).hasDerivWithinAt)
      hf_sm.injective.injOn g
    rw [hch] at hint_img
    have hind_int : IntegrableOn (fun t ↦ (f ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) t) s volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).indicator
        (hN_meas.preimage hf_meas)
    have hp_cont : Continuous (poissonKernel (-w)) := by
      rw [show poissonKernel (-w) = fun t : ℝ ↦
          (1 - ‖-w‖ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (-w)‖ ^ 2 from
        funext fun t ↦ poissonKernel_def (-w) t]
      refine continuous_const.div ?_ fun t ↦ ?_
      · exact ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm.pow 2
      · have hne : Complex.exp ((t : ℂ) * Complex.I) - (-w) ≠ 0 := fun h ↦ by
          have heq := sub_eq_zero.mp h
          have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
          rw [heq, norm_neg] at h1
          linarith [mem_unitDisc_iff.mp hw]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have h_pos_bound : IntegrableOn (fun t ↦ poissonKernel (-w) t * g (f t)) s volume := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ))).exists_bound_of_continuousOn
        hp_cont.continuousOn
      refine ((integrableOn_const (C := max M 0) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_)
      · exact (hp_cont.aestronglyMeasurable.mul
          (((measurable_const.indicator hN_meas).comp hf_meas).aestronglyMeasurable)).restrict
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [norm_mul]
        have hM1 : ‖poissonKernel (-w) t‖ ≤ max M 0 := (hM t ht).trans (le_max_left _ _)
        have hg1 : ‖g (f t)‖ ≤ 1 := by
          dsimp [g]
          by_cases h : f t ∈ N
          · simp [h]
          · simp [h]
        exact (mul_le_mul hM1 hg1 (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
    have h_le_int : ∫ t in s, c * (f ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) t ≤
        ∫ t in s, poissonKernel (-w) t * g (f t) := by
      refine MeasureTheory.integral_mono_ae (hind_int.const_mul c) h_pos_bound ?_
      refine Eventually.of_forall fun t ↦ ?_
      change c * (f ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) t ≤ poissonKernel (-w) t * g (f t)
      have h_eq : (f ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) t = g (f t) := by
        by_cases ht : f t ∈ N
        · have ht' : t ∈ f ⁻¹' N := ht
          simp [g, ht, ht']
        · have ht' : t ∉ f ⁻¹' N := ht
          simp [g, ht, ht']
      rw [h_eq]
      by_cases ht : f t ∈ N
      · simp only [g, Set.indicator_of_mem ht, mul_one]
        exact poissonKernel_neg_ge_const hw t
      · simp [g, ht]
    have h_nonneg : 0 ≤ ∫ t in s, (f ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) t :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ zero_le_one) _
    have h_eq_zero : ∫ t in s, (f ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
      have hint_zero : ∫ t in s, poissonKernel (-w) t * g (f t) = 0 := by
        rw [← hint_img]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        rw [abs_of_nonneg (poissonKernel_nonneg hnw t), smul_eq_mul]
      rw [MeasureTheory.integral_const_mul, hint_zero] at h_le_int
      nlinarith [hc_pos]
    rw [MeasureTheory.setIntegral_indicator (hN_meas.preimage hf_meas),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h_eq_zero
    have hfin : volume (s ∩ f ⁻¹' N) ≠ ⊤ :=
      (measure_mono Set.inter_subset_left |>.trans_lt measure_Icc_lt_top).ne
    have hzero' : volume (s ∩ f ⁻¹' N) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h_eq_zero |>.resolve_right hfin
    simpa only [Set.inter_comm] using hzero'
  have hcov : f ⁻¹' N = ⋃ n : ℕ, f ⁻¹' N ∩ Icc (-(n : ℝ)) (n : ℝ) := by
    ext t
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact mem_iUnion.mpr ⟨n, ht, abs_le.mp hn⟩
    · obtain ⟨_, h, _⟩ := mem_iUnion.mp ht
      exact h
  have hnull_pre : volume (f ⁻¹' N) = 0 := by
    rw [hcov]
    exact measure_iUnion_null h_pre_null
  have hsub_pre : {t : ℝ | ¬ p (f t)} ⊆ f ⁻¹' N := fun t ht ↦ by
    change f t ∈ N
    exact hN_sub ht
  exact ae_iff.mpr (measure_mono_null hsub_pre hnull_pre)

end BoundaryAngleAndPoisson

end PaperLib.SmirnovDomains
