module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic

/-!
# Möbius Disk Factors, Schwarz–Pick Lemma, Finite Blaschke Products, and Jensen's Formula

This module develops a unified growth toolkit for holomorphic functions on the unit disk and on
concentric closed disks under standard Lean axioms.

## Main Definitions
* `Complex.GrowthToolkit.mobiusDiskFactor`: the involutive Möbius disk automorphism
  `z ↦ (a - z) / (1 - starRingEnd ℂ a * z)`.
* `Complex.GrowthToolkit.finiteBlaschkeProd`: finite Blaschke products
  `z ↦ (u : ℂ) * ∏ a ∈ A, mobiusDiskFactor a z` parametrized by a unimodular constant `u : Circle`
  and a zero multiset `A : Multiset ℂ`.
* `Complex.GrowthToolkit.diskZeroCount`: total zero multiplicity of a holomorphic function on a
  closed disk `Metric.closedBall 0 r`.

## Main Results
* `Complex.GrowthToolkit.schwarz_pick_deriv_le` and
  `Complex.GrowthToolkit.schwarz_pick_deriv_eq_iff`: the infinitesimal Schwarz–Pick inequality
  and complete characterization of equality by Möbius disk automorphisms.
* `Complex.GrowthToolkit.poincareDiskDist_contract`,
  `Complex.GrowthToolkit.poincareDiskDist_eq_iff`,
  `Complex.GrowthToolkit.poincareDiskDist_mobiusDiskFactor`, and
  `Complex.GrowthToolkit.poincareDisc_dist_contract`: contraction and rigidity for the Poincaré
  hyperbolic distance on the unit disk.
* `Complex.GrowthToolkit.analyticOrderNatAt_finiteBlaschkeProd` and boundary/interior modulus
  identities for finite Blaschke products.
* `Complex.GrowthToolkit.jensen_log_modulus_formula`,
  `Complex.GrowthToolkit.jensen_log_modulus_formula_multiset`,
  `Complex.GrowthToolkit.jensen_log_modulus_formula_finiteBlaschkeProd`, and
  `Complex.GrowthToolkit.jensen_zeroCount_le`: Jensen's log-modulus formula and zero-counting
  bound for arbitrary positive boundary majorants `M` (including `0 < M < 1`).
* `Complex.GrowthToolkit.mobiusDiskFactor_half_witness`,
  `Complex.GrowthToolkit.schwarz_pick_strict_and_equality_witness`, and
  `Complex.GrowthToolkit.jensen_zeroCount_witness_sub_one`: non-vacuity and sharpness witnesses.
-/

public section

namespace Complex.GrowthToolkit

open scoped Topology

/-! ### Section 1: Möbius Disk Automorphisms -/

/-- The involutive Möbius disk factor `z ↦ (a - z) / (1 - conj a * z)`. -/
noncomputable def mobiusDiskFactor (a z : ℂ) : ℂ :=
  (a - z) / (1 - starRingEnd ℂ a * z)

/-- Definitional formula for `mobiusDiskFactor`. -/
theorem mobiusDiskFactor_def (a z : ℂ) :
    mobiusDiskFactor a z = (a - z) / (1 - starRingEnd ℂ a * z) := by
  rw [mobiusDiskFactor]

/-- Evaluating `mobiusDiskFactor a` at `a` yields `0`. -/
@[simp, grind =]
theorem mobiusDiskFactor_self (a : ℂ) : mobiusDiskFactor a a = 0 := by
  simp [mobiusDiskFactor_def]

/-- For `a = 0`, `mobiusDiskFactor 0 z = -z`. -/
@[simp, grind =]
theorem mobiusDiskFactor_zero_left (z : ℂ) : mobiusDiskFactor 0 z = -z := by
  simp [mobiusDiskFactor_def]

/-- Evaluating `mobiusDiskFactor a` at `0` yields `a`. -/
@[simp, grind =]
theorem mobiusDiskFactor_zero_right (a : ℂ) : mobiusDiskFactor a 0 = a := by
  simp [mobiusDiskFactor_def]

/-- The modulus of `mobiusDiskFactor a z` coincides with the pseudo-hyperbolic expression
between `z` and `a`. -/
@[simp, grind =]
theorem norm_mobiusDiskFactor_eq_pseudoHyperbolicExpr (a z : ℂ) :
    ‖mobiusDiskFactor a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  rw [mobiusDiskFactor_def, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div, norm_sub_rev]

/-- On `Complex.UnitDisc`, `mobiusDiskFactor` is the negative of `TauCeti.unitDiscMoebius`. -/
theorem mobiusDiskFactor_eq_neg_unitDiscMoebius (a z : Complex.UnitDisc) :
    mobiusDiskFactor (a : ℂ) (z : ℂ) = -(TauCeti.unitDiscMoebius a z : ℂ) := by
  rw [mobiusDiskFactor_def, TauCeti.coe_unitDiscMoebius]
  ring

/-- Fundamental norm-squared identity for `mobiusDiskFactor`. -/
theorem one_sub_norm_mobiusDiskFactor_sq {a z : ℂ}
    (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    1 - ‖mobiusDiskFactor a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have hden_norm : ‖1 - starRingEnd ℂ a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  rw [mobiusDiskFactor_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_norm)]
  rw [norm_sub_rev a z, TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a, mul_comm]

/-- For `‖a‖ < 1`, `mobiusDiskFactor a` sends the open unit disk into itself. -/
theorem norm_mobiusDiskFactor_lt_one {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖mobiusDiskFactor a z‖ < 1 := by
  rw [norm_mobiusDiskFactor_eq_pseudoHyperbolicExpr]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
    (by simpa [Metric.mem_ball, dist_zero_right] using hz) ha

/-- For `‖a‖ < 1`, `mobiusDiskFactor a` has unit modulus on the unit circle. -/
theorem norm_mobiusDiskFactor_eq_one {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖mobiusDiskFactor a z‖ = 1 := by
  have hz_norm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_norm.le ha
  have hsq : 1 - ‖mobiusDiskFactor a z‖ ^ 2 = 0 := by
    simpa [hz_norm] using one_sub_norm_mobiusDiskFactor_sq hden
  nlinarith [norm_nonneg (mobiusDiskFactor a z)]

/-- For `‖a‖ < 1` and `‖z‖ ≤ 1`, `mobiusDiskFactor a` is an involution. -/
theorem mobiusDiskFactor_involutive {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    mobiusDiskFactor a (mobiusDiskFactor a z) = z := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha
  have haa : 1 - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  have hnum : a - (a - z) / (1 - starRingEnd ℂ a * z) =
      z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden]; ring
  have hden2 : 1 - starRingEnd ℂ a * ((a - z) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [mul_div_assoc', sub_eq_iff_eq_add, ← add_div, eq_div_iff hden]; ring
  rw [mobiusDiskFactor_def, mobiusDiskFactor_def, hnum, hden2, div_div_div_cancel_right₀ hden,
    mul_div_cancel_right₀ z haa]

/-- `mobiusDiskFactor a` maps the open unit disk into itself when `‖a‖ < 1`. -/
theorem mapsTo_mobiusDiskFactor_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (mobiusDiskFactor a) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using norm_mobiusDiskFactor_lt_one ha hz

/-- `mobiusDiskFactor a` is a bijection from the open unit disk onto itself when `‖a‖ < 1`. -/
theorem bijOn_mobiusDiskFactor_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Set.BijOn (mobiusDiskFactor a) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hmaps := mapsTo_mobiusDiskFactor_ball ha
  have hinv : Set.LeftInvOn (mobiusDiskFactor a) (mobiusDiskFactor a) (Metric.ball (0 : ℂ) 1) :=
    fun _ hz ↦ mobiusDiskFactor_involutive ha
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz))
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

/-- `mobiusDiskFactor a` maps the unit circle into itself when `‖a‖ < 1`. -/
theorem mapsTo_mobiusDiskFactor_sphere {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (mobiusDiskFactor a) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) :=
  fun _ hz ↦ by simpa [Metric.mem_sphere, dist_zero_right] using norm_mobiusDiskFactor_eq_one ha hz

/-- `mobiusDiskFactor a` is a bijection from the unit circle onto itself when `‖a‖ < 1`. -/
theorem bijOn_mobiusDiskFactor_sphere {a : ℂ} (ha : ‖a‖ < 1) :
    Set.BijOn (mobiusDiskFactor a) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  have hmaps := mapsTo_mobiusDiskFactor_sphere ha
  have hinv : Set.LeftInvOn (mobiusDiskFactor a) (mobiusDiskFactor a) (Metric.sphere (0 : ℂ) 1) :=
    fun _ hz ↦ mobiusDiskFactor_involutive ha
      (le_of_eq (by simpa [Metric.mem_sphere, dist_zero_right] using hz))
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

/-- Derivative of `mobiusDiskFactor a` wherever `1 - starRingEnd ℂ a * z ≠ 0`. -/
theorem hasDerivAt_mobiusDiskFactor {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    HasDerivAt (mobiusDiskFactor a)
      (-(1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have h1 := (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hden).neg
  have hfun : (-fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w)) = mobiusDiskFactor a := by
    ext w; simp only [Pi.neg_apply]; rw [mobiusDiskFactor_def]; ring
  rw [hfun, ← neg_div] at h1
  exact h1

/-- `mobiusDiskFactor a` is holomorphic on the open unit disk when `‖a‖ < 1`. -/
theorem differentiableOn_mobiusDiskFactor_ball {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobiusDiskFactor a) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)) ha
  exact (hasDerivAt_mobiusDiskFactor hden).differentiableAt.differentiableWithinAt

/-- `mobiusDiskFactor a` is analytic on the closed unit disk when `‖a‖ < 1`. -/
theorem analyticOnNhd_mobiusDiskFactor_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (mobiusDiskFactor a) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) ha
  have heq : mobiusDiskFactor a = fun w : ℂ ↦ (a - w) / (1 - starRingEnd ℂ a * w) := by
    ext w; exact mobiusDiskFactor_def a w
  rw [heq]
  exact (analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden

/-! ### Section 2: Schwarz–Pick Lemma & Poincaré Hyperbolic Distance Contraction -/

/-- Infinitesimal Schwarz–Pick inequality for holomorphic self-maps of the open unit disk. -/
theorem schwarz_pick_deriv_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) :=
  TauCeti.norm_deriv_div_one_sub_norm_sq_le hf hmaps hz

private theorem eqOn_mobius_of_unitDiscStandardAutomorphism {f : ℂ → ℂ}
    {u₀ : Circle} {a₀ : Complex.UnitDisc}
    (h : ∀ ζ : Complex.UnitDisc,
      f (ζ : ℂ) = (TauCeti.unitDiscStandardAutomorphismEquiv u₀ a₀ ζ : ℂ)) :
    ∃ u : Circle, ∃ a : ℂ, ‖a‖ < 1 ∧
      Set.EqOn f (fun w ↦ (u : ℂ) * mobiusDiskFactor a w) (Metric.ball (0 : ℂ) 1) := by
  refine ⟨-u₀, (a₀ : ℂ), a₀.norm_lt_one, fun w hw ↦ ?_⟩
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hζ := h (Complex.UnitDisc.mk w hw')
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at hζ
  dsimp only
  rw [hζ, mobiusDiskFactor_def]
  simp only [Circle.coe_neg]
  ring

open TauCeti in
/-- Equality characterization in the infinitesimal Schwarz–Pick lemma: equality holds at a point
in the open unit disk if and only if `f` agrees on the unit disk with a Möbius disk automorphism
`w ↦ u * mobiusDiskFactor a w`. -/
theorem schwarz_pick_deriv_eq_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) = 1 / (1 - ‖z‖ ^ 2) ↔
      ∃ u : Circle, ∃ a : ℂ, ‖a‖ < 1 ∧
        Set.EqOn f (fun w ↦ (u : ℂ) * mobiusDiskFactor a w) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro heq
    have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hfz_norm : ‖f z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmaps hz
    obtain ⟨hg_diff, hg_maps, hg0⟩ :=
      differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hf hmaps hz_norm
    set g := schwarzPickConjugate f z
    have hden_fz : (1 : ℂ) - starRingEnd ℂ (f z) * f z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hfz_norm.le hfz_norm
    have hg_deriv : HasDerivAt g
        (deriv f z * (1 - starRingEnd ℂ z * z) / (1 - starRingEnd ℂ (f z) * f z)) 0 :=
      hasDerivAt_schwarzPickConjugate_zero hden_fz
        (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have h_pos_z : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hz_norm
    have hnorm_dg0 : ‖deriv g 0‖ = 1 := by
      rw [hg_deriv.deriv, norm_div, norm_mul,
        norm_one_sub_conj_mul_self_of_norm_le_one hz_norm.le,
        norm_one_sub_conj_mul_self_of_norm_le_one hfz_norm.le]
      have h1 : ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2) = 1 := by
        rw [heq, one_div_mul_cancel h_pos_z.ne']
      linarith [show ‖deriv f z‖ * (1 - ‖z‖ ^ 2) / (1 - ‖f z‖ ^ 2) =
        ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) * (1 - ‖z‖ ^ 2) by ring]
    have hg_maps_cl : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (g 0) 1) := by
      intro w hw; rw [hg0]; exact Metric.ball_subset_closedBall (hg_maps hw)
    have h_affine := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_diff hg_maps_cl
      (Metric.mem_ball_self zero_lt_one) (by simpa [dslope_same] using hnorm_dg0)
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, w₀ ≠ z := by
      by_cases hz0 : z = 0
      · refine ⟨(1 / 2 : ℂ), ?_, by rw [hz0]; norm_num⟩
        simp only [Metric.mem_ball, dist_zero_right, norm_div, norm_one, norm_ofNat]; norm_num
      · exact ⟨0, Metric.mem_ball_self zero_lt_one, Ne.symm hz0⟩
    have hw₀_norm : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀_mem
    set ξ := (w₀ - z) / (1 - starRingEnd ℂ z * w₀)
    have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 :=
      mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_norm hw₀_mem
    have hgξ_eq : g ξ = (f w₀ - f z) / (1 - starRingEnd ℂ (f z) * f w₀) :=
      schwarzPickConjugate_apply_unitDiscMoebiusFormula hz_norm hw₀_norm
    have h_aff_ξ := h_affine hξ_mem
    simp only [hg0, zero_add, sub_zero, dslope_same, smul_eq_mul] at h_aff_ξ
    have h_ph_eq : pseudoHyperbolicExpr (f w₀) (f z) = pseudoHyperbolicExpr w₀ z := by
      rw [pseudoHyperbolicExpr_def, pseudoHyperbolicExpr_def,
        ← hgξ_eq, h_aff_ξ, norm_mul, hnorm_dg0, mul_one]
    obtain ⟨u₀, a₀, hauto⟩ :=
      exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_pseudoHyperbolicExpr_map_eq
        hf hmaps hw₀_mem hz hw₀_ne h_ph_eq
    exact eqOn_mobius_of_unitDiscStandardAutomorphism hauto
  · rintro ⟨u, a, ha, heq⟩
    have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_norm.le ha
    have hev : f =ᶠ[𝓝 z] fun w ↦ (u : ℂ) * mobiusDiskFactor a w :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) heq
    have hderiv_eq : deriv f z =
        (u : ℂ) * (-(1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) := by
      rw [hev.deriv_eq]
      exact ((hasDerivAt_mobiusDiskFactor hden).const_mul (u : ℂ)).deriv
    have hnorm_fz : ‖f z‖ = ‖mobiusDiskFactor a z‖ := by
      have hfz_eq : f z = (u : ℂ) * mobiusDiskFactor a z := heq hz
      rw [hfz_eq, norm_mul, Circle.norm_coe, one_mul]
    have hpos_a : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
    have hpos_z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_norm
    have hden_norm : ‖1 - starRingEnd ℂ a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
    rw [hderiv_eq, hnorm_fz, one_sub_norm_mobiusDiskFactor_sq hden, norm_mul, Circle.norm_coe,
      one_mul, norm_div, norm_neg, norm_pow,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha.le]
    field_simp [hpos_a.ne', hpos_z.ne', hden_norm]

/-- Schwarz–Pick contraction for the Poincaré hyperbolic distance on the open unit disk. -/
theorem poincareDiskDist_contract {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (f z) (f w) ≤ TauCeti.hyperbolicDist z w :=
  TauCeti.hyperbolicDist_map_le hf hmaps hz hw

/-- Rigidity for the Poincaré hyperbolic distance: equality at two distinct points of the open
unit disk holds if and only if `f` is a Möbius disk automorphism. -/
theorem poincareDiskDist_eq_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hne : z ≠ w) :
    TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w ↔
      ∃ u : Circle, ∃ a : ℂ, ‖a‖ < 1 ∧
        Set.EqOn f (fun ζ ↦ (u : ℂ) * mobiusDiskFactor a ζ) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro heq
    obtain ⟨u₀, a₀, hauto⟩ :=
      TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_hyperbolicDist_map_eq
        hf hmaps hz hw hne heq
    exact eqOn_mobius_of_unitDiscStandardAutomorphism hauto
  · rintro ⟨u, a, ha, heq⟩
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hiso := TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv (-u)
      (Complex.UnitDisc.mk a ha) (Complex.UnitDisc.mk z hz') (Complex.UnitDisc.mk w hw')
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hiso
    have hfz : f z = ((-u : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) := by
      have h1 : f z = (u : ℂ) * mobiusDiskFactor a z := heq hz
      rw [h1, mobiusDiskFactor_def, Circle.coe_neg]; ring
    have hfw : f w = ((-u : Circle) : ℂ) * ((w - a) / (1 - starRingEnd ℂ a * w)) := by
      have h2 : f w = (u : ℂ) * mobiusDiskFactor a w := heq hw
      rw [h2, mobiusDiskFactor_def, Circle.coe_neg]; ring
    simpa [hfz, hfw] using hiso

/-- Each Möbius disk factor `mobiusDiskFactor a` (`‖a‖ < 1`) preserves the Poincaré hyperbolic
distance on the open unit disk. -/
theorem poincareDiskDist_mobiusDiskFactor {a z w : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (mobiusDiskFactor a z) (mobiusDiskFactor a w) =
      TauCeti.hyperbolicDist z w := by
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hiso := TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv (-1 : Circle)
    (Complex.UnitDisc.mk a ha) (Complex.UnitDisc.mk z hz') (Complex.UnitDisc.mk w hw')
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
    TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hiso
  have h1 : mobiusDiskFactor a z =
      ((-1 : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) := by
    rw [mobiusDiskFactor_def, Circle.coe_neg, Circle.coe_one]; ring
  have h2 : mobiusDiskFactor a w =
      ((-1 : Circle) : ℂ) * ((w - a) / (1 - starRingEnd ℂ a * w)) := by
    rw [mobiusDiskFactor_def, Circle.coe_neg, Circle.coe_one]; ring
  simpa [h1, h2] using hiso

/-- Metric-space form of Schwarz–Pick contraction on `TauCeti.PoincareDisc`. -/
theorem poincareDisc_dist_contract {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (z w : TauCeti.PoincareDisc) :
    dist
      (Complex.UnitDisc.toPoincare
        (Complex.UnitDisc.mk (f (z.toUnitDisc : ℂ))
          (by simpa [Metric.mem_ball, dist_zero_right] using hmaps z.coe_mem_ball)))
      (Complex.UnitDisc.toPoincare
        (Complex.UnitDisc.mk (f (w.toUnitDisc : ℂ))
          (by simpa [Metric.mem_ball, dist_zero_right] using hmaps w.coe_mem_ball))) ≤
      dist z w := by
  rw [TauCeti.PoincareDisc.dist_eq, TauCeti.PoincareDisc.dist_eq,
    TauCeti.PoincareDisc.toUnitDisc_toPoincare, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
    Complex.UnitDisc.coe_mk, Complex.UnitDisc.coe_mk]
  exact poincareDiskDist_contract hf hmaps z.coe_mem_ball w.coe_mem_ball

/-! ### Section 3: Finite Blaschke Products -/

/-- A finite Blaschke product with unimodular rotation factor `u : Circle` and zero multiset
`A : Multiset ℂ`. -/
noncomputable def finiteBlaschkeProd (u : Circle) (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (u : ℂ) * (A.map fun a ↦ mobiusDiskFactor a z).prod

/-- Definitional formula for `finiteBlaschkeProd`. -/
theorem finiteBlaschkeProd_def (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    finiteBlaschkeProd u A z = (u : ℂ) * (A.map fun a ↦ mobiusDiskFactor a z).prod := by
  rw [finiteBlaschkeProd]

/-- The empty finite Blaschke product is the constant unimodular rotation `u`. -/
@[simp, grind =]
theorem finiteBlaschkeProd_zero (u : Circle) (z : ℂ) :
    finiteBlaschkeProd u 0 z = (u : ℂ) := by
  simp [finiteBlaschkeProd_def]

/-- Inserting a zero `a` multiplies a finite Blaschke product by `mobiusDiskFactor a z`. -/
@[simp, grind =]
theorem finiteBlaschkeProd_cons (u : Circle) (a : ℂ) (A : Multiset ℂ) (z : ℂ) :
    finiteBlaschkeProd u (a ::ₘ A) z = mobiusDiskFactor a z * finiteBlaschkeProd u A z := by
  simp only [finiteBlaschkeProd_def, Multiset.map_cons, Multiset.prod_cons]; ring

/-- A single-zero Blaschke product is `u * mobiusDiskFactor a z`. -/
@[simp, grind =]
theorem finiteBlaschkeProd_singleton (u : Circle) (a z : ℂ) :
    finiteBlaschkeProd u {a} z = (u : ℂ) * mobiusDiskFactor a z := by
  simp [finiteBlaschkeProd_def]

/-- Adding zero multisets multiplies the corresponding finite Blaschke products. -/
@[simp, grind =]
theorem finiteBlaschkeProd_add (u : Circle) (A B : Multiset ℂ) (z : ℂ) :
    finiteBlaschkeProd u (A + B) z =
      finiteBlaschkeProd u A z * finiteBlaschkeProd 1 B z := by
  simp only [finiteBlaschkeProd_def, Multiset.map_add, Multiset.prod_add, Circle.coe_one, one_mul]
  ring

/-- Multiplying unimodular rotation factors scales the finite Blaschke product. -/
@[simp, grind =]
theorem finiteBlaschkeProd_mul (u v : Circle) (A : Multiset ℂ) (z : ℂ) :
    finiteBlaschkeProd (u * v) A z = (u : ℂ) * finiteBlaschkeProd v A z := by
  simp only [finiteBlaschkeProd_def, Circle.coe_mul]; ring

/-- A repeated zero of multiplicity `n` gives the `n`-th power of `mobiusDiskFactor a z`. -/
@[simp, grind =]
theorem finiteBlaschkeProd_replicate (u : Circle) (n : ℕ) (a z : ℂ) :
    finiteBlaschkeProd u (Multiset.replicate n a) z = (u : ℂ) * mobiusDiskFactor a z ^ n := by
  simp [finiteBlaschkeProd_def]

/-- Evaluating a finite Blaschke product at `0` yields `u * A.prod`. -/
@[simp, grind =]
theorem finiteBlaschkeProd_apply_zero (u : Circle) (A : Multiset ℂ) :
    finiteBlaschkeProd u A 0 = (u : ℂ) * A.prod := by
  simp [finiteBlaschkeProd_def]

/-- Every finite Blaschke product with zeros in the open unit disk is analytic on the closed unit
disk. -/
theorem analyticOnNhd_finiteBlaschkeProd_closedBall {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    AnalyticOnNhd ℂ (finiteBlaschkeProd u A) (Metric.closedBall (0 : ℂ) 1) := by
  induction A using Multiset.induction_on with
  | empty =>
    have hfun : finiteBlaschkeProd u 0 = fun _ ↦ (u : ℂ) := by
      ext z; exact finiteBlaschkeProd_zero u z
    rw [hfun]; exact analyticOnNhd_const
  | cons a B ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a B)
    have hB : ∀ b ∈ B, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hfun : finiteBlaschkeProd u (a ::ₘ B) =
        fun z ↦ mobiusDiskFactor a z * finiteBlaschkeProd u B z := by
      ext z; exact finiteBlaschkeProd_cons u a B z
    rw [hfun]
    exact (analyticOnNhd_mobiusDiskFactor_closedBall ha).mul (ih hB)

/-- Every finite Blaschke product with zeros in the open unit disk is holomorphic on the open
unit disk. -/
theorem differentiableOn_finiteBlaschkeProd_ball {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    DifferentiableOn ℂ (finiteBlaschkeProd u A) (Metric.ball (0 : ℂ) 1) :=
  (analyticOnNhd_finiteBlaschkeProd_closedBall hA).differentiableOn.mono
    Metric.ball_subset_closedBall

/-- Every finite Blaschke product has unit modulus on the unit circle. -/
theorem norm_finiteBlaschkeProd_eq_one {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖finiteBlaschkeProd u A z‖ = 1 := by
  induction A using Multiset.induction_on with
  | empty => rw [finiteBlaschkeProd_zero, Circle.norm_coe]
  | cons a B ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a B)
    have hB : ∀ b ∈ B, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    rw [finiteBlaschkeProd_cons, norm_mul, norm_mobiusDiskFactor_eq_one ha hz, ih hB, mul_one]

/-- Every finite Blaschke product has modulus at most `1` on the closed unit disk. -/
theorem norm_finiteBlaschkeProd_le_one {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖finiteBlaschkeProd u A z‖ ≤ 1 := by
  induction A using Multiset.induction_on with
  | empty => rw [finiteBlaschkeProd_zero, Circle.norm_coe]
  | cons a B ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a B)
    have hB : ∀ b ∈ B, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hfac : ‖mobiusDiskFactor a z‖ ≤ 1 := by
      have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rcases hz'.lt_or_eq with hlt | heq
      · exact (norm_mobiusDiskFactor_lt_one ha
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt)).le
      · exact (norm_mobiusDiskFactor_eq_one ha
          (by simpa [Metric.mem_sphere, dist_zero_right] using heq)).le
    rw [finiteBlaschkeProd_cons, norm_mul]
    calc
      ‖mobiusDiskFactor a z‖ * ‖finiteBlaschkeProd u B z‖ ≤ 1 * 1 :=
        mul_le_mul hfac (ih hB) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Every non-constant finite Blaschke product (`A ≠ 0`) has modulus strictly less than `1` on
the open unit disk. -/
theorem norm_finiteBlaschkeProd_lt_one {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) (hAne : A ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖finiteBlaschkeProd u A z‖ < 1 := by
  induction A using Multiset.induction_on with
  | empty => exact absurd rfl hAne
  | cons a B _ =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a B)
    have hB : ∀ b ∈ B, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hfac : ‖mobiusDiskFactor a z‖ < 1 := norm_mobiusDiskFactor_lt_one ha hz
    have hrest : ‖finiteBlaschkeProd u B z‖ ≤ 1 :=
      norm_finiteBlaschkeProd_le_one hB (Metric.ball_subset_closedBall hz)
    rw [finiteBlaschkeProd_cons, norm_mul]
    calc
      ‖mobiusDiskFactor a z‖ * ‖finiteBlaschkeProd u B z‖
          ≤ ‖mobiusDiskFactor a z‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ = ‖mobiusDiskFactor a z‖ := mul_one _
      _ < 1 := hfac

/-- On the open unit disk, a finite Blaschke product vanishes at `z` if and only if `z ∈ A`. -/
theorem finiteBlaschkeProd_eq_zero_iff {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    finiteBlaschkeProd u A z = 0 ↔ z ∈ A := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [finiteBlaschkeProd_def, mul_eq_zero, or_iff_right (Circle.coe_ne_zero u),
    Multiset.prod_eq_zero_iff]
  simp only [Multiset.mem_map]
  constructor
  · rintro ⟨a, haA, hzero⟩
    have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_norm.le (hA a haA)
    rw [mobiusDiskFactor_def, div_eq_zero_iff] at hzero
    exact (sub_eq_zero.mp (hzero.resolve_right hden)) ▸ haA
  · exact fun hzA ↦ ⟨z, hzA, mobiusDiskFactor_self z⟩

private theorem analyticOrderAt_mobiusDiskFactor {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (mobiusDiskFactor a) z = if z = a then 1 else 0 := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hana : AnalyticAt ℂ (mobiusDiskFactor a) z :=
    analyticOnNhd_mobiusDiskFactor_closedBall ha z (Metric.ball_subset_closedBall hz)
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_norm.le ha
  split_ifs with hza
  · subst hza
    have hderiv_ne : deriv (mobiusDiskFactor z) z ≠ 0 := by
      rw [(hasDerivAt_mobiusDiskFactor hden).deriv]
      exact div_ne_zero (neg_ne_zero.mpr hden) (pow_ne_zero 2 hden)
    exact hana.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (mobiusDiskFactor_self z) hderiv_ne
  · apply hana.analyticOrderAt_eq_zero.mpr
    rw [mobiusDiskFactor_def]
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hza)) hden

private theorem analyticOrderAt_finiteBlaschkeProd {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (finiteBlaschkeProd u A) z = (A.count z : ℕ∞) := by
  induction A using Multiset.induction_on with
  | empty =>
    have hfun : finiteBlaschkeProd u 0 = fun _ ↦ (u : ℂ) := by
      ext w; exact finiteBlaschkeProd_zero u w
    rw [hfun]
    simp
  | cons a B ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a B)
    have hB : ∀ b ∈ B, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hfun : finiteBlaschkeProd u (a ::ₘ B) = mobiusDiskFactor a * finiteBlaschkeProd u B := by
      ext w; exact finiteBlaschkeProd_cons u a B w
    have hana_a : AnalyticAt ℂ (mobiusDiskFactor a) z :=
      analyticOnNhd_mobiusDiskFactor_closedBall ha z (Metric.ball_subset_closedBall hz)
    have hana_B : AnalyticAt ℂ (finiteBlaschkeProd u B) z :=
      analyticOnNhd_finiteBlaschkeProd_closedBall hB z (Metric.ball_subset_closedBall hz)
    rw [hfun, analyticOrderAt_mul hana_a hana_B, analyticOrderAt_mobiusDiskFactor ha hz, ih hB]
    classical
    rw [Multiset.count_cons]
    split_ifs <;> simp [add_comm]

/-- The zero multiplicity of `finiteBlaschkeProd u A` at `z ∈ Metric.ball 0 1` equals `A.count z`.
-/
theorem analyticOrderNatAt_finiteBlaschkeProd {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderNatAt (finiteBlaschkeProd u A) z = A.count z := by
  rw [analyticOrderNatAt, analyticOrderAt_finiteBlaschkeProd hA hz, ENat.toNat_natCast]

/-! ### Section 4: Jensen's Formula & Zero-Counting Bounds -/

private theorem divisor_closedBall_eq_analyticOrderNatAt {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) (hf0 : f 0 ≠ 0)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) R) :
    MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R) u = (analyticOrderNatAt f u : ℤ) := by
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR
  have h0_ne_top : analyticOrderAt f 0 ≠ ⊤ := by
    rw [(hf 0 h0_mem).analyticOrderAt_eq_zero.mpr hf0]
    exact ENat.zero_ne_top
  have hu_ne_top : analyticOrderAt f u ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall (0 : ℂ) R).isPreconnected
      h0_mem hu h0_ne_top
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, ← Nat.cast_analyticOrderNatAt hu_ne_top]
  simp

/-- Jensen's log-modulus formula on a closed disk `Metric.closedBall 0 R` (`R > 0`) for a
holomorphic function with `f 0 ≠ 0`. -/
theorem jensen_log_modulus_formula {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) (hf0 : f 0 ≠ 0) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
      Real.log ‖f 0‖ +
        ∑ᶠ u ∈ Metric.ball (0 : ℂ) R,
          (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) := by
  have hf_abs : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) |R|) := by rwa [abs_of_pos hR]
  have hj := hf_abs.circleAverage_log_norm hf0
  have h_lhs : Real.circleAverage (fun x ↦ Real.log ‖f x‖) (0 : ℂ) R =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    simp [Real.circleAverage, circleMap]
  rw [h_lhs, abs_of_pos hR, add_comm] at hj
  rw [hj]
  congr 1
  apply finsum_congr
  intro u
  by_cases hub : u ∈ Metric.ball (0 : ℂ) R
  · have huc : u ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hub
    simp [hub, divisor_closedBall_eq_analyticOrderNatAt hR.le hf hf0 huc, div_eq_mul_inv]
  · by_cases huc : u ∈ Metric.closedBall (0 : ℂ) R
    · have hu_norm : ‖u‖ = R := by
        have h1 : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using huc
        have h2 : ¬ ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hub
        linarith
      simp [hub, hu_norm, mul_inv_cancel₀ hR.ne']
    · simp [hub, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huc]

private theorem finsum_multiset_count_mul_eq_sum_map {A : Multiset ℂ} {S : Set ℂ}
    (hAS : ∀ a ∈ A, a ∈ S) (g : ℂ → ℝ) :
    (∑ᶠ u ∈ S, (A.count u : ℝ) * g u) = (A.map g).sum := by
  classical
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    have haS : a ∈ S := hAS a (Multiset.mem_cons_self a B)
    have hBS : ∀ b ∈ B, b ∈ S := fun b hb ↦ hAS b (Multiset.mem_cons_of_mem hb)
    have h_eq : (fun u ↦ ∑ᶠ (_ : u ∈ S), ((a ::ₘ B).count u : ℝ) * g u) =
        fun u ↦ (if u = a then g a else 0) + ∑ᶠ (_ : u ∈ S), (B.count u : ℝ) * g u := by
      ext u
      by_cases huS : u ∈ S
      · simp only [huS, finsum_true, Multiset.count_cons]
        split_ifs with hua
        · subst hua; push_cast; ring
        · push_cast; ring
      · have hua : u ≠ a := fun h ↦ huS (h ▸ haS)
        simp [huS, hua]
    have hsupp1 : (Function.support fun u : ℂ ↦ if u = a then g a else 0).Finite :=
      (Set.finite_singleton a).subset fun u hu ↦ by
        by_contra hne
        exact hu (by simp [Set.mem_singleton_iff.not.mp hne])
    have hsupp2 : (Function.support fun u : ℂ ↦
        ∑ᶠ (_ : u ∈ S), (B.count u : ℝ) * g u).Finite :=
      B.toFinset.finite_toSet.subset fun u hu ↦ by
        by_contra huB
        have hcnt : B.count u = 0 := Multiset.count_eq_zero.mpr (by simpa using huB)
        exact hu (by simp [hcnt])
    rw [h_eq, finsum_add_distrib hsupp1 hsupp2, ih hBS, Multiset.map_cons, Multiset.sum_cons]
    congr 1
    rw [finsum_eq_single (fun u : ℂ ↦ if u = a then g a else 0) a (fun u hu ↦ by simp [hu])]
    simp

/-- Multiset form of Jensen's log-modulus formula when the zeros of `f` in `Metric.ball 0 R`
(counted with multiplicity) are given by `A : Multiset ℂ`. -/
theorem jensen_log_modulus_formula_multiset {f : ℂ → ℂ} {R : ℝ} {A : Multiset ℂ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) (hf0 : f 0 ≠ 0)
    (hA_mem : ∀ a ∈ A, ‖a‖ < R)
    (hA_count : ∀ u ∈ Metric.ball (0 : ℂ) R, analyticOrderNatAt f u = A.count u) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
      Real.log ‖f 0‖ + (A.map fun a ↦ Real.log (R / ‖a‖)).sum := by
  rw [jensen_log_modulus_formula hR hf hf0]
  congr 1
  have hcongr :
      (∑ᶠ u ∈ Metric.ball (0 : ℂ) R, (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖)) =
      (∑ᶠ u ∈ Metric.ball (0 : ℂ) R, (A.count u : ℝ) * Real.log (R / ‖u‖)) := by
    apply finsum_congr; intro u
    by_cases hu : u ∈ Metric.ball (0 : ℂ) R
    · simp [hu, hA_count u hu]
    · simp [hu]
  rw [hcongr]
  exact finsum_multiset_count_mul_eq_sum_map
    (fun a ha ↦ by simpa [Metric.mem_ball, dist_zero_right] using hA_mem a ha)
    (fun a ↦ Real.log (R / ‖a‖))

/-- Jensen's identity for a finite Blaschke product nonvanishing at the origin: the boundary
log-integral vanishes identically, so `log ‖B(0)‖ + ∑_{a ∈ A} log (1 / ‖a‖) = 0`. -/
theorem jensen_log_modulus_formula_finiteBlaschkeProd {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) (h0 : (0 : ℂ) ∉ A) :
    Real.log ‖finiteBlaschkeProd u A 0‖ + (A.map fun a ↦ Real.log (1 / ‖a‖)).sum = 0 := by
  have hf0 : finiteBlaschkeProd u A 0 ≠ 0 := by
    rw [ne_eq, finiteBlaschkeProd_eq_zero_iff hA (Metric.mem_ball_self zero_lt_one)]
    exact h0
  have hj := jensen_log_modulus_formula_multiset zero_lt_one
    (analyticOnNhd_finiteBlaschkeProd_closedBall hA) hf0 hA
    (fun _ hz ↦ analyticOrderNatAt_finiteBlaschkeProd hA hz)
  have hpt : ∀ θ : ℝ,
      Real.log ‖finiteBlaschkeProd u A (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        0 := by
    intro θ
    have hmem : ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    rw [norm_finiteBlaschkeProd_eq_one hA hmem, Real.log_one]
  have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖finiteBlaschkeProd u A (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        0 := by
    rw [intervalIntegral.integral_congr (fun θ _ ↦ hpt θ), intervalIntegral.integral_zero]
  rw [hzero, mul_zero] at hj
  exact hj.symm

/-- Total number of zeros (counted with multiplicity) of `f` in the closed disk
`Metric.closedBall 0 r`. -/
noncomputable def diskZeroCount (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ u ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt f u

/-- Definitional formula for `diskZeroCount`. -/
theorem diskZeroCount_def (f : ℂ → ℂ) (r : ℝ) :
    diskZeroCount f r = ∑ᶠ u ∈ Metric.closedBall (0 : ℂ) r, analyticOrderNatAt f u := by
  rw [diskZeroCount]

private theorem support_analyticOrderNatAt_closedBall_finite {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) (hf0 : f 0 ≠ 0) :
    (Function.support fun u ↦
      ∑ᶠ (_ : u ∈ Metric.closedBall (0 : ℂ) R), analyticOrderNatAt f u).Finite := by
  have hdiv_fin : (MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R)).support.Finite :=
    (MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R)).finiteSupport
      (isCompact_closedBall (0 : ℂ) R)
  refine hdiv_fin.subset fun u hu ↦ ?_
  rw [Function.mem_support] at hu ⊢
  by_cases huc : u ∈ Metric.closedBall (0 : ℂ) R
  · simp only [huc, finsum_true] at hu
    rw [divisor_closedBall_eq_analyticOrderNatAt hR hf hf0 huc]
    exact Nat.cast_ne_zero.mpr hu
  · simp [huc] at hu

/-- Monotonicity of `diskZeroCount` in the radius when `f` is analytic on the larger closed disk
and nonvanishing at `0`. -/
theorem diskZeroCount_mono {f : ℂ → ℂ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) r₂)) (hf0 : f 0 ≠ 0) :
    diskZeroCount f r₁ ≤ diskZeroCount f r₂ := by
  by_cases hr₂ : r₂ < 0
  · have h1 : Metric.closedBall (0 : ℂ) r₁ = ∅ :=
      Metric.closedBall_eq_empty.mpr (lt_of_le_of_lt h hr₂)
    have h2 : Metric.closedBall (0 : ℂ) r₂ = ∅ := Metric.closedBall_eq_empty.mpr hr₂
    simp [diskZeroCount_def, h1, h2]
  · push Not at hr₂
    have hsupp₂ := support_analyticOrderNatAt_closedBall_finite hr₂ hf hf0
    have hsupp₁ : (Function.support fun u ↦
        ∑ᶠ (_ : u ∈ Metric.closedBall (0 : ℂ) r₁), analyticOrderNatAt f u).Finite := by
      refine hsupp₂.subset fun u hu ↦ ?_
      rw [Function.mem_support] at hu ⊢
      by_cases hu₁ : u ∈ Metric.closedBall (0 : ℂ) r₁
      · have hu₂ : u ∈ Metric.closedBall (0 : ℂ) r₂ := Metric.closedBall_subset_closedBall h hu₁
        simp only [hu₁, finsum_true] at hu
        simp [hu₂, hu]
      · simp [hu₁] at hu
    rw [diskZeroCount_def, diskZeroCount_def]
    refine finsum_le_finsum hsupp₁ hsupp₂ fun u ↦ ?_
    by_cases hu₁ : u ∈ Metric.closedBall (0 : ℂ) r₁
    · simp [hu₁, Metric.closedBall_subset_closedBall h hu₁]
    · simp [hu₁]

/-- For a finite Blaschke product whose zeros all lie in `Metric.closedBall 0 r` with `r < 1`,
the zero count in `Metric.closedBall 0 r` equals `A.card`. -/
theorem diskZeroCount_finiteBlaschkeProd {u : Circle} {A : Multiset ℂ} {r : ℝ}
    (hr : r < 1) (hA : ∀ a ∈ A, ‖a‖ ≤ r) :
    diskZeroCount (finiteBlaschkeProd u A) r = A.card := by
  have hA_lt : ∀ a ∈ A, ‖a‖ < 1 := fun a ha ↦ lt_of_le_of_lt (hA a ha) hr
  have hcongr :
      diskZeroCount (finiteBlaschkeProd u A) r =
        ∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, A.count z := by
    rw [diskZeroCount_def]
    apply finsum_congr; intro z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r
    · have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        have : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt this hr
      simp [hz, analyticOrderNatAt_finiteBlaschkeProd hA_lt hz_ball]
    · simp [hz]
  rw [hcongr]
  have hreal : ((∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, A.count z : ℕ) : ℝ) = (A.card : ℝ) := by
    have hsupp : (Function.support fun z : ℂ ↦
        ∑ᶠ (_ : z ∈ Metric.closedBall (0 : ℂ) r), A.count z).Finite := by
      classical
      refine A.toFinset.finite_toSet.subset fun z hz ↦ ?_
      by_contra hzA
      have hcnt : A.count z = 0 := Multiset.count_eq_zero.mpr (by simpa using hzA)
      exact hz (by simp [hcnt])
    have hmap := map_finsum (Nat.castAddMonoidHom ℝ) hsupp
    change ((∑ᶠ z ∈ Metric.closedBall (0 : ℂ) r, A.count z : ℕ) : ℝ) = _ at hmap
    rw [hmap]
    have hpt : (fun z ↦ (Nat.castAddMonoidHom ℝ)
        (∑ᶠ (_ : z ∈ Metric.closedBall (0 : ℂ) r), A.count z)) =
        fun z ↦ ∑ᶠ (_ : z ∈ Metric.closedBall (0 : ℂ) r), (A.count z : ℝ) * (1 : ℝ) := by
      ext z
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r <;> simp [hz]
    rw [hpt, finsum_multiset_count_mul_eq_sum_map
      (fun a ha ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hA a ha)
      (fun _ ↦ (1 : ℝ))]
    simp
  exact Nat.cast_injective hreal

/-- Jensen's zero-counting inequality on concentric disks `0 < r < R` for any boundary majorant
`M` (with no restriction `1 ≤ M`: positivity `0 < M` is deduced automatically from `f 0 ≠ 0` and
the maximum modulus principle). -/
theorem jensen_zeroCount_le {f : ℂ → ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R)) (hf0 : f 0 ≠ 0)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) :
    (diskZeroCount f r : ℝ) ≤ Real.log (M / ‖f 0‖) / Real.log (R / r) := by
  have hR : 0 < R := lt_trans hr hrR
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
    ⟨hf.differentiableOn.mono Metric.ball_subset_closedBall, by
      rw [closure_ball (0 : ℂ) hR.ne']; exact hf.continuousOn⟩
  have hf0_le_M : ‖f 0‖ ≤ M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_cl
      (fun z hz ↦ hM z (Metric.frontier_ball_subset_sphere hz))
      (by rw [closure_ball (0 : ℂ) hR.ne']; exact Metric.mem_closedBall_self hR.le)
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hf0) hf0_le_M
  let c : ℂ := ((M⁻¹ : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')
  let g : ℂ → ℂ := c • f
  have hg_ana : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) |R|) := by
    rw [abs_of_pos hR]; exact analyticOnNhd_const.mul hf
  have hg0 : g 0 ≠ 0 := by
    simp only [g, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hc_ne hf0
  have hg_bound : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, ‖g z‖ ≤ 1 := by
    intro z hz
    rw [abs_of_pos hR] at hz
    simp only [g, c, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
    calc
      M⁻¹ * ‖f z‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hM z hz) (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hsum := hg_ana.sum_divisor_le (r := r) (R := R) (M := 1)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR]) le_rfl hg0 hg_bound
  have hdiv_eq : MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) r) =
      MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) r) :=
    MeromorphicOn.divisor_const_smul hc_ne
  have hfr_ana : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) r) :=
    hf.mono (Metric.closedBall_subset_closedBall hrR.le)
  have hsupp_nat := support_analyticOrderNatAt_closedBall_finite hr.le hfr_ana hf0
  have hcast_eq :
      ((∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) |r|) u : ℤ) : ℝ) =
        (diskZeroCount f r : ℝ) := by
    rw [abs_of_pos hr, hdiv_eq, diskZeroCount_def]
    have hpt : (fun u ↦ MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) r) u) =
        fun u ↦ (Nat.castAddMonoidHom ℤ)
          (∑ᶠ (_ : u ∈ Metric.closedBall (0 : ℂ) r), analyticOrderNatAt f u) := by
      ext u
      by_cases hu : u ∈ Metric.closedBall (0 : ℂ) r
      · simp [hu, divisor_closedBall_eq_analyticOrderNatAt hr.le hfr_ana hf0 hu]
      · simp [hu, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    have hmap := map_finsum (Nat.castAddMonoidHom ℤ) hsupp_nat
    rw [hpt, ← hmap]
    simp
  have hlog_eq : Real.log (1 / ‖g 0‖) = Real.log (M / ‖f 0‖) := by
    congr 1
    simp only [g, c, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
    field_simp [hM_pos.ne', (norm_pos_iff.mpr hf0).ne']
  rw [hcast_eq, hlog_eq] at hsum
  exact hsum

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

/-- Non-vacuity witness for `mobiusDiskFactor`: for `a = 1 / 2`, `mobiusDiskFactor (1 / 2)` is a
non-trivial involutive bijection on the unit disk swapping `0` with `1 / 2` and `1` with `-1`. -/
theorem mobiusDiskFactor_half_witness :
    Set.BijOn (mobiusDiskFactor (1 / 2 : ℂ)) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        mobiusDiskFactor (1 / 2 : ℂ) (mobiusDiskFactor (1 / 2 : ℂ) z) = z) ∧
      mobiusDiskFactor (1 / 2 : ℂ) 0 = (1 / 2 : ℂ) ∧
      mobiusDiskFactor (1 / 2 : ℂ) (1 / 2 : ℂ) = 0 ∧
      mobiusDiskFactor (1 / 2 : ℂ) 1 = -1 ∧
      mobiusDiskFactor (1 / 2 : ℂ) (-1) = 1 := by
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by simp only [norm_div, norm_one, norm_ofNat]; norm_num
  refine ⟨bijOn_mobiusDiskFactor_ball ha, fun z hz ↦
    mobiusDiskFactor_involutive ha (by simpa [Metric.mem_closedBall, dist_zero_right] using hz),
    mobiusDiskFactor_zero_right _, mobiusDiskFactor_self _, ?_, ?_⟩
  · rw [mobiusDiskFactor_def]; simp only [map_div₀, map_one, map_ofNat]; norm_num
  · rw [mobiusDiskFactor_def]; simp only [map_div₀, map_one, map_ofNat]; norm_num

/-- Sharpness witness for the Schwarz–Pick inequality: `z ↦ z ^ 2` gives strict inequality at `0`,
while `mobiusDiskFactor (1 / 2)` achieves exact equality at every point of the open unit disk. -/
theorem schwarz_pick_strict_and_equality_witness :
    (DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
        ‖deriv (fun z : ℂ ↦ z ^ 2) 0‖ / (1 - ‖(0 : ℂ) ^ 2‖ ^ 2) <
          1 / (1 - ‖(0 : ℂ)‖ ^ 2)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv (mobiusDiskFactor (1 / 2 : ℂ)) z‖ /
            (1 - ‖mobiusDiskFactor (1 / 2 : ℂ) z‖ ^ 2) =
          1 / (1 - ‖z‖ ^ 2)) := by
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by simp only [norm_div, norm_one, norm_ofNat]; norm_num
  refine ⟨⟨(differentiable_pow 2).differentiableOn, ?_, ?_⟩, ?_⟩
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    simp only [Metric.mem_ball, dist_zero_right, norm_pow]
    nlinarith [norm_nonneg z]
  · have hderiv0 : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
      rw [(hasDerivAt_pow 2 (0 : ℂ)).deriv]
      simp
    rw [hderiv0]; norm_num
  · intro z hz
    refine (schwarz_pick_deriv_eq_iff (differentiableOn_mobiusDiskFactor_ball ha)
      (mapsTo_mobiusDiskFactor_ball ha) hz).mpr ⟨1, (1 / 2 : ℂ), ha, fun _ _ ↦ by simp⟩

/-- Non-vacuity and sub-unit majorant witness for `jensen_zeroCount_le`: for
`f z = (1 / 4) * (z - 1 / 2)`, `r = 1 / 2`, `R = 1`, and `M = 3 / 8 < 1`, we have
`diskZeroCount f (1 / 2) = 1` and the Jensen bound holds with `M < 1`. -/
theorem jensen_zeroCount_witness_sub_one :
    let f : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * (z - 1 / 2)
    ((3 / 8 : ℝ) < 1) ∧
      diskZeroCount f (1 / 2) = 1 ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ 3 / 8) ∧
      (diskZeroCount f (1 / 2) : ℝ) ≤
        Real.log ((3 / 8 : ℝ) / ‖f 0‖) / Real.log ((1 : ℝ) / (1 / 2)) := by
  intro f
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ 3 / 8 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have htri : ‖z - (1 / 2 : ℂ)‖ ≤ 3 / 2 := by
      calc
        ‖z - (1 / 2 : ℂ)‖ ≤ ‖z‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le z (1 / 2 : ℂ)
        _ = 1 + 1 / 2 := by rw [hz1]; simp only [norm_div, norm_one, norm_ofNat]
        _ = 3 / 2 := by norm_num
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by simp only [norm_div, norm_one, norm_ofNat]
    simp only [f, norm_mul, hq]; linarith
  have hf_ana : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)
  have hf0 : f 0 ≠ 0 := by simp only [f]; norm_num
  have hcount : diskZeroCount f (1 / 2) = 1 := by
    have horder : ∀ z : ℂ, analyticOrderNatAt f z = if z = (1 / 2 : ℂ) then 1 else 0 := by
      intro z
      have hconst_ana : AnalyticAt ℂ (fun _ : ℂ ↦ (1 / 4 : ℂ)) z := analyticAt_const
      have hlin_ana : AnalyticAt ℂ (fun w : ℂ ↦ w - (1 / 2 : ℂ)) z :=
        analyticAt_id.sub analyticAt_const
      have hconst_ord : analyticOrderAt (fun _ : ℂ ↦ (1 / 4 : ℂ)) z = 0 :=
        hconst_ana.analyticOrderAt_eq_zero.mpr (by norm_num)
      have hf_eq : f = (fun _ : ℂ ↦ (1 / 4 : ℂ)) * (fun w : ℂ ↦ w - (1 / 2 : ℂ)) := rfl
      rw [analyticOrderNatAt, hf_eq, analyticOrderAt_mul hconst_ana hlin_ana, hconst_ord, zero_add]
      split_ifs with hz
      · subst hz; rw [analyticOrderAt_id_sub_const_self]; rfl
      · rw [analyticOrderAt_id_sub_const_of_ne hz]; rfl
    have hmem_half : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_div, norm_one, norm_ofNat]; norm_num
    rw [diskZeroCount_def,
      finsum_eq_single (fun u : ℂ ↦ ∑ᶠ (_ : u ∈ Metric.closedBall (0 : ℂ) (1 / 2)),
        analyticOrderNatAt f u) (1 / 2 : ℂ)]
    · simp only [hmem_half, finsum_true, horder, ↓reduceIte]
    · intro z hz
      by_cases hzm : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)
      · simp only [hzm, finsum_true, horder, hz, ↓reduceIte]
      · simp only [hzm, finsum_false]
  refine ⟨by norm_num, hcount, hbound, ?_⟩
  exact jensen_zeroCount_le (by norm_num) (by norm_num) hf_ana hf0 hbound

end Complex.GrowthToolkit
