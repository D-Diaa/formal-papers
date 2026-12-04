module

public import TauCeti.Analysis.Complex.UnitDisc.Cokernel
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.UnitDisc.AdjointBoundary
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Green
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Unit-Disc Cauchy–Riemann Adjoint Pairings and Rational Fixed-Point Residues

This module bridges the Fredholm adjoint pairing for the Cauchy–Riemann operator on the unit
disc (`TauCeti.unitDiscCauchyRiemannData`, `TauCeti.unitDiscAdjointPairing`,
`TauCeti.unitDiscCauchyRiemannRange`) with meromorphic contour residues
(`TauCeti.Contour.residue`) and fixed-point holomorphic index theory for holomorphic and rational
self-maps of the unit disc. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Analysis.DiscResidueTorusFourInterop.holomorphicDiscData`: embeds any `C²` function on
  the closed unit disc into `TauCeti.unitDiscCauchyRiemannData`.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.unitDiscAdjointPairing_holomorphicEval` and
  `PaperLib.Analysis.DiscResidueTorusFourInterop.unitDiscAdjointPairing_holomorphic_eq_residue`:
  evaluates the adjoint pairing against any holomorphic disc datum via Green's formula and Cauchy's
  integral formula, identifying it with `π * (residue (fun z ↦ z⁻¹ * (v z * F z)) 0).re`.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.unitDiscAdjointPairing_holomorphicOrthog`: any
  holomorphic disc datum vanishing at the origin is orthogonal to the entire adjoint kernel for
  every winding index `k : ℤ`, hence lies in `TauCeti.unitDiscCauchyRiemannRange k`.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.residue_analyticPerturbation_invariant`: adding
  an analytic perturbation near a point leaves `TauCeti.Contour.residue` invariant.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.fixedPointResidue_eval` and
  `PaperLib.Analysis.DiscResidueTorusFourInterop.rationalFixedPoint_multiplierResidue_simp`:
  computes the holomorphic fixed-point index residue
  `residue (fun z ↦ (z - f z)⁻¹) z₀ = (1 - deriv f z₀)⁻¹` and its explicit rational-function
  quotient formula.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.unitDiscHolomorphic_fixedPointResidue_re_ge_half`
  and `unitDiscHolomorphic_fixedPointResidue_re_gt_half_of_not_injOn`: via Schwarz–Pick derivative
  bounds, every disc-preserving holomorphic map with non-unit multiplier at an interior fixed
  point has residue real part at least `1 / 2`, and strictly greater than `1 / 2` whenever the
  map is non-injective on the unit disc.
* `PaperLib.Analysis.DiscResidueTorusFourInterop.unitDiscRational_fixedPoint_discData_orthog`:
  links the fixed-point discrepancy `z ↦ z - p(z)/q(z)` to `unitDiscCauchyRiemannRange` and
  provides the corresponding fixed-point residue lower bound.

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics,
  Springer New York, 1978, DOI: `10.1007/978-1-4612-6313-5`.
* Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill Book Company, 1987,
  ISBN: `0-07-100276-6`.
* Alan F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*,
  Graduate Texts in Mathematics 132, Springer-Verlag, New York, 1991,
  DOI: `10.1007/978-1-4612-4422-6`.
* Christian Pommerenke, *Boundary Behaviour of Conformal Maps*, Grundlehren der mathematischen
  Wissenschaften, Springer Berlin Heidelberg, 1992, DOI: `10.1007/978-3-662-02770-7`.
* John Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, ISBN: `978-0-691-12488-9`.
-/

public section

namespace PaperLib.Analysis.DiscResidueTorusFourInterop

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Section 1: Unit-disc Cauchy–Riemann holomorphic data and Green–residue evaluation -/

/-- Embeds a `C²` function on the closed unit disc into `TauCeti.unitDiscCauchyRiemannData`. -/
noncomputable def holomorphicDiscData (F : ℂ → ℂ)
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z) :
    TauCeti.unitDiscCauchyRiemannData :=
  ⟨(closedBall (0 : ℂ) 1).domRestrict F,
    TauCeti.mem_unitDiscCauchyRiemannData_iff.mpr ⟨F, hF, rfl⟩⟩

/-- Unapplied definitional equation for `holomorphicDiscData`. -/
theorem holomorphicDiscData_def (F : ℂ → ℂ)
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z) :
    (holomorphicDiscData F hF : closedBall (0 : ℂ) 1 → ℂ) =
      (closedBall (0 : ℂ) 1).domRestrict F := by
  rfl

/-- Evaluation of `holomorphicDiscData` at a point of the closed unit disc. -/
@[simp]
theorem holomorphicDiscData_apply (F : ℂ → ℂ)
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z) (z : closedBall (0 : ℂ) 1) :
    (holomorphicDiscData F hF : closedBall (0 : ℂ) 1 → ℂ) z = F z := by
  rfl

private lemma contDiffAt_starRingEnd (z : ℂ) : ContDiffAt ℝ 1 (starRingEnd ℂ) z := by
  have h : (starRingEnd ℂ : ℂ → ℂ) = fun w ↦ Complex.conjCLE w := rfl
  rw [h]
  exact (Complex.conjCLE.contDiff (n := 1)).contDiffAt

private lemma conjWirtingerDeriv_conj_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (starRingEnd ℂ) z 1 = 1 := by
  have hf : fderiv ℝ (starRingEnd ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    have h : (starRingEnd ℂ : ℂ → ℂ) = fun w ↦ Complex.conjCLE w := rfl
    rw [h]
    exact Complex.conjCLE.hasFDerivAt.fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, hf]
  change (2 : ℂ)⁻¹ • (Complex.conjCLE 1 + I • Complex.conjCLE (I • (1 : ℂ))) = 1
  simp only [Complex.conjCLE_apply, smul_eq_mul, mul_one, map_one, conj_I, mul_neg, I_mul_I,
    neg_neg]
  ring

private lemma conjWirtingerDeriv_conj_mul_holomorphic {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ starRingEnd ℂ w * F w) z 1 = F z := by
  have hconj : DifferentiableAt ℝ (starRingEnd ℂ) z :=
    (contDiffAt_starRingEnd z).differentiableAt one_ne_zero
  have hFR : DifferentiableAt ℝ F z := hF.restrictScalars ℝ
  have hmul := TauCeti.conjWirtingerDeriv_fun_mul hconj hFR
  have happ := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hmul
  simp only [add_apply, smul_apply, smul_eq_mul,
    hF.conjWirtingerDeriv_eq_zero, zero_apply, mul_zero, zero_add,
    conjWirtingerDeriv_conj_apply_one, mul_one] at happ
  exact happ

private lemma integral_ball_mul_holomorphic_eq {v F : ℂ → ℂ}
    (hv : DiffContOnCl ℂ v (ball (0 : ℂ) 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    (∫ z in ball (0 : ℂ) 1, (v z * F z).re) = Real.pi * (v 0 * F 0).re := by
  let ξ : ℂ → ℂ := fun w ↦ starRingEnd ℂ w * F w
  have hξ : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 ξ z := fun z hz ↦
    (contDiffAt_starRingEnd z).mul ((hF z hz).of_le (by norm_num))
  have hF_diff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ F z := fun z hz ↦
    hFholo.differentiableAt (isOpen_ball.mem_nhds hz)
  have hEqBall : EqOn (fun z ↦ v z * F z) (fun z ↦ v z • TauCeti.conjWirtingerDeriv ξ z 1)
      (ball (0 : ℂ) 1) := by
    intro z hz
    simp only [smul_eq_mul, ξ, conjWirtingerDeriv_conj_mul_holomorphic (hF_diff z hz)]
  have hint_ξ : IntegrableOn (fun z ↦ v z • TauCeti.conjWirtingerDeriv ξ z 1)
      (ball (0 : ℂ) 1) :=
    TauCeti.integrableOn_ball_smul_conjWirtingerDeriv
      (by simpa [closure_ball (0 : ℂ) one_ne_zero] using hv.continuousOn) hξ
  have hint : IntegrableOn (fun z ↦ v z * F z) (ball (0 : ℂ) 1) :=
    hint_ξ.congr_fun (fun z hz ↦ (hEqBall hz).symm) measurableSet_ball
  have hre : (∫ z in ball (0 : ℂ) 1, (v z * F z).re) =
      (∫ z in ball (0 : ℂ) 1, v z * F z).re := by
    simpa using integral_re hint
  rw [hre, setIntegral_congr_fun measurableSet_ball hEqBall,
    TauCeti.integral_ball_smul_conjWirtingerDeriv_eq_circleIntegral_of_diffContOnCl
      zero_lt_one hv hξ]
  have hEqSphere : EqOn (fun z ↦ v z • ξ z) (fun z ↦ (z - 0)⁻¹ • (v z * F z))
      (sphere (0 : ℂ) 1) := by
    intro z hz
    have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    have hmul_conj : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hconj_eq : starRingEnd ℂ z = z⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul_conj
    simp only [ξ, smul_eq_mul, sub_zero, hconj_eq]
    ring
  rw [circleIntegral.integral_congr zero_le_one hEqSphere]
  have hF_cont : ContinuousOn F (closure (ball (0 : ℂ) 1)) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt
  have hvF : DiffContOnCl ℂ (fun z ↦ v z * F z) (ball (0 : ℂ) 1) :=
    ⟨hv.differentiableOn.mul hFholo, hv.continuousOn.mul hF_cont⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  rw [hvF.circleIntegral_sub_inv_smul h0]
  have hsimp : (2 * I)⁻¹ • ((2 * Real.pi * I : ℂ) • (v 0 * F 0)) =
      (Real.pi : ℂ) * (v 0 * F 0) := by
    simp only [smul_eq_mul]
    have hI : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    field_simp [hI]
  rw [hsimp, Complex.re_ofReal_mul]

/-- Green–Cauchy evaluation of `TauCeti.unitDiscAdjointPairing` against a holomorphic datum:
the area pairing equals `π * (g 0 * F 0).re`. -/
theorem unitDiscAdjointPairing_holomorphicEval (k : ℤ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (g : TauCeti.unitDiscAdjointKernel k) :
    TauCeti.unitDiscAdjointPairing k (holomorphicDiscData F hF) g =
      Real.pi * ((g : closedBall (0 : ℂ) 1 → ℂ)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ * F 0).re := by
  obtain ⟨v, hv, _, hv_eq⟩ := TauCeti.mem_unitDiscAdjointKernel_iff.mp g.2
  rw [TauCeti.unitDiscAdjointPairing_apply_of_domRestrict_eq
    (holomorphicDiscData_def F hF).symm hv_eq]
  rw [integral_ball_mul_holomorphic_eq hv hF hFholo]
  have hv0 : v 0 = (g : closedBall (0 : ℂ) 1 → ℂ)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
    simpa [Set.domRestrict_apply] using
      congrFun hv_eq ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [hv0]

/-- Residue representation of `TauCeti.unitDiscAdjointPairing` on holomorphic disc data:
for any `DiffContOnCl ℂ` extension `v` of `g`, the pairing equals
`π * (TauCeti.Contour.residue (fun z ↦ z⁻¹ * (v z * F z)) 0).re`. -/
theorem unitDiscAdjointPairing_holomorphic_eq_residue (k : ℤ) {F v : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (g : TauCeti.unitDiscAdjointKernel k)
    (hv : DiffContOnCl ℂ v (ball (0 : ℂ) 1))
    (hv_eq : (closedBall (0 : ℂ) 1).domRestrict v = g) :
    TauCeti.unitDiscAdjointPairing k (holomorphicDiscData F hF) g =
      Real.pi * (TauCeti.Contour.residue (fun z ↦ z⁻¹ * (v z * F z)) 0).re := by
  rw [unitDiscAdjointPairing_holomorphicEval k hF hFholo g]
  have hv0 : v 0 = (g : closedBall (0 : ℂ) 1 → ℂ)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
    simpa [Set.domRestrict_apply] using
      congrFun hv_eq ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hvF_ana : AnalyticAt ℂ (fun z ↦ v z * F z) 0 :=
    (hv.differentiableOn.mul hFholo).analyticAt (isOpen_ball.mem_nhds h0)
  have hres : TauCeti.Contour.residue (fun z ↦ z⁻¹ * (v z * F z)) 0 = v 0 * F 0 := by
    have hfun : (fun z : ℂ ↦ z⁻¹ * (v z * F z)) =
        fun z ↦ (v z * F z) / (z - 0) ^ (0 + 1) := by
      ext z
      simp [div_eq_inv_mul]
    rw [hfun, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hvF_ana 0]
    simp
  rw [hres, hv0]

/-- Any `C²` holomorphic datum on the unit disc vanishing at the origin is orthogonal to the
entire adjoint kernel `TauCeti.unitDiscAdjointKernel k` for every integer winding index `k`. -/
theorem unitDiscAdjointPairing_holomorphicOrthog (k : ℤ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hF0 : F 0 = 0)
    (g : TauCeti.unitDiscAdjointKernel k) :
    TauCeti.unitDiscAdjointPairing k (holomorphicDiscData F hF) g = 0 := by
  rw [unitDiscAdjointPairing_holomorphicEval k hF hFholo g, hF0]
  simp

/-- Any `C²` holomorphic datum on the unit disc vanishing at the origin belongs to the
Cauchy–Riemann range `TauCeti.unitDiscCauchyRiemannRange k` for every winding index `k`. -/
theorem holomorphicDiscData_mem_unitDiscCauchyRiemannRange_of_apply_zero (k : ℤ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hF0 : F 0 = 0) :
    holomorphicDiscData F hF ∈ TauCeti.unitDiscCauchyRiemannRange k := by
  rw [← TauCeti.ker_unitDiscAdjointPairing, LinearMap.mem_ker]
  ext g
  exact unitDiscAdjointPairing_holomorphicOrthog k hF hFholo hF0 g

/-- Subtracting a `C²` holomorphic datum vanishing at the origin does not change the
unit-disc adjoint pairing. -/
theorem unitDiscAdjointPairing_sub_holomorphic_zero_eq (k : ℤ)
    (d : TauCeti.unitDiscCauchyRiemannData) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hF0 : F 0 = 0)
    (g : TauCeti.unitDiscAdjointKernel k) :
    TauCeti.unitDiscAdjointPairing k (d - holomorphicDiscData F hF) g =
      TauCeti.unitDiscAdjointPairing k d g := by
  rw [map_sub, LinearMap.sub_apply,
    unitDiscAdjointPairing_holomorphicOrthog k hF hFholo hF0 g, sub_zero]

/-- Adding a `C²` holomorphic datum vanishing at the origin does not change the
unit-disc adjoint pairing. -/
theorem unitDiscAdjointPairing_add_holomorphic_zero_eq (k : ℤ)
    (d : TauCeti.unitDiscCauchyRiemannData) {F : ℂ → ℂ}
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z)
    (hFholo : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hF0 : F 0 = 0)
    (g : TauCeti.unitDiscAdjointKernel k) :
    TauCeti.unitDiscAdjointPairing k (d + holomorphicDiscData F hF) g =
      TauCeti.unitDiscAdjointPairing k d g := by
  rw [map_add, LinearMap.add_apply,
    unitDiscAdjointPairing_holomorphicOrthog k hF hFholo hF0 g, add_zero]

/-- Adding an arbitrary holomorphic function `H` to a `C³` potential `u` leaves the
Cauchy–Riemann adjoint pairing of `∂u/∂z̄` invariant. -/
theorem unitDiscAdjointPairing_conjWirtingerDeriv_add_holomorphic (k : ℤ) {u H : ℂ → ℂ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 3 u z)
    (hH : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 3 H z)
    (hHholo : DifferentiableOn ℂ H (ball (0 : ℂ) 1))
    (g : TauCeti.unitDiscAdjointKernel k) :
    TauCeti.unitDiscAdjointPairing k
      (holomorphicDiscData (fun z ↦ TauCeti.conjWirtingerDeriv (u + H) z 1)
        (fun z hz ↦ ((hu z hz).add (hH z hz)).conjWirtingerDeriv_apply (by norm_num) 1)) g =
    TauCeti.unitDiscAdjointPairing k
      (holomorphicDiscData (fun z ↦ TauCeti.conjWirtingerDeriv u z 1)
        (fun z hz ↦ (hu z hz).conjWirtingerDeriv_apply (by norm_num) 1)) g := by
  obtain ⟨v, _, _, hv_eq⟩ := TauCeti.mem_unitDiscAdjointKernel_iff.mp g.2
  rw [TauCeti.unitDiscAdjointPairing_apply_of_domRestrict_eq
      (holomorphicDiscData_def _ _).symm hv_eq,
    TauCeti.unitDiscAdjointPairing_apply_of_domRestrict_eq
      (holomorphicDiscData_def _ _).symm hv_eq]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hz_cl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have huR : DifferentiableAt ℝ u z := (hu z hz_cl).differentiableAt (by norm_num)
  have hHR : DifferentiableAt ℝ H z := (hH z hz_cl).differentiableAt (by norm_num)
  have hHC : DifferentiableAt ℂ H z := hHholo.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [TauCeti.conjWirtingerDeriv_add huR hHR, add_apply,
    hHC.conjWirtingerDeriv_eq_zero, zero_apply, add_zero]

/-! ### Section 2: Analytic perturbation invariance and fixed-point holomorphic-index residues -/

/-- Adding an analytic perturbation near `z₀` leaves `TauCeti.Contour.residue` invariant. -/
theorem residue_analyticPerturbation_invariant {f g h : ℂ → ℂ} {z₀ : ℂ}
    (hg : MeromorphicAt g z₀) (hh : AnalyticAt ℂ h z₀)
    (hfg : f =ᶠ[𝓝[≠] z₀] fun z ↦ g z + h z) :
    TauCeti.Contour.residue f z₀ = TauCeti.Contour.residue g z₀ := by
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg]
  change TauCeti.Contour.residue (g + h) z₀ = TauCeti.Contour.residue g z₀
  rw [TauCeti.Contour.residue_add hg hh.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hh, add_zero]

/-- Adding an analytic function at `z₀` does not change the residue at `z₀`. -/
theorem residue_add_analyticAt {g h : ℂ → ℂ} {z₀ : ℂ}
    (hg : MeromorphicAt g z₀) (hh : AnalyticAt ℂ h z₀) :
    TauCeti.Contour.residue (fun z ↦ g z + h z) z₀ = TauCeti.Contour.residue g z₀ :=
  residue_analyticPerturbation_invariant hg hh EventuallyEq.rfl

/-- Subtracting an analytic function at `z₀` does not change the residue at `z₀`. -/
theorem residue_sub_analyticAt {g h : ℂ → ℂ} {z₀ : ℂ}
    (hg : MeromorphicAt g z₀) (hh : AnalyticAt ℂ h z₀) :
    TauCeti.Contour.residue (fun z ↦ g z - h z) z₀ = TauCeti.Contour.residue g z₀ := by
  have hneg : AnalyticAt ℂ (fun z ↦ -h z) z₀ := hh.neg
  have hfg : (fun z ↦ g z - h z) =ᶠ[𝓝[≠] z₀] fun z ↦ g z + (-h z) :=
    Eventually.of_forall fun z ↦ sub_eq_add_neg (g z) (h z)
  exact residue_analyticPerturbation_invariant hg hneg hfg

/-- The holomorphic fixed-point index residue at a simple fixed point `f z₀ = z₀` with
multiplier `deriv f z₀ ≠ 1` equals `(1 - deriv f z₀)⁻¹`. -/
theorem fixedPointResidue_eval {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : f z₀ = z₀) (hmult : deriv f z₀ ≠ 1) :
    TauCeti.Contour.residue (fun z ↦ (z - f z)⁻¹) z₀ = (1 - deriv f z₀)⁻¹ := by
  have hsub_ana : AnalyticAt ℂ (fun z ↦ z - f z) z₀ := analyticAt_id.sub hf
  have hmero : MeromorphicAt (fun z ↦ (z - f z)⁻¹) z₀ := hsub_ana.meromorphicAt.inv
  have hslope : Tendsto (fun z ↦ (z - z₀)⁻¹ * (f z - f z₀)) (𝓝[≠] z₀) (𝓝 (deriv f z₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hf.differentiableAt.hasDerivAt).congr fun z ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  have hdenom : Tendsto (fun z ↦ 1 - (z - z₀)⁻¹ * (f z - f z₀)) (𝓝[≠] z₀)
      (𝓝 (1 - deriv f z₀)) := tendsto_const_nhds.sub hslope
  have hne : (1 : ℂ) - deriv f z₀ ≠ 0 := sub_ne_zero.mpr hmult.symm
  have hinv : Tendsto (fun z ↦ (1 - (z - z₀)⁻¹ * (f z - f z₀))⁻¹) (𝓝[≠] z₀)
      (𝓝 (1 - deriv f z₀)⁻¹) := hdenom.inv₀ hne
  have hlim : Tendsto (fun z ↦ (z - z₀) * (z - f z)⁻¹) (𝓝[≠] z₀)
      (𝓝 (1 - deriv f z₀)⁻¹) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    have halg : 1 - (z - z₀)⁻¹ * (f z - f z₀) = (z - z₀)⁻¹ * (z - f z) := by
      rw [hfix]
      field_simp [hzne]
      ring
    rw [halg, mul_inv, inv_inv]
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim

/-- Perturbing an analytic map `f` by a second-order analytic term `(z - z₀) ^ 2 * ψ z`
preserves its holomorphic fixed-point index residue at `z₀`. -/
theorem fixedPointResidue_orderTwoPerturbation_invariant {f ψ : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hψ : AnalyticAt ℂ ψ z₀)
    (hfix : f z₀ = z₀) (hmult : deriv f z₀ ≠ 1) :
    TauCeti.Contour.residue (fun z ↦ (z - (f z + (z - z₀) ^ 2 * ψ z))⁻¹) z₀ =
      TauCeti.Contour.residue (fun z ↦ (z - f z)⁻¹) z₀ := by
  let g : ℂ → ℂ := fun z ↦ f z + (z - z₀) ^ 2 * ψ z
  have hg_ana : AnalyticAt ℂ g z₀ :=
    hf.add (((analyticAt_id.sub analyticAt_const).pow 2).mul hψ)
  have hg_fix : g z₀ = z₀ := by simp [g, hfix]
  have hquad_deriv : HasDerivAt (fun z ↦ (z - z₀) ^ 2) 0 z₀ := by
    have h1 : HasDerivAt (fun z ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    simpa [pow_one] using h1.fun_pow 2
  have hpert_deriv : HasDerivAt (fun z ↦ (z - z₀) ^ 2 * ψ z) 0 z₀ := by
    simpa using hquad_deriv.fun_mul hψ.differentiableAt.hasDerivAt
  have hg_deriv : deriv g z₀ = deriv f z₀ := by
    have hd : HasDerivAt g (deriv f z₀ + 0) z₀ :=
      hf.differentiableAt.hasDerivAt.add hpert_deriv
    simpa [add_zero] using hd.deriv
  rw [fixedPointResidue_eval hg_ana hg_fix (by simpa [hg_deriv] using hmult),
    fixedPointResidue_eval hf hfix hmult, hg_deriv]

/-- Quotient-rule derivative formula for a rational function `p / q` away from zeros of `q`. -/
theorem deriv_rational_eq (p q : Polynomial ℂ) {z₀ : ℂ} (hq : q.eval z₀ ≠ 0) :
    deriv (fun z ↦ p.eval z / q.eval z) z₀ =
      (p.derivative.eval z₀ * q.eval z₀ - p.eval z₀ * q.derivative.eval z₀) /
        q.eval z₀ ^ 2 :=
  ((p.hasDerivAt z₀).div (q.hasDerivAt z₀) hq).deriv

private lemma analyticAt_polynomial_eval (p : Polynomial ℂ) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ p.eval z) z₀ := by
  have hd : DifferentiableOn ℂ (fun z ↦ p.eval z) Set.univ := fun z _ ↦
    (p.hasDerivAt z).differentiableAt.differentiableWithinAt
  exact hd.analyticAt Filter.univ_mem

/-- Closed-form fixed-point multiplier residue for a rational function `p / q` at a simple
fixed point `p(z₀) / q(z₀) = z₀`. -/
theorem rationalFixedPoint_multiplierResidue_simp (p q : Polynomial ℂ) {z₀ : ℂ}
    (hq : q.eval z₀ ≠ 0) (hfix : p.eval z₀ / q.eval z₀ = z₀)
    (hmult :
      (p.derivative.eval z₀ * q.eval z₀ - p.eval z₀ * q.derivative.eval z₀) /
        q.eval z₀ ^ 2 ≠ 1) :
    TauCeti.Contour.residue (fun z ↦ (z - p.eval z / q.eval z)⁻¹) z₀ =
      (1 - (p.derivative.eval z₀ * q.eval z₀ - p.eval z₀ * q.derivative.eval z₀) /
        q.eval z₀ ^ 2)⁻¹ := by
  have hana : AnalyticAt ℂ (fun z ↦ p.eval z / q.eval z) z₀ :=
    (analyticAt_polynomial_eval p z₀).div (analyticAt_polynomial_eval q z₀) hq
  have hd : deriv (fun z ↦ p.eval z / q.eval z) z₀ =
      (p.derivative.eval z₀ * q.eval z₀ - p.eval z₀ * q.derivative.eval z₀) /
        q.eval z₀ ^ 2 := deriv_rational_eq p q hq
  rw [fixedPointResidue_eval hana hfix (by simpa [hd] using hmult), hd]

/-! ### Section 3: Schwarz–Pick multiplier bounds and half-plane residue inequalities -/

private lemma re_one_sub_inv_sub_half {μ : ℂ} (hμ : μ ≠ 1) :
    ((1 - μ)⁻¹).re - 1 / 2 = (1 - ‖μ‖ ^ 2) / (2 * ‖1 - μ‖ ^ 2) := by
  have hne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hpos : (0 : ℝ) < ‖(1 : ℂ) - μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hnorm_sub : ‖(1 : ℂ) - μ‖ ^ 2 = (1 - μ.re) ^ 2 + μ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hnorm_μ : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h2ne : 2 * ‖(1 : ℂ) - μ‖ ^ 2 ≠ 0 := by positivity
  have h1ne : ‖(1 : ℂ) - μ‖ ^ 2 ≠ 0 := ne_of_gt hpos
  simp only [Complex.sub_re, Complex.one_re]
  field_simp [h1ne, h2ne]
  rw [hnorm_sub, hnorm_μ]
  ring

/-- For `μ ≠ 1`, the Cayley-type inequality `1 / 2 ≤ ((1 - μ)⁻¹).re` holds if and only if
`‖μ‖ ≤ 1`. -/
theorem half_le_re_one_sub_inv_iff {μ : ℂ} (hμ : μ ≠ 1) :
    (1 / 2 : ℝ) ≤ ((1 - μ)⁻¹).re ↔ ‖μ‖ ≤ 1 := by
  have hne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hpos : (0 : ℝ) < 2 * ‖(1 : ℂ) - μ‖ ^ 2 := by positivity
  rw [← sub_nonneg, re_one_sub_inv_sub_half hμ, div_nonneg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · have hsq : ‖μ‖ ^ 2 ≤ 1 ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg μ) zero_le_one).mp hsq
    · linarith
  · intro hle
    left
    refine ⟨?_, le_of_lt hpos⟩
    have hsq : ‖μ‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg μ) zero_le_one).mpr hle
    linarith

/-- For `μ ≠ 1`, the strict inequality `1 / 2 < ((1 - μ)⁻¹).re` holds if and only if `‖μ‖ < 1`. -/
theorem half_lt_re_one_sub_inv_iff {μ : ℂ} (hμ : μ ≠ 1) :
    (1 / 2 : ℝ) < ((1 - μ)⁻¹).re ↔ ‖μ‖ < 1 := by
  have hne : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hpos : (0 : ℝ) < 2 * ‖(1 : ℂ) - μ‖ ^ 2 := by positivity
  rw [← sub_pos, re_one_sub_inv_sub_half hμ, div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · have hsq : ‖μ‖ ^ 2 < 1 ^ 2 := by linarith
      exact (sq_lt_sq₀ (norm_nonneg μ) zero_le_one).mp hsq
    · linarith
  · intro hlt
    left
    refine ⟨?_, hpos⟩
    have hsq : ‖μ‖ ^ 2 < 1 ^ 2 := (sq_lt_sq₀ (norm_nonneg μ) zero_le_one).mpr hlt
    linarith

/-- By the Schwarz–Pick lemma, any holomorphic self-map of the open unit disc has multiplier
modulus at most `1` at every interior fixed point. -/
theorem unitDiscHolomorphic_fixedPoint_norm_deriv_le_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix : f z₀ = z₀) :
    ‖deriv f z₀‖ ≤ 1 := by
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf hmaps hz₀
  rw [hfix] at hsp
  have hnorm : ‖z₀‖ < 1 := by simpa [Metric.mem_ball] using hz₀
  have hdenom : 0 < 1 - ‖z₀‖ ^ 2 := by
    have hsq : ‖z₀‖ ^ 2 < 1 ^ 2 := (sq_lt_sq₀ (norm_nonneg z₀) zero_le_one).mpr hnorm
    linarith
  exact (div_le_div_iff_of_pos_right hdenom).mp hsp

/-- A non-injective holomorphic self-map of the open unit disc has multiplier modulus strictly
less than `1` at every interior fixed point. -/
theorem unitDiscHolomorphic_fixedPoint_norm_deriv_lt_one_of_not_injOn {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix : f z₀ = z₀)
    (hnotinj : ¬ InjOn f (ball (0 : ℂ) 1)) :
    ‖deriv f z₀‖ < 1 := by
  have hz₀_norm : ‖z₀‖ < 1 := by simpa [Metric.mem_ball] using hz₀
  obtain ⟨hg_diff, hg_maps, hg_zero⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hf hmaps hz₀_norm
  have hg_maps_cl : MapsTo (TauCeti.schwarzPickConjugate f z₀) (ball (0 : ℂ) 1)
      (closedBall (TauCeti.schwarzPickConjugate f z₀ 0) 1) := by
    rw [hg_zero]
    exact hg_maps.mono_right ball_subset_closedBall
  have hg_notinj : ¬ InjOn (TauCeti.schwarzPickConjugate f z₀) (ball (0 : ℂ) 1) := by
    intro hginj
    apply hnotinj
    intro u hu v hv hfuv
    let φ : ℂ → ℂ := fun z ↦ (z - z₀) / (1 - starRingEnd ℂ z₀ * z)
    have hφu : φ u ∈ ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_norm hu
    have hφv : φ v ∈ ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_norm hv
    have hu_norm : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    have hv_norm : ‖v‖ < 1 := by simpa [Metric.mem_ball] using hv
    have hguv : TauCeti.schwarzPickConjugate f z₀ (φ u) =
        TauCeti.schwarzPickConjugate f z₀ (φ v) := by
      dsimp only [φ]
      rw [TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula hz₀_norm hu_norm,
        TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula hz₀_norm hv_norm, hfuv]
    have hφeq : φ u = φ v := hginj hφu hφv hguv
    have hlinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_norm
    calc
      u = ((φ u) - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * φ u) := (hlinv hu).symm
      _ = ((φ v) - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * φ v) := by rw [hφeq]
      _ = v := hlinv hv
  have hlt : ‖deriv (TauCeti.schwarzPickConjugate f z₀) 0‖ < 1 :=
    TauCeti.norm_deriv_lt_one_of_not_injOn zero_lt_one hg_diff hg_maps_cl hg_notinj
  have h1sub_ne : (1 : ℂ) - starRingEnd ℂ (f z₀) * f z₀ ≠ 0 := by
    rw [hfix, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq : ‖z₀‖ ^ 2 < 1 := by
      have := (sq_lt_sq₀ (norm_nonneg z₀) zero_le_one).mpr hz₀_norm
      simpa using this
    intro h0
    have h0' : ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [Complex.ofReal_sub, Complex.ofReal_pow] using h0
    rw [Complex.ofReal_eq_zero] at h0'
    linarith
  have hf_at : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hd_conj := TauCeti.hasDerivAt_schwarzPickConjugate_zero h1sub_ne hf_at
  have hd_eq : deriv (TauCeti.schwarzPickConjugate f z₀) 0 = deriv f z₀ := by
    rw [hd_conj.deriv, hfix]
    have hden : (1 : ℂ) - starRingEnd ℂ z₀ * z₀ ≠ 0 := by simpa [hfix] using h1sub_ne
    exact mul_div_cancel_right₀ (deriv f z₀) hden
  rwa [hd_eq] at hlt

/-- Every holomorphic self-map of the open unit disc with a simple interior fixed point
(`deriv f z₀ ≠ 1`) has holomorphic fixed-point index residue of real part at least `1 / 2`. -/
theorem unitDiscHolomorphic_fixedPointResidue_re_ge_half {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix : f z₀ = z₀) (hmult : deriv f z₀ ≠ 1) :
    (1 / 2 : ℝ) ≤ (TauCeti.Contour.residue (fun z ↦ (z - f z)⁻¹) z₀).re := by
  have hana : AnalyticAt ℂ f z₀ := hf.analyticAt (isOpen_ball.mem_nhds hz₀)
  rw [fixedPointResidue_eval hana hfix hmult, half_le_re_one_sub_inv_iff hmult]
  exact unitDiscHolomorphic_fixedPoint_norm_deriv_le_one hf hmaps hz₀ hfix

/-- Every non-injective holomorphic self-map of the open unit disc fixing an interior point `z₀`
has holomorphic fixed-point index residue of real part strictly greater than `1 / 2`. -/
theorem unitDiscHolomorphic_fixedPointResidue_re_gt_half_of_not_injOn {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix : f z₀ = z₀)
    (hnotinj : ¬ InjOn f (ball (0 : ℂ) 1)) :
    (1 / 2 : ℝ) < (TauCeti.Contour.residue (fun z ↦ (z - f z)⁻¹) z₀).re := by
  have hlt : ‖deriv f z₀‖ < 1 :=
    unitDiscHolomorphic_fixedPoint_norm_deriv_lt_one_of_not_injOn hf hmaps hz₀ hfix hnotinj
  have hmult : deriv f z₀ ≠ 1 := by
    intro h1
    rw [h1, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hana : AnalyticAt ℂ f z₀ := hf.analyticAt (isOpen_ball.mem_nhds hz₀)
  rw [fixedPointResidue_eval hana hfix hmult, half_lt_re_one_sub_inv_iff hmult]
  exact hlt

/-! ### Section 4: Integrated rational self-map bridge on the unit disc -/

/-- A rational fixed-point discrepancy `w ↦ w - p(w)/q(w)` with `q` non-vanishing on the closed
unit disc is `C²` (in fact real-analytic) at every point of the closed unit disc. -/
theorem contDiffAt_rational_discrepancy (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w ↦ w - p.eval w / q.eval w) z := by
  intro z hz
  have hana : AnalyticAt ℂ (fun w ↦ w - p.eval w / q.eval w) z :=
    analyticAt_id.sub ((analyticAt_polynomial_eval p z).div (analyticAt_polynomial_eval q z)
      (hq z hz))
  exact (hana.contDiffAt (n := 2)).restrict_scalars ℝ

/-- For a pole-free rational self-map `p / q` of the unit disc fixing the origin, its
fixed-point discrepancy `z ↦ z - p(z)/q(z)` defines a `TauCeti.unitDiscCauchyRiemannData`
element that annihilates every adjoint pairing `TauCeti.unitDiscAdjointPairing k`, lies in
`TauCeti.unitDiscCauchyRiemannRange k` for every `k : ℤ`, and whenever its multiplier differs
from `1` has fixed-point residue real part at least `1 / 2`. -/
theorem unitDiscRational_fixedPoint_discData_orthog (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0)
    (hmaps : MapsTo (fun z ↦ p.eval z / q.eval z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hfix : p.eval 0 / q.eval 0 = 0) :
    let hF := contDiffAt_rational_discrepancy p q hq
    (∀ k : ℤ, ∀ g : TauCeti.unitDiscAdjointKernel k,
      TauCeti.unitDiscAdjointPairing k
        (holomorphicDiscData (fun z ↦ z - p.eval z / q.eval z) hF) g = 0) ∧
    (∀ k : ℤ,
      holomorphicDiscData (fun z ↦ z - p.eval z / q.eval z) hF ∈
        TauCeti.unitDiscCauchyRiemannRange k) ∧
    (deriv (fun z ↦ p.eval z / q.eval z) 0 ≠ 1 →
      (1 / 2 : ℝ) ≤ (TauCeti.Contour.residue
        (fun z ↦ (z - p.eval z / q.eval z)⁻¹) 0).re) := by
  intro hF
  have hrat_diff : DifferentiableOn ℂ (fun z ↦ p.eval z / q.eval z) (ball (0 : ℂ) 1) := by
    intro z hz
    exact ((p.hasDerivAt z).div (q.hasDerivAt z)
      (hq z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ (fun z ↦ z - p.eval z / q.eval z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.sub hrat_diff
  have hF0 : (0 : ℂ) - p.eval 0 / q.eval 0 = 0 := by simp [hfix]
  refine ⟨?_, ?_, ?_⟩
  · intro k g
    exact unitDiscAdjointPairing_holomorphicOrthog k hF hF_diff hF0 g
  · intro k
    exact holomorphicDiscData_mem_unitDiscCauchyRiemannRange_of_apply_zero k hF hF_diff hF0
  · intro hmult
    exact unitDiscHolomorphic_fixedPointResidue_re_ge_half hrat_diff hmaps
      (Metric.mem_ball_self zero_lt_one) hfix hmult

/-! ### Section 5: Non-degenerate concrete witness -/

/-- Non-degenerate witness on the unit disc via the non-injective disc-preserving rational map
`f(z) = (z² + i z) / 2`:
1. the discrepancy `F(z) = z - f(z)` annihilates `TauCeti.unitDiscAdjointPairing (-2)` on the
   generator `-i` of `TauCeti.unitDiscAdjointKernel (-2)`;
2. the constant holomorphic datum `z ↦ i` has non-zero pairing `π ≠ 0` against `-i`;
3. the fixed-point residue at `0` equals `(1 - i / 2)⁻¹` and has real part strictly exceeding
   `1 / 2`. -/
private theorem unitDiscMoebius_fixedPointResidue_witness :
    let p : Polynomial ℂ := Polynomial.C ((1 / 2 : ℂ)) * Polynomial.X ^ 2 +
      Polynomial.C (I / 2) * Polynomial.X
    let q : Polynomial ℂ := 1
    ∃ (hF : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w ↦ w - p.eval w / q.eval w) z)
      (hI : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun _ : ℂ ↦ I) z)
      (g₀ : TauCeti.unitDiscAdjointKernel (-2)),
      (∀ z, (g₀ : closedBall (0 : ℂ) 1 → ℂ) z = -I) ∧
      TauCeti.unitDiscAdjointPairing (-2)
        (holomorphicDiscData (fun w ↦ w - p.eval w / q.eval w) hF) g₀ = 0 ∧
      TauCeti.unitDiscAdjointPairing (-2) (holomorphicDiscData (fun _ ↦ I) hI) g₀ = Real.pi ∧
      TauCeti.unitDiscAdjointPairing (-2) (holomorphicDiscData (fun _ ↦ I) hI) g₀ ≠ 0 ∧
      TauCeti.Contour.residue (fun z ↦ (z - p.eval z / q.eval z)⁻¹) 0 = (1 - I / 2)⁻¹ ∧
      (1 / 2 : ℝ) < (TauCeti.Contour.residue (fun z ↦ (z - p.eval z / q.eval z)⁻¹) 0).re := by
  intro p q
  have hq : ∀ z ∈ closedBall (0 : ℂ) 1, q.eval z ≠ 0 := by
    intro z _
    simp [q]
  have hpeval : ∀ z : ℂ, p.eval z / q.eval z = (z ^ 2 + I * z) / 2 := by
    intro z
    simp [p, q]
    ring
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun w ↦ w - p.eval w / q.eval w) z :=
    contDiffAt_rational_discrepancy p q hq
  have hI : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun _ : ℂ ↦ I) z := fun z _ ↦
    contDiffAt_const
  have hg₀_mem : (fun _ : closedBall (0 : ℂ) 1 ↦ (-I : ℂ)) ∈
      TauCeti.unitDiscAdjointKernel (-2) := by
    rw [TauCeti.unitDiscAdjointKernel_neg_two]
    exact Submodule.mem_span_singleton_self _
  let g₀ : TauCeti.unitDiscAdjointKernel (-2) := ⟨fun _ ↦ -I, hg₀_mem⟩
  have hmaps : MapsTo (fun z ↦ p.eval z / q.eval z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only
    rw [hpeval]
    have htri : ‖z ^ 2 + I * z‖ ≤ ‖z‖ ^ 2 + ‖z‖ := by
      calc
        ‖z ^ 2 + I * z‖ ≤ ‖z ^ 2‖ + ‖I * z‖ := norm_add_le _ _
        _ = ‖z‖ ^ 2 + ‖z‖ := by simp [norm_pow]
    have hsq : ‖z‖ ^ 2 < 1 := by
      have := (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hzn
      simpa using this
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hfix : p.eval 0 / q.eval 0 = 0 := by simp [hpeval]
  have hnotinj : ¬ InjOn (fun z ↦ p.eval z / q.eval z) (ball (0 : ℂ) 1) := by
    intro hinj
    let u : ℂ := (-1 / 4 : ℂ) * I
    let v : ℂ := (-3 / 4 : ℂ) * I
    have hu : u ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [u, norm_mul, norm_I, mul_one, norm_div, norm_neg, norm_one, Complex.norm_ofNat]
      norm_num
    have hv : v ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [v, norm_mul, norm_I, mul_one, norm_div, norm_neg, Complex.norm_ofNat]
      norm_num
    have huv_eq : p.eval u / q.eval u = p.eval v / q.eval v := by
      rw [hpeval, hpeval]
      simp only [u, v]
      ring_nf
    have huv : u = v := hinj hu hv huv_eq
    have him := congrArg Complex.im huv
    simp [u, v] at him
  have hrat_diff : DifferentiableOn ℂ (fun z ↦ p.eval z / q.eval z) (ball (0 : ℂ) 1) := by
    intro z hz
    exact ((p.hasDerivAt z).div (q.hasDerivAt z)
      (hq z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  have horth := (unitDiscRational_fixedPoint_discData_orthog p q hq hmaps hfix).1 (-2) g₀
  have hpairI : TauCeti.unitDiscAdjointPairing (-2)
      (holomorphicDiscData (fun _ ↦ I) hI) g₀ = Real.pi := by
    rw [unitDiscAdjointPairing_holomorphicEval (-2) hI (differentiableOn_const I) g₀]
    simp [g₀]
  have hderiv0 : (p.derivative.eval 0 * q.eval 0 - p.eval 0 * q.derivative.eval 0) /
      q.eval 0 ^ 2 = I / 2 := by
    simp [p, q]
  have hmult : (p.derivative.eval 0 * q.eval 0 - p.eval 0 * q.derivative.eval 0) /
      q.eval 0 ^ 2 ≠ 1 := by
    rw [hderiv0]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hres_eq : TauCeti.Contour.residue (fun z ↦ (z - p.eval z / q.eval z)⁻¹) 0 =
      (1 - I / 2)⁻¹ := by
    rw [rationalFixedPoint_multiplierResidue_simp p q
      (hq 0 (Metric.mem_closedBall_self zero_le_one)) hfix hmult, hderiv0]
  have hres_gt : (1 / 2 : ℝ) <
      (TauCeti.Contour.residue (fun z ↦ (z - p.eval z / q.eval z)⁻¹) 0).re :=
    unitDiscHolomorphic_fixedPointResidue_re_gt_half_of_not_injOn hrat_diff hmaps
      (Metric.mem_ball_self zero_lt_one) hfix hnotinj
  exact ⟨hF, hI, g₀, fun _ ↦ rfl, horth, hpairI, hpairI.symm ▸ Real.pi_ne_zero,
    hres_eq, hres_gt⟩

end PaperLib.Analysis.DiscResidueTorusFourInterop
