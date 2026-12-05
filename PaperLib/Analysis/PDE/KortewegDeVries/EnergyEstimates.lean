module

public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws

import PaperLib.Analysis.Sobolev.AgmonInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Global Sobolev and Pointwise A Priori Bounds for the Korteweg–de Vries Equation

This module synthesizes one-dimensional Agmon–Gagliardo–Nirenberg multiplicative inequalities with
the Lax–Miura–Gardner–Kruskal conservation laws of the Korteweg–de Vries (KdV) equation
$\partial_t u + \beta\,\partial_x^3 u + \alpha\,u\,\partial_x u = 0$ to establish unconditional
global-in-time Sobolev and pointwise a priori bounds for arbitrary nonzero dispersion $\beta \neq 0$
and arbitrary nonlinearity $\alpha \in \mathbb{R}$ (independent of focusing vs. defocusing sign).

Under $L^2$-invariant dilations, $\int |f|^3\,dx$ and $\int |f| (\partial_x f)^2\,dx$ scale
subcritically relative to $\|\partial_x f\|_{L^2}^2$ and $\|\partial_x^2 f\|_{L^2}^2$, allowing
weighted Young polynomial trapping to absorb all nonlinear terms into the conserved Hamiltonian and
Gardner functionals both on whole-line Schwartz profiles and uniformly in time along classical
spatially periodic flows.

## Main declarations

* Whole-line Schwartz bounds: `PaperLib.SchwartzMap.norm_toLp_two_lineDerivOp_sq_le_kdvHamiltonian`,
  `PaperLib.SchwartzMap.pow_four_apply_le_kdvHamiltonian`,
  `PaperLib.SchwartzMap.pow_four_lineDerivOp_apply_le`,
  `PaperLib.SchwartzMap.norm_toLp_two_iteratedLineDerivOp_two_sq_le_kdvGardnerInvariant`,
  `PaperLib.SchwartzMap.pow_four_lineDerivOp_apply_le_invariants`.
* Periodic bounds and evolution: `PaperLib.PDE.periodicKdVH1Bound`,
  `PaperLib.PDE.periodicKdVH2Bound`, `PaperLib.PDE.periodic_integral_deriv_sq_le`,
  `PaperLib.PDE.periodic_sq_apply_le`, `PaperLib.PDE.periodic_integral_iteratedDeriv_two_sq_le`,
  `PaperLib.PDE.periodic_deriv_sq_apply_le`, `PaperLib.PDE.periodicKdVH1Bound_eq`,
  `PaperLib.PDE.periodicKdVH2Bound_eq`, `PaperLib.PDE.periodic_integral_sq_eq_initial`,
  `PaperLib.PDE.periodic_integral_deriv_sq_le_initial`,
  `PaperLib.PDE.periodic_integral_iteratedDeriv_two_sq_le_initial`,
  `PaperLib.PDE.periodic_sq_apply_le_initial`, `PaperLib.PDE.periodic_deriv_sq_apply_le_initial`.
* Non-vacuity witnesses: `PaperLib.PDE.exists_schwartz_pos_kdvHamiltonian_apriori`,
  `PaperLib.PDE.exists_periodic_pos_deriv_sq_bound`,
  `PaperLib.PDE.exists_periodic_kdvSolution_pos_energy`.

## References

* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg-de Vries equation*,
  Philos. Trans. Roy. Soc. London Ser. A 278 (1975), no. 1287, 555–601,
  DOI `10.1098/rsta.1975.0035`.
* R. M. Miura, C. S. Gardner, and M. D. Kruskal, *Korteweg-de Vries Equation and Generalizations.
  II. Existence of Conservation Laws and Constants of Motion*, J. Math. Phys. 9 (1968), no. 8,
  1204–1209, DOI `10.1063/1.1664701`.
* P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*,
  Comm. Pure Appl. Math. 21 (1968), no. 5, 467–490, DOI `10.1002/cpa.3160210503`.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, 2014,
  DOI `10.1007/978-1-4939-2181-2`.
* M. A. Ablowitz and P. A. Clarkson, *Solitons, Nonlinear Evolution Equations and Inverse
  Scattering*, Cambridge Univ. Press, 1991, DOI `10.1017/cbo9780511623998`.
* P. G. Drazin and R. S. Johnson, *Solitons: An Introduction*, Cambridge Univ. Press, 1989,
  DOI `10.1017/cbo9781139172059`.
-/

public section

noncomputable section

open MeasureTheory
open scoped SchwartzMap LineDeriv ContDiff Real

/-! ### Shared fractional-power absorption helpers -/

private lemma le_of_half_mul_le_add_rpow_quarter {b H c E p D : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hlin : (b / 2) * D ≤ H + c * E ^ p * D ^ (1 / 4 : ℝ)) :
    D ≤ (4 / b) * H + 3 * (c / b) ^ (4 / 3 : ℝ) * E ^ (p * (4 / 3 : ℝ)) := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have hy := PaperLib.Sobolev.mul_rpow_quarter_le_add (ε := b / 4) (A := c * E ^ p) (D := D)
    (by positivity) (mul_nonneg hc (Real.rpow_nonneg hE p)) hD
  rw [Real.mul_rpow hc (Real.rpow_nonneg hE p), ← Real.rpow_mul hE] at hy
  have hquarter : (b / 4) * D ≤ H +
      (3 / 4) * (4 * (b / 4)) ^ (-(1 / 3 : ℝ)) * (c ^ (4 / 3 : ℝ) * E ^ (p * (4 / 3 : ℝ))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ 4 / b)
  have hpow : b⁻¹ * b ^ (-(1 / 3 : ℝ)) = (b⁻¹) ^ (4 / 3 : ℝ) := by
    rw [show (-(1 / 3 : ℝ)) = -((1 / 3 : ℝ)) by rfl, Real.rpow_neg hb.le, ← Real.inv_rpow hb.le]
    nth_rw 1 [← Real.rpow_one b⁻¹]; rw [← Real.rpow_add hb_inv]; norm_num
  have hcoeff : (4 / b) * ((3 / 4) * (4 * (b / 4)) ^ (-(1 / 3 : ℝ)) * c ^ (4 / 3 : ℝ)) =
      3 * (c / b) ^ (4 / 3 : ℝ) := by
    rw [show 4 * (b / 4) = b by ring]
    calc (4 / b) * ((3 / 4) * b ^ (-(1 / 3 : ℝ)) * c ^ (4 / 3 : ℝ))
        = 3 * ((b⁻¹ * b ^ (-(1 / 3 : ℝ))) * c ^ (4 / 3 : ℝ)) := by ring
      _ = 3 * (c / b) ^ (4 / 3 : ℝ) := by rw [hpow, ← Real.mul_rpow hb_inv.le hc, inv_mul_eq_div]
  have hlhs : (4 / b) * ((b / 4) * D) = D := by field_simp [hb.ne']
  calc D = (4 / b) * ((b / 4) * D) := hlhs.symm
    _ ≤ (4 / b) * H + ((4 / b) * ((3 / 4) * (4 * (b / 4)) ^ (-(1 / 3 : ℝ)) *
          c ^ (4 / 3 : ℝ))) * E ^ (p * (4 / 3 : ℝ)) := by linarith
    _ = (4 / b) * H + 3 * (c / b) ^ (4 / 3 : ℝ) * E ^ (p * (4 / 3 : ℝ)) := by rw [hcoeff]

private lemma rpow_eight_thirds_gardner_coeff {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    (4 / b ^ 2) * ((3 / 8) * (5 / (8 * (b ^ 2 / 4))) ^ (5 / 3 : ℝ) *
      ((5 / 6) * b * a) ^ (8 / 3 : ℝ)) = (3 / 5) * (25 * a / (12 * b)) ^ (8 / 3 : ℝ) := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have h1 : (5 / (8 * (b ^ 2 / 4))) ^ (5 / 3 : ℝ) =
      (5 / 2 : ℝ) ^ (5 / 3 : ℝ) * (b⁻¹) ^ (10 / 3 : ℝ) := by
    rw [show 5 / (8 * (b ^ 2 / 4)) = (5 / 2 : ℝ) * (b⁻¹) ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast b⁻¹ 2, ← Real.rpow_mul hb_inv.le]; norm_num
  have h2 : ((5 / 6) * b * a) ^ (8 / 3 : ℝ) = (5 * a / 6) ^ (8 / 3 : ℝ) * b ^ (8 / 3 : ℝ) := by
    rw [show (5 / 6) * b * a = (5 * a / 6) * b by ring, Real.mul_rpow (by positivity) hb.le]
  have h52 : (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ (5 / 3 : ℝ) = (5 / 2 : ℝ) ^ (8 / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (5 / 2 : ℝ)]; rw [← Real.rpow_add (by positivity)]; norm_num
  have hb_cancel : (b⁻¹) ^ 2 * (b⁻¹) ^ (10 / 3 : ℝ) * b ^ (8 / 3 : ℝ) = (b⁻¹) ^ (8 / 3 : ℝ) := by
    have hsum : (b⁻¹) ^ 2 * (b⁻¹) ^ (10 / 3 : ℝ) = (b⁻¹) ^ (8 / 3 : ℝ) * (b⁻¹) ^ (8 / 3 : ℝ) := by
      rw [← Real.rpow_natCast b⁻¹ 2, ← Real.rpow_add hb_inv,
        show ((2 : ℕ) : ℝ) + 10 / 3 = 8 / 3 + 8 / 3 by norm_num, Real.rpow_add hb_inv]
    have hmul1 : (b⁻¹) ^ (8 / 3 : ℝ) * b ^ (8 / 3 : ℝ) = 1 := by
      rw [← Real.mul_rpow hb_inv.le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow]
    rw [hsum, mul_assoc, hmul1, mul_one]
  calc (4 / b ^ 2) * ((3 / 8) * (5 / (8 * (b ^ 2 / 4))) ^ (5 / 3 : ℝ) *
        ((5 / 6) * b * a) ^ (8 / 3 : ℝ))
      = (3 / 5) * ((5 / 2 : ℝ) * (5 / 2 : ℝ) ^ (5 / 3 : ℝ)) * (5 * a / 6) ^ (8 / 3 : ℝ) *
          ((b⁻¹) ^ 2 * (b⁻¹) ^ (10 / 3 : ℝ) * b ^ (8 / 3 : ℝ)) := by rw [h1, h2]; ring
    _ = (3 / 5) * ((5 / 2 : ℝ) ^ (8 / 3 : ℝ) * (5 * a / 6) ^ (8 / 3 : ℝ) *
          (b⁻¹) ^ (8 / 3 : ℝ)) := by rw [h52, hb_cancel]; ring
    _ = (3 / 5) * (25 * a / (12 * b)) ^ (8 / 3 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) hb_inv.le,
          show (5 / 2 : ℝ) * (5 * a / 6) * b⁻¹ = 25 * a / (12 * b) by ring]

private lemma half_abs_mul_le_abs_add (β H α : ℝ) {D I J : ℝ} (hD : 0 ≤ D)
    (heq : (β / 2) * D = H + (α / 6) * I) (hIJ : |I| ≤ J) :
    (|β| / 2) * D ≤ |H| + (|α| / 6) * J := by
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have habs6 : |(6 : ℝ)| = 6 := by norm_num
  calc (|β| / 2) * D = |(β / 2) * D| := by rw [abs_mul, abs_div, habs2, abs_of_nonneg hD]
    _ = |H + (α / 6) * I| := by rw [heq]
    _ ≤ |H| + |(α / 6) * I| := abs_add_le _ _
    _ = |H| + (|α| / 6) * |I| := by rw [abs_mul, abs_div, habs6]
    _ ≤ |H| + (|α| / 6) * J := add_le_add_right (mul_le_mul_of_nonneg_left hIJ (by positivity)) _

private lemma five_sixths_mul_le_abs (β α : ℝ) {I J : ℝ} (hIJ : |I| ≤ J) :
    (5 / 6) * β * α * I ≤ (5 / 6) * |β| * |α| * J := by
  have habs56 : |(5 / 6 : ℝ)| = 5 / 6 := by norm_num
  calc (5 / 6) * β * α * I ≤ |(5 / 6) * β * α * I| := le_abs_self _
    _ = (5 / 6) * |β| * |α| * |I| := by rw [abs_mul, abs_mul, abs_mul, habs56]
    _ ≤ (5 / 6) * |β| * |α| * J := mul_le_mul_of_nonneg_left hIJ (by positivity)

/-! ### Whole-line Schwartz profile global a priori bounds -/

namespace PaperLib.SchwartzMap

open _root_.SchwartzMap

private lemma norm_toLp_two_sq_eq_integral_sq (f : 𝓢(ℝ, ℝ)) :
    ‖f.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  have h := _root_.SchwartzMap.norm_toLp' (f := f) (p := 2) (μ := volume) (by norm_num) (by simp)
  have h0 : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofNat] at h
  have hsq : ‖f.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) := by
    rw [h, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h0]; norm_num
  exact hsq.trans (by congr 1; ext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])

/-- **Whole-line $\dot{H}^1$ a priori bound from the KdV Hamiltonian and $L^2$ norm.** For `β ≠ 0`,
`α : ℝ`, and `f : 𝓢(ℝ, ℝ)`, `‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2` is bounded by
`(4 / |β|) * |kdvHamiltonian β α f| + 3 * (|α| / (6 * |β|)) ^ (4 / 3) * ‖f.toLp 2‖ ^ (10 / 3)`. -/
theorem norm_toLp_two_lineDerivOp_sq_le_kdvHamiltonian {β : ℝ} (hβ : β ≠ 0) (α : ℝ)
    (f : 𝓢(ℝ, ℝ)) : ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 ≤ (4 / |β|) * |kdvHamiltonian β α f| +
      3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2‖ ^ (10 / 3 : ℝ) := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let f1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f
  change ‖f1.toLp 2 volume‖ ^ 2 ≤ (4 / |β|) * |kdvHamiltonian β α f| +
    3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2 volume‖ ^ (10 / 3 : ℝ)
  set E := ‖f.toLp 2 volume‖; set D₁ := ‖f1.toLp 2 volume‖ ^ 2
  have hint1 : Integrable (fun x : ℝ ↦ (β / 2) * (∂_{(1 : ℝ)} f x) ^ 2) volume :=
    (((β / 2 : ℝ) • m f1 f1).integrable (μ := volume)).congr (.of_forall fun x ↦ by
      simp only [m, f1, smul_apply, smul_eq_mul, pairing_apply_apply,
        ContinuousLinearMap.mul_apply']; ring)
  have hint2 : Integrable (fun x : ℝ ↦ (α / 6) * (f x) ^ 3) volume :=
    (((α / 6 : ℝ) • m f (m f f)).integrable (μ := volume)).congr (.of_forall fun x ↦ by
      simp only [m, smul_apply, smul_eq_mul, pairing_apply_apply,
        ContinuousLinearMap.mul_apply']; ring)
  have hH_split : kdvHamiltonian β α f = (β / 2) * D₁ - (α / 6) * ∫ x : ℝ, (f x) ^ 3 := by
    rw [kdvHamiltonian_def, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      ← norm_toLp_two_sq_eq_integral_sq f1]
  have hcube_abs : |∫ x : ℝ, (f x) ^ 3| ≤ ∫ x : ℝ, ‖f x‖ ^ 3 :=
    (norm_integral_le_integral_norm (μ := volume) fun x : ℝ ↦ (f x) ^ 3).trans_eq
      (by congr 1; ext x; rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs])
  have hlin0 := half_abs_mul_le_abs_add β (kdvHamiltonian β α f) α (D := D₁) (sq_nonneg _)
    (by linarith [hH_split]) hcube_abs
  have hgn : ∫ x : ℝ, ‖f x‖ ^ 3 ≤ E ^ (5 / 2 : ℝ) * D₁ ^ (1 / 4 : ℝ) := by
    have h1 : ∫ x : ℝ, ‖f x‖ ^ 3 ≤ E ^ (5 / 2 : ℝ) * ‖f1.toLp 2 volume‖ ^ (1 / 2 : ℝ) :=
      integral_norm_cube_le_rpow f
    have hD_pow : D₁ ^ (1 / 4 : ℝ) = ‖f1.toLp 2 volume‖ ^ (1 / 2 : ℝ) := by
      dsimp only [D₁]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rwa [hD_pow]
  have hlin : (|β| / 2) * D₁ ≤
      |kdvHamiltonian β α f| + (|α| / 6) * E ^ (5 / 2 : ℝ) * D₁ ^ (1 / 4 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ |α| / 6)
    linarith [show (|α| / 6) * (E ^ (5 / 2 : ℝ) * D₁ ^ (1 / 4 : ℝ)) =
      (|α| / 6) * E ^ (5 / 2 : ℝ) * D₁ ^ (1 / 4 : ℝ) by ring]
  have habs := le_of_half_mul_le_add_rpow_quarter (abs_pos.mpr hβ)
    (by positivity : 0 ≤ |α| / 6) (norm_nonneg _) (sq_nonneg _) hlin
  simpa only [show (|α| / 6) / |β| = |α| / (6 * |β|) by ring,
    show (5 / 2 : ℝ) * (4 / 3 : ℝ) = 10 / 3 by norm_num] using habs

/-- **Whole-line $L^\infty$ a priori bound from the KdV Hamiltonian and $L^2$ norm.** For `β ≠ 0`,
`α : ℝ`, `f : 𝓢(ℝ, ℝ)`, and `x : ℝ`, `(f x) ^ 4` is bounded uniformly in `x` by `‖f.toLp 2‖ ^ 2`
times the Hamiltonian $\dot{H}^1$ bound. -/
theorem pow_four_apply_le_kdvHamiltonian {β : ℝ} (hβ : β ≠ 0) (α : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    (f x) ^ 4 ≤ ‖f.toLp 2‖ ^ 2 * ((4 / |β|) * |kdvHamiltonian β α f| +
      3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2‖ ^ (10 / 3 : ℝ)) := by
  let f1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f
  change (f x) ^ 4 ≤ ‖f.toLp 2 volume‖ ^ 2 * ((4 / |β|) * |kdvHamiltonian β α f| +
    3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2 volume‖ ^ (10 / 3 : ℝ))
  have hag : ‖f x‖ ^ 2 ≤ ‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖ :=
    norm_sq_apply_le_norm_toLp_two_mul f x
  rw [Real.norm_eq_abs, sq_abs] at hag
  have h1 : ‖f1.toLp 2 volume‖ ^ 2 ≤ (4 / |β|) * |kdvHamiltonian β α f| +
      3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2 volume‖ ^ (10 / 3 : ℝ) :=
    norm_toLp_two_lineDerivOp_sq_le_kdvHamiltonian hβ α f
  calc (f x) ^ 4 = ((f x) ^ 2) ^ 2 := by ring
    _ ≤ (‖f.toLp 2 volume‖ * ‖f1.toLp 2 volume‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hag 2
    _ = ‖f.toLp 2 volume‖ ^ 2 * ‖f1.toLp 2 volume‖ ^ 2 := by ring
    _ ≤ ‖f.toLp 2 volume‖ ^ 2 * ((4 / |β|) * |kdvHamiltonian β α f| +
          3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2 volume‖ ^ (10 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- **Whole-line $\dot{H}^2$ a priori bound from the Gardner invariant and $L^2$ norm.** For
`β ≠ 0`, `α : ℝ`, and `f : 𝓢(ℝ, ℝ)`, `‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ 2` is bounded by
`(4 / β ^ 2) * kdvGardnerInvariant β α f + (3 / 5) * (25 * |α| / (12 * |β|)) ^ (8 / 3) *
‖f.toLp 2‖ ^ (14 / 3)`. -/
theorem norm_toLp_two_iteratedLineDerivOp_two_sq_le_kdvGardnerInvariant {β : ℝ} (hβ : β ≠ 0)
    (α : ℝ) (f : 𝓢(ℝ, ℝ)) : ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ 2 ≤
      (4 / β ^ 2) * kdvGardnerInvariant β α f +
        (3 / 5) * (25 * |α| / (12 * |β|)) ^ (8 / 3 : ℝ) * ‖f.toLp 2‖ ^ (14 / 3 : ℝ) := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let f1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f; let f2 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[2] f
  let sqf : 𝓢(ℝ, ℝ) := m f f
  change ‖f2.toLp 2 volume‖ ^ 2 ≤ (4 / β ^ 2) * kdvGardnerInvariant β α f +
    (3 / 5) * (25 * |α| / (12 * |β|)) ^ (8 / 3 : ℝ) * ‖f.toLp 2 volume‖ ^ (14 / 3 : ℝ)
  set E := ‖f.toLp 2 volume‖; set D₂ := ‖f2.toLp 2 volume‖ ^ 2
  have hb : 0 < |β| := abs_pos.mpr hβ
  have hint1 : Integrable (fun x : ℝ ↦ (β ^ 2 / 2) * ((∂_{(1 : ℝ)})^[2] f x) ^ 2) volume :=
    (((β ^ 2 / 2 : ℝ) • m f2 f2).integrable (μ := volume)).congr (.of_forall fun x ↦ by
      simp only [m, f2, smul_apply, smul_eq_mul, pairing_apply_apply,
        ContinuousLinearMap.mul_apply']; ring)
  have hint2 : Integrable (fun x : ℝ ↦ (5 / 6) * β * α * f x * (∂_{(1 : ℝ)} f x) ^ 2) volume :=
    ((((5 / 6 : ℝ) * β * α) • m f (m f1 f1)).integrable (μ := volume)).congr (.of_forall fun x ↦ by
      simp only [m, f1, smul_apply, smul_eq_mul, pairing_apply_apply,
        ContinuousLinearMap.mul_apply']; ring)
  have hint3 : Integrable (fun x : ℝ ↦ (5 / 72) * α ^ 2 * (f x) ^ 4) volume :=
    ((((5 / 72 : ℝ) * α ^ 2) • m sqf sqf).integrable (μ := volume)).congr (.of_forall fun x ↦ by
      simp only [m, sqf, smul_apply, smul_eq_mul, pairing_apply_apply,
        ContinuousLinearMap.mul_apply']; ring)
  have hI_split : kdvGardnerInvariant β α f =
      (β ^ 2 / 2) * D₂ - (5 / 6) * β * α * (∫ x : ℝ, f x * (∂_{(1 : ℝ)} f x) ^ 2) +
        (5 / 72) * α ^ 2 * ∫ x : ℝ, (f x) ^ 4 := by
    rw [kdvGardnerInvariant_def,
      integral_add (f := fun x ↦ (β ^ 2 / 2) * ((∂_{(1 : ℝ)})^[2] f x) ^ 2 -
        (5 / 6) * β * α * f x * (∂_{(1 : ℝ)} f x) ^ 2) (hint1.sub hint2) hint3,
      integral_sub hint1 hint2]
    have hm : (fun x : ℝ ↦ (5 / 6) * β * α * f x * (∂_{(1 : ℝ)} f x) ^ 2) =
        fun x : ℝ ↦ ((5 / 6) * β * α) * (f x * (∂_{(1 : ℝ)} f x) ^ 2) := funext fun _ ↦ by ring
    rw [hm, integral_const_mul, integral_const_mul, integral_const_mul,
      ← norm_toLp_two_sq_eq_integral_sq f2]
  have hquartic : 0 ≤ (5 / 72) * α ^ 2 * ∫ x : ℝ, (f x) ^ 4 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hmix_abs : |∫ x : ℝ, f x * (∂_{(1 : ℝ)} f x) ^ 2| ≤
      ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2 :=
    (norm_integral_le_integral_norm (μ := volume)
      fun x : ℝ ↦ f x * (∂_{(1 : ℝ)} f x) ^ 2).trans_eq (by
        congr 1; ext x; rw [Real.norm_eq_abs, abs_mul, abs_pow, ← Real.norm_eq_abs,
          ← Real.norm_eq_abs])
  have hlin : (β ^ 2 / 2) * D₂ ≤ kdvGardnerInvariant β α f +
      (5 / 6) * |β| * |α| * ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2 := by
    linarith [five_sixths_mul_le_abs β α hmix_abs]
  have hgn : ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2 ≤ E ^ (7 / 4 : ℝ) * D₂ ^ (5 / 8 : ℝ) := by
    have h1 : ∫ x : ℝ, ‖f x‖ * ‖∂_{(1 : ℝ)} f x‖ ^ 2 ≤
        E ^ (7 / 4 : ℝ) * ‖f2.toLp 2 volume‖ ^ (5 / 4 : ℝ) :=
      integral_norm_mul_norm_lineDerivOp_sq_le_rpow_snd f
    have hD_pow : D₂ ^ (5 / 8 : ℝ) = ‖f2.toLp 2 volume‖ ^ (5 / 4 : ℝ) := by
      dsimp only [D₂]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rwa [hD_pow]
  have hy := PaperLib.Sobolev.mul_rpow_five_eighths_le_add (ε := |β| ^ 2 / 4)
    (A := ((5 / 6) * |β| * |α|) * E ^ (7 / 4 : ℝ)) (D := D₂)
    (by positivity) (by positivity) (sq_nonneg _)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
    show (7 / 4 : ℝ) * (8 / 3 : ℝ) = 14 / 3 by norm_num, sq_abs] at hy
  have hquarter : (β ^ 2 / 4) * D₂ ≤ kdvGardnerInvariant β α f +
      (3 / 8) * (5 / (8 * (β ^ 2 / 4))) ^ (5 / 3 : ℝ) *
        ((5 / 6) * |β| * |α|) ^ (8 / 3 : ℝ) * E ^ (14 / 3 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ (5 / 6) * |β| * |α|)
    linarith [show ((5 / 6) * |β| * |α|) * (E ^ (7 / 4 : ℝ) * D₂ ^ (5 / 8 : ℝ)) =
      (((5 / 6) * |β| * |α|) * E ^ (7 / 4 : ℝ)) * D₂ ^ (5 / 8 : ℝ) by ring]
  have hmul := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ 4 / β ^ 2)
  have hcoeff := rpow_eight_thirds_gardner_coeff hb (abs_nonneg α)
  rw [sq_abs] at hcoeff
  have hlhs : (4 / β ^ 2) * ((β ^ 2 / 4) * D₂) = D₂ := by
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ; field_simp [hβ2]
  calc D₂ = (4 / β ^ 2) * ((β ^ 2 / 4) * D₂) := hlhs.symm
    _ ≤ (4 / β ^ 2) * kdvGardnerInvariant β α f +
          ((4 / β ^ 2) * ((3 / 8) * (5 / (8 * (β ^ 2 / 4))) ^ (5 / 3 : ℝ) *
            ((5 / 6) * |β| * |α|) ^ (8 / 3 : ℝ))) * E ^ (14 / 3 : ℝ) := by linarith
    _ = (4 / β ^ 2) * kdvGardnerInvariant β α f +
          (3 / 5) * (25 * |α| / (12 * |β|)) ^ (8 / 3 : ℝ) * E ^ (14 / 3 : ℝ) := by rw [hcoeff]

/-- **Whole-line $W^{1,\infty}$ multiplicative slope bound on Schwartz space.** -/
theorem pow_four_lineDerivOp_apply_le (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    (∂_{(1 : ℝ)} f x) ^ 4 ≤ ‖(∂_{(1 : ℝ)} f).toLp 2‖ ^ 2 * ‖((∂_{(1 : ℝ)})^[2] f).toLp 2‖ ^ 2 := by
  let f1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f; let f2 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[2] f
  change (f1 x) ^ 4 ≤ ‖f1.toLp 2 volume‖ ^ 2 * ‖f2.toLp 2 volume‖ ^ 2
  have hag : ‖f1 x‖ ^ 2 ≤ ‖f1.toLp 2 volume‖ * ‖f2.toLp 2 volume‖ :=
    norm_sq_apply_le_norm_toLp_two_mul f1 x
  rw [Real.norm_eq_abs, sq_abs] at hag
  calc (f1 x) ^ 4 = ((f1 x) ^ 2) ^ 2 := by ring
    _ ≤ (‖f1.toLp 2 volume‖ * ‖f2.toLp 2 volume‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hag 2
    _ = ‖f1.toLp 2 volume‖ ^ 2 * ‖f2.toLp 2 volume‖ ^ 2 := by ring

/-- **Whole-line $W^{1,\infty}$ slope bound from KdV conserved functionals.** For `β ≠ 0`, `α : ℝ`,
`f : 𝓢(ℝ, ℝ)`, and `x : ℝ`, `(∂_{(1 : ℝ)} f x) ^ 4` is bounded uniformly in `x` in terms of
`‖f.toLp 2‖`, `|kdvHamiltonian β α f|`, and `kdvGardnerInvariant β α f`. -/
theorem pow_four_lineDerivOp_apply_le_invariants {β : ℝ} (hβ : β ≠ 0) (α : ℝ)
    (f : 𝓢(ℝ, ℝ)) (x : ℝ) : (∂_{(1 : ℝ)} f x) ^ 4 ≤
      ((4 / |β|) * |kdvHamiltonian β α f| +
        3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2‖ ^ (10 / 3 : ℝ)) *
      ((4 / β ^ 2) * kdvGardnerInvariant β α f +
        (3 / 5) * (25 * |α| / (12 * |β|)) ^ (8 / 3 : ℝ) * ‖f.toLp 2‖ ^ (14 / 3 : ℝ)) := by
  have h0 : 0 ≤ ‖(∂_{(1 : ℝ)} f).toLp 2 volume‖ ^ 2 := sq_nonneg _
  have h1 := norm_toLp_two_lineDerivOp_sq_le_kdvHamiltonian hβ α f
  have h2 := norm_toLp_two_iteratedLineDerivOp_two_sq_le_kdvGardnerInvariant hβ α f
  exact (pow_four_lineDerivOp_apply_le f x).trans (mul_le_mul h1 h2 (sq_nonneg _) (h0.trans h1))

end PaperLib.SchwartzMap

/-! ### Periodic KdV $H^1$, $H^2$, $L^\infty$, and $W^{1,\infty}$ a priori bounds -/

namespace PaperLib.PDE

/-- Explicit initial-profile upper bound $B_1(T,\beta,\alpha,f)$ for the periodic $\dot{H}^1$ energy
$\int_0^T (f'(y))^2\,dy$ from $2 \mathcal{P}_T(f)$ and $|\mathcal{H}_{T,\beta,\alpha}(f)|$. -/
def periodicKdVH1Bound (T β α : ℝ) (f : ℝ → ℝ) : ℝ :=
  let E₀ := 2 * periodicKdVMomentum T f; let H₀ := |periodicKdVHamiltonian T β α f|
  (4 / |β|) * H₀ + (2 * |α| / (3 * |β| * √T)) * E₀ ^ (3 / 2 : ℝ) +
    3 * (√2 * |α| / (6 * |β|)) ^ (4 / 3 : ℝ) * E₀ ^ (5 / 3 : ℝ)

/-- Definitional formula for `PaperLib.PDE.periodicKdVH1Bound`. -/
lemma periodicKdVH1Bound_def (T β α : ℝ) (f : ℝ → ℝ) : periodicKdVH1Bound T β α f =
    let E₀ := 2 * periodicKdVMomentum T f; let H₀ := |periodicKdVHamiltonian T β α f|
    (4 / |β|) * H₀ + (2 * |α| / (3 * |β| * √T)) * E₀ ^ (3 / 2 : ℝ) +
      3 * (√2 * |α| / (6 * |β|)) ^ (4 / 3 : ℝ) * E₀ ^ (5 / 3 : ℝ) := by rfl

/-- The periodic $\dot{H}^1$ bound functional vanishes on the zero profile. -/
@[simp] lemma periodicKdVH1Bound_zero (T β α : ℝ) : periodicKdVH1Bound T β α 0 = 0 := by
  rw [periodicKdVH1Bound_def, periodicKdVMomentum_zero, periodicKdVHamiltonian_zero]; norm_num

/-- For `0 ≤ T`, `periodicKdVH1Bound T β α f` is nonnegative. -/
lemma periodicKdVH1Bound_nonneg {T : ℝ} (hT : 0 ≤ T) (β α : ℝ) (f : ℝ → ℝ) :
    0 ≤ periodicKdVH1Bound T β α f := by
  rw [periodicKdVH1Bound_def]
  have hE : 0 ≤ 2 * periodicKdVMomentum T f :=
    mul_nonneg zero_le_two (periodicKdVMomentum_nonneg hT f)
  positivity

/-- Explicit initial-profile upper bound $B_2(T,\beta,\alpha,f)$ for the periodic $\dot{H}^2$ energy
$\int_0^T (f''(y))^2\,dy$ from $2 \mathcal{P}_T(f)$, $\mathcal{I}_{2,T,\beta,\alpha}(f)$, and
`periodicKdVH1Bound T β α f`. -/
def periodicKdVH2Bound (T β α : ℝ) (f : ℝ → ℝ) : ℝ :=
  let E₀ := 2 * periodicKdVMomentum T f; let I₂₀ := periodicKdVGardnerInvariant T β α f
  let B₁ := periodicKdVH1Bound T β α f
  max 0 ((2 / β ^ 2) * I₂₀ +
    (5 * |α| / (3 * |β|)) * ((1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ +
      √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ)))

/-- Definitional formula for `PaperLib.PDE.periodicKdVH2Bound`. -/
lemma periodicKdVH2Bound_def (T β α : ℝ) (f : ℝ → ℝ) : periodicKdVH2Bound T β α f =
    let E₀ := 2 * periodicKdVMomentum T f; let I₂₀ := periodicKdVGardnerInvariant T β α f
    let B₁ := periodicKdVH1Bound T β α f
    max 0 ((2 / β ^ 2) * I₂₀ +
      (5 * |α| / (3 * |β|)) * ((1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ +
        √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ))) := by rfl

/-- The periodic $\dot{H}^2$ bound functional vanishes on the zero profile. -/
@[simp] lemma periodicKdVH2Bound_zero (T β α : ℝ) : periodicKdVH2Bound T β α 0 = 0 := by
  rw [periodicKdVH2Bound_def, periodicKdVMomentum_zero, periodicKdVGardnerInvariant_zero,
    periodicKdVH1Bound_zero]; norm_num

/-- `periodicKdVH2Bound T β α f` is always nonnegative. -/
lemma periodicKdVH2Bound_nonneg (T β α : ℝ) (f : ℝ → ℝ) : 0 ≤ periodicKdVH2Bound T β α f := by
  rw [periodicKdVH2Bound_def]; exact le_max_left 0 _

private lemma periodic_abs_apply_le_rpow {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f T) (x : ℝ) :
    |f x| ≤ (2 * periodicKdVMomentum T f) ^ (1 / 2 : ℝ) / √T +
      √2 * (2 * periodicKdVMomentum T f) ^ (1 / 4 : ℝ) *
        (∫ y in (0 : ℝ)..T, deriv f y ^ 2) ^ (1 / 4 : ℝ) := by
  set E₀ := 2 * periodicKdVMomentum T f; set D₁ := ∫ y in (0 : ℝ)..T, deriv f y ^ 2
  have hE₀_eq : ∫ y in (0 : ℝ)..T, f y ^ 2 = E₀ := by
    dsimp only [E₀]; rw [periodicKdVMomentum_def]; ring
  have hE₀ : 0 ≤ E₀ := mul_nonneg zero_le_two (periodicKdVMomentum_nonneg hT.le f)
  have hD₁ : 0 ≤ D₁ := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hag :=
    PaperLib.Sobolev.Periodic.sq_le_intervalIntegral_add_two_mul_sqrt hT hf hper x
  rw [hE₀_eq] at hag
  set a := E₀ ^ (1 / 2 : ℝ) / √T; set b := √2 * E₀ ^ (1 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha2 : a ^ 2 = T⁻¹ * E₀ := by
    dsimp only [a]; rw [div_pow, Real.sq_sqrt hT.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hE₀]
    norm_num; ring
  have hb2 : b ^ 2 = 2 * √E₀ * √D₁ := by
    dsimp only [b]
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (E₀ ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hE₀, ← Real.rpow_natCast (D₁ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hD₁]
    norm_num; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hsq : |f x| ^ 2 ≤ (a + b) ^ 2 := by
    rw [sq_abs]; nlinarith [hag, ha2, hb2, mul_nonneg ha0 hb0]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg ha0 hb0)).2

/-- **Static periodic $\dot{H}^1$ bound from momentum and Hamiltonian.** For `0 < T`, `β ≠ 0`,
`α : ℝ`, and any `C^1`, `T`-periodic profile `f : ℝ → ℝ`,
`∫ y in 0..T, deriv f y ^ 2 ≤ periodicKdVH1Bound T β α f`. -/
theorem periodic_integral_deriv_sq_le {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f T) :
    (∫ y in (0 : ℝ)..T, deriv f y ^ 2) ≤ periodicKdVH1Bound T β α f := by
  set E₀ := 2 * periodicKdVMomentum T f; set H₀ := |periodicKdVHamiltonian T β α f|
  set D₁ := ∫ y in (0 : ℝ)..T, deriv f y ^ 2
  set R := E₀ ^ (1 / 2 : ℝ) / √T + √2 * E₀ ^ (1 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ)
  have hE₀ : 0 ≤ E₀ := mul_nonneg zero_le_two (periodicKdVMomentum_nonneg hT.le f)
  have hD₁ : 0 ≤ D₁ := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hE₀_eq : ∫ y in (0 : ℝ)..T, f y ^ 2 = E₀ := by
    dsimp only [E₀]; rw [periodicKdVMomentum_def]; ring
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hint1 : IntervalIntegrable (fun y ↦ (β / 2) * deriv f y ^ 2) volume 0 T :=
    (continuous_const.mul (hf'_cont.pow 2)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun y ↦ (α / 6) * f y ^ 3) volume 0 T :=
    (by fun_prop : Continuous fun y ↦ (α / 6) * f y ^ 3).intervalIntegrable 0 T
  have hH_split : periodicKdVHamiltonian T β α f =
      (β / 2) * D₁ - (α / 6) * ∫ y in (0 : ℝ)..T, f y ^ 3 := by
    rw [periodicKdVHamiltonian_def, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcube_le : ∫ y in (0 : ℝ)..T, |f y| ^ 3 ≤
      (1 / √T) * E₀ ^ (3 / 2 : ℝ) + √2 * E₀ ^ (5 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ) := by
    have hmono : ∫ y in (0 : ℝ)..T, |f y| ^ 3 ≤ ∫ y in (0 : ℝ)..T, R * f y ^ 2 := by
      refine intervalIntegral.integral_mono_on (μ := volume) hT.le
        ((by fun_prop : Continuous fun y ↦ |f y| ^ 3).intervalIntegrable 0 T)
        ((by fun_prop : Continuous fun y ↦ R * f y ^ 2).intervalIntegrable 0 T) fun y _ ↦ ?_
      rw [show |f y| ^ 3 = |f y| * f y ^ 2 by linear_combination |f y| * sq_abs (f y)]
      exact mul_le_mul_of_nonneg_right (periodic_abs_apply_le_rpow hT hf hper y) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul, hE₀_eq] at hmono
    have hp1 : E₀ ^ (1 / 2 : ℝ) * E₀ = E₀ ^ (3 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one E₀]; rw [← Real.rpow_add' hE₀ (by norm_num)]; norm_num
    have hp2 : E₀ ^ (1 / 4 : ℝ) * E₀ = E₀ ^ (5 / 4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one E₀]; rw [← Real.rpow_add' hE₀ (by norm_num)]; norm_num
    exact hmono.trans_eq (by
      calc R * E₀ = (1 / √T) * (E₀ ^ (1 / 2 : ℝ) * E₀) +
              √2 * (E₀ ^ (1 / 4 : ℝ) * E₀) * D₁ ^ (1 / 4 : ℝ) := by dsimp only [R]; ring
        _ = (1 / √T) * E₀ ^ (3 / 2 : ℝ) + √2 * E₀ ^ (5 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ) := by
              rw [hp1, hp2])
  have habs_int : |∫ y in (0 : ℝ)..T, f y ^ 3| ≤ ∫ y in (0 : ℝ)..T, |f y| ^ 3 :=
    (intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun y ↦ f y ^ 3)
      hT.le).trans_eq (intervalIntegral.integral_congr fun y _ ↦ abs_pow (f y) 3)
  have hlin0 := half_abs_mul_le_abs_add β (periodicKdVHamiltonian T β α f) α hD₁
    (by linarith [hH_split]) habs_int
  have hlin : (|β| / 2) * D₁ ≤ (H₀ + (|α| / (6 * √T)) * E₀ ^ (3 / 2 : ℝ)) +
      (√2 * |α| / 6) * E₀ ^ (5 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hcube_le (by positivity : 0 ≤ |α| / 6)
    linarith [show (|α| / 6) * ((1 / √T) * E₀ ^ (3 / 2 : ℝ) +
        √2 * E₀ ^ (5 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ)) =
      (|α| / (6 * √T)) * E₀ ^ (3 / 2 : ℝ) +
        (√2 * |α| / 6) * E₀ ^ (5 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ) by ring]
  have habs := le_of_half_mul_le_add_rpow_quarter (abs_pos.mpr hβ)
    (by positivity : 0 ≤ √2 * |α| / 6) hE₀ hD₁ hlin
  rw [periodicKdVH1Bound_def]; refine habs.trans_eq ?_
  rw [show (√2 * |α| / 6) / |β| = √2 * |α| / (6 * |β|) by ring,
    show (5 / 4 : ℝ) * (4 / 3 : ℝ) = 5 / 3 by norm_num]; ring

/-- **Static periodic $L^\infty$ bound from momentum and Hamiltonian.** For `0 < T`, `β ≠ 0`,
`α : ℝ`, any `C^1`, `T`-periodic `f : ℝ → ℝ`, and `x : ℝ`, `(f x) ^ 2` is bounded by
`(2 * periodicKdVMomentum T f) / T + 2 * √((2 * periodicKdVMomentum T f) *
periodicKdVH1Bound T β α f)`. -/
theorem periodic_sq_apply_le {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f T) (x : ℝ) :
    (f x) ^ 2 ≤ (2 * periodicKdVMomentum T f) / T +
      2 * √((2 * periodicKdVMomentum T f) * periodicKdVH1Bound T β α f) := by
  set E₀ := 2 * periodicKdVMomentum T f
  have hE₀ : 0 ≤ E₀ := mul_nonneg zero_le_two (periodicKdVMomentum_nonneg hT.le f)
  have hE₀_eq : ∫ y in (0 : ℝ)..T, f y ^ 2 = E₀ := by
    dsimp only [E₀]; rw [periodicKdVMomentum_def]; ring
  have hag :=
    PaperLib.Sobolev.Periodic.sq_le_intervalIntegral_add_two_mul_sqrt hT hf hper x
  rw [hE₀_eq] at hag
  have hB₁ := Real.sqrt_le_sqrt (periodic_integral_deriv_sq_le hT hβ α hf hper)
  calc (f x) ^ 2 ≤ T⁻¹ * E₀ + 2 * √E₀ * √(∫ y in (0 : ℝ)..T, deriv f y ^ 2) := hag
    _ ≤ T⁻¹ * E₀ + 2 * √E₀ * √(periodicKdVH1Bound T β α f) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hB₁ (by positivity)) _
    _ = E₀ / T + 2 * √(E₀ * periodicKdVH1Bound T β α f) := by
        rw [inv_mul_eq_div, mul_assoc, ← Real.sqrt_mul hE₀]

/-- **Static periodic $\dot{H}^2$ bound from momentum, Hamiltonian, and Gardner invariant.** For
`0 < T`, `β ≠ 0`, `α : ℝ`, and any `C^2`, `T`-periodic profile `f : ℝ → ℝ`,
`∫ y in 0..T, iteratedDeriv 2 f y ^ 2 ≤ periodicKdVH2Bound T β α f`. -/
theorem periodic_integral_iteratedDeriv_two_sq_le {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) :
    (∫ y in (0 : ℝ)..T, iteratedDeriv 2 f y ^ 2) ≤ periodicKdVH2Bound T β α f := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  set E₀ := 2 * periodicKdVMomentum T f; set B₁ := periodicKdVH1Bound T β α f
  set D₁ := ∫ y in (0 : ℝ)..T, deriv f y ^ 2; set D₂ := ∫ y in (0 : ℝ)..T, iteratedDeriv 2 f y ^ 2
  set R := E₀ ^ (1 / 2 : ℝ) / √T + √2 * E₀ ^ (1 / 4 : ℝ) * D₁ ^ (1 / 4 : ℝ)
  have hb : 0 < |β| := abs_pos.mpr hβ
  have hE₀ : 0 ≤ E₀ := mul_nonneg zero_le_two (periodicKdVMomentum_nonneg hT.le f)
  have hD₁ : 0 ≤ D₁ := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hB₁ : 0 ≤ B₁ := periodicKdVH1Bound_nonneg hT.le β α f
  have hD₁_le : D₁ ≤ B₁ := periodic_integral_deriv_sq_le hT hβ α hf1 hper
  have hf_cont : Continuous f := hf1.continuous
  have hf'_cont : Continuous (deriv f) := hf1.continuous_deriv le_rfl
  have hf''_cont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have hint1 : IntervalIntegrable (fun y ↦ (β ^ 2 / 2) * iteratedDeriv 2 f y ^ 2) volume 0 T :=
    (continuous_const.mul (hf''_cont.pow 2)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun y ↦ (5 / 6) * β * α * f y * deriv f y ^ 2) volume 0 T :=
    (((continuous_const.mul hf_cont).mul (hf'_cont.pow 2))).intervalIntegrable 0 T
  have hint3 : IntervalIntegrable (fun y ↦ (5 / 72) * α ^ 2 * f y ^ 4) volume 0 T :=
    (by fun_prop : Continuous fun y ↦ (5 / 72) * α ^ 2 * f y ^ 4).intervalIntegrable 0 T
  have hI_split : periodicKdVGardnerInvariant T β α f =
      (β ^ 2 / 2) * D₂ - (5 / 6) * β * α * (∫ y in (0 : ℝ)..T, f y * deriv f y ^ 2) +
        (5 / 72) * α ^ 2 * ∫ y in (0 : ℝ)..T, f y ^ 4 := by
    rw [periodicKdVGardnerInvariant_def, intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2]
    have hm : (fun y : ℝ ↦ (5 / 6) * β * α * f y * deriv f y ^ 2) =
        fun y : ℝ ↦ ((5 / 6) * β * α) * (f y * deriv f y ^ 2) := funext fun _ ↦ by ring
    rw [hm, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hquartic : 0 ≤ (5 / 72) * α ^ 2 * ∫ y in (0 : ℝ)..T, f y ^ 4 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity)
  have hmix_le : ∫ y in (0 : ℝ)..T, |f y| * deriv f y ^ 2 ≤
      (1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ) := by
    have hmono : ∫ y in (0 : ℝ)..T, |f y| * deriv f y ^ 2 ≤ ∫ y in (0 : ℝ)..T, R * deriv f y ^ 2 :=
      intervalIntegral.integral_mono_on (μ := volume) hT.le
        ((by fun_prop : Continuous fun y ↦ |f y| * deriv f y ^ 2).intervalIntegrable 0 T)
        ((by fun_prop : Continuous fun y ↦ R * deriv f y ^ 2).intervalIntegrable 0 T)
        fun y _ ↦ mul_le_mul_of_nonneg_right (periodic_abs_apply_le_rpow hT hf1 hper y)
          (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hR_le : R ≤ E₀ ^ (1 / 2 : ℝ) / √T + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (1 / 4 : ℝ) := by
      dsimp only [R]; gcongr
    have hB_pow : B₁ ^ (1 / 4 : ℝ) * B₁ = B₁ ^ (5 / 4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one B₁]; rw [← Real.rpow_add' hB₁ (by norm_num)]; norm_num
    refine (hmono.trans (mul_le_mul hR_le hD₁_le hD₁ (by positivity))).trans_eq ?_
    calc (E₀ ^ (1 / 2 : ℝ) / √T + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (1 / 4 : ℝ)) * B₁
        = (1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ +
            √2 * E₀ ^ (1 / 4 : ℝ) * (B₁ ^ (1 / 4 : ℝ) * B₁) := by ring
      _ = (1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ) := by
          rw [hB_pow]
  have habs_int : |∫ y in (0 : ℝ)..T, f y * deriv f y ^ 2| ≤
      ∫ y in (0 : ℝ)..T, |f y| * deriv f y ^ 2 :=
    (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun y ↦ f y * deriv f y ^ 2) hT.le).trans_eq
      (intervalIntegral.integral_congr fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (deriv f y))])
  have hlin : (β ^ 2 / 2) * D₂ ≤ periodicKdVGardnerInvariant T β α f + (5 / 6) * |β| * |α| *
      ((1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ)) := by
    linarith [five_sixths_mul_le_abs β α habs_int,
      mul_le_mul_of_nonneg_left hmix_le (by positivity : 0 ≤ (5 / 6) * |β| * |α|)]
  have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / β ^ 2)
  have hlhs : (2 / β ^ 2) * ((β ^ 2 / 2) * D₂) = D₂ := by
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ; field_simp [hβ2]
  have hcoeff : (2 / β ^ 2) * ((5 / 6) * |β| * |α|) = 5 * |α| / (3 * |β|) := by
    rw [← sq_abs]; field_simp [hb.ne']; ring
  rw [periodicKdVH2Bound_def]; refine le_trans ?_ (le_max_right 0 _)
  calc D₂ = (2 / β ^ 2) * ((β ^ 2 / 2) * D₂) := hlhs.symm
    _ ≤ (2 / β ^ 2) * periodicKdVGardnerInvariant T β α f + ((2 / β ^ 2) * ((5 / 6) * |β| * |α|)) *
          ((1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ)) := by
          linarith
    _ = (2 / β ^ 2) * periodicKdVGardnerInvariant T β α f + (5 * |α| / (3 * |β|)) *
          ((1 / √T) * E₀ ^ (1 / 2 : ℝ) * B₁ + √2 * E₀ ^ (1 / 4 : ℝ) * B₁ ^ (5 / 4 : ℝ)) := by
          rw [hcoeff]

/-- **Static periodic $W^{1,\infty}$ slope bound from conserved functionals.** For `0 < T`,
`β ≠ 0`, `α : ℝ`, any `C^2`, `T`-periodic profile `f : ℝ → ℝ`, and `x : ℝ`,
`(deriv f x) ^ 2 ≤ √(periodicKdVH1Bound T β α f * periodicKdVH2Bound T β α f)`. -/
theorem periodic_deriv_sq_apply_le {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) (x : ℝ) :
    (deriv f x) ^ 2 ≤ √(periodicKdVH1Bound T β α f * periodicKdVH2Bound T β α f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hf11 : ContDiff ℝ (1 + 1) f := by rwa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf11).2.2
  have hmean : ∫ y in (0 : ℝ)..T, deriv f y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ ((hf1.differentiable one_ne_zero) y).hasDerivAt)
      ((hf1.continuous_deriv le_rfl).intervalIntegrable 0 T)]
    simpa using sub_eq_zero.mpr (hper 0)
  have hag :=
    PaperLib.Sobolev.Periodic.sq_le_sqrt_intervalIntegral_mul_of_zero_mean hT hdf hper.deriv hmean x
  have hd2 : (fun y ↦ deriv (deriv f) y ^ 2) = fun y ↦ iteratedDeriv 2 f y ^ 2 := by
    ext y; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [hd2] at hag
  have h1 := Real.sqrt_le_sqrt (periodic_integral_deriv_sq_le hT hβ α hf1 hper)
  have h2 := Real.sqrt_le_sqrt (periodic_integral_iteratedDeriv_two_sq_le hT hβ α hf hper)
  exact (hag.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
    (Real.sqrt_mul (periodicKdVH1Bound_nonneg hT.le β α f) _).symm

/-! #### Uniform-in-time periodic KdV evolution estimates -/

/-- **Time invariance of `periodicKdVH1Bound`** along any jointly `C^4`, spatially `T`-periodic
classical KdV solution `u`. -/
theorem periodicKdVH1Bound_eq {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₁ t₂ : ℝ) :
    periodicKdVH1Bound T β α (u t₁) = periodicKdVH1Bound T β α (u t₂) := by
  simp only [periodicKdVH1Bound_def,
    periodicKdVMomentum_eq (hu.of_le (by norm_num)) hper hsol t₁ t₂,
    periodicKdVHamiltonian_eq hu hper hsol t₁ t₂]

/-- **Time invariance of `periodicKdVH2Bound`** along any jointly `C^5`, spatially `T`-periodic
classical KdV solution `u`. -/
theorem periodicKdVH2Bound_eq {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₁ t₂ : ℝ) :
    periodicKdVH2Bound T β α (u t₁) = periodicKdVH2Bound T β α (u t₂) := by
  simp only [periodicKdVH2Bound_def,
    periodicKdVMomentum_eq (hu.of_le (by norm_num)) hper hsol t₁ t₂,
    periodicKdVGardnerInvariant_eq hu hper hsol t₁ t₂,
    periodicKdVH1Bound_eq (hu.of_le (by norm_num)) hper hsol t₁ t₂]

/-- **Exact periodic $L^2$ norm conservation from initial data** along any jointly `C^1`, spatially
`T`-periodic classical KdV solution `u`. -/
theorem periodic_integral_sq_eq_initial {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₀ t : ℝ) :
    (∫ y in (0 : ℝ)..T, u t y ^ 2) = 2 * periodicKdVMomentum T (u t₀) := by
  rw [← periodicKdVMomentum_eq hu hper hsol t t₀, periodicKdVMomentum_def]; ring

/-- **Uniform-in-time global periodic $\dot{H}^1$ bound from initial data** along any jointly `C^4`,
spatially `T`-periodic classical KdV solution `u` with `0 < T` and `β ≠ 0`. -/
theorem periodic_integral_deriv_sq_le_initial {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hper : ∀ t : ℝ, Function.Periodic (u t) T) (hsol : IsKdVSolution β α u) (t₀ t : ℝ) :
    (∫ y in (0 : ℝ)..T, deriv (u t) y ^ 2) ≤ periodicKdVH1Bound T β α (u t₀) := by
  rw [← periodicKdVH1Bound_eq hu hper hsol t t₀]
  exact periodic_integral_deriv_sq_le hT hβ α
    (f := u t)
    ((hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by norm_num)) (hper t)

/-- **Uniform-in-time global periodic $\dot{H}^2$ bound from initial data** along any jointly `C^5`,
spatially `T`-periodic classical KdV solution `u` with `0 < T` and `β ≠ 0`. -/
theorem periodic_integral_iteratedDeriv_two_sq_le_initial {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0)
    (α : ℝ) {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 5 (Function.uncurry u))
    (hper : ∀ t : ℝ, Function.Periodic (u t) T) (hsol : IsKdVSolution β α u) (t₀ t : ℝ) :
    (∫ y in (0 : ℝ)..T, iteratedDeriv 2 (u t) y ^ 2) ≤ periodicKdVH2Bound T β α (u t₀) := by
  rw [← periodicKdVH2Bound_eq hu hper hsol t t₀]
  exact periodic_integral_iteratedDeriv_two_sq_le hT hβ α
    (f := u t)
    ((hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by norm_num)) (hper t)

/-- **Uniform-in-time global periodic $L^\infty$ bound from initial data** along any jointly `C^4`,
spatially `T`-periodic classical KdV solution `u` with `0 < T` and `β ≠ 0`. -/
theorem periodic_sq_apply_le_initial {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hper : ∀ t : ℝ, Function.Periodic (u t) T) (hsol : IsKdVSolution β α u) (t₀ t x : ℝ) :
    (u t x) ^ 2 ≤ (2 * periodicKdVMomentum T (u t₀)) / T +
      2 * √((2 * periodicKdVMomentum T (u t₀)) * periodicKdVH1Bound T β α (u t₀)) := by
  rw [← periodicKdVMomentum_eq (hu.of_le (by norm_num)) hper hsol t t₀,
    ← periodicKdVH1Bound_eq hu hper hsol t t₀]
  exact periodic_sq_apply_le hT hβ α
    (f := u t)
    ((hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by norm_num)) (hper t) x

/-- **Uniform-in-time global periodic $W^{1,\infty}$ slope bound from initial data** along any
jointly `C^5`, spatially `T`-periodic classical KdV solution `u` with `0 < T` and `β ≠ 0`. -/
theorem periodic_deriv_sq_apply_le_initial {T β : ℝ} (hT : 0 < T) (hβ : β ≠ 0) (α : ℝ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 5 (Function.uncurry u))
    (hper : ∀ t : ℝ, Function.Periodic (u t) T) (hsol : IsKdVSolution β α u) (t₀ t x : ℝ) :
    (deriv (u t) x) ^ 2 ≤
      √(periodicKdVH1Bound T β α (u t₀) * periodicKdVH2Bound T β α (u t₀)) := by
  rw [← periodicKdVH1Bound_eq (hu.of_le (by norm_num)) hper hsol t t₀,
    ← periodicKdVH2Bound_eq hu hper hsol t t₀]
  exact periodic_deriv_sq_apply_le hT hβ α
    (f := u t)
    ((hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by norm_num)) (hper t) x

/-! ### Non-vacuity witnesses -/

/-- **Active non-vacuity witness for the whole-line KdV Hamiltonian $L^\infty$ bound.** For any
`β ≠ 0` and `α : ℝ`, there exists `f : 𝓢(ℝ, ℝ)` with `0 < (f 0) ^ 4` satisfying
`PaperLib.SchwartzMap.pow_four_apply_le_kdvHamiltonian`. -/
theorem exists_schwartz_pos_kdvHamiltonian_apriori {β : ℝ} (hβ : β ≠ 0) (α : ℝ) :
    ∃ f : 𝓢(ℝ, ℝ), 0 < (f 0) ^ 4 ∧ (f 0) ^ 4 ≤ ‖f.toLp 2‖ ^ 2 *
      ((4 / |β|) * |PaperLib.SchwartzMap.kdvHamiltonian β α f| +
        3 * (|α| / (6 * |β|)) ^ (4 / 3 : ℝ) * ‖f.toLp 2‖ ^ (10 / 3 : ℝ)) := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : 𝓢(ℝ, ℝ) := B.hasCompactSupport.toSchwartzMap B.contDiff
  have hf0 : f 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  exact ⟨f, by simp [hf0], PaperLib.SchwartzMap.pow_four_apply_le_kdvHamiltonian hβ α f 0⟩

/-- **Active non-vacuity witness for the periodic $W^{1,\infty}$ and $H^1$/$H^2$ bounds.** For any
`β ≠ 0` and `α : ℝ`, `x ↦ sin (2 * π * x)` is `C^2` and `1`-periodic with `0 < (deriv f 0) ^ 2`
bounded by `√(periodicKdVH1Bound 1 β α f * periodicKdVH2Bound 1 β α f)`. -/
theorem exists_periodic_pos_deriv_sq_bound {β : ℝ} (hβ : β ≠ 0) (α : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ Function.Periodic f 1 ∧ 0 < (deriv f 0) ^ 2 ∧
      (deriv f 0) ^ 2 ≤ √(periodicKdVH1Bound 1 β α f * periodicKdVH2Bound 1 β α f) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin (2 * π * x)
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hper : Function.Periodic f 1 := fun x ↦ by
    dsimp [f]; rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.sin_add_two_pi]
  have hd0 : deriv f 0 = 2 * π := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * π * x) (2 * π) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
    have h2 : HasDerivAt f (Real.cos (2 * π * 0) * (2 * π)) 0 :=
      (Real.hasDerivAt_sin (2 * π * 0)).comp 0 h1
    simpa using h2.deriv
  exact ⟨f, hf, hper, by rw [hd0]; positivity,
    periodic_deriv_sq_apply_le zero_lt_one hβ α hf hper 0⟩

/-- **Active non-vacuity witness for periodic global KdV flows.** For any `β ≠ 0` and `α : ℝ`,
there exists a jointly `C^6`, spatially `1`-periodic global classical KdV solution `u` with
`0 < 2 * periodicKdVMomentum 1 (u 0)` satisfying the uniform amplitude bound at every `(t, x)`. -/
theorem exists_periodic_kdvSolution_pos_energy {β : ℝ} (hβ : β ≠ 0) (α : ℝ) :
    ∃ u : ℝ → ℝ → ℝ, ContDiff ℝ 6 (Function.uncurry u) ∧
      (∀ t : ℝ, Function.Periodic (u t) 1) ∧ IsKdVSolution β α u ∧
      0 < 2 * periodicKdVMomentum 1 (u 0) ∧
      ∀ t x : ℝ, (u t x) ^ 2 ≤ (2 * periodicKdVMomentum 1 (u 0)) / 1 +
        2 * √((2 * periodicKdVMomentum 1 (u 0)) * periodicKdVH1Bound 1 β α (u 0)) := by
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hu : ContDiff ℝ 6 (Function.uncurry u) := contDiff_const
  have hper : ∀ t : ℝ, Function.Periodic (u t) 1 := fun _ _ ↦ rfl
  have hsol : IsKdVSolution β α u := isKdVSolution_const β α 1
  have hpos : 0 < 2 * periodicKdVMomentum 1 (u 0) := by rw [periodicKdVMomentum_def]; simp [u]
  refine ⟨u, hu, hper, hsol, hpos, fun t x ↦ ?_⟩
  exact periodic_sq_apply_le_initial zero_lt_one hβ α (hu.of_le (by norm_num)) hper hsol 0 t x

end PaperLib.PDE

end
