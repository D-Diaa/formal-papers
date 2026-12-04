module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.HolomorphicIndex
public import PaperLib.Dynamics.RationalMap.MultiplierDegree.CriticalBasin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc

import PaperLib.Dynamics.Complex.Multiplier.Defs
import PaperLib.Dynamics.RationalMap.MultiplierDegree.PeriodicMultiplier
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Projective Holomorphic Fixed-Point Formula, Fatou Bounds, and Explicit Multiplier Spectra

This module develops the global projective holomorphic fixed-point formula on
$\mathbb{P}^1(\mathbb{C})$ for rational maps of arbitrary multiplicity, Fatou's fixed-point
bounds, periodic-point counting with multiplicity, and explicit multiplier spectra for power,
Chebyshev, and Lattès rational maps, under standard Lean axioms.

## Main results

- `PaperLib.Dynamics.MooreMyhillFatouBowen.ratHolomorphicIndex` and
  `ratHolomorphicIndex_conjugateGL`: projective holomorphic fixed-point index on
  `PaperLib.Dynamics.RationalSelfMap ℂ` with Möbius invariance.
- `PaperLib.Dynamics.MooreMyhillFatouBowen.rationalMap_holomorphicFixedPoint_sumEqOne`: global
  residue sum $\sum_{z \in \mathrm{Fix}(\varphi)} \iota(\varphi, z) = 1$ on
  $\mathbb{P}^1(\mathbb{C})$.
- `PaperLib.Dynamics.MooreMyhillFatouBowen.rationalMap_nonrepellingFixedPoint_exists`,
  `rationalMap_repellingOrParabolicOneFixedPoint_exists`, and `rationalMap_not_all_attracting`:
  Fatou's fixed-point bounds plus the strictly repelling sharpness witness `lattesTwoRatMap ℂ`.
- `PaperLib.Dynamics.MooreMyhillFatouBowen.periodicPoints_card_with_multiplicity`: exact
  $d^n + 1$ periodic-point count with multiplicity over algebraically closed fields.
- `PaperLib.Dynamics.MooreMyhillFatouBowen.lattesChebyshev_multiplierSpectrum_explicit`: explicit
  periodic multiplier spectra for `powerRatMap`, `chebyshevRatMap`, `lattesTwoRatMap`, and
  `ellipticLattesRatMap`.

## References

* J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, ISBN 978-0-691-12488-9.
* A. F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*,
  Graduate Texts in Mathematics 132, Springer-Verlag, New York, 1991,
  `doi:10.1007/978-1-4612-4422-6`, ISBN 978-0-387-97589-4.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Springer, New York, 2007,
  `doi:10.1007/978-0-387-69904-2`.
* P. Fatou, *Sur les équations fonctionnelles*, Bull. Soc. Math. France **47** (1919), 161–271,
  `doi:10.24033/bsmf.998`; **48** (1920), 208–314, `doi:10.24033/bsmf.1008`.
* M. Shishikura, *On the quasiconformal surgery of rational functions*, Ann. Sci. Éc. Norm. Supér.
  (4) **20** (1987), no. 1, 1–29, `doi:10.24033/asens.1522`.
-/

public section

open Dynamics

namespace PaperLib.Dynamics.MooreMyhillFatouBowen

open Polynomial Complex Filter Topology Metric Set OnePoint
open PaperLib.Dynamics (inversionGL inversionGL_apply)
open PaperLib.Dynamics.RationalSelfMap (fixPoly fixPoly_def fixPoly_natDegree_le
  fixPoly_ne_zero_of_two_le_deg fixMultiplicityAtInfty fixMultiplicityAtInfty_eq
  pos_fixMultiplicityAtInfty_iff evalOnePoint_coe_eq_self_iff hasDerivAt_evalFinite
  sum_fixedPoints_rootMultiplicity card_fixedPoints_with_multiplicity)
open scoped Real

/-! ### Section 1: Projective Holomorphic Fixed-Point Index -/

section ProjectiveIndex

private lemma inversionGL_inv_eq {K : Type*} [Field K] : (inversionGL K)⁻¹ = inversionGL K :=
  inv_eq_of_mul_eq_one_right (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [inversionGL_apply, Matrix.mul_apply,
      Fin.sum_univ_two])

private lemma ofGL_inversionGL_eq {K : Type*} [Field K] :
    RationalSelfMap.ofGL (inversionGL K) = RationalSelfMap.inv K :=
  RationalSelfMap.ext
    (by simp [RationalSelfMap.ofGL_num, RationalSelfMap.inv_num, inversionGL_apply])
    (by simp [RationalSelfMap.ofGL_den, RationalSelfMap.inv_den, inversionGL_apply])

private lemma inversionGL_smul_infty {K : Type*} [Field K] [DecidableEq K] :
    inversionGL K • (∞ : OnePoint K) = ((0 : K) : OnePoint K) := by
  rw [← RationalSelfMap.ofGL_evalOnePoint, ofGL_inversionGL_eq,
    RationalSelfMap.inv_evalOnePoint_infty]

private lemma inversionGL_smul_zero {K : Type*} [Field K] [DecidableEq K] :
    inversionGL K • ((0 : K) : OnePoint K) = (∞ : OnePoint K) := by
  rw [← RationalSelfMap.ofGL_evalOnePoint, ofGL_inversionGL_eq,
    RationalSelfMap.inv_evalOnePoint_zero]

private lemma homSubst_one_X_eq {R : Type*} [CommRing R] {d : ℕ} {f : Polynomial R}
    (hd : f.natDegree ≤ d) : homSubst d f 1 X = f.reflect d := by
  rw [homSubst_def]; ext k; simp only [finsetSum_coeff, one_pow, mul_one, coeff_C_mul_X_pow,
    coeff_reflect]
  by_cases hk : k ≤ d
  · rw [revAt_le hk, Finset.sum_eq_single (d - k)]
    · split_ifs <;> first | rfl | omega
    · intro i hi _; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs <;> first | rfl | omega
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · have hlt : d < k := lt_of_not_ge hk
    rw [revAt_eq_self_of_lt hlt, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hlt)]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); split_ifs <;> first | rfl | omega

private lemma conjugateGL_inversionGL_num_den {K : Type*} [Field K] (φ : RationalSelfMap K) :
    (φ.conjugateGL (inversionGL K)).num = φ.den.reflect φ.deg ∧
      (φ.conjugateGL (inversionGL K)).den = φ.num.reflect φ.deg := by
  have h1 : ∀ P Q : Polynomial K, homSubst 1 1 P Q = Q := fun _ _ ↦ by
    rw [homSubst_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [coeff_one]
  have hX : ∀ P Q : Polynomial K, homSubst 1 X P Q = P := fun _ _ ↦ by
    rw [homSubst_def, Finset.sum_range_succ, Finset.sum_range_one]; simp
  exact ⟨by rw [RationalSelfMap.conjugateGL_def, inversionGL_inv_eq, ofGL_inversionGL_eq,
      RationalSelfMap.comp_num, RationalSelfMap.inv_deg, RationalSelfMap.inv_num, h1,
      RationalSelfMap.comp_den, RationalSelfMap.inv_num, RationalSelfMap.inv_den,
      homSubst_one_X_eq φ.den_natDegree_le],
    by rw [RationalSelfMap.conjugateGL_def, inversionGL_inv_eq, ofGL_inversionGL_eq,
      RationalSelfMap.comp_den, RationalSelfMap.inv_deg, RationalSelfMap.inv_den, hX,
      RationalSelfMap.comp_num, RationalSelfMap.inv_num, RationalSelfMap.inv_den,
      homSubst_one_X_eq φ.num_natDegree_le]⟩

private lemma den_eval_ne_zero_of_fixed {K : Type*} [Field K] (φ : RationalSelfMap K) {x : K}
    (hfix : φ.evalOnePoint (x : OnePoint K) = (x : OnePoint K)) : φ.den.eval x ≠ 0 :=
  fun h0 ↦ (OnePoint.coe_ne_infty x).symm (by rwa [φ.evalOnePoint_coe_of_eq h0] at hfix)

private lemma evalFinite_eq_of_fixed {K : Type*} [Field K] (φ : RationalSelfMap K) {x : K}
    (hfix : φ.evalOnePoint (x : OnePoint K) = (x : OnePoint K)) : φ.evalFinite x = x := by
  rw [φ.evalOnePoint_coe_of_ne (den_eval_ne_zero_of_fixed φ hfix)] at hfix
  rw [RationalSelfMap.evalFinite_apply]; exact OnePoint.coe_injective hfix

private lemma analyticAt_poly_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ p.eval z :=
  p.differentiable.differentiableOn.analyticAt Filter.univ_mem

private lemma analyticAt_evalFinite (φ : RationalSelfMap ℂ) {x : ℂ}
    (hden : φ.den.eval x ≠ 0) : AnalyticAt ℂ φ.evalFinite x := by
  rw [show φ.evalFinite = fun w ↦ φ.num.eval w / φ.den.eval w from funext φ.evalFinite_apply]
  exact (analyticAt_poly_eval φ.num x).div (analyticAt_poly_eval φ.den x) hden

private lemma deriv_evalFinite_eq_chartDeriv (φ : RationalSelfMap ℂ) {x : ℂ}
    (hden : φ.den.eval x ≠ 0) : deriv φ.evalFinite x = φ.chartDeriv (x : OnePoint ℂ) :=
  (hasDerivAt_evalFinite φ
    (by rw [φ.evalOnePoint_coe_of_ne hden]; exact OnePoint.coe_ne_infty _)).deriv

private lemma evalOnePoint_eq_id_of_fixPoly_eq_zero {K : Type*} [Field K]
    (φ : RationalSelfMap K) (h0 : fixPoly φ = 0) : ∀ z : OnePoint K, φ.evalOnePoint z = z := by
  rw [fixPoly_def, sub_eq_zero] at h0
  obtain ⟨c, hc, hden_eq⟩ := Polynomial.isUnit_iff.mp
    (φ.coprime.isUnit_of_dvd' ⟨X, by rw [← h0, mul_comm]⟩ (dvd_refl _))
  have hc0 : c ≠ 0 := hc.ne_zero; have hnum_eq : φ.num = X * C c := by rw [← h0, ← hden_eq]
  intro z; cases z with
  | infty =>
    have hdeg : φ.deg = 1 := by
      rw [RationalSelfMap.deg_def, hnum_eq, ← hden_eq, natDegree_C, mul_comm,
        natDegree_C_mul hc0, natDegree_X]; simp
    exact φ.evalOnePoint_infty_of_eq (by rw [hdeg, ← hden_eq, coeff_C]; simp)
  | coe x =>
    rw [φ.evalOnePoint_coe_of_ne (by rw [← hden_eq, eval_C]; exact hc0), hnum_eq, ← hden_eq,
      eval_mul, eval_X, eval_C, mul_div_cancel_right₀ _ hc0]

/-- The projective holomorphic fixed-point index of a complex rational map `φ : RationalSelfMap ℂ`
at `z : OnePoint ℂ`, given by `Dynamics.holomorphicFixedPtIndex` on the affine chart at finite
fixed points and on `φ.conjugateGL (inversionGL ℂ)` at `∞`, and `0` away from fixed points. -/
noncomputable def ratHolomorphicIndex (φ : RationalSelfMap ℂ) (z : OnePoint ℂ) : ℂ :=
  have := Classical.propDecidable
  match z with
  | ∞ => if φ.evalOnePoint ∞ = ∞ then
      Dynamics.holomorphicFixedPtIndex (φ.conjugateGL (inversionGL ℂ)).evalFinite 0 else 0
  | (x : ℂ) => if φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) then
      Dynamics.holomorphicFixedPtIndex φ.evalFinite x else 0

/-- Evaluation of `ratHolomorphicIndex` at a finite point `x : ℂ`. -/
@[simp] theorem ratHolomorphicIndex_coe (φ : RationalSelfMap ℂ) (x : ℂ)
    [Decidable (φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ))] :
    ratHolomorphicIndex φ (x : OnePoint ℂ) =
      if φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) then
        Dynamics.holomorphicFixedPtIndex φ.evalFinite x else 0 := by
  unfold ratHolomorphicIndex; dsimp only; split_ifs <;> rfl

/-- Evaluation of `ratHolomorphicIndex` at `∞`. -/
@[simp] theorem ratHolomorphicIndex_infty (φ : RationalSelfMap ℂ)
    [Decidable (φ.evalOnePoint ∞ = ∞)] :
    ratHolomorphicIndex φ ∞ =
      if φ.evalOnePoint ∞ = ∞ then
        Dynamics.holomorphicFixedPtIndex (φ.conjugateGL (inversionGL ℂ)).evalFinite 0 else 0 := by
  unfold ratHolomorphicIndex; dsimp only; split_ifs <;> rfl

/-- Definitional expansion of `ratHolomorphicIndex`. -/
theorem ratHolomorphicIndex_def (φ : RationalSelfMap ℂ) (z : OnePoint ℂ)
    [DecidableEq (OnePoint ℂ)] :
    ratHolomorphicIndex φ z =
      match z with
      | ∞ => if φ.evalOnePoint ∞ = ∞ then
          Dynamics.holomorphicFixedPtIndex (φ.conjugateGL (inversionGL ℂ)).evalFinite 0 else 0
      | (x : ℂ) => if φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) then
          Dynamics.holomorphicFixedPtIndex φ.evalFinite x else 0 := by
  cases z with
  | infty => exact ratHolomorphicIndex_infty φ
  | coe x => exact ratHolomorphicIndex_coe φ x

/-- The projective holomorphic fixed-point index vanishes outside the fixed-point set. -/
theorem ratHolomorphicIndex_of_not_fixed (φ : RationalSelfMap ℂ) {z : OnePoint ℂ}
    (hz : φ.evalOnePoint z ≠ z) : ratHolomorphicIndex φ z = 0 := by
  classical
  cases z with
  | infty => rw [ratHolomorphicIndex_infty]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
  | coe x => rw [ratHolomorphicIndex_coe]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- At a finite fixed point `x : ℂ`, `ratHolomorphicIndex` agrees with
`Dynamics.holomorphicFixedPtIndex φ.evalFinite x`. -/
theorem ratHolomorphicIndex_coe_of_fixed (φ : RationalSelfMap ℂ) {x : ℂ}
    (hfix : φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ)) :
    ratHolomorphicIndex φ (x : OnePoint ℂ) = Dynamics.holomorphicFixedPtIndex φ.evalFinite x := by
  classical
  rw [ratHolomorphicIndex_coe]; exact ite_eq_left_iff.mpr fun h ↦ absurd hfix h

/-- When `∞` is fixed, `ratHolomorphicIndex φ ∞` equals the local holomorphic index at `0` of
`φ.conjugateGL (inversionGL ℂ)`. -/
theorem ratHolomorphicIndex_infty_of_fixed (φ : RationalSelfMap ℂ)
    (hfix : φ.evalOnePoint ∞ = ∞) :
    ratHolomorphicIndex φ ∞ =
      Dynamics.holomorphicFixedPtIndex (φ.conjugateGL (inversionGL ℂ)).evalFinite 0 := by
  classical
  rw [ratHolomorphicIndex_infty]; exact ite_eq_left_iff.mpr fun h ↦ absurd hfix h

/-- At any simple fixed point `z` (`φ.chartDeriv z ≠ 1`), the projective holomorphic index equals
`(1 - φ.chartDeriv z)⁻¹`. -/
theorem ratHolomorphicIndex_of_chartDeriv_ne_one (φ : RationalSelfMap ℂ) {z : OnePoint ℂ}
    (hfix : φ.evalOnePoint z = z) (hderiv : φ.chartDeriv z ≠ 1) :
    ratHolomorphicIndex φ z = (1 - φ.chartDeriv z)⁻¹ := by
  classical
  cases z with
  | coe x =>
    rw [ratHolomorphicIndex_coe_of_fixed φ hfix]
    have hden := den_eval_ne_zero_of_fixed φ hfix; have hd := deriv_evalFinite_eq_chartDeriv φ hden
    rw [Dynamics.holomorphicFixedPtIndex_of_deriv_ne_one (analyticAt_evalFinite φ hden)
      (evalFinite_eq_of_fixed φ hfix) (hd.symm ▸ hderiv), hd]
  | infty =>
    rw [ratHolomorphicIndex_infty_of_fixed φ hfix]
    set ψ := φ.conjugateGL (inversionGL ℂ)
    have hfix0 : ψ.evalOnePoint ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [← inversionGL_smul_infty (K := ℂ), RationalSelfMap.conjugateGL_evalOnePoint, hfix]
    have hden0 := den_eval_ne_zero_of_fixed ψ hfix0
    have hd0 : deriv ψ.evalFinite 0 = φ.chartDeriv ∞ := by
      rw [deriv_evalFinite_eq_chartDeriv ψ hden0]
      simpa [ψ, inversionGL_smul_infty, RationalSelfMap.cycleMultiplier_one] using
        periodicMultiplier_conjugacyInvariant (inversionGL ℂ) φ ∞ 1 (by simpa using hfix)
    rw [Dynamics.holomorphicFixedPtIndex_of_deriv_ne_one (analyticAt_evalFinite ψ hden0)
      (evalFinite_eq_of_fixed ψ hfix0) (hd0.symm ▸ hderiv), hd0]

/-- At any superattracting fixed point (`φ.chartDeriv z = 0`), the projective holomorphic index
equals `1`. -/
theorem ratHolomorphicIndex_eq_one_of_chartDeriv_zero (φ : RationalSelfMap ℂ) {z : OnePoint ℂ}
    (hfix : φ.evalOnePoint z = z) (hderiv : φ.chartDeriv z = 0) :
    ratHolomorphicIndex φ z = 1 := by
  rw [ratHolomorphicIndex_of_chartDeriv_ne_one φ hfix (by rw [hderiv]; norm_num), hderiv]; norm_num

private lemma isIsolatedHolomorphicFixedPt_of_fixPoly_ne_zero (φ : RationalSelfMap ℂ)
    (hfixPoly : fixPoly φ ≠ 0) {x : ℂ}
    (hfix : φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ)) :
    Dynamics.IsIsolatedHolomorphicFixedPt φ.evalFinite x := by
  rw [Dynamics.isIsolatedHolomorphicFixedPt_iff]
  have hden := den_eval_ne_zero_of_fixed φ hfix
  refine ⟨analyticAt_evalFinite φ hden, evalFinite_eq_of_fixed φ hfix, fun hid ↦ ?_⟩
  have hzero_ev : ∀ᶠ w in 𝓝 x, (fixPoly φ).eval w = 0 := by
    filter_upwards [hid,
      (analyticAt_poly_eval φ.den x).continuousAt.eventually_ne hden] with w hw hdw
    rw [fixPoly_def, eval_sub, eval_mul, eval_X, sub_eq_zero, ← eq_div_iff hdw,
      show φ.num.eval w / φ.den.eval w = w by simpa [RationalSelfMap.evalFinite_apply] using hw]
  have heq_on : Set.EqOn (fixPoly φ).eval (0 : ℂ → ℂ) Set.univ :=
    (show AnalyticOnNhd ℂ (fixPoly φ).eval Set.univ from
      fun w _ ↦ analyticAt_poly_eval (fixPoly φ) w).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ ↦ analyticAt_const) isPreconnected_univ (Set.mem_univ x) hzero_ev
  exact hfixPoly (Polynomial.funext fun w ↦ by simpa using heq_on (Set.mem_univ w))

private lemma evalFinite_eventuallyEq_of_evalOnePoint_eq {φ₁ φ₂ : RationalSelfMap ℂ}
    (heq : ∀ z : OnePoint ℂ, φ₁.evalOnePoint z = φ₂.evalOnePoint z) {x : ℂ}
    (hden₁ : φ₁.den.eval x ≠ 0) : φ₁.evalFinite =ᶠ[𝓝 x] φ₂.evalFinite := by
  filter_upwards [(analyticAt_poly_eval φ₁.den x).continuousAt.eventually_ne hden₁] with w hdw₁
  have h1 := heq (w : OnePoint ℂ); rw [φ₁.evalOnePoint_coe_of_ne hdw₁] at h1
  have hdw₂ : φ₂.den.eval w ≠ 0 := fun h0 ↦
    OnePoint.coe_ne_infty _ (by rwa [φ₂.evalOnePoint_coe_of_eq h0] at h1)
  rw [φ₂.evalOnePoint_coe_of_ne hdw₂] at h1
  rw [RationalSelfMap.evalFinite_apply, RationalSelfMap.evalFinite_apply]
  exact OnePoint.coe_injective h1

private lemma holomorphicFixedPtIndex_conjugateGL_finite (B : GL (Fin 2) ℂ)
    (ψ : RationalSelfMap ℂ) (hfixPoly : fixPoly ψ ≠ 0) {x y : ℂ}
    (hfix : ψ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ))
    (hBy : B • (x : OnePoint ℂ) = (y : OnePoint ℂ)) :
    Dynamics.holomorphicFixedPtIndex (ψ.conjugateGL B).evalFinite y =
      Dynamics.holomorphicFixedPtIndex ψ.evalFinite x := by
  classical
  set ψB := ψ.conjugateGL B; set M : Matrix (Fin 2) (Fin 2) ℂ := (B : Matrix (Fin 2) (Fin 2) ℂ)
  have hfixy : ψB.evalOnePoint (y : OnePoint ℂ) = (y : OnePoint ℂ) := by
    rw [← hBy, RationalSelfMap.conjugateGL_evalOnePoint, hfix]
  have hdenx := den_eval_ne_zero_of_fixed ψ hfix; have hdeny := den_eval_ne_zero_of_fixed ψB hfixy
  have hBx_ne : M 1 0 * x + M 1 1 ≠ 0 := fun h0 ↦
    OnePoint.coe_ne_infty y (by rw [← hBy, (OnePoint.smul_some_eq_infty_iff).mpr h0])
  set fM : ℂ → ℂ := (RationalSelfMap.ofGL B).evalFinite
  have hfM_denx : (RationalSelfMap.ofGL B).den.eval x ≠ 0 := by
    simpa [RationalSelfMap.ofGL_den, M] using hBx_ne
  have hfM_an : AnalyticAt ℂ fM x := analyticAt_evalFinite (RationalSelfMap.ofGL B) hfM_denx
  have hfM_x : fM x = y := by
    have h1 := RationalSelfMap.ofGL_evalOnePoint B (x : OnePoint ℂ)
    rw [hBy, (RationalSelfMap.ofGL B).evalOnePoint_coe_of_ne hfM_denx,
      ← RationalSelfMap.evalFinite_apply] at h1
    exact OnePoint.coe_injective h1
  have hfM_deriv : deriv fM x ≠ 0 := by
    have hq := (((hasDerivAt_id x).const_mul (M 0 0)).add_const (M 0 1)).div
      (((hasDerivAt_id x).const_mul (M 1 0)).add_const (M 1 1)) hBx_ne
    have hfun : ((fun w ↦ M 0 0 * w + M 0 1) / fun w ↦ M 1 0 * w + M 1 1) = fM := funext fun w ↦ by
      simp [fM, M, RationalSelfMap.evalFinite_apply, RationalSelfMap.ofGL_num,
        RationalSelfMap.ofGL_den]
    simp only [mul_one, id_eq] at hq; rw [hfun] at hq
    rw [hq.deriv, show M 0 0 * (M 1 0 * x + M 1 1) - (M 0 0 * x + M 0 1) * M 1 0 = M.det by
      rw [Matrix.det_fin_two]; ring]
    exact div_ne_zero (Matrix.GeneralLinearGroup.det B).ne_zero (pow_ne_zero 2 hBx_ne)
  have hconj : fM ∘ ψ.evalFinite =ᶠ[𝓝 x] ψB.evalFinite ∘ fM := by
    have hB_ev := (analyticAt_poly_eval (RationalSelfMap.ofGL B).den x).continuousAt.eventually_ne
      hfM_denx
    filter_upwards [(analyticAt_poly_eval ψ.den x).continuousAt.eventually_ne hdenx, hB_ev,
      (analyticAt_evalFinite ψ hdenx).continuousAt.eventually
        (by rw [evalFinite_eq_of_fixed ψ hfix]; exact hB_ev),
      hfM_an.continuousAt.eventually
        (by rw [hfM_x]; exact (analyticAt_poly_eval ψB.den y).continuousAt.eventually_ne hdeny)]
      with w hdw hBw hBψw hψBw
    simp only [Function.comp_apply]
    have h1 := ψ.conjugateGL_evalOnePoint B (w : OnePoint ℂ)
    rw [← RationalSelfMap.ofGL_evalOnePoint B (w : OnePoint ℂ),
      (RationalSelfMap.ofGL B).evalOnePoint_coe_of_ne hBw, ← RationalSelfMap.evalFinite_apply,
      ψB.evalOnePoint_coe_of_ne hψBw, ← RationalSelfMap.evalFinite_apply,
      ψ.evalOnePoint_coe_of_ne hdw, ← RationalSelfMap.evalFinite_apply,
      ← RationalSelfMap.ofGL_evalOnePoint B (ψ.evalFinite w : OnePoint ℂ),
      (RationalSelfMap.ofGL B).evalOnePoint_coe_of_ne hBψw,
      ← RationalSelfMap.evalFinite_apply] at h1
    exact (OnePoint.coe_injective h1).symm
  have hres := Dynamics.holomorphicFixedPtIndex_eq_of_eventuallyEq_comp
    (isIsolatedHolomorphicFixedPt_of_fixPoly_ne_zero ψ hfixPoly hfix) hfM_an hfM_deriv
    (by rw [hfM_x]; exact analyticAt_evalFinite ψB hdeny) hconj
  rwa [hfM_x] at hres

private lemma fixPoly_ne_zero_conjugateGL_complex (A : GL (Fin 2) ℂ) (φ : RationalSelfMap ℂ)
    (hfix : fixPoly φ ≠ 0) : (fixPoly (φ.conjugateGL A)) ≠ 0 := fun h0 ↦ by
  classical
  have hid := evalOnePoint_eq_id_of_fixPoly_eq_zero (φ.conjugateGL A) h0
  exact hfix (Polynomial.funext fun x ↦ by
    have h1 := φ.conjugateGL_evalOnePoint A (x : OnePoint ℂ); rw [hid] at h1
    simpa [Polynomial.IsRoot.def] using
      (evalOnePoint_coe_eq_self_iff φ x).mp (MulAction.injective A h1.symm))

private lemma ratHolomorphicIndex_eq_zero_of_evalOnePoint_eq_id (ψ : RationalSelfMap ℂ)
    (w : OnePoint ℂ) (hψ : ∀ u, ψ.evalOnePoint u = u) : ratHolomorphicIndex ψ w = 0 := by
  classical
  have hres0 : ∀ (χ : RationalSelfMap ℂ) (x : ℂ), (∀ u, χ.evalOnePoint u = u) →
      Dynamics.holomorphicFixedPtIndex χ.evalFinite x = 0 := fun χ x hχ ↦ by
    rw [show χ.evalFinite = id from funext fun t ↦ evalFinite_eq_of_fixed χ (hχ t),
      Dynamics.holomorphicFixedPtIndex_def,
      show (fun z : ℂ ↦ (z - id z)⁻¹) = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt (analyticAt_const (v := (0 : ℂ)))
  cases w with
  | coe x => rw [ratHolomorphicIndex_coe_of_fixed ψ (hψ _)]; exact hres0 ψ x hψ
  | infty =>
    rw [ratHolomorphicIndex_infty_of_fixed ψ (hψ _)]
    refine hres0 (ψ.conjugateGL (inversionGL ℂ)) 0 fun u ↦ ?_
    obtain ⟨v, rfl⟩ := MulAction.surjective (inversionGL ℂ) u
    exact (RationalSelfMap.conjugateGL_evalOnePoint _ _ _).trans (congrArg _ (hψ v))

/-- Möbius conjugacy invariance of the projective holomorphic fixed-point index on
`RationalSelfMap ℂ`. -/
theorem ratHolomorphicIndex_conjugateGL (A : GL (Fin 2) ℂ) (φ : RationalSelfMap ℂ)
    (z : OnePoint ℂ) :
    ratHolomorphicIndex (φ.conjugateGL A) (A • z) = ratHolomorphicIndex φ z := by
  classical
  by_cases hfix : φ.evalOnePoint z = z
  · have hfixA : (φ.conjugateGL A).evalOnePoint (A • z) = A • z := by
      rw [RationalSelfMap.conjugateGL_evalOnePoint, hfix]
    by_cases hfp : fixPoly φ = 0
    · have hid := evalOnePoint_eq_id_of_fixPoly_eq_zero φ hfp
      have hidA : ∀ w : OnePoint ℂ, (φ.conjugateGL A).evalOnePoint w = w := fun w ↦ by
        obtain ⟨u, rfl⟩ := MulAction.surjective A w
        exact (RationalSelfMap.conjugateGL_evalOnePoint _ _ _).trans (congrArg _ (hid u))
      rw [ratHolomorphicIndex_eq_zero_of_evalOnePoint_eq_id _ _ hidA,
        ratHolomorphicIndex_eq_zero_of_evalOnePoint_eq_id _ _ hid]
    · set J := inversionGL ℂ
      have hJJ : J * J = 1 := by
        change inversionGL ℂ * inversionGL ℂ = 1
        conv_lhs => arg 2; rw [← inversionGL_inv_eq]
        exact mul_inv_cancel _
      have hcomp : ∀ (B C : GL (Fin 2) ℂ) (ψ : RationalSelfMap ℂ) (u : OnePoint ℂ),
          ((ψ.conjugateGL C).conjugateGL B).evalOnePoint u =
            (ψ.conjugateGL (B * C)).evalOnePoint u := fun B C ψ u ↦ by
        obtain ⟨v, rfl⟩ := MulAction.surjective (B * C) u; dsimp only
        rw [RationalSelfMap.conjugateGL_evalOnePoint, mul_smul,
          RationalSelfMap.conjugateGL_evalOnePoint, RationalSelfMap.conjugateGL_evalOnePoint,
          ← mul_smul]
      have hstep : ∀ {ψ χ : RationalSelfMap ℂ} {B : GL (Fin 2) ℂ} {x y : ℂ},
          fixPoly ψ ≠ 0 → ψ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) →
          B • (x : OnePoint ℂ) = (y : OnePoint ℂ) →
          (∀ u, χ.evalOnePoint u = (ψ.conjugateGL B).evalOnePoint u) →
          Dynamics.holomorphicFixedPtIndex χ.evalFinite y =
            Dynamics.holomorphicFixedPtIndex ψ.evalFinite x :=
        fun {ψ χ B x y} hfp' hx' hBy heq ↦ by
        have hy' : χ.evalOnePoint (y : OnePoint ℂ) = (y : OnePoint ℂ) := by
          rw [heq, ← hBy, RationalSelfMap.conjugateGL_evalOnePoint, hx']
        exact (Dynamics.holomorphicFixedPtIndex_congr
          (evalFinite_eventuallyEq_of_evalOnePoint_eq heq (den_eval_ne_zero_of_fixed χ hy'))).trans
          (holomorphicFixedPtIndex_conjugateGL_finite B ψ hfp' hx' hBy)
      cases z with
      | coe x =>
        rw [ratHolomorphicIndex_coe_of_fixed φ hfix]
        cases hAz : A • (x : OnePoint ℂ) with
        | coe y =>
          rw [ratHolomorphicIndex_coe_of_fixed (φ.conjugateGL A) (hAz ▸ hfixA)]
          exact holomorphicFixedPtIndex_conjugateGL_finite A φ hfp hfix hAz
        | infty =>
          rw [ratHolomorphicIndex_infty_of_fixed (φ.conjugateGL A) (hAz ▸ hfixA)]
          exact hstep hfp hfix (by rw [mul_smul, hAz, inversionGL_smul_infty]) (hcomp J A φ)
      | infty =>
        rw [ratHolomorphicIndex_infty_of_fixed φ hfix]
        set ψ := φ.conjugateGL J; have hψfp := fixPoly_ne_zero_conjugateGL_complex J φ hfp
        have hψfix : ψ.evalOnePoint ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
          rw [← inversionGL_smul_infty (K := ℂ), RationalSelfMap.conjugateGL_evalOnePoint, hfix]
        cases hAinf : A • (∞ : OnePoint ℂ) with
        | coe y =>
          rw [ratHolomorphicIndex_coe_of_fixed (φ.conjugateGL A) (hAinf ▸ hfixA)]
          exact hstep hψfp hψfix (by rw [mul_smul, inversionGL_smul_zero, hAinf])
            fun u ↦ by rw [hcomp (A * J) J φ u, mul_assoc, hJJ, mul_one]
        | infty =>
          rw [ratHolomorphicIndex_infty_of_fixed (φ.conjugateGL A) (hAinf ▸ hfixA)]
          exact hstep hψfp hψfix
            (by rw [mul_smul, inversionGL_smul_zero, mul_smul, hAinf, inversionGL_smul_infty])
            fun u ↦ by rw [hcomp J A φ u, hcomp (J * A * J) J φ u, mul_assoc (J * A), hJJ, mul_one]
  · have hnotA : (φ.conjugateGL A).evalOnePoint (A • z) ≠ A • z := fun heq ↦
      hfix (MulAction.injective A (by rwa [RationalSelfMap.conjugateGL_evalOnePoint] at heq))
    rw [ratHolomorphicIndex_of_not_fixed _ hnotA, ratHolomorphicIndex_of_not_fixed _ hfix]

/-- The finite set of all fixed points of `φ : RationalSelfMap ℂ` on `OnePoint ℂ` (exact whenever
`fixPoly φ ≠ 0`). -/
noncomputable def ratFixedFinset (φ : RationalSelfMap ℂ) : Finset (OnePoint ℂ) :=
  have := Classical.decEq ℂ; have := Classical.decEq (OnePoint ℂ)
  (fixPoly φ).roots.toFinset.image ((↑) : ℂ → OnePoint ℂ) ∪ if φ.evalOnePoint ∞ = ∞ then {∞} else ∅

/-- Definitional expansion of `ratFixedFinset`. -/
theorem ratFixedFinset_def (φ : RationalSelfMap ℂ) [DecidableEq ℂ] [DecidableEq (OnePoint ℂ)] :
    ratFixedFinset φ =
      (fixPoly φ).roots.toFinset.image ((↑) : ℂ → OnePoint ℂ) ∪
        if φ.evalOnePoint ∞ = ∞ then {∞} else ∅ := by
  unfold ratFixedFinset; ext z
  simp only [Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]; split_ifs <;> rfl

/-- Membership characterization for `ratFixedFinset` whenever `fixPoly φ ≠ 0`. -/
@[simp, grind =] theorem mem_ratFixedFinset_iff (φ : RationalSelfMap ℂ) (hfix : fixPoly φ ≠ 0)
    (z : OnePoint ℂ) : z ∈ ratFixedFinset φ ↔ φ.evalOnePoint z = z := by
  classical
  rw [ratFixedFinset_def]
  cases z with
  | infty =>
    simp only [Finset.mem_union, Finset.mem_image, OnePoint.coe_ne_infty, and_false,
      exists_false, false_or]
    split_ifs with h <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty, true_iff, false_iff] <;> exact h
  | coe x =>
    simp only [Finset.mem_union, Finset.mem_image, OnePoint.coe_injective.eq_iff, exists_eq_right,
      Multiset.mem_toFinset, Polynomial.mem_roots hfix, evalOnePoint_coe_eq_self_iff φ]
    split_ifs <;> simp [OnePoint.coe_ne_infty]

/-- Cardinality upper bound `|ratFixedFinset φ| ≤ φ.deg + 1` whenever `fixPoly φ ≠ 0`. -/
theorem card_ratFixedFinset_le (φ : RationalSelfMap ℂ) (hfix : fixPoly φ ≠ 0) :
    (ratFixedFinset φ).card ≤ φ.deg + 1 := by
  classical
  have hcount := card_fixedPoints_with_multiplicity φ hfix
  have hcard_fin : ((fixPoly φ).roots.toFinset.image ((↑) : ℂ → OnePoint ℂ)).card ≤
      (fixPoly φ).roots.card := by
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]; exact Multiset.toFinset_card_le _
  rw [ratFixedFinset_def]
  split_ifs with hinf
  · have hpos := (pos_fixMultiplicityAtInfty_iff φ hfix).mpr hinf
    have hle := Finset.card_union_le
      ((fixPoly φ).roots.toFinset.image ((↑) : ℂ → OnePoint ℂ)) ({∞} : Finset (OnePoint ℂ))
    simp only [Finset.card_singleton] at hle; omega
  · simp only [Finset.union_empty]; omega

private lemma sum_ratFixedFinset_eq_fin_add_infty (φ : RationalSelfMap ℂ) [DecidableEq ℂ] :
    ∑ z ∈ ratFixedFinset φ, ratHolomorphicIndex φ z =
      (∑ x ∈ (fixPoly φ).roots.toFinset, ratHolomorphicIndex φ (x : OnePoint ℂ)) +
        ratHolomorphicIndex φ ∞ := by
  classical
  rw [ratFixedFinset_def]
  split_ifs with hinf
  · rw [Finset.sum_union (by simp [Finset.disjoint_singleton_right]), Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ h ↦ OnePoint.coe_injective h)]
  · rw [Finset.union_empty, Finset.sum_image (fun _ _ _ _ h ↦ OnePoint.coe_injective h),
      ratHolomorphicIndex_of_not_fixed φ hinf, add_zero]

end ProjectiveIndex

/-! ### Section 2: Global Holomorphic Fixed-Point Residue Formula on `ℙ¹(ℂ)` -/

section GlobalResidueFormula

private lemma eval_reflect_inv {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d) {w : ℂ} (hw : w ≠ 0) :
    (p.reflect d).eval w⁻¹ = w⁻¹ ^ d * p.eval w := by
  have href : (p.reflect d).natDegree ≤ d :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hp)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le href),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum,
      ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - 1 - k = d - k by omega, coeff_reflect, revAt_le (Nat.sub_le d k),
    Nat.sub_sub_self hk_le, show w⁻¹ ^ (d - k) = w⁻¹ ^ d * w ^ k by
      conv_rhs => rw [show d = (d - k) + k by omega, pow_add, mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hw, one_pow, mul_one]]; ring

private lemma rational_inversion_identity (φ : RationalSelfMap ℂ) {w : ℂ} (hw : w ≠ 0)
    (hH : (fixPoly φ).eval w ≠ 0) :
    φ.den.eval w / (fixPoly φ).eval w =
      w⁻¹ - w⁻¹ ^ 2 * ((φ.conjugateGL (inversionGL ℂ)).den.eval w⁻¹ /
        (fixPoly (φ.conjugateGL (inversionGL ℂ))).eval w⁻¹) := by
  set φt := φ.conjugateGL (inversionGL ℂ)
  have hden_ev : φt.den.eval w⁻¹ = w⁻¹ ^ φ.deg * φ.num.eval w := by
    rw [(conjugateGL_inversionGL_num_den φ).2, eval_reflect_inv φ.num_natDegree_le hw]
  have hnum_ev : φt.num.eval w⁻¹ = w⁻¹ ^ φ.deg * φ.den.eval w := by
    rw [(conjugateGL_inversionGL_num_den φ).1, eval_reflect_inv φ.den_natDegree_le hw]
  have hfixt_ev : (fixPoly φt).eval w⁻¹ = -(w⁻¹ ^ (φ.deg + 1)) * (fixPoly φ).eval w := by
    rw [fixPoly_def, eval_sub, eval_mul, eval_X, hden_ev, hnum_ev,
      fixPoly_def, eval_sub, eval_mul, eval_X, pow_succ']; field_simp [hw]; ring
  rw [show φt.den.eval w⁻¹ / (fixPoly φt).eval w⁻¹ = -(w * φ.num.eval w) / (fixPoly φ).eval w by
    rw [hden_ev, hfixt_ev, pow_succ']; field_simp [hw, pow_ne_zero φ.deg (inv_ne_zero hw), hH]]
  have hfix_def : (fixPoly φ).eval w = w * φ.den.eval w - φ.num.eval w := by
    rw [fixPoly_def, eval_sub, eval_mul, eval_X]
  field_simp [hw, hH]; linear_combination -hfix_def

private lemma circleIntegral_inv_subst (g : ℂ → ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ w in C(0, R), (-(w⁻¹ ^ 2) * g w⁻¹)) = -(∮ u in C(0, R⁻¹), g u) := by
  simp only [circleIntegral]; rw [← intervalIntegral.integral_neg]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ -(deriv (circleMap 0 R⁻¹) t • g (circleMap 0 R⁻¹ t))) (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp_shift : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * I) = Complex.exp (-(θ * I)) := by
    rw [show (((2 * Real.pi - θ : ℝ) : ℂ) * I) = -(θ * I) + (2 * Real.pi : ℂ) * I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [show (circleMap 0 R θ)⁻¹ = circleMap 0 R⁻¹ (2 * Real.pi - θ) by
    simp only [circleMap, zero_add, hexp_shift, mul_inv, Complex.ofReal_inv, Complex.exp_neg]]
  simp only [smul_eq_mul, deriv_circleMap, circleMap, zero_add, hexp_shift, Complex.ofReal_inv,
    Complex.exp_neg]
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.exp_ne_zero (θ * I)]

private lemma residue_den_div_fixPoly (φ : RationalSelfMap ℂ) {x : ℂ}
    (hfix : φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ)) :
    TauCeti.Contour.residue (fun w ↦ φ.den.eval w / (fixPoly φ).eval w) x =
      ratHolomorphicIndex φ (x : OnePoint ℂ) := by
  rw [ratHolomorphicIndex_coe_of_fixed φ hfix, Dynamics.holomorphicFixedPtIndex_def]
  refine TauCeti.Contour.residue_congr_nhdsNE ?_
  filter_upwards [nhdsWithin_le_nhds ((analyticAt_poly_eval φ.den x).continuousAt.eventually_ne
    (den_eval_ne_zero_of_fixed φ hfix))] with w hdw
  rw [RationalSelfMap.evalFinite_apply, fixPoly_def, eval_sub, eval_mul, eval_X,
    show w - φ.num.eval w / φ.den.eval w =
      (w * φ.den.eval w - φ.num.eval w) / φ.den.eval w by field_simp [hdw], inv_div]

private lemma circleIntegral_den_div_fixPoly_eq_sum (φ : RationalSelfMap ℂ) [DecidableEq ℂ]
    (hfix : fixPoly φ ≠ 0) {R : ℝ} (hR : 0 < R)
    (hsub : ((fixPoly φ).roots.toFinset : Set ℂ) ⊆ Metric.ball 0 R) :
    (2 * ↑Real.pi * I)⁻¹ * (∮ w in C(0, R), φ.den.eval w / (fixPoly φ).eval w) =
      ∑ x ∈ (fixPoly φ).roots.toFinset, ratHolomorphicIndex φ (x : OnePoint ℂ) := by
  set S : Finset ℂ := (fixPoly φ).roots.toFinset
  set g : ℂ → ℂ := fun w ↦ φ.den.eval w / (fixPoly φ).eval w
  have hg_mero : MeromorphicOn g (Metric.closedBall 0 R) := fun w _ ↦
    (analyticAt_poly_eval φ.den w).meromorphicAt.div
      (analyticAt_poly_eval (fixPoly φ) w).meromorphicAt
  have hsupp : ∀ z ∈ Metric.closedBall (0 : ℂ) R, meromorphicOrderAt g z < 0 → z ∈ S :=
    fun z _ hlt ↦ by
    by_contra hzS
    have hHne : (fixPoly φ).eval z ≠ 0 := fun h0 ↦
      hzS (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfix).mpr h0))
    exact not_lt.mpr ((analyticAt_poly_eval φ.den z).div
      (analyticAt_poly_eval (fixPoly φ) z) hHne).meromorphicOrderAt_nonneg hlt
  rw [TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S
    hg_mero hsub hsupp, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
  exact Finset.sum_congr rfl fun x hx ↦ residue_den_div_fixPoly φ
    ((evalOnePoint_coe_eq_self_iff φ x).mpr ((Polynomial.mem_roots hfix).mp
      (Multiset.mem_toFinset.mp hx)))

private lemma poly_norm_eval_le_const_mul_pow (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
    ∃ C ≥ 0, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖p.eval z‖ ≤ C * ‖z‖ ^ d := by
  refine ⟨∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z hz ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)

/-- Global holomorphic fixed-point residue formula on $\mathbb{P}^1(\mathbb{C})$: for every complex
rational map `φ : RationalSelfMap ℂ` with `fixPoly φ ≠ 0`, the projective holomorphic fixed-point
indices sum to `1`. -/
theorem rationalMap_holomorphicFixedPoint_sumEqOne_of_fixPoly_ne_zero (φ : RationalSelfMap ℂ)
    (hfix : fixPoly φ ≠ 0) :
    ∑ z ∈ ratFixedFinset φ, ratHolomorphicIndex φ z = 1 := by
  classical
  rw [sum_ratFixedFinset_eq_fin_add_infty]
  set S : Finset ℂ := (fixPoly φ).roots.toFinset
  set g : ℂ → ℂ := fun w ↦ φ.den.eval w / (fixPoly φ).eval w
  have h2pi_ne : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  obtain ⟨R₂, hR₂_sub⟩ := S.finite_toSet.isBounded.subset_ball (0 : ℂ)
  have hne_sphere : ∀ {R : ℝ}, 0 < R → R₂ < R →
      ((S : Set ℂ) ⊆ Metric.ball 0 R) ∧ (∀ w ∈ Metric.sphere (0 : ℂ) R, (fixPoly φ).eval w ≠ 0) ∧
      (∀ w ∈ Metric.sphere (0 : ℂ) R, w ≠ 0) ∧
      (∮ w in C(0, R), (w : ℂ)⁻¹) = 2 * ↑Real.pi * I := fun {R} hR hR2 ↦ by
    have hsub : (S : Set ℂ) ⊆ Metric.ball 0 R := hR₂_sub.trans (Metric.ball_subset_ball hR2.le)
    refine ⟨hsub, fun w hw h0 ↦ ?_, fun w hw h0 ↦ ?_, by
      simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0)
        (Metric.mem_ball_self hR)⟩
    · have hwb := hsub (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfix).mpr h0))
      rw [Metric.mem_ball, dist_zero_right] at hwb; rw [Metric.mem_sphere, dist_zero_right] at hw
      linarith
    · rw [Metric.mem_sphere, h0, dist_zero_right, norm_zero] at hw; linarith
  by_cases hinf : φ.evalOnePoint ∞ = ∞
  · set φt := φ.conjugateGL (inversionGL ℂ); set gt : ℂ → ℂ :=
    fun u ↦ φt.den.eval u / (fixPoly φt).eval u
    have hfixt := fixPoly_ne_zero_conjugateGL_complex (inversionGL ℂ) φ hfix
    have hfix0 : φt.evalOnePoint ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [← inversionGL_smul_infty (K := ℂ), RationalSelfMap.conjugateGL_evalOnePoint, hinf]
    obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ > 0,
        ∀ u ∈ (fixPoly φt).roots.toFinset.erase 0, r₀ < ‖u‖ := by
      by_cases hemp : ((fixPoly φt).roots.toFinset.erase 0).Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := ((fixPoly φt).roots.toFinset.erase 0).exists_min_image (‖·‖) hemp
        have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr (Finset.ne_of_mem_erase hu₀)
        exact ⟨‖u₀‖ / 2, half_pos hu₀_pos, fun u hu ↦
          lt_of_lt_of_le (half_lt_self hu₀_pos) (hmin u hu)⟩
      · exact ⟨1, zero_lt_one, fun u hu ↦ absurd ⟨u, hu⟩ hemp⟩
    set R : ℝ := max (max 1 (R₂ + 1)) (r₀⁻¹ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
    have hR_gt_R₂ : R₂ < R := by
      linarith [(le_max_right 1 (R₂ + 1)).trans (le_max_left _ (r₀⁻¹ + 1))]
    have hRinv_lt_r₀ : R⁻¹ < r₀ := by
      have h2 := (inv_lt_inv₀ hR_pos (inv_pos.mpr hr₀_pos)).mpr
        (lt_of_lt_of_le (by linarith) (le_max_right _ _)); rwa [inv_inv] at h2
    obtain ⟨hS_sub, hH_ne, hw_ne, hinv_val⟩ := hne_sphere hR_pos hR_gt_R₂
    have hcongr : (∮ w in C(0, R), g w) = ∮ w in C(0, R), (w⁻¹ + (-(w⁻¹ ^ 2) * gt w⁻¹)) :=
      circleIntegral.integral_congr hR_pos.le fun w hw ↦ by
        simpa [g, gt, sub_eq_add_neg, neg_mul] using
          rational_inversion_identity φ (hw_ne w hw) (hH_ne w hw)
    have hint_inv : CircleIntegrable (fun w : ℂ ↦ w⁻¹) 0 R :=
      (ContinuousOn.inv₀ continuousOn_id hw_ne).circleIntegrable hR_pos.le
    have hint_gt : CircleIntegrable (fun w : ℂ ↦ -(w⁻¹ ^ 2) * gt w⁻¹) 0 R := by
      refine (ContinuousOn.mul (ContinuousOn.neg ((ContinuousOn.inv₀ continuousOn_id
        hw_ne).pow 2)) (ContinuousOn.div
        (φt.den.continuous.continuousOn.comp (ContinuousOn.inv₀ continuousOn_id hw_ne)
          (Set.mapsTo_univ _ _))
        ((fixPoly φt).continuous.continuousOn.comp (ContinuousOn.inv₀ continuousOn_id hw_ne)
          (Set.mapsTo_univ _ _)) fun w hw h0 ↦ ?_)).circleIntegrable hR_pos.le
      have hlt := hr₀_lt w⁻¹ (Finset.mem_erase.mpr ⟨inv_ne_zero (hw_ne w hw),
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfixt).mpr h0)⟩)
      rw [norm_inv, show ‖w‖ = R by simpa using hw] at hlt; linarith
    have hgt_int : (∮ u in C(0, R⁻¹), gt u) = 2 * ↑Real.pi * I * ratHolomorphicIndex φ ∞ := by
      have hmero_t : MeromorphicOn gt (Metric.closedBall 0 R⁻¹) := fun u _ ↦
        (analyticAt_poly_eval φt.den u).meromorphicAt.div
          (analyticAt_poly_eval (fixPoly φt) u).meromorphicAt
      have hord_t : ∀ u ∈ Metric.closedBall (0 : ℂ) R⁻¹, u ≠ 0 → 0 ≤ meromorphicOrderAt gt u :=
        fun u hu hu0 ↦ by
        have hHt_ne : (fixPoly φt).eval u ≠ 0 := fun h0 ↦ by
          have hlt := hr₀_lt u (Finset.mem_erase.mpr ⟨hu0, Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hfixt).mpr h0)⟩)
          rw [Metric.mem_closedBall, dist_zero_right] at hu; linarith
        exact ((analyticAt_poly_eval φt.den u).div (analyticAt_poly_eval (fixPoly φt) u)
          hHt_ne).meromorphicOrderAt_nonneg
      rw [TauCeti.Contour.circleIntegral_eq_residue_of_meromorphicOrderAt_nonneg
        (Metric.mem_ball_self (inv_pos.mpr hR_pos)) hmero_t hord_t,
        residue_den_div_fixPoly φt hfix0, ratHolomorphicIndex_coe_of_fixed φt hfix0,
        ratHolomorphicIndex_infty_of_fixed φ hinf]
    rw [← circleIntegral_den_div_fixPoly_eq_sum φ hfix hR_pos hS_sub, hcongr,
      circleIntegral.integral_add hint_inv hint_gt, hinv_val, circleIntegral_inv_subst gt hR_pos,
      hgt_int]; field_simp [h2pi_ne]; ring
  · rw [ratHolomorphicIndex_of_not_fixed φ hinf, add_zero]
    have hden_top : φ.den.coeff φ.deg ≠ 0 := fun h0 ↦ hinf (φ.evalOnePoint_infty_of_eq h0)
    have hH_deg : (fixPoly φ).natDegree = φ.deg + 1 :=
      le_antisymm (fixPoly_natDegree_le φ) (Polynomial.le_natDegree_of_ne_zero (by
        rw [fixPoly_def, coeff_sub, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le φ.num_natDegree_le), sub_zero]
        exact hden_top))
    set a : ℂ := (fixPoly φ).leadingCoeff; have ha_pos : 0 < ‖a‖ :=
      norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hfix)
    obtain ⟨Cnum, hCnum_nn, hCnum⟩ := poly_norm_eval_le_const_mul_pow φ.num φ.num_natDegree_le
    obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
      ((fixPoly φ).isEquivalent_cobounded_leading_monomial.isLittleO.bound
        (by norm_num : (0 : ℝ) < 1 / 2))
    set R₀ : ℝ := max 1 (max R₁ R₂)
    have h_const : ∀ᶠ R : ℝ in atTop,
        (∑ x ∈ S, ratHolomorphicIndex φ (x : OnePoint ℂ)) - 1 =
          (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(0, R), (g w - w⁻¹) := by
      filter_upwards [eventually_gt_atTop R₀] with R hR
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hR.le)
      obtain ⟨hS_sub, hH_ne, hw_ne, hinv_val⟩ := hne_sphere hR_pos
        (lt_of_le_of_lt ((le_max_right R₁ R₂).trans (le_max_right 1 _)) hR)
      have hg_int : CircleIntegrable g 0 R :=
        (φ.den.continuous.continuousOn.div (fixPoly φ).continuous.continuousOn
          hH_ne).circleIntegrable hR_pos.le
      have hinv_int : CircleIntegrable (fun w : ℂ ↦ w⁻¹) 0 R :=
        (ContinuousOn.inv₀ continuousOn_id hw_ne).circleIntegrable hR_pos.le
      rw [← circleIntegral_den_div_fixPoly_eq_sum φ hfix hR_pos hS_sub,
        circleIntegral.integral_sub hg_int hinv_int, mul_sub, hinv_val, inv_mul_cancel₀ h2pi_ne]
    have h_tendsto : Tendsto
        (fun R : ℝ ↦ (2 * ↑Real.pi * I)⁻¹ * ∮ w in C(0, R), (g w - w⁻¹)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun R : ℝ ↦ (2 * Cnum / ‖a‖) * R⁻¹)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * Cnum / ‖a‖))
      filter_upwards [eventually_gt_atTop R₀] with R hR
      rw [sub_zero]; have hR_gt_1 : 1 < R := lt_of_le_of_lt (le_max_left 1 _) hR
      have hR_pos : 0 < R := zero_lt_one.trans hR_gt_1
      have hR_ge_R₁ : R₁ ≤ R := ((le_max_left R₁ R₂).trans (le_max_right 1 _)).trans hR.le
      have h_bound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖g w - w⁻¹‖ ≤ (2 * Cnum / ‖a‖) * R⁻¹ ^ 2 := by
        intro w hw; have hw_norm : ‖w‖ = R := by simpa using hw
        have hw_ne : w ≠ 0 := by rw [← norm_pos_iff, hw_norm]; exact hR_pos
        have hlo : ‖(fixPoly φ).eval w - a * w ^ (fixPoly φ).natDegree‖ ≤
            (1 / 2 : ℝ) * ‖a * w ^ (fixPoly φ).natDegree‖ :=
          hR₁ (by rw [Set.mem_ofPred_eq, hw_norm]; exact hR_ge_R₁)
        have hlead : ‖a * w ^ (fixPoly φ).natDegree‖ = ‖a‖ * R ^ (φ.deg + 1) := by
          rw [norm_mul, norm_pow, hw_norm, hH_deg]
        have htri := norm_add_le ((fixPoly φ).eval w)
          (a * w ^ (fixPoly φ).natDegree - (fixPoly φ).eval w)
        rw [add_sub_cancel, norm_sub_rev] at htri
        have hH_ge : (1 / 2 : ℝ) * (‖a‖ * R ^ (φ.deg + 1)) ≤ ‖(fixPoly φ).eval w‖ := by
          linarith [hlo, hlead, htri]
        have hH_ne : (fixPoly φ).eval w ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hH_ge)
        rw [show g w - w⁻¹ = φ.num.eval w / (w * (fixPoly φ).eval w) by
          have hfix_w : (fixPoly φ).eval w = w * φ.den.eval w - φ.num.eval w := by
            rw [fixPoly_def, eval_sub, eval_mul, eval_X]
          dsimp only [g]; field_simp [hw_ne, hH_ne]; linear_combination -hfix_w,
          norm_div, norm_mul, hw_norm]
        have hnum_le : ‖φ.num.eval w‖ ≤ Cnum * R ^ φ.deg := by
          simpa [hw_norm] using hCnum w (by rw [hw_norm]; exact hR_gt_1.le)
        have hden_ge : (1 / 2 : ℝ) * (‖a‖ * R ^ (φ.deg + 2)) ≤ R * ‖(fixPoly φ).eval w‖ :=
          (by rw [pow_succ]; ring :
            (1 / 2 : ℝ) * (‖a‖ * R ^ (φ.deg + 2)) =
              R * ((1 / 2 : ℝ) * (‖a‖ * R ^ (φ.deg + 1)))).trans_le
            (mul_le_mul_of_nonneg_left hH_ge hR_pos.le)
        calc ‖φ.num.eval w‖ / (R * ‖(fixPoly φ).eval w‖)
            ≤ (Cnum * R ^ φ.deg) / ((1 / 2 : ℝ) * (‖a‖ * R ^ (φ.deg + 2))) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = (2 * Cnum / ‖a‖) * R⁻¹ ^ 2 := by rw [pow_add]; field_simp [ha_pos.ne', hR_pos.ne']
      have hint_le := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        hR_pos.le h_bound
      rw [smul_eq_mul] at hint_le
      calc ‖(2 * ↑Real.pi * I)⁻¹ * ∮ w in C(0, R), (g w - w⁻¹)‖
          ≤ R * ((2 * Cnum / ‖a‖) * R⁻¹ ^ 2) := hint_le
        _ = (2 * Cnum / ‖a‖) * R⁻¹ := by field_simp [ha_pos.ne', hR_pos.ne']
    exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.congr' h_const) h_tendsto)

/-- Global holomorphic fixed-point formula for every complex rational map of degree `d ≥ 2`. -/
theorem rationalMap_holomorphicFixedPoint_sumEqOne (φ : RationalSelfMap ℂ) (hdeg : 2 ≤ φ.deg) :
    ∑ z ∈ ratFixedFinset φ, ratHolomorphicIndex φ z = 1 :=
  rationalMap_holomorphicFixedPoint_sumEqOne_of_fixPoly_ne_zero φ
    (fixPoly_ne_zero_of_two_le_deg φ hdeg)

/-- Simple-fixed-point specialization of the global holomorphic fixed-point formula on
`RationalSelfMap ℂ`. -/
theorem rationalMap_sum_inv_one_sub_chartDeriv_eq_one (φ : RationalSelfMap ℂ)
    (hfix : fixPoly φ ≠ 0) (hsimple : ∀ z ∈ ratFixedFinset φ, φ.chartDeriv z ≠ 1) :
    ∑ z ∈ ratFixedFinset φ, (1 - φ.chartDeriv z)⁻¹ = 1 := by
  conv_rhs => rw [← rationalMap_holomorphicFixedPoint_sumEqOne_of_fixPoly_ne_zero φ hfix]
  exact Finset.sum_congr rfl fun z hz ↦ (ratHolomorphicIndex_of_chartDeriv_ne_one φ
    ((mem_ratFixedFinset_iff φ hfix z).mp hz) (hsimple z hz)).symm

end GlobalResidueFormula

/-! ### Section 3: Fatou's Fixed-Point Corollaries -/

section FatouCorollaries

private lemma card_ratFixedFinset_eq_of_simple (φ : RationalSelfMap ℂ) (hfix : fixPoly φ ≠ 0)
    (hsimple : ∀ z ∈ ratFixedFinset φ, φ.chartDeriv z ≠ 1) :
    (ratFixedFinset φ).card = φ.deg + 1 := by
  classical
  have hsum_mult := sum_fixedPoints_rootMultiplicity φ hfix
  have hfin_mult : ∀ x ∈ (fixPoly φ).roots.toFinset, (fixPoly φ).rootMultiplicity x = 1 :=
    fun x hx ↦ by
    have hroot : (fixPoly φ).IsRoot x :=
      (Polynomial.mem_roots hfix).mp (Multiset.mem_toFinset.mp hx)
    have hfix_x := (evalOnePoint_coe_eq_self_iff φ x).mpr hroot
    have hden_x := den_eval_ne_zero_of_fixed φ hfix_x
    have hderiv_ne : (fixPoly φ).derivative.eval x ≠ 0 := by
      rw [show (fixPoly φ).derivative.eval x = φ.den.eval x * (1 - φ.chartDeriv (x : OnePoint ℂ)) by
        rw [fixPoly_def, derivative_sub, derivative_mul, derivative_X, one_mul,
          eval_sub, eval_add, eval_mul, eval_X, φ.chartDeriv_coe_of_ne hden_x,
          RationalSelfMap.wronskianPoly_def, Polynomial.wronskian]
        have hrel : x * φ.den.eval x = φ.num.eval x := by
          rw [fixPoly_def, IsRoot.def, eval_sub, eval_mul, eval_X,
            sub_eq_zero] at hroot; exact hroot
        simp only [eval_sub, eval_mul]; field_simp [hden_x]
        linear_combination hrel * φ.den.derivative.eval x]
      exact mul_ne_zero hden_x
        (sub_ne_zero.mpr (hsimple _ ((mem_ratFixedFinset_iff φ hfix _).mpr hfix_x)).symm)
    have hpos := (Polynomial.rootMultiplicity_pos hfix).mpr hroot
    have hle1 : (fixPoly φ).rootMultiplicity x ≤ 1 := by
      by_contra hgt
      exact hderiv_ne ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hfix).mp (by omega)).2
    omega
  rw [Finset.sum_congr rfl hfin_mult, Finset.sum_const, smul_eq_mul, mul_one] at hsum_mult
  rw [ratFixedFinset_def]
  split_ifs with hinf
  · have hden_top : φ.den.coeff φ.deg = 0 := by
      by_contra hne; exact (OnePoint.coe_ne_infty _).symm (hinf ▸ φ.evalOnePoint_infty_of_ne hne)
    have hnum_top : φ.num.coeff φ.deg ≠ 0 := fun h0 ↦ φ.not_coeff_deg_eq_zero ⟨h0, hden_top⟩
    have hcoeff_d_ne : (fixPoly φ).coeff φ.deg ≠ 0 := by
      rw [show (fixPoly φ).coeff φ.deg = φ.num.coeff φ.deg * (φ.chartDeriv ∞ - 1) by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero φ.deg_pos.ne'
        rw [fixPoly_def, coeff_sub, φ.chartDeriv_infty_of_eq hden_top, hm,
          coeff_X_mul, Nat.succ_sub_one]; rw [hm] at hnum_top; field_simp [hnum_top]]
      exact mul_ne_zero hnum_top
        (sub_ne_zero.mpr (hsimple ∞ ((mem_ratFixedFinset_iff φ hfix ∞).mpr hinf)))
    have hcoeff_d1 : (fixPoly φ).coeff (φ.deg + 1) = 0 := by
      rw [fixPoly_def, coeff_sub, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le φ.num_natDegree_le), hden_top, sub_zero]
    have hnatdeg : (fixPoly φ).natDegree = φ.deg := by
      have hle := fixPoly_natDegree_le φ; have hge := Polynomial.le_natDegree_of_ne_zero hcoeff_d_ne
      by_contra hne; exact (Polynomial.leadingCoeff_ne_zero.mpr hfix)
        (by rw [Polynomial.leadingCoeff, show (fixPoly φ).natDegree = φ.deg + 1 by omega,
          hcoeff_d1])
    have hmult_inf : fixMultiplicityAtInfty φ = 1 := by
      rw [fixMultiplicityAtInfty_eq φ hfix, hnatdeg]; omega
    rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_singleton_right]),
      Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_singleton]; omega
  · have hmult_inf : fixMultiplicityAtInfty φ = 0 := by
      by_contra hne
      exact hinf ((pos_fixMultiplicityAtInfty_iff φ hfix).mp (Nat.pos_of_ne_zero hne))
    rw [Finset.union_empty, Finset.card_image_of_injective _ OnePoint.coe_injective]; omega

/-- Fatou's real-part index bound: every complex rational map `φ : RationalSelfMap ℂ` of degree
`d ≥ 2` has a fixed point that is either parabolic of multiplier `1` or satisfies
$\mathrm{Re}((1 - \lambda)^{-1}) \ge 1/(d + 1)$. -/
theorem rationalMap_nonrepellingFixedPoint_exists (φ : RationalSelfMap ℂ) (hdeg : 2 ≤ φ.deg) :
    ∃ z : OnePoint ℂ, φ.evalOnePoint z = z ∧
      (φ.chartDeriv z = 1 ∨
        (φ.chartDeriv z ≠ 1 ∧ 1 / ((φ.deg : ℝ) + 1) ≤ ((1 - φ.chartDeriv z)⁻¹).re)) := by
  have hfix := fixPoly_ne_zero_of_two_le_deg φ hdeg
  have hsum := rationalMap_holomorphicFixedPoint_sumEqOne φ hdeg
  have hne : (ratFixedFinset φ).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum; exact zero_ne_one hsum
  by_cases hpar : ∃ z ∈ ratFixedFinset φ, φ.chartDeriv z = 1
  · obtain ⟨z, hz, h1⟩ := hpar; exact ⟨z, (mem_ratFixedFinset_iff φ hfix z).mp hz, Or.inl h1⟩
  · push Not at hpar; by_contra hlt_all
    have hlt : ∀ z ∈ ratFixedFinset φ,
        ((1 - φ.chartDeriv z)⁻¹).re < 1 / ((φ.deg : ℝ) + 1) := fun z hz ↦ by
      by_contra hge
      exact hlt_all ⟨z, (mem_ratFixedFinset_iff φ hfix z).mp hz, Or.inr ⟨hpar z hz, not_lt.mp hge⟩⟩
    have hsum_re : ∑ z ∈ ratFixedFinset φ, ((1 - φ.chartDeriv z)⁻¹).re = 1 := by
      simpa [Complex.re_sum] using
        congrArg Complex.re (rationalMap_sum_inv_one_sub_chartDeriv_eq_one φ hfix hpar)
    have hstrict := Finset.sum_lt_sum_of_nonempty hne hlt
    rw [hsum_re, Finset.sum_const, nsmul_eq_mul] at hstrict
    have hcard : ((ratFixedFinset φ).card : ℝ) ≤ (φ.deg : ℝ) + 1 := by
      exact_mod_cast card_ratFixedFinset_le φ hfix
    have hle1 : ((ratFixedFinset φ).card : ℝ) * (1 / ((φ.deg : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; exact hcard
    linarith

/-- Every complex rational map of degree `d ≥ 2` has at least one fixed point that is either
repelling (`1 < ‖φ.chartDeriv z‖`) or parabolic with multiplier `1`. -/
theorem rationalMap_repellingOrParabolicOneFixedPoint_exists (φ : RationalSelfMap ℂ)
    (hdeg : 2 ≤ φ.deg) :
    ∃ z : OnePoint ℂ, φ.evalOnePoint z = z ∧ (φ.chartDeriv z = 1 ∨ 1 < ‖φ.chartDeriv z‖) := by
  have hfix := fixPoly_ne_zero_of_two_le_deg φ hdeg
  by_cases hpar : ∃ z ∈ ratFixedFinset φ, φ.chartDeriv z = 1
  · obtain ⟨z, hz, h1⟩ := hpar; exact ⟨z, (mem_ratFixedFinset_iff φ hfix z).mp hz, Or.inl h1⟩
  · push Not at hpar; by_contra hno
    have hle : ∀ z ∈ ratFixedFinset φ, ‖φ.chartDeriv z‖ ≤ 1 := fun z hz ↦ by
      by_contra hgt
      exact hno ⟨z, (mem_ratFixedFinset_iff φ hfix z).mp hz, Or.inr (not_le.mp hgt)⟩
    have hre_ge : ∀ z ∈ ratFixedFinset φ, (1 / 2 : ℝ) ≤ ((1 - φ.chartDeriv z)⁻¹).re := fun z hz ↦ by
      rw [Complex.re_inv_one_sub (hpar z hz)]
      have hsq : ‖φ.chartDeriv z‖ ^ 2 ≤ 1 := by nlinarith [hle z hz, norm_nonneg (φ.chartDeriv z)]
      linarith [div_nonneg (show (0 : ℝ) ≤ 1 - ‖φ.chartDeriv z‖ ^ 2 by linarith)
        (show (0 : ℝ) ≤ 2 * ‖1 - φ.chartDeriv z‖ ^ 2 by positivity)]
    have hsum_re : ∑ z ∈ ratFixedFinset φ, ((1 - φ.chartDeriv z)⁻¹).re = 1 := by
      simpa [Complex.re_sum] using
        congrArg Complex.re (rationalMap_sum_inv_one_sub_chartDeriv_eq_one φ hfix hpar)
    have hge_sum : ((ratFixedFinset φ).card : ℝ) * (1 / 2 : ℝ) ≤ 1 :=
      (by rw [Finset.sum_const, nsmul_eq_mul] :
        ((ratFixedFinset φ).card : ℝ) * (1 / 2 : ℝ) = ∑ _z ∈ ratFixedFinset φ, (1 / 2 : ℝ)).trans_le
        ((Finset.sum_le_sum hre_ge).trans_eq hsum_re)
    have hcard_ge : (3 : ℝ) ≤ ((ratFixedFinset φ).card : ℝ) := by
      rw [card_ratFixedFinset_eq_of_simple φ hfix hpar]; exact_mod_cast (by omega : 3 ≤ φ.deg + 1)
    linarith

/-- A complex rational map of degree `d ≥ 2` cannot have all of its fixed points attracting. -/
theorem rationalMap_not_all_attracting (φ : RationalSelfMap ℂ) (hdeg : 2 ≤ φ.deg) :
    ¬ ∀ z : OnePoint ℂ, φ.evalOnePoint z = z → ‖φ.chartDeriv z‖ < 1 := fun hall ↦ by
  obtain ⟨z, hfix, h1 | hgt⟩ := rationalMap_repellingOrParabolicOneFixedPoint_exists φ hdeg
  · have hlt := hall z hfix; rw [h1, norm_one] at hlt; exact lt_irrefl _ hlt
  · exact not_lt.mpr hgt.le (hall z hfix)

end FatouCorollaries

/-! ### Section 4: Periodic Points Counted with Multiplicity -/

section PeriodicPointCount

/-- Over an algebraically closed field `K`, a rational map `φ : RationalSelfMap K` of degree
`d ≥ 2` has exactly `d ^ n + 1` periodic points of period dividing `n ≥ 1`, counted with
multiplicity (including multiplicity at `∞`). -/
theorem periodicPoints_card_with_multiplicity {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (φ : RationalSelfMap K) (hdeg : 2 ≤ φ.deg) {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ (fixPoly (φ.iterate n)).roots.toFinset, (fixPoly (φ.iterate n)).rootMultiplicity x) +
      (fixMultiplicityAtInfty (φ.iterate n)) = φ.deg ^ n + 1 := by
  have hdeg_n : 2 ≤ (φ.iterate n).deg := by
    rw [RationalSelfMap.iterate_deg]; exact le_trans hdeg (Nat.le_self_pow (by omega : n ≠ 0) φ.deg)
  simpa [RationalSelfMap.iterate_deg] using sum_fixedPoints_rootMultiplicity (φ.iterate n)
    (fixPoly_ne_zero_of_two_le_deg (φ.iterate n) hdeg_n)

/-- Multiset-cardinality form of the `d ^ n + 1` periodic-point count. -/
theorem periodicPoints_roots_card_add_infty {K : Type*} [Field K] [IsAlgClosed K]
    (φ : RationalSelfMap K) (hdeg : 2 ≤ φ.deg) {n : ℕ} (hn : 1 ≤ n) :
    (fixPoly (φ.iterate n)).roots.card + fixMultiplicityAtInfty (φ.iterate n) =
      φ.deg ^ n + 1 := by
  have hdeg_n : 2 ≤ (φ.iterate n).deg := by
    rw [RationalSelfMap.iterate_deg]; exact le_trans hdeg (Nat.le_self_pow (by omega : n ≠ 0) φ.deg)
  simpa [RationalSelfMap.iterate_deg] using card_fixedPoints_with_multiplicity (φ.iterate n)
    (fixPoly_ne_zero_of_two_le_deg (φ.iterate n) hdeg_n)

end PeriodicPointCount

/-! ### Section 5: Explicit Multiplier Spectra (Power, Chebyshev, and Lattès Maps) -/

section ExplicitSpectra

/-- The power map $z \mapsto z^d$ as a `RationalSelfMap K` for $d \ge 1$. -/
noncomputable def powerRatMap (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d) : RationalSelfMap K where
  num := X ^ d; den := 1; coprime := isCoprime_one_right
  degree_pos := by rw [natDegree_X_pow, natDegree_one]; omega

/-- Numerator, denominator, and degree of `powerRatMap`. -/
theorem powerRatMap_def (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d) :
    (powerRatMap K d hd).num = X ^ d ∧
      (powerRatMap K d hd).den = 1 ∧ (powerRatMap K d hd).deg = d := by
  refine ⟨rfl, rfl, ?_⟩
  rw [RationalSelfMap.deg_def]; change max (X ^ d : K[X]).natDegree (1 : K[X]).natDegree = d
  rw [natDegree_X_pow, natDegree_one]; exact max_eq_left (Nat.zero_le d)

/-- Finite evaluation of `powerRatMap`. -/
theorem powerRatMap_evalFinite (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d) (z : K) :
    (powerRatMap K d hd).evalFinite z = z ^ d := by
  rw [RationalSelfMap.evalFinite_apply, (powerRatMap_def K d hd).1,
    (powerRatMap_def K d hd).2.1]; simp

/-- Projective evaluation of `powerRatMap` at finite points. -/
theorem powerRatMap_evalOnePoint_coe (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d) (z : K) :
    (powerRatMap K d hd).evalOnePoint (z : OnePoint K) = ((z ^ d : K) : OnePoint K) := by
  rw [(powerRatMap K d hd).evalOnePoint_coe_of_ne
    (by rw [(powerRatMap_def K d hd).2.1, eval_one]; exact one_ne_zero),
    (powerRatMap_def K d hd).1, (powerRatMap_def K d hd).2.1]; simp

/-- Projective evaluation of `powerRatMap` at `∞`. -/
theorem powerRatMap_evalOnePoint_infty (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d) :
    (powerRatMap K d hd).evalOnePoint ∞ = ∞ :=
  (powerRatMap K d hd).evalOnePoint_infty_of_eq (by
    rw [(powerRatMap_def K d hd).2.1, (powerRatMap_def K d hd).2.2, coeff_one]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))

/-- Iterated projective evaluation of `powerRatMap` at finite points. -/
theorem powerRatMap_iterate_evalOnePoint_coe (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d)
    (n : ℕ) (z : K) :
    (powerRatMap K d hd).evalOnePoint^[n] (z : OnePoint K) = ((z ^ (d ^ n) : K) : OnePoint K) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, powerRatMap_evalOnePoint_coe, ← pow_mul, pow_succ]

/-- Explicit cycle multiplier of `powerRatMap` at any finite point. -/
theorem powerRatMap_cycleMultiplier_coe (K : Type*) [Field K] (d : ℕ) (hd : 1 ≤ d) (z : K)
    (n : ℕ) :
    (powerRatMap K d hd).cycleMultiplier (z : OnePoint K) n = (d : K) ^ n * z ^ (d ^ n - 1) := by
  induction n with
  | zero => simp [RationalSelfMap.cycleMultiplier_zero]
  | succ k ih =>
    rw [RationalSelfMap.cycleMultiplier_succ, powerRatMap_iterate_evalOnePoint_coe, ih,
      (powerRatMap K d hd).chartDeriv_coe_of_ne
        (by rw [(powerRatMap_def K d hd).2.1, eval_one]; exact one_ne_zero),
      RationalSelfMap.wronskianPoly_def, Polynomial.wronskian,
      (powerRatMap_def K d hd).1, (powerRatMap_def K d hd).2.1]
    simp only [derivative_X_pow, derivative_one, zero_mul, sub_zero, eval_mul, eval_one, one_mul,
      eval_C, eval_pow, eval_X, one_pow, div_one]
    have hpow : (z ^ (d ^ k)) ^ (d - 1) * z ^ (d ^ k - 1) = z ^ (d ^ (k + 1) - 1) := by
      have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d hd; have hmul : 1 ≤ d ^ k * d := Nat.mul_pos h1 hd
      rw [← pow_mul, ← pow_add,
        show d ^ k * (d - 1) + (d ^ k - 1) = d ^ k * d - 1 by zify [hd, h1, hmul]; ring, pow_succ]
    calc ((d : K) * (z ^ d ^ k) ^ (d - 1)) * ((d : K) ^ k * z ^ (d ^ k - 1))
        = ((d : K) * (d : K) ^ k) * ((z ^ d ^ k) ^ (d - 1) * z ^ (d ^ k - 1)) := by ring
      _ = (d : K) ^ (k + 1) * z ^ (d ^ (k + 1) - 1) := by rw [← pow_succ', hpow]

/-- Explicit multiplier spectrum for `powerRatMap` ($2 \le d$, $1 \le n$). -/
theorem powerRatMap_multiplierSpectrum (K : Type*) [Field K] {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (powerRatMap K d (by omega)).cycleMultiplier ((0 : K) : OnePoint K) n = 0 ∧
      (powerRatMap K d (by omega)).cycleMultiplier ∞ n = 0 ∧
      ∀ ζ : K, ζ ^ (d ^ n - 1) = 1 →
        (powerRatMap K d (by omega)).evalOnePoint^[n] (ζ : OnePoint K) = (ζ : OnePoint K) ∧
        (powerRatMap K d (by omega)).cycleMultiplier (ζ : OnePoint K) n = (d : K) ^ n := by
  refine ⟨by rw [powerRatMap_cycleMultiplier_coe,
    zero_pow (by have : 2 ≤ d ^ n := le_trans hd (Nat.le_self_pow (by omega) d); omega), mul_zero],
    ?_, fun ζ hζ ↦ ⟨?_, by rw [powerRatMap_cycleMultiplier_coe, hζ, mul_one]⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); clear hn
    have hinf_iter : (powerRatMap K d (by omega)).evalOnePoint^[k] ∞ = ∞ := by
      induction k with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, powerRatMap_evalOnePoint_infty]
    have hden : (powerRatMap K d (by omega)).den.coeff (powerRatMap K d (by omega)).deg = 0 := by
      rw [(powerRatMap_def K d (by omega)).2.1, (powerRatMap_def K d (by omega)).2.2, coeff_one]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [RationalSelfMap.cycleMultiplier_succ, hinf_iter,
      (powerRatMap K d (by omega)).chartDeriv_infty_of_eq hden,
      (powerRatMap_def K d (by omega)).2.1, (powerRatMap_def K d (by omega)).2.2, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_div, zero_mul]
  · rw [powerRatMap_iterate_evalOnePoint_coe,
      show d ^ n = (d ^ n - 1) + 1 by have := Nat.one_le_pow n d (by omega); omega,
      pow_succ, hζ, one_mul]

/-- The Chebyshev polynomial $T_d$ as a `RationalSelfMap K` for `[CharZero K]` and `1 ≤ d`. -/
noncomputable def chebyshevRatMap (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d) :
    RationalSelfMap K where
  num := Polynomial.Chebyshev.T K d; den := 1; coprime := isCoprime_one_right
  degree_pos := by rw [Polynomial.Chebyshev.natDegree_T, natDegree_one]; simp; omega

/-- Numerator, denominator, and degree of `chebyshevRatMap`. -/
theorem chebyshevRatMap_def (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d) :
    (chebyshevRatMap K d hd).num = Polynomial.Chebyshev.T K d ∧
      (chebyshevRatMap K d hd).den = 1 ∧ (chebyshevRatMap K d hd).deg = d := by
  refine ⟨rfl, rfl, ?_⟩
  rw [RationalSelfMap.deg_def]
  change max (Polynomial.Chebyshev.T K d).natDegree (1 : K[X]).natDegree = d
  rw [Polynomial.Chebyshev.natDegree_T, natDegree_one]; simp

/-- Finite evaluation of `chebyshevRatMap`. -/
theorem chebyshevRatMap_evalFinite (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d)
    (z : K) : (chebyshevRatMap K d hd).evalFinite z = (Polynomial.Chebyshev.T K d).eval z := by
  rw [RationalSelfMap.evalFinite_apply, (chebyshevRatMap_def K d hd).1,
    (chebyshevRatMap_def K d hd).2.1]; simp

private lemma homSubst_one_den {R : Type*} [CommRing R] {d : ℕ} {f P : Polynomial R}
    (hf : f.natDegree ≤ d) : homSubst d f P 1 = f.comp P := by
  rw [homSubst_def, Polynomial.comp_eq_sum_left, Polynomial.sum_def,
    Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hf)))]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · intro i _ hi; rw [Polynomial.notMem_support_iff.mp hi]; simp

/-- The `n`-th iterate of `chebyshevRatMap K d hd` has numerator `T K (d ^ n)` and
denominator `1`. -/
theorem chebyshevRatMap_iterate_num_den (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 1 ≤ d)
    (n : ℕ) :
    ((chebyshevRatMap K d hd).iterate n).num = Polynomial.Chebyshev.T K (d ^ n : ℕ) ∧
      ((chebyshevRatMap K d hd).iterate n).den = 1 := by
  induction n with
  | zero =>
    rw [RationalSelfMap.iterate_zero, RationalSelfMap.id_num, RationalSelfMap.id_den]
    simp [Polynomial.Chebyshev.T_one]
  | succ k ih =>
    rw [RationalSelfMap.iterate_succ, RationalSelfMap.comp_num, RationalSelfMap.comp_den,
      ih.1, ih.2, (chebyshevRatMap_def K d hd).1, (chebyshevRatMap_def K d hd).2.1,
      (chebyshevRatMap_def K d hd).2.2,
      homSubst_one_den (by rw [Polynomial.Chebyshev.natDegree_T]; simp),
      homSubst_one_den (by rw [natDegree_one]; exact Nat.zero_le d), Polynomial.one_comp]
    exact ⟨by rw [← Polynomial.Chebyshev.T_mul, ← Nat.cast_mul, pow_succ'], rfl⟩

/-- The `n`-th iterate of `chebyshevRatMap ℂ d hd` evaluates on `ℂ` as `T ℂ (d ^ n)`. -/
theorem chebyshevRatMap_iterate_evalFinite (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (z : ℂ) :
    ((chebyshevRatMap ℂ d hd).iterate n).evalFinite z =
      (Polynomial.Chebyshev.T ℂ (d ^ n : ℕ)).eval z := by
  rw [RationalSelfMap.evalFinite_apply, (chebyshevRatMap_iterate_num_den ℂ d hd n).1,
    (chebyshevRatMap_iterate_num_den ℂ d hd n).2]; simp

/-- Derivative identity `T_m'(cos θ) * sin θ = m * sin (m * θ)` for complex Chebyshev
polynomials. -/
theorem chebyshev_derivative_eval_cos_mul_sin (m : ℕ) (θ : ℂ) :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).derivative.eval (Complex.cos θ) * Complex.sin θ =
      (m : ℂ) * Complex.sin ((m : ℂ) * θ) := by
  have h1 := (Polynomial.hasDerivAt (Polynomial.Chebyshev.T ℂ (m : ℤ)) (Complex.cos θ)).comp θ
    (Complex.hasDerivAt_cos θ)
  have h2 := (Complex.hasDerivAt_cos ((m : ℂ) * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (m : ℂ) :
      HasDerivAt (fun t : ℂ ↦ (m : ℂ) * t) (m : ℂ) θ)
  have heq : (fun x ↦ (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval x) ∘ Complex.cos =
      Complex.cos ∘ ((m : ℂ) * ·) :=
    funext fun t ↦ Polynomial.Chebyshev.T_complex_cos (θ := t) (m : ℤ)
  have h3 := (heq ▸ h1).unique h2; linear_combination -h3

/-- Explicit cycle-multiplier spectrum of `chebyshevRatMap ℂ d hd` (`2 ≤ d`, `1 ≤ n`). -/
theorem chebyshevRatMap_multiplierSpectrum {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (chebyshevRatMap ℂ d (by omega)).cycleMultiplier ∞ n = 0 ∧
      (chebyshevRatMap ℂ d (by omega)).cycleMultiplier ((1 : ℂ) : OnePoint ℂ) n =
        ((d : ℂ) ^ n) ^ 2 ∧
      ∀ θ : ℂ, Complex.sin θ ≠ 0 →
        Complex.cos (((d ^ n : ℕ) : ℂ) * θ) = Complex.cos θ →
          (chebyshevRatMap ℂ d (by omega)).evalOnePoint^[n] (Complex.cos θ : OnePoint ℂ) =
            (Complex.cos θ : OnePoint ℂ) ∧
          (Complex.sin (((d ^ n : ℕ) : ℂ) * θ) = Complex.sin θ →
            (chebyshevRatMap ℂ d (by omega)).cycleMultiplier (Complex.cos θ : OnePoint ℂ) n =
              (d : ℂ) ^ n) ∧
          (Complex.sin (((d ^ n : ℕ) : ℂ) * θ) = -Complex.sin θ →
            (chebyshevRatMap ℂ d (by omega)).cycleMultiplier (Complex.cos θ : OnePoint ℂ) n =
              -((d : ℂ) ^ n)) := by
  set φ := chebyshevRatMap ℂ d (by omega)
  have hiter_num := (chebyshevRatMap_iterate_num_den ℂ d (by omega) n).1
  have hiter_den := (chebyshevRatMap_iterate_num_den ℂ d (by omega) n).2
  have hiter_deg : (φ.iterate n).deg = d ^ n := by
    rw [RationalSelfMap.iterate_deg, (chebyshevRatMap_def ℂ d (by omega)).2.2]
  have hmult_coe : ∀ z : ℂ, φ.cycleMultiplier (z : OnePoint ℂ) n =
      (Polynomial.Chebyshev.T ℂ (d ^ n : ℕ)).derivative.eval z := fun z ↦ by
    rw [RationalSelfMap.cycleMultiplier_eq_chartDeriv_iterate,
      (φ.iterate n).chartDeriv_coe_of_ne (by rw [hiter_den, eval_one]; exact one_ne_zero),
      RationalSelfMap.wronskianPoly_def, Polynomial.wronskian, hiter_num, hiter_den]; simp
  refine ⟨?_, by rw [hmult_coe 1, Polynomial.Chebyshev.derivative_T_eval_one]; push_cast; ring,
    fun θ hsin hcos ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [RationalSelfMap.cycleMultiplier_eq_chartDeriv_iterate]
    have hge2 : 2 ≤ d ^ n := le_trans hd (Nat.le_self_pow (by omega : n ≠ 0) d)
    have hden_top : (φ.iterate n).den.coeff (φ.iterate n).deg = 0 := by
      rw [hiter_den, hiter_deg, coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [(φ.iterate n).chartDeriv_infty_of_eq hden_top, hiter_den, hiter_deg, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_div]
  · rw [← RationalSelfMap.iterate_evalOnePoint,
      (φ.iterate n).evalOnePoint_coe_of_ne (by rw [hiter_den, eval_one]; exact one_ne_zero),
      hiter_num, hiter_den, eval_one, div_one]
    have hT := Polynomial.Chebyshev.T_complex_cos (θ := θ) ((d ^ n : ℕ) : ℤ)
    simp only [Int.cast_natCast] at hT; rw [hT, hcos]
  · intro hsin_pos; rw [hmult_coe (Complex.cos θ)]
    have hder := chebyshev_derivative_eval_cos_mul_sin (d ^ n) θ
    rw [hsin_pos] at hder; simpa using mul_right_cancel₀ hsin hder
  · intro hsin_neg; rw [hmult_coe (Complex.cos θ)]
    have hder := chebyshev_derivative_eval_cos_mul_sin (d ^ n) θ
    rw [hsin_neg, mul_neg, ← neg_mul] at hder; simpa using mul_right_cancel₀ hsin hder

private lemma sin_two_pi_mul_div_ne_zero {k m : ℕ} (hk : 0 < k) (hlt : 2 * k < m) :
    Complex.sin (((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ)) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlt_pi : 2 * Real.pi * (k : ℝ) / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]; have : (2 * (k : ℝ)) < (m : ℝ) := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  rw [← Complex.ofReal_sin]
  exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi).ne'

/-- Explicit trigonometric witnesses for `+d^n` and `-d^n` periodic multipliers of
`chebyshevRatMap ℂ d hd`. -/
private theorem chebyshevRatMap_explicit_trig_witnesses {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (∀ k : ℕ, 0 < k → 2 * k < d ^ n - 1 →
      let θ : ℂ := ((2 * Real.pi * (k : ℝ) / ((d ^ n - 1 : ℕ) : ℝ) : ℝ) : ℂ)
      (chebyshevRatMap ℂ d (by omega)).evalOnePoint^[n] (Complex.cos θ : OnePoint ℂ) =
        (Complex.cos θ : OnePoint ℂ) ∧
      (chebyshevRatMap ℂ d (by omega)).cycleMultiplier (Complex.cos θ : OnePoint ℂ) n =
        (d : ℂ) ^ n) ∧
    (∀ k : ℕ, 0 < k → 2 * k < d ^ n + 1 →
      let θ : ℂ := ((2 * Real.pi * (k : ℝ) / ((d ^ n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
      (chebyshevRatMap ℂ d (by omega)).evalOnePoint^[n] (Complex.cos θ : OnePoint ℂ) =
        (Complex.cos θ : OnePoint ℂ) ∧
      (chebyshevRatMap ℂ d (by omega)).cycleMultiplier (Complex.cos θ : OnePoint ℂ) n =
        -((d : ℂ) ^ n)) := by
  have hspec := chebyshevRatMap_multiplierSpectrum hd hn
  have hge2 : 2 ≤ d ^ n := le_trans hd (Nat.le_self_pow (by omega : n ≠ 0) d)
  refine ⟨fun k hk hlt ↦ ?_, fun k hk hlt ↦ ?_⟩
  · set r : ℝ := 2 * Real.pi * (k : ℝ) / ((d ^ n - 1 : ℕ) : ℝ)
    have hden_ne : ((d ^ n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d ^ n - 1 ≠ 0 by omega)
    have hang : (((d ^ n : ℕ) : ℂ) * (r : ℂ)) = (r : ℂ) + (k : ℂ) * (2 * ↑Real.pi) := by
      have hcast : ((d ^ n : ℕ) : ℝ) = ((d ^ n - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show d ^ n = (d ^ n - 1) + 1 by omega)
      exact_mod_cast (show ((d ^ n : ℕ) : ℝ) * r = r + (k : ℝ) * (2 * Real.pi) by
        rw [hcast]; dsimp only [r]; field_simp [hden_ne]; ring)
    obtain ⟨hper, hpos, -⟩ := hspec.2.2 (r : ℂ) (sin_two_pi_mul_div_ne_zero hk hlt)
      (by rw [hang]; exact Complex.cos_add_nat_mul_two_pi (r : ℂ) k)
    exact ⟨hper, hpos (by rw [hang]; exact Complex.sin_add_nat_mul_two_pi (r : ℂ) k)⟩
  · set r : ℝ := 2 * Real.pi * (k : ℝ) / ((d ^ n + 1 : ℕ) : ℝ)
    have hden_ne : ((d ^ n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hang : (((d ^ n : ℕ) : ℂ) * (r : ℂ)) = (-(r : ℂ)) + (k : ℂ) * (2 * ↑Real.pi) := by
      exact_mod_cast (show ((d ^ n : ℕ) : ℝ) * r = -r + (k : ℝ) * (2 * Real.pi) by
        rw [show ((d ^ n : ℕ) : ℝ) = ((d ^ n + 1 : ℕ) : ℝ) - 1 by push_cast; ring]
        dsimp only [r]; field_simp [hden_ne]; ring)
    obtain ⟨hper, -, hneg⟩ := hspec.2.2 (r : ℂ) (sin_two_pi_mul_div_ne_zero hk hlt)
      (by rw [hang, Complex.cos_add_nat_mul_two_pi, Complex.cos_neg])
    exact ⟨hper, hneg (by rw [hang, Complex.sin_add_nat_mul_two_pi, Complex.sin_neg])⟩

private lemma lattesTwoNum_natDegree (K : Type*) [Field K] :
    (X ^ 4 - C (2 : K) * X ^ 2 + 1 : K[X]).natDegree = 4 := by
  have h1 : (X ^ 4 - C (2 : K) * X ^ 2 : K[X]).natDegree = 4 :=
    (natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
      (by rw [natDegree_X_pow, natDegree_X_pow]; norm_num))).trans (natDegree_X_pow 4)
  exact (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, h1]; norm_num)).trans h1

/-- The degree-$4$ Lattès rational map $L_2(z) = (z^4 - 2z^2 + 1) / (4z^3 + 4z)$ induced by
duplication on $y^2 = x^3 + x$, over any field `K` with `2 ≠ 0`. -/
noncomputable def lattesTwoRatMap (K : Type*) [Field K] [NeZero (2 : K)] : RationalSelfMap K where
  num := X ^ 4 - C 2 * X ^ 2 + 1
  den := C 4 * X ^ 3 + C 4 * X
  coprime := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
    have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 4 * 4 by ring]; exact mul_ne_zero h4 h4
    refine ⟨C (4⁻¹ : K) * (C 3 * X ^ 2 + C 4), C (16⁻¹ : K) * (C (-3) * X ^ 3 + C 5 * X), ?_⟩
    rw [show C (4⁻¹ : K) * (C 3 * X ^ 2 + C 4) * (X ^ 4 - C 2 * X ^ 2 + 1) +
        C (16⁻¹ : K) * (C (-3) * X ^ 3 + C 5 * X) * (C 4 * X ^ 3 + C 4 * X) =
        C (4⁻¹ * 4 : K) + C (4⁻¹ * 3 + 16⁻¹ * (-12) : K) * X ^ 6 +
        C (4⁻¹ * (-2) + 16⁻¹ * 8 : K) * X ^ 4 + C (4⁻¹ * (-5) + 16⁻¹ * 20 : K) * X ^ 2 by
      simp only [map_add, map_mul, map_neg, map_ofNat]; ring, inv_mul_cancel₀ h4,
      show (4⁻¹ * 3 + 16⁻¹ * (-12) : K) = 0 by field_simp [h4, h16]; ring,
      show (4⁻¹ * (-2) + 16⁻¹ * 8 : K) = 0 by field_simp [h4, h16]; ring,
      show (4⁻¹ * (-5) + 16⁻¹ * 20 : K) = 0 by field_simp [h4, h16]; ring]; simp
  degree_pos := by
    rw [lattesTwoNum_natDegree K]; exact lt_of_lt_of_le (by norm_num : 0 < 4) (le_max_left _ _)

/-- Numerator, denominator, and degree of `lattesTwoRatMap`. -/
theorem lattesTwoRatMap_def (K : Type*) [Field K] [NeZero (2 : K)] :
    (lattesTwoRatMap K).num = X ^ 4 - C 2 * X ^ 2 + 1 ∧
      (lattesTwoRatMap K).den = C 4 * X ^ 3 + C 4 * X ∧ (lattesTwoRatMap K).deg = 4 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [RationalSelfMap.deg_def]
  have hden : (C (4 : K) * X ^ 3 + C (4 : K) * X : K[X]).natDegree ≤ 3 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]))
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))
  change max (X ^ 4 - C (2 : K) * X ^ 2 + 1 : K[X]).natDegree
    (C (4 : K) * X ^ 3 + C (4 : K) * X : K[X]).natDegree = 4
  rw [lattesTwoNum_natDegree K]; exact max_eq_left (by omega)

/-- The Lattès rational map associated to multiplication by a nonzero integer `m` on an elliptic
Weierstrass curve `E` over a field `F`, realized as a `RationalSelfMap F` via `(E.Φ m, E.ΨSq m)`. -/
noncomputable def ellipticLattesRatMap {F : Type*} [Field F] (E : WeierstrassCurve F)
    [E.IsElliptic] (m : ℤ) (hm : m ≠ 0) : RationalSelfMap F where
  num := E.Φ m; den := E.ΨSq m; coprime := E.isCoprime_Φ_ΨSq m E.isUnit_Δ.ne_zero
  degree_pos := by
    rw [WeierstrassCurve.natDegree_Φ]
    exact lt_of_lt_of_le (pow_pos (Int.natAbs_pos.mpr hm) 2) (le_max_left _ _)

/-- Numerator, denominator, and degree of `ellipticLattesRatMap`. -/
theorem ellipticLattesRatMap_def {F : Type*} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
    (m : ℤ) (hm : m ≠ 0) :
    (ellipticLattesRatMap E m hm).num = E.Φ m ∧
      (ellipticLattesRatMap E m hm).den = E.ΨSq m ∧
      (ellipticLattesRatMap E m hm).deg = m.natAbs ^ 2 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [RationalSelfMap.deg_def]; change max (E.Φ m).natDegree (E.ΨSq m).natDegree = m.natAbs ^ 2
  rw [WeierstrassCurve.natDegree_Φ]
  exact max_eq_left ((E.natDegree_ΨSq_le m).trans (Nat.sub_le _ _))

/-- `ellipticLattesRatMap` matches the $x$-coordinate rational function of `[m]` on `E`. -/
theorem ellipticLattesRatMap_eq_xRatFunc {F : Type*} [Field F] (E : WeierstrassCurve F)
    [E.IsElliptic] (m : ℤ) (hm : m ≠ 0) :
    algebraMap F[X] (RatFunc F) (ellipticLattesRatMap E m hm).num /
        algebraMap F[X] (RatFunc F) (ellipticLattesRatMap E m hm).den =
      (TauCeti.Isogeny.mulByIntIsogenyOfNeZero E.toAffine hm).xRatFunc := by
  rw [TauCeti.Isogeny.eq_xRatFunc_iff, WeierstrassCurve.Affine.genericX_eq_algebraMap,
    (ellipticLattesRatMap_def E m hm).1, (ellipticLattesRatMap_def E m hm).2.1,
    TauCeti.Isogeny.fieldPullback_mulByIntIsogeny_X]

/-- Over any field `K` with `2 ≠ 0`, `lattesTwoRatMap K` coincides with the duplication Lattès map
of the elliptic curve $E : y^2 = x^3 + x$. -/
theorem lattesTwoRatMap_eq_ellipticLattesRatMap (K : Type*) [Field K] [NeZero (2 : K)] :
    let E : WeierstrassCurve K := ⟨0, 0, 0, 1, 0⟩
    have hE : E.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      have hΔ : E.Δ = -((2 : K) ^ 6) := by
        simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      rw [hΔ]; exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 6 (NeZero.ne 2)))
    lattesTwoRatMap K = @ellipticLattesRatMap K _ E hE 2 (by decide) := by
  intro E hE; apply RationalSelfMap.ext
  · rw [(lattesTwoRatMap_def K).1, (@ellipticLattesRatMap_def K _ E hE 2 (by decide)).1,
      WeierstrassCurve.Φ_two, show E.b₄ = 2 by simp [E, WeierstrassCurve.b₄],
      show E.b₆ = 0 by simp [E, WeierstrassCurve.b₆],
      show E.b₈ = -1 by simp [E, WeierstrassCurve.b₈]]; simp [C_1, sub_eq_add_neg]
  · rw [(lattesTwoRatMap_def K).2.1, (@ellipticLattesRatMap_def K _ E hE 2 (by decide)).2.1,
      WeierstrassCurve.ΨSq_two, WeierstrassCurve.Ψ₂Sq,
      show E.b₂ = 0 by simp [E, WeierstrassCurve.b₂],
      show E.b₄ = 2 by simp [E, WeierstrassCurve.b₄],
      show E.b₆ = 0 by simp [E, WeierstrassCurve.b₆]]
    simp only [map_zero, zero_mul, add_zero]; norm_num

/-- Fixed-point polynomial of `lattesTwoRatMap ℂ`: `3 * X ^ 4 + 6 * X ^ 2 - 1`. -/
theorem lattesTwoRatMap_fixPoly :
    fixPoly (lattesTwoRatMap ℂ) = C 3 * X ^ 4 + C 6 * X ^ 2 - 1 := by
  rw [fixPoly_def, (lattesTwoRatMap_def ℂ).1, (lattesTwoRatMap_def ℂ).2.1]
  simp only [map_ofNat]; ring

/-- Complete fixed-point multiplier and holomorphic-index analysis for `lattesTwoRatMap ℂ`. -/
theorem lattesTwoRatMap_fixedPoint_spectrum :
    (lattesTwoRatMap ℂ).evalOnePoint ∞ = ∞ ∧ (lattesTwoRatMap ℂ).chartDeriv ∞ = 4 ∧
      ratHolomorphicIndex (lattesTwoRatMap ℂ) ∞ = -(1 / 3 : ℂ) ∧
      (∀ x : ℂ, (lattesTwoRatMap ℂ).evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) ↔
        3 * x ^ 4 + 6 * x ^ 2 - 1 = 0) ∧
      (∀ x : ℂ, (lattesTwoRatMap ℂ).evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) →
        (lattesTwoRatMap ℂ).chartDeriv (x : OnePoint ℂ) = -2 ∧
        ratHolomorphicIndex (lattesTwoRatMap ℂ) (x : OnePoint ℂ) = 1 / 3) ∧
      (ratFixedFinset (lattesTwoRatMap ℂ)).card = 5 ∧
      (∀ z : OnePoint ℂ, (lattesTwoRatMap ℂ).evalOnePoint z = z →
        1 < ‖(lattesTwoRatMap ℂ).chartDeriv z‖) := by
  set φ := lattesTwoRatMap ℂ; have hdef := lattesTwoRatMap_def ℂ
  have hden4 : φ.den.coeff φ.deg = 0 := by rw [hdef.2.1, hdef.2.2]; simp [coeff_X_pow]
  have hinf_fix : φ.evalOnePoint ∞ = ∞ := φ.evalOnePoint_infty_of_eq hden4
  have hinf_deriv : φ.chartDeriv ∞ = 4 := by
    rw [φ.chartDeriv_infty_of_eq hden4, hdef.1, hdef.2.1, hdef.2.2]; simp [coeff_X_pow, coeff_one]
  have hinf_idx : ratHolomorphicIndex φ ∞ = -(1 / 3 : ℂ) := by
    rw [ratHolomorphicIndex_of_chartDeriv_ne_one φ hinf_fix (by rw [hinf_deriv]; norm_num),
      hinf_deriv]; norm_num
  have hfin_iff : ∀ x : ℂ, φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) ↔
      3 * x ^ 4 + 6 * x ^ 2 - 1 = 0 := fun x ↦ by
    rw [evalOnePoint_coe_eq_self_iff φ, Polynomial.IsRoot.def, lattesTwoRatMap_fixPoly]; simp
  have hfin_deriv : ∀ x : ℂ, φ.evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) →
      φ.chartDeriv (x : OnePoint ℂ) = -2 := fun x hx ↦ by
    have hroot := (hfin_iff x).mp hx; have hdenx := den_eval_ne_zero_of_fixed φ hx
    rw [φ.chartDeriv_coe_of_ne hdenx, RationalSelfMap.wronskianPoly_def,
      Polynomial.wronskian, hdef.1, hdef.2.1]
    rw [hdef.2.1] at hdenx
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X, derivative_one, zero_mul, zero_add, add_zero, mul_one, eval_add, eval_sub,
      eval_mul, eval_pow, eval_C, eval_X, eval_one] at hdenx ⊢
    rw [div_eq_iff (pow_ne_zero 2 hdenx)]; linear_combination 4 * (3 * x ^ 2 + 1) * hroot
  have hall_rep : ∀ z : OnePoint ℂ, φ.evalOnePoint z = z → 1 < ‖φ.chartDeriv z‖ := fun z hz ↦ by
    cases z with
    | infty => rw [hinf_deriv]; norm_num
    | coe x => rw [hfin_deriv x hz]; norm_num
  have hcard5 : (ratFixedFinset φ).card = 5 := by
    have hfixP := fixPoly_ne_zero_of_two_le_deg φ (by rw [hdef.2.2]; norm_num)
    have hsimple : ∀ z ∈ ratFixedFinset φ, φ.chartDeriv z ≠ 1 := fun z hz h1 ↦ by
      have hgt := hall_rep z ((mem_ratFixedFinset_iff φ hfixP z).mp hz)
      rw [h1, norm_one] at hgt; exact lt_irrefl _ hgt
    rw [card_ratFixedFinset_eq_of_simple φ hfixP hsimple, hdef.2.2]
  exact ⟨hinf_fix, hinf_deriv, hinf_idx, hfin_iff, fun x hx ↦ ⟨hfin_deriv x hx, by
    rw [ratHolomorphicIndex_of_chartDeriv_ne_one φ hx (by rw [hfin_deriv x hx]; norm_num),
      hfin_deriv x hx]; norm_num⟩, hcard5, hall_rep⟩

/-- Sharpness witness for `rationalMap_nonrepellingFixedPoint_exists`: `lattesTwoRatMap ℂ` has
degree `4` yet possesses no fixed point with `‖φ.chartDeriv z‖ ≤ 1`. -/
theorem lattesTwoRatMap_no_nonrepelling_norm_le_one :
    ¬ ∃ z : OnePoint ℂ,
      (lattesTwoRatMap ℂ).evalOnePoint z = z ∧ ‖(lattesTwoRatMap ℂ).chartDeriv z‖ ≤ 1 :=
  fun ⟨z, hfix, hle⟩ ↦ not_lt.mpr hle (lattesTwoRatMap_fixedPoint_spectrum.2.2.2.2.2.2 z hfix)

/-- For every elliptic curve `E` over a field `F` and nonzero integer `m`, `ellipticLattesRatMap`
has degree `m.natAbs ^ 2`, fixes `∞`, and has multiplier `m ^ 2` at `∞`. -/
theorem ellipticLattesRatMap_infty_multiplier {F : Type*} [Field F] (E : WeierstrassCurve F)
    [E.IsElliptic] (m : ℤ) (hm : m ≠ 0) :
    (ellipticLattesRatMap E m hm).deg = m.natAbs ^ 2 ∧
      (ellipticLattesRatMap E m hm).evalOnePoint ∞ = ∞ ∧
      (ellipticLattesRatMap E m hm).chartDeriv ∞ = (m : F) ^ 2 := by
  have hdef := ellipticLattesRatMap_def E m hm; have hpos : 0 < m.natAbs ^ 2 := by positivity
  have hden_top : (ellipticLattesRatMap E m hm).den.coeff (ellipticLattesRatMap E m hm).deg =
      0 := by
    rw [hdef.2.1, hdef.2.2]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (E.natDegree_ΨSq_le m) (by omega))
  exact ⟨hdef.2.2, (ellipticLattesRatMap E m hm).evalOnePoint_infty_of_eq hden_top, by
    rw [(ellipticLattesRatMap E m hm).chartDeriv_infty_of_eq hden_top, hdef.1, hdef.2.1, hdef.2.2,
      WeierstrassCurve.coeff_ΨSq, WeierstrassCurve.coeff_Φ, div_one]⟩

/-- Combined explicit multiplier-spectrum theorem for complex power maps, Chebyshev maps, the
explicit degree-$4$ Lattès map, and general complex elliptic Lattès maps. -/
theorem lattesChebyshev_multiplierSpectrum_explicit :
    (∀ (d n : ℕ) (_hd : 2 ≤ d) (_hn : 1 ≤ n),
      (powerRatMap ℂ d (by omega)).cycleMultiplier ((0 : ℂ) : OnePoint ℂ) n = 0 ∧
      (powerRatMap ℂ d (by omega)).cycleMultiplier ∞ n = 0 ∧
      (∀ ζ : ℂ, ζ ^ (d ^ n - 1) = 1 →
        (powerRatMap ℂ d (by omega)).evalOnePoint^[n] (ζ : OnePoint ℂ) = (ζ : OnePoint ℂ) ∧
        (powerRatMap ℂ d (by omega)).cycleMultiplier (ζ : OnePoint ℂ) n = (d : ℂ) ^ n)) ∧
    (∀ (d n : ℕ) (_hd : 2 ≤ d) (_hn : 1 ≤ n),
      (chebyshevRatMap ℂ d (by omega)).cycleMultiplier ∞ n = 0 ∧
      (chebyshevRatMap ℂ d (by omega)).cycleMultiplier ((1 : ℂ) : OnePoint ℂ) n =
        ((d : ℂ) ^ n) ^ 2 ∧
      (∀ θ : ℂ, Complex.sin θ ≠ 0 →
        Complex.cos (((d ^ n : ℕ) : ℂ) * θ) = Complex.cos θ →
          (chebyshevRatMap ℂ d (by omega)).evalOnePoint^[n] (Complex.cos θ : OnePoint ℂ) =
            (Complex.cos θ : OnePoint ℂ) ∧
          (Complex.sin (((d ^ n : ℕ) : ℂ) * θ) = Complex.sin θ →
            (chebyshevRatMap ℂ d (by omega)).cycleMultiplier (Complex.cos θ : OnePoint ℂ) n =
              (d : ℂ) ^ n) ∧
          (Complex.sin (((d ^ n : ℕ) : ℂ) * θ) = -Complex.sin θ →
            (chebyshevRatMap ℂ d (by omega)).cycleMultiplier (Complex.cos θ : OnePoint ℂ) n =
              -((d : ℂ) ^ n)))) ∧
    ((lattesTwoRatMap ℂ).evalOnePoint ∞ = ∞ ∧
      (lattesTwoRatMap ℂ).chartDeriv ∞ = 4 ∧
      (∀ x : ℂ, (lattesTwoRatMap ℂ).evalOnePoint (x : OnePoint ℂ) = (x : OnePoint ℂ) →
        (lattesTwoRatMap ℂ).chartDeriv (x : OnePoint ℂ) = -2) ∧
      (∀ z : OnePoint ℂ, (lattesTwoRatMap ℂ).evalOnePoint z = z →
        1 < ‖(lattesTwoRatMap ℂ).chartDeriv z‖)) ∧
    (∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (m : ℤ) (hm : 2 ≤ m.natAbs),
      let hm0 : m ≠ 0 := by intro h0; rw [h0] at hm; simp at hm
      (ellipticLattesRatMap E m hm0).deg = m.natAbs ^ 2 ∧
      (ellipticLattesRatMap E m hm0).evalOnePoint ∞ = ∞ ∧
      (ellipticLattesRatMap E m hm0).chartDeriv ∞ = (m : ℂ) ^ 2) :=
  ⟨fun _ _ hd hn ↦ powerRatMap_multiplierSpectrum ℂ hd hn,
    fun _ _ hd hn ↦ chebyshevRatMap_multiplierSpectrum hd hn,
    ⟨lattesTwoRatMap_fixedPoint_spectrum.1, lattesTwoRatMap_fixedPoint_spectrum.2.1,
      fun x hx ↦ (lattesTwoRatMap_fixedPoint_spectrum.2.2.2.2.1 x hx).1,
      lattesTwoRatMap_fixedPoint_spectrum.2.2.2.2.2.2⟩,
    fun E _ m hm ↦ ellipticLattesRatMap_infty_multiplier E m
      (by intro h0; rw [h0] at hm; simp at hm)⟩

end ExplicitSpectra

end PaperLib.Dynamics.MooreMyhillFatouBowen
