module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

import PaperLib.Analysis.CoronaCauchyBeltrami.TwbSobolev
import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Fubini–Study Spherical Area Identity for Rational Maps

Given complex polynomials $P, Q \in \mathbb{C}[X]$, the pullback of the normalized Fubini–Study
area form on the Riemann sphere along the rational map $z \mapsto P(z) / Q(z)$, scaled by $\pi$,
has planar Lebesgue density
\[
  \sigma_{P, Q}(z)
  = \frac{\lVert P'(z) Q(z) - P(z) Q'(z) \rVert^2}{(\lVert Q(z) \rVert^2 + \lVert P(z) \rVert^2)^2}.
\]
This module establishes the Ahlfors–Shimizu / Fubini–Study spherical area formula under standard
Lean axioms: for arbitrary polynomials $P, Q \in \mathbb{C}[X]$, $\sigma_{P, Q}$ is integrable
with respect to planar Lebesgue measure on $\mathbb{C}$ and integrates to
$\deg_{\mathrm{red}}(P, Q)\,\pi$, where $\deg_{\mathrm{red}}(P, Q) = \max(\deg(P / G), \deg(Q / G))$
for $G = \gcd(P, Q)$ is the reduced degree after cancelling common polynomial factors.

## Main declarations

* `Polynomial.rationalSphericalDensity`: the spherical area integrand
  `‖(P' * Q - P * Q').eval z‖ ^ 2 / (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2` on `ℂ`.
* `Polynomial.rationalReducedDegree`: the reduced rational degree
  `max (P / gcd P Q).natDegree (Q / gcd P Q).natDegree`, with symmetry, coprime, and common-factor
  cancellation identities (`Polynomial.rationalReducedDegree_symm`,
  `Polynomial.rationalReducedDegree_of_isCoprime`, `Polynomial.rationalReducedDegree_mul_left`).
* `Polynomial.rationalSphericalDensity_eq_fubiniStudyDensity`: pointwise identity
  `rationalSphericalDensity P Q z = π * OnePoint.fubiniStudyDensity (P(z)/Q(z)) * ‖(P/Q)'(z)‖ ^ 2`
  away from poles `Q.eval z ≠ 0`.
* `Polynomial.rationalSphericalDensity_mul_left`,
  `Polynomial.rationalSphericalDensity_mul_left_ae`: pointwise and almost-everywhere invariance of
  `rationalSphericalDensity` under multiplication by a nonzero polynomial factor.
* `Polynomial.integrable_rationalSphericalDensity`: planar Lebesgue integrability of
  `rationalSphericalDensity P Q` for all `P Q : ℂ[X]`.
* `Polynomial.integral_rationalSphericalDensity_of_isCoprime`: coprime spherical area identity
  `∫ z : ℂ, rationalSphericalDensity P Q z = (max P.natDegree Q.natDegree : ℝ) * Real.pi`.
* `Polynomial.integral_rationalSphericalDensity`,
  `Polynomial.setIntegral_rationalSphericalDensity_compl_zeros`: general spherical area identity
  `∫ z : ℂ, rationalSphericalDensity P Q z = (rationalReducedDegree P Q : ℝ) * Real.pi` over `ℂ`
  and over the complement of the common zero locus.
* `Polynomial.integral_rationalSphericalDensity_X_pow`,
  `Polynomial.integral_rationalSphericalDensity_X_sq_sub_one_X_sub_one`: monomial and non-coprime
  specializations.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Polynomial

/-! ### Spherical area density and reduced rational degree -/

/-- The spherical area density
`‖(P.derivative * Q - P * Q.derivative).eval z‖ ^ 2 / (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2`
associated with a pair of complex polynomials `P Q : ℂ[X]`, representing `π` times the pullback of
the normalized Fubini–Study area density along `z ↦ P(z) / Q(z)`. -/
@[expose] noncomputable def rationalSphericalDensity (P Q : ℂ[X]) (z : ℂ) : ℝ :=
  ‖(P.derivative * Q - P * Q.derivative).eval z‖ ^ 2 /
    (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2

@[simp, grind =]
theorem rationalSphericalDensity_apply (P Q : ℂ[X]) (z : ℂ) :
    rationalSphericalDensity P Q z =
      ‖(P.derivative * Q - P * Q.derivative).eval z‖ ^ 2 /
        (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2 :=
  rfl

/-- Function-level unfolding of `Polynomial.rationalSphericalDensity`. -/
theorem rationalSphericalDensity_def (P Q : ℂ[X]) :
    rationalSphericalDensity P Q = fun z ↦
      ‖(P.derivative * Q - P * Q.derivative).eval z‖ ^ 2 /
        (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2 :=
  rfl

/-- The reduced rational degree `max (P / d).natDegree (Q / d).natDegree` of a pair of complex
polynomials `P Q : ℂ[X]`, where `d = EuclideanDomain.gcd P Q`. -/
@[expose] noncomputable def rationalReducedDegree (P Q : ℂ[X]) : ℕ :=
  let d := EuclideanDomain.gcd P Q
  max (P / d).natDegree (Q / d).natDegree

/-- Unfolding formula for `Polynomial.rationalReducedDegree`. -/
theorem rationalReducedDegree_def (P Q : ℂ[X]) :
    rationalReducedDegree P Q =
      let d := EuclideanDomain.gcd P Q
      max (P / d).natDegree (Q / d).natDegree :=
  rfl

private lemma natDegree_div_of_dvd {P d : ℂ[X]} (h : d ∣ P) :
    (P / d).natDegree = P.natDegree - d.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hd : d ≠ 0 := by
      rintro rfl
      exact hP (zero_dvd_iff.mp h)
    have hmul : d * (P / d) = P := EuclideanDomain.mul_div_cancel' hd h
    have hq : P / d ≠ 0 := fun h0 ↦ hP (by rw [← hmul, h0, mul_zero])
    have hdeg : P.natDegree = d.natDegree + (P / d).natDegree := by
      conv_lhs => rw [← hmul]
      exact natDegree_mul hd hq
    omega

private lemma natDegree_eq_of_dvd_of_dvd {d₁ d₂ : ℂ[X]} (h₁₂ : d₁ ∣ d₂) (h₂₁ : d₂ ∣ d₁) :
    d₁.natDegree = d₂.natDegree := by
  rcases eq_or_ne d₁ 0 with rfl | hd₁
  · rw [zero_dvd_iff.mp h₁₂]
  · have hd₂ : d₂ ≠ 0 := fun h0 ↦ hd₁ (zero_dvd_iff.mp (h0 ▸ h₂₁))
    exact le_antisymm (natDegree_le_of_dvd h₁₂ hd₂) (natDegree_le_of_dvd h₂₁ hd₁)

@[simp]
theorem rationalReducedDegree_zero_left (Q : ℂ[X]) : rationalReducedDegree 0 Q = 0 := by
  rw [rationalReducedDegree_def]
  dsimp only
  rw [EuclideanDomain.gcd_zero_left, EuclideanDomain.zero_div, natDegree_zero]
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  · rw [EuclideanDomain.div_self hQ, natDegree_one, max_self]

@[simp]
theorem rationalReducedDegree_zero_right (P : ℂ[X]) : rationalReducedDegree P 0 = 0 := by
  rw [rationalReducedDegree_def]
  dsimp only
  rw [EuclideanDomain.gcd_zero_right, EuclideanDomain.zero_div, natDegree_zero]
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · rw [EuclideanDomain.div_self hP, natDegree_one, max_self]

/-- The reduced rational degree of a pair of constant polynomials is zero. -/
theorem rationalReducedDegree_C_C (a b : ℂ) : rationalReducedDegree (C a) (C b) = 0 := by
  rw [rationalReducedDegree_def]
  dsimp only
  rw [natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_left _ _),
    natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_right _ _)]
  simp

/-- The reduced rational degree is symmetric in numerator and denominator. -/
theorem rationalReducedDegree_symm (P Q : ℂ[X]) :
    rationalReducedDegree P Q = rationalReducedDegree Q P := by
  rw [rationalReducedDegree_def, rationalReducedDegree_def]
  dsimp only
  set d₁ := EuclideanDomain.gcd P Q
  set d₂ := EuclideanDomain.gcd Q P
  have hd₁₂ : d₁ ∣ d₂ :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right P Q) (EuclideanDomain.gcd_dvd_left P Q)
  have hd₂₁ : d₂ ∣ d₁ :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right Q P) (EuclideanDomain.gcd_dvd_left Q P)
  have hdeg : d₁.natDegree = d₂.natDegree := natDegree_eq_of_dvd_of_dvd hd₁₂ hd₂₁
  rw [natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_left P Q),
    natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_right P Q),
    natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_left Q P),
    natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_right Q P), hdeg, max_comm]

/-- For coprime polynomials `P, Q : ℂ[X]`, `rationalReducedDegree P Q` equals
`max P.natDegree Q.natDegree`. -/
theorem rationalReducedDegree_of_isCoprime {P Q : ℂ[X]} (hcop : IsCoprime P Q) :
    rationalReducedDegree P Q = max P.natDegree Q.natDegree := by
  rw [rationalReducedDegree_def]
  dsimp only
  have hu : IsUnit (EuclideanDomain.gcd P Q) := EuclideanDomain.gcd_isUnit_iff.mpr hcop
  have hd0 : (EuclideanDomain.gcd P Q).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_left P Q),
    natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_right P Q), hd0, Nat.sub_zero, Nat.sub_zero]

@[simp]
theorem rationalReducedDegree_one_right (P : ℂ[X]) :
    rationalReducedDegree P 1 = P.natDegree := by
  rw [rationalReducedDegree_of_isCoprime isCoprime_one_right, natDegree_one, Nat.max_zero]

@[simp]
theorem rationalReducedDegree_one_left (Q : ℂ[X]) :
    rationalReducedDegree 1 Q = Q.natDegree := by
  rw [rationalReducedDegree_of_isCoprime isCoprime_one_left, natDegree_one, Nat.zero_max]

/-- Cancelling a nonzero common polynomial factor `R` leaves `rationalReducedDegree` unchanged. -/
theorem rationalReducedDegree_mul_left {R P Q : ℂ[X]} (hR : R ≠ 0) :
    rationalReducedDegree (R * P) (R * Q) = rationalReducedDegree P Q := by
  by_cases hPQ : P = 0 ∧ Q = 0
  · rcases hPQ with ⟨rfl, rfl⟩
    simp
  · rw [rationalReducedDegree_def, rationalReducedDegree_def]
    dsimp only
    set d := EuclideanDomain.gcd P Q
    set d' := EuclideanDomain.gcd (R * P) (R * Q)
    have hd : d ≠ 0 := fun h0 ↦ hPQ (EuclideanDomain.gcd_eq_zero_iff.mp h0)
    have hRd_dvd : R * d ∣ d' :=
      EuclideanDomain.dvd_gcd (mul_dvd_mul_left R (EuclideanDomain.gcd_dvd_left P Q))
        (mul_dvd_mul_left R (EuclideanDomain.gcd_dvd_right P Q))
    have hd'_dvd : d' ∣ R * d := by
      have hbez : R * d = R * P * EuclideanDomain.gcdA P Q + R * Q * EuclideanDomain.gcdB P Q := by
        rw [show d = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q from
          EuclideanDomain.gcd_eq_gcd_ab P Q]
        ring
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left (R * P) (R * Q)) _)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right (R * P) (R * Q)) _)
    have hdeg_d' : d'.natDegree = R.natDegree + d.natDegree :=
      (natDegree_eq_of_dvd_of_dvd hd'_dvd hRd_dvd).trans (natDegree_mul hR hd)
    have hleft : (R * P / d').natDegree = (P / d).natDegree := by
      rcases eq_or_ne P 0 with rfl | hP
      · simp
      · have hdP : d.natDegree ≤ P.natDegree :=
          natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P Q) hP
        rw [natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_left (R * P) (R * Q)),
          natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_left P Q),
          natDegree_mul hR hP, hdeg_d']
        dsimp only [d] at hdP ⊢
        omega
    have hright : (R * Q / d').natDegree = (Q / d).natDegree := by
      rcases eq_or_ne Q 0 with rfl | hQ
      · simp
      · have hdQ : d.natDegree ≤ Q.natDegree :=
          natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right P Q) hQ
        rw [natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_right (R * P) (R * Q)),
          natDegree_div_of_dvd (EuclideanDomain.gcd_dvd_right P Q),
          natDegree_mul hR hQ, hdeg_d']
        dsimp only [d] at hdQ ⊢
        omega
    rw [hleft, hright]

/-! ### Pointwise identities and common-factor invariance of the spherical density -/

/-- The rational spherical density is everywhere nonnegative. -/
theorem rationalSphericalDensity_nonneg (P Q : ℂ[X]) (z : ℂ) :
    0 ≤ rationalSphericalDensity P Q z := by
  rw [rationalSphericalDensity_apply]
  positivity

/-- Exchanging numerator and denominator preserves `rationalSphericalDensity` (corresponding to
inversion `w ↦ w⁻¹` on the Riemann sphere). -/
theorem rationalSphericalDensity_symm (P Q : ℂ[X]) (z : ℂ) :
    rationalSphericalDensity P Q z = rationalSphericalDensity Q P z := by
  rw [rationalSphericalDensity_apply, rationalSphericalDensity_apply]
  have hsub : (P.derivative * Q - P * Q.derivative).eval z =
      -((Q.derivative * P - Q * P.derivative).eval z) := by
    simp only [eval_sub, eval_mul]
    ring
  rw [hsub, norm_neg, add_comm (‖Q.eval z‖ ^ 2)]

@[simp]
theorem rationalSphericalDensity_zero_left (Q : ℂ[X]) :
    rationalSphericalDensity 0 Q = 0 := by
  ext z
  simp

@[simp]
theorem rationalSphericalDensity_zero_right (P : ℂ[X]) :
    rationalSphericalDensity P 0 = 0 := by
  ext z
  simp

/-- The rational spherical density of a pair of constant polynomials vanishes identically. -/
theorem rationalSphericalDensity_C_C (a b : ℂ) :
    rationalSphericalDensity (C a) (C b) = 0 := by
  ext z
  simp

private lemma hasDerivAt_eval_div {P Q : ℂ[X]} {z : ℂ} (hQ : Q.eval z ≠ 0) :
    HasDerivAt (fun w ↦ P.eval w / Q.eval w)
      ((P.derivative * Q - P * Q.derivative).eval z / Q.eval z ^ 2) z := by
  have h := (P.hasDerivAt z).div (Q.hasDerivAt z) hQ
  convert h using 1
  simp [eval_sub, eval_mul]

/-- Away from poles (`Q.eval z ≠ 0`), `rationalSphericalDensity P Q z` equals `π` times the
pullback of `OnePoint.fubiniStudyDensity` along `w ↦ P.eval w / Q.eval w`. -/
theorem rationalSphericalDensity_eq_fubiniStudyDensity {P Q : ℂ[X]} {z : ℂ}
    (hQ : Q.eval z ≠ 0) :
    rationalSphericalDensity P Q z =
      Real.pi * OnePoint.fubiniStudyDensity (P.eval z / Q.eval z) *
        ‖deriv (fun w ↦ P.eval w / Q.eval w) z‖ ^ 2 := by
  have hderiv : deriv (fun w ↦ P.eval w / Q.eval w) z =
      (P.derivative * Q - P * Q.derivative).eval z / Q.eval z ^ 2 :=
    (hasDerivAt_eval_div hQ).deriv
  have hQn : ‖Q.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsum : ‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2 ≠ 0 := by
    have : 0 < ‖Q.eval z‖ ^ 2 := sq_pos_of_ne_zero hQn
    positivity
  rw [rationalSphericalDensity_apply, hderiv, OnePoint.fubiniStudyDensity_def]
  simp only [norm_div, norm_pow]
  field_simp

/-- Multiplying numerator and denominator by `R : ℂ[X]` leaves `rationalSphericalDensity`
unchanged at every point `z` where `R.eval z ≠ 0`. -/
theorem rationalSphericalDensity_mul_left {R P Q : ℂ[X]} {z : ℂ} (hR : R.eval z ≠ 0) :
    rationalSphericalDensity (R * P) (R * Q) z = rationalSphericalDensity P Q z := by
  rw [rationalSphericalDensity_apply, rationalSphericalDensity_apply]
  have hwron : (R * P).derivative * (R * Q) - R * P * (R * Q).derivative =
      R ^ 2 * (P.derivative * Q - P * Q.derivative) := by
    simp only [derivative_mul]
    ring
  have hnum : ‖((R * P).derivative * (R * Q) - R * P * (R * Q).derivative).eval z‖ ^ 2 =
      ‖R.eval z‖ ^ 4 * ‖(P.derivative * Q - P * Q.derivative).eval z‖ ^ 2 := by
    rw [hwron, eval_mul, eval_pow, norm_mul, norm_pow]
    ring
  have hden : (‖(R * Q).eval z‖ ^ 2 + ‖(R * P).eval z‖ ^ 2) ^ 2 =
      ‖R.eval z‖ ^ 4 * (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2 := by
    simp only [eval_mul, norm_mul]
    ring
  have hR4 : ‖R.eval z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hR)
  rw [hnum, hden, mul_div_mul_left _ _ hR4]

private lemma finite_setOf_eval_eq_zero {R : ℂ[X]} (hR : R ≠ 0) :
    {z : ℂ | R.eval z = 0}.Finite := by
  classical
  refine R.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hR, IsRoot]
  exact hz

/-- Multiplying numerator and denominator by a nonzero polynomial `R` leaves
`rationalSphericalDensity` unchanged almost everywhere with respect to planar Lebesgue measure. -/
theorem rationalSphericalDensity_mul_left_ae {R P Q : ℂ[X]} (hR : R ≠ 0) :
    rationalSphericalDensity (R * P) (R * Q) =ᵐ[volume] rationalSphericalDensity P Q := by
  have hnull : volume {z : ℂ | R.eval z = 0} = 0 :=
    (finite_setOf_eval_eq_zero hR).measure_zero volume
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hnull
  by_contra hRz
  exact hz (rationalSphericalDensity_mul_left hRz)

/-! ### Ahlfors–Shimizu spherical area identity -/

private lemma measurable_rationalSphericalDensity (P Q : ℂ[X]) :
    Measurable (rationalSphericalDensity P Q) := by
  rw [rationalSphericalDensity_def]
  have hcont_num : Continuous fun z : ℂ ↦
      ‖(P.derivative * Q - P * Q.derivative).eval z‖ ^ 2 :=
    ((P.derivative * Q - P * Q.derivative).continuous.norm).pow 2
  have hcont_den : Continuous fun z : ℂ ↦ (‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2) ^ 2 :=
    ((Q.continuous.norm.pow 2).add (P.continuous.norm.pow 2)).pow 2
  exact hcont_num.measurable.div hcont_den.measurable

private lemma wronskian_ne_zero_of_isCoprime {P Q : ℂ[X]} (hcop : IsCoprime P Q)
    (hd : 1 ≤ max P.natDegree Q.natDegree) :
    P.derivative * Q - P * Q.derivative ≠ 0 := by
  intro hW
  have heq : P.derivative * Q = P * Q.derivative := sub_eq_zero.mp hW
  obtain ⟨a, b, hab⟩ := hcop
  have hPdvd : P ∣ P.derivative := by
    refine ⟨a * P.derivative + b * Q.derivative, ?_⟩
    calc
      P.derivative = P.derivative * 1 := (mul_one _).symm
      _ = P.derivative * (a * P + b * Q) := by rw [← hab]
      _ = P * (a * P.derivative) + b * (P.derivative * Q) := by ring
      _ = P * (a * P.derivative + b * Q.derivative) := by rw [heq]; ring
  have hQdvd : Q ∣ Q.derivative := by
    refine ⟨a * P.derivative + b * Q.derivative, ?_⟩
    calc
      Q.derivative = Q.derivative * 1 := (mul_one _).symm
      _ = Q.derivative * (a * P + b * Q) := by rw [← hab]
      _ = a * (P * Q.derivative) + Q * (b * Q.derivative) := by ring
      _ = Q * (a * P.derivative + b * Q.derivative) := by rw [← heq]; ring
  have hdeg0 : ∀ R : ℂ[X], R ∣ R.derivative → R.natDegree = 0 := by
    intro R hRdvd
    rcases eq_or_ne R.derivative 0 with hR' | hR'
    · exact Polynomial.derivative_eq_zero.mp hR'
    · by_contra hRdeg
      exact absurd (natDegree_le_of_dvd hRdvd hR') (not_le.mpr (natDegree_derivative_lt hRdeg))
  have hP0 := hdeg0 P hPdvd
  have hQ0 := hdeg0 Q hQdvd
  omega

private lemma lintegral_rationalSphericalDensity_of_isCoprime_pos {P Q : ℂ[X]}
    (hcop : IsCoprime P Q) (hQ0 : Q ≠ 0) (hd : 1 ≤ max P.natDegree Q.natDegree) :
    ∫⁻ z : ℂ, ENNReal.ofReal (rationalSphericalDensity P Q z) =
      ENNReal.ofReal ((max P.natDegree Q.natDegree : ℝ) * Real.pi) := by
  classical
  set d := max P.natDegree Q.natDegree
  set W : ℂ[X] := P.derivative * Q - P * Q.derivative
  have hW0 : W ≠ 0 := wronskian_ne_zero_of_isCoprime hcop hd
  set f : ℂ → ℂ := fun z ↦ P.eval z / Q.eval z
  set s : Set ℂ := {z : ℂ | Q.eval z ≠ 0 ∧ W.eval z ≠ 0}
  have hs_open : IsOpen s :=
    (isOpen_ne.preimage Q.continuous).inter (isOpen_ne.preimage W.continuous)
  have hs : MeasurableSet s := hs_open.measurableSet
  have hs_compl_fin : sᶜ.Finite := by
    refine ((finite_setOf_eval_eq_zero hQ0).union (finite_setOf_eval_eq_zero hW0)).subset ?_
    intro z hz
    simp only [mem_compl_iff, mem_ofPred_eq, s, not_and_or, not_ne_iff] at hz
    exact hz
  have hs_compl_zero : volume sᶜ = 0 := hs_compl_fin.measure_zero volume
  have hf_meas : Measurable f := P.continuous.measurable.div Q.continuous.measurable
  have hdiff_c : ∀ z ∈ s, DifferentiableAt ℂ f z :=
    fun z hz ↦ (hasDerivAt_eval_div hz.1).differentiableAt
  have hdiff_r : ∀ z ∈ s, DifferentiableAt ℝ f z :=
    fun z hz ↦ (hdiff_c z hz).restrictScalars ℝ
  have hdet_eq : ∀ z ∈ s, (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := fun z hz ↦ by
    rw [Complex.fderiv_det_eq_complexJacobian, Complex.complexJacobian_of_differentiableAt
      (hdiff_c z hz)]
  have hdet_ne : ∀ z ∈ s, (fderiv ℝ f z).det ≠ 0 := fun z hz ↦ by
    rw [hdet_eq z hz, (hasDerivAt_eval_div hz.1).deriv]
    have hne : W.eval z / Q.eval z ^ 2 ≠ 0 := div_ne_zero hz.2 (pow_ne_zero 2 hz.1)
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  -- Bad target values: critical values union the asymptotic value `P.coeff d / Q.coeff d`.
  set badW : Set ℂ := (f '' {z : ℂ | W.eval z = 0}) ∪ {w : ℂ | P.coeff d - w * Q.coeff d = 0}
  have hbad_asymp_fin : {w : ℂ | P.coeff d - w * Q.coeff d = 0}.Finite := by
    rcases eq_or_ne (Q.coeff d) 0 with hQd | hQd
    · have hPd : P.coeff d ≠ 0 := by
        rcases max_choice P.natDegree Q.natDegree with hPdeg | hQdeg
        · rw [show d = P.natDegree from hPdeg, coeff_natDegree]
          refine leadingCoeff_ne_zero.mpr fun h0 ↦ ?_
          dsimp only [d] at hd
          rw [hPdeg, h0, natDegree_zero] at hd
          omega
        · refine absurd hQd ?_
          rw [show d = Q.natDegree from hQdeg, coeff_natDegree]
          exact leadingCoeff_ne_zero.mpr hQ0
      have hemp : {w : ℂ | P.coeff d - w * Q.coeff d = 0} = ∅ := by
        ext w
        simp [hQd, hPd]
      rw [hemp]
      exact finite_empty
    · refine (finite_singleton (P.coeff d / Q.coeff d)).subset fun w hw ↦ ?_
      rw [mem_singleton_iff, eq_div_iff hQd]
      exact (sub_eq_zero.mp hw).symm
  have hbad_fin : badW.Finite :=
    ((finite_setOf_eval_eq_zero hW0).image f).union hbad_asymp_fin
  have hbad_null : volume badW = 0 := hbad_fin.measure_zero volume
  have hno_common : ∀ z : ℂ, Q.eval z = 0 → P.eval z ≠ 0 := by
    intro z hQz
    have h := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ) (p := P) (q := Q)).mp hcop z
    simp only [coe_aeval_eq_eval] at h
    exact h.resolve_right (not_not.mpr hQz)
  have hfiber : ∀ w ∉ badW, ((s ∩ f ⁻¹' {w}).encard : ℝ≥0∞) = (d : ℝ≥0∞) := by
    intro w hw
    set Rw : ℂ[X] := P - C w * Q
    have hcoeff : Rw.coeff d ≠ 0 := by
      simp only [Rw, coeff_sub, coeff_C_mul]
      exact fun h0 ↦ hw (Or.inr h0)
    have hRw0 : Rw ≠ 0 := fun h0 ↦ hcoeff (by simp [h0])
    have hRw_deg : Rw.natDegree = d := by
      apply le_antisymm
      · refine (natDegree_sub_le P (C w * Q)).trans ?_
        exact max_le (le_max_left _ _) ((natDegree_C_mul_le w Q).trans (le_max_right _ _))
      · exact le_natDegree_of_ne_zero hcoeff
    have hset : s ∩ f ⁻¹' {w} = (Rw.roots.toFinset : Set ℂ) := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Finset.mem_coe,
        Multiset.mem_toFinset, mem_roots hRw0, IsRoot, Rw, eval_sub, eval_mul, eval_C, s, f]
      constructor
      · rintro ⟨⟨hQz, _⟩, hfz⟩
        rw [(div_eq_iff hQz).mp hfz, sub_self]
      · intro hRz
        have hPQz : P.eval z = w * Q.eval z := sub_eq_zero.mp hRz
        have hQz : Q.eval z ≠ 0 := by
          intro hQ0
          apply hno_common z hQ0
          rw [hPQz, hQ0, mul_zero]
        have hfz : P.eval z / Q.eval z = w := (div_eq_iff hQz).mpr hPQz
        have hWz : W.eval z ≠ 0 := by
          intro hW0
          exact hw (Or.inl ⟨z, hW0, hfz⟩)
        exact ⟨⟨hQz, hWz⟩, hfz⟩
    have hnodup : Rw.roots.Nodup := by
      refine nodup_roots_of_forall_derivative_eval_ne_zero fun z hz ↦ ?_
      have hmem : z ∈ s ∩ f ⁻¹' {w} := by
        rw [hset, Finset.mem_coe, Multiset.mem_toFinset]
        exact hz
      rcases hmem with ⟨⟨hQz, hWz⟩, hfz⟩
      have hPQz : P.eval z = w * Q.eval z := (div_eq_iff hQz).mp hfz
      intro hderiv0
      apply hWz
      have hmul : Rw.derivative.eval z * Q.eval z = W.eval z := by
        simp only [Rw, W, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, hPQz]
        ring
      rw [← hmul, hderiv0, zero_mul]
    rw [hset, Set.encard_coe_eq_coe_finsetCard]
    norm_cast
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hRw_deg]
  -- Evaluate the lower Lebesgue integral via the multiplicity area formula.
  set g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.pi * OnePoint.fubiniStudyDensity w)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (OnePoint.contDiff_fubiniStudyDensity (n := ⊤)).continuous.measurable)
  set J : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal |(fderiv ℝ f z).det|
  set J₀ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖W.eval z / Q.eval z ^ 2‖ ^ 2)
  have hJ₀_meas : Measurable J₀ :=
    ENNReal.measurable_ofReal.comp
      ((W.continuous.measurable.div (Q.continuous.pow 2).measurable).norm.pow_const 2)
  have hJ_eq_s : ∀ z ∈ s, J z = J₀ z := by
    intro z hz
    have hdet_abs : |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
      rw [hdet_eq z hz, abs_of_nonneg (sq_nonneg _)]
    dsimp only [J, J₀, f]
    rw [hdet_abs, (hasDerivAt_eval_div hz.1).deriv]
  have hsplit : ∫⁻ z : ℂ, ENNReal.ofReal (rationalSphericalDensity P Q z) =
      ∫⁻ z in s, ENNReal.ofReal (rationalSphericalDensity P Q z) := by
    rw [← lintegral_add_compl (fun z ↦ ENNReal.ofReal (rationalSphericalDensity P Q z)) hs,
      Measure.restrict_eq_zero.mpr hs_compl_zero, lintegral_zero_measure, add_zero]
  have hon_s : ∫⁻ z in s, ENNReal.ofReal (rationalSphericalDensity P Q z) =
      ∫⁻ z in s, J₀ z * g (f z) := by
    refine setLIntegral_congr_fun hs fun z hz ↦ ?_
    have hdet_abs : |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
      rw [hdet_eq z hz, abs_of_nonneg (sq_nonneg _)]
    rw [rationalSphericalDensity_eq_fubiniStudyDensity hz.1, mul_comm _ (‖deriv f z‖ ^ 2),
      ← hdet_abs, ENNReal.ofReal_mul (abs_nonneg _), ← hJ_eq_s z hz]
  have hwd : (volume.restrict s).withDensity J₀ = (volume.restrict s).withDensity J :=
    withDensity_congr_ae (ae_restrict_of_forall_mem hs fun z hz ↦ (hJ_eq_s z hz).symm)
  have harea : ∫⁻ z in s, J₀ z * g (f z) =
      ∫⁻ w : ℂ, ((s ∩ f ⁻¹' {w}).encard : ℝ≥0∞) * g w := by
    calc
      ∫⁻ z in s, J₀ z * g (f z)
          = ∫⁻ z, g (f z) ∂(volume.restrict s).withDensity J₀ :=
            (lintegral_withDensity_eq_lintegral_mul (volume.restrict s) hJ₀_meas
              (hg_meas.comp hf_meas)).symm
      _ = ∫⁻ w, g w ∂((volume.restrict s).withDensity J).map f := by
            rw [hwd, lintegral_map hg_meas hf_meas]
      _ = ∫⁻ w, g w ∂volume.withDensity (fun w ↦ ((s ∩ f ⁻¹' {w}).encard : ℝ≥0∞)) := by
            rw [TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard
              hs hf_meas hdiff_r hdet_ne]
      _ = ∫⁻ w : ℂ, ((s ∩ f ⁻¹' {w}).encard : ℝ≥0∞) * g w :=
            lintegral_withDensity_eq_lintegral_mul volume
              (TauCeti.measurable_encard_inter_preimage_singleton hs hdiff_r hdet_ne) hg_meas
  have hae_d : (fun w : ℂ ↦ ((s ∩ f ⁻¹' {w}).encard : ℝ≥0∞) * g w) =ᵐ[volume]
      fun w : ℂ ↦ (d : ℝ≥0∞) * g w := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) hbad_null
    by_contra hw_not
    exact hw (congrArg (· * g w) (hfiber w hw_not))
  have hf_fs_int : Integrable OnePoint.fubiniStudyDensity (volume : Measure ℂ) :=
    Integrable.of_integral_ne_zero (by rw [OnePoint.integral_fubiniStudyDensity]; exact one_ne_zero)
  have hlint_fs : ∫⁻ w : ℂ, ENNReal.ofReal (OnePoint.fubiniStudyDensity w) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_fs_int
      (Filter.Eventually.of_forall fun w ↦ (OnePoint.fubiniStudyDensity_pos w).le),
      OnePoint.integral_fubiniStudyDensity, ENNReal.ofReal_one]
  have hlint_g : ∫⁻ w : ℂ, g w = ENNReal.ofReal Real.pi := by
    have hpull : ∀ w : ℂ, g w =
        ENNReal.ofReal Real.pi * ENNReal.ofReal (OnePoint.fubiniStudyDensity w) :=
      fun w ↦ ENNReal.ofReal_mul Real.pi_pos.le
    have hmeas_fs : Measurable fun w : ℂ ↦ ENNReal.ofReal (OnePoint.fubiniStudyDensity w) :=
      ENNReal.measurable_ofReal.comp
        (OnePoint.contDiff_fubiniStudyDensity (n := ⊤)).continuous.measurable
    simp_rw [hpull]
    rw [lintegral_const_mul _ hmeas_fs, hlint_fs, mul_one]
  rw [hsplit, hon_s, harea, lintegral_congr_ae hae_d, lintegral_const_mul _ hg_meas, hlint_g,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  dsimp only [d]
  rw [Nat.cast_max]

private lemma integrable_and_integral_of_isCoprime {P Q : ℂ[X]} (hcop : IsCoprime P Q) :
    Integrable (rationalSphericalDensity P Q) (volume : Measure ℂ) ∧
      ∫ z : ℂ, rationalSphericalDensity P Q z =
        (max P.natDegree Q.natDegree : ℝ) * Real.pi := by
  set d := max P.natDegree Q.natDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hd0.le)
    have hQ0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans hd0.le)
    rw [eq_C_of_natDegree_eq_zero hP0, eq_C_of_natDegree_eq_zero hQ0,
      rationalSphericalDensity_C_C]
    simp
  · have hQ_ne : Q ≠ 0 := by
      rintro rfl
      have hu : IsUnit P := isCoprime_zero_right.mp hcop
      have hP0 : P.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      simp [d, hP0] at hdpos
    have hlint := lintegral_rationalSphericalDensity_of_isCoprime_pos hcop hQ_ne hdpos
    have hnn : 0 ≤ᵐ[volume] rationalSphericalDensity P Q :=
      Filter.Eventually.of_forall (rationalSphericalDensity_nonneg P Q)
    have hmeas : AEStronglyMeasurable (rationalSphericalDensity P Q) volume :=
      (measurable_rationalSphericalDensity P Q).aestronglyMeasurable
    have hint : Integrable (rationalSphericalDensity P Q) volume :=
      ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (by rw [hlint]; exact ENNReal.ofReal_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlint]
    exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) Real.pi_pos.le)

/-- **Ahlfors–Shimizu spherical area identity (coprime case).** For coprime polynomials
`P, Q : ℂ[X]`, the planar integral of `rationalSphericalDensity P Q` equals
`max P.natDegree Q.natDegree * π`. -/
theorem integral_rationalSphericalDensity_of_isCoprime {P Q : ℂ[X]} (hcop : IsCoprime P Q) :
    ∫ z : ℂ, rationalSphericalDensity P Q z = (max P.natDegree Q.natDegree : ℝ) * Real.pi :=
  (integrable_and_integral_of_isCoprime hcop).2

private lemma exists_gcd_factorization {P Q : ℂ[X]} (hPQ : ¬ (P = 0 ∧ Q = 0)) :
    let d := EuclideanDomain.gcd P Q
    d ≠ 0 ∧ d * (P / d) = P ∧ d * (Q / d) = Q ∧ IsCoprime (P / d) (Q / d) := by
  dsimp only
  set d := EuclideanDomain.gcd P Q
  have hd : d ≠ 0 := fun h0 ↦ hPQ (EuclideanDomain.gcd_eq_zero_iff.mp h0)
  have hP : d * (P / d) = P :=
    EuclideanDomain.mul_div_cancel' hd (EuclideanDomain.gcd_dvd_left P Q)
  have hQ : d * (Q / d) = Q :=
    EuclideanDomain.mul_div_cancel' hd (EuclideanDomain.gcd_dvd_right P Q)
  have hcop : IsCoprime (P / d) (Q / d) := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hd
    calc
      d * (EuclideanDomain.gcdA P Q * (P / d) + EuclideanDomain.gcdB P Q * (Q / d))
          = (d * (P / d)) * EuclideanDomain.gcdA P Q +
              (d * (Q / d)) * EuclideanDomain.gcdB P Q := by ring
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by rw [hP, hQ]
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab P Q).symm
      _ = d * 1 := (mul_one d).symm
  exact ⟨hd, hP, hQ, hcop⟩

/-- For arbitrary polynomials `P, Q : ℂ[X]`, `rationalSphericalDensity P Q` is integrable on `ℂ`
with respect to planar Lebesgue measure. -/
theorem integrable_rationalSphericalDensity (P Q : ℂ[X]) :
    Integrable (rationalSphericalDensity P Q) (volume : Measure ℂ) := by
  by_cases hPQ : P = 0 ∧ Q = 0
  · rcases hPQ with ⟨rfl, rfl⟩
    simp
  · obtain ⟨hd, hP, hQ, hcop⟩ := exists_gcd_factorization hPQ
    set d := EuclideanDomain.gcd P Q
    have hrew : rationalSphericalDensity P Q =
        rationalSphericalDensity (d * (P / d)) (d * (Q / d)) := by
      rw [hP, hQ]
    have hae : rationalSphericalDensity P Q =ᵐ[volume]
        rationalSphericalDensity (P / d) (Q / d) := by
      rw [hrew]
      exact rationalSphericalDensity_mul_left_ae hd
    exact (integrable_congr hae).mpr (integrable_and_integral_of_isCoprime hcop).1

/-- **Ahlfors–Shimizu / Fubini–Study spherical area identity.** For arbitrary complex polynomials
`P, Q : ℂ[X]`, the planar integral of `rationalSphericalDensity P Q` equals
`rationalReducedDegree P Q * π`. -/
theorem integral_rationalSphericalDensity (P Q : ℂ[X]) :
    ∫ z : ℂ, rationalSphericalDensity P Q z = (rationalReducedDegree P Q : ℝ) * Real.pi := by
  by_cases hPQ : P = 0 ∧ Q = 0
  · rcases hPQ with ⟨rfl, rfl⟩
    simp
  · obtain ⟨hd, hP, hQ, hcop⟩ := exists_gcd_factorization hPQ
    set d := EuclideanDomain.gcd P Q
    have hrew : rationalSphericalDensity P Q =
        rationalSphericalDensity (d * (P / d)) (d * (Q / d)) := by
      rw [hP, hQ]
    have hae : rationalSphericalDensity P Q =ᵐ[volume]
        rationalSphericalDensity (P / d) (Q / d) := by
      rw [hrew]
      exact rationalSphericalDensity_mul_left_ae hd
    rw [integral_congr_ae hae, integral_rationalSphericalDensity_of_isCoprime hcop,
      rationalReducedDegree_def, Nat.cast_max]

/-- Restricting the spherical area integral to the complement
`{z : ℂ | ‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2 ≠ 0}` of the common zero locus yields the same value
`rationalReducedDegree P Q * π`. -/
theorem setIntegral_rationalSphericalDensity_compl_zeros (P Q : ℂ[X]) :
    ∫ z in {z : ℂ | ‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2 ≠ 0}, rationalSphericalDensity P Q z =
      (rationalReducedDegree P Q : ℝ) * Real.pi := by
  set Ω : Set ℂ := {z : ℂ | ‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2 ≠ 0}
  have hΩ : MeasurableSet Ω :=
    (isOpen_ne.preimage ((Q.continuous.norm.pow 2).add (P.continuous.norm.pow 2))).measurableSet
  have hind : Ω.indicator (rationalSphericalDensity P Q) = rationalSphericalDensity P Q := by
    ext z
    by_cases hz : z ∈ Ω
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, rationalSphericalDensity_apply]
      have hz0 : ‖Q.eval z‖ ^ 2 + ‖P.eval z‖ ^ 2 = 0 := not_ne_iff.mp hz
      simp [hz0]
  rw [← integral_indicator hΩ, hind, integral_rationalSphericalDensity]

/-! ### Specializations -/

/-- For the monomial map `z ↦ z ^ n`, the spherical area integral over `ℂ` equals `n * π`. -/
theorem integral_rationalSphericalDensity_X_pow (n : ℕ) :
    ∫ z : ℂ, rationalSphericalDensity (X ^ n) 1 z = (n : ℝ) * Real.pi := by
  rw [integral_rationalSphericalDensity, rationalReducedDegree_one_right, natDegree_X_pow]

/-- Non-coprime specialization: for `P = X ^ 2 - 1` and `Q = X - 1`, cancelling the common linear
factor `X - 1` reduces the spherical area from `2 * π` to `π`. -/
theorem integral_rationalSphericalDensity_X_sq_sub_one_X_sub_one :
    ∫ z : ℂ, rationalSphericalDensity (X ^ 2 - 1) (X - 1) z = Real.pi := by
  have hX1 : (X - 1 : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hdegX1 : (X + 1 : ℂ[X]).natDegree = 1 := by
    simp
  have hred : rationalReducedDegree (X ^ 2 - 1) (X - 1) =
      rationalReducedDegree ((X - 1) * (X + 1)) ((X - 1) * 1) := by
    congr 1 <;> ring
  rw [integral_rationalSphericalDensity, hred, rationalReducedDegree_mul_left hX1,
    rationalReducedDegree_one_right, hdegX1, Nat.cast_one, one_mul]

end Polynomial
