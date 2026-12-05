module

public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Algebra.Polynomial.Taylor

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Two-Point Frobenius and Baker Padé Approximants

Algebraic theory of two-point univariate Padé approximation to a pair of formal power series
$f_1, f_2 \in R\llbracket X \rrbracket$ centered at points $x_1, x_2 \in R$: the two-point
Frobenius and Baker approximation conditions, scaling invariance, reduction to one-point Padé
approximation, Taylor-shift divisibility, cross-multiplication uniqueness when $x_1 \neq x_2$
and $m + n < k_1 + k_2$, and uniqueness of coprime normalized approximants.

## Main declarations

* `PowerSeries.IsTwoPointPadeApprox`, `PowerSeries.IsBakerTwoPointPadeApprox`,
  `PowerSeries.isBakerTwoPointPadeApprox_iff_invOfUnit`,
  `PowerSeries.isBakerTwoPointPadeApprox_iff_inv`: two-point Frobenius and Baker $[m/n]$-Padé
  conditions and rational-series characterizations.
* `PowerSeries.IsTwoPointPadeApprox.smul_of_isUnit`, `PowerSeries.IsTwoPointPadeApprox.smul`,
  `PowerSeries.IsBakerTwoPointPadeApprox.smul_of_isUnit`,
  `PowerSeries.IsBakerTwoPointPadeApprox.smul`: scaling invariance.
* `PowerSeries.isTwoPointPadeApprox_right_zero_iff`,
  `PowerSeries.isTwoPointPadeApprox_zero_zero_iff`,
  `PowerSeries.isTwoPointPadeApprox_left_zero_iff`,
  `PowerSeries.isBakerTwoPointPadeApprox_zero_zero_iff`,
  `PowerSeries.isTwoPointPadeApprox_same_point_iff`: reduction to one-point Padé and coincident
  center order collapse.
* `PowerSeries.X_sub_C_pow_dvd_iff_coeff_taylor`,
  `PowerSeries.IsTwoPointPadeApprox.cross_mul_eq_of_isUnit_sub`,
  `PowerSeries.IsTwoPointPadeApprox.cross_mul_eq`: Taylor divisibility and cross-multiplication
  uniqueness $P_1 Q_2 = P_2 Q_1$.
* `PowerSeries.IsTwoPointPadeApprox.exists_unit_smul_eq_of_isCoprime`,
  `PowerSeries.IsTwoPointPadeApprox.exists_smul_eq_of_isCoprime`,
  `PowerSeries.IsTwoPointPadeApprox.eq_of_monic_isCoprime_of_isUnit_sub`,
  `PowerSeries.IsTwoPointPadeApprox.eq_of_monic_isCoprime`,
  `PowerSeries.IsTwoPointPadeApprox.eq_of_eval_eq`,
  `PowerSeries.IsTwoPointPadeApprox.eq_of_isCoprime`,
  `PowerSeries.IsBakerTwoPointPadeApprox.eq_of_eval_left_eq`: uniqueness of coprime approximants.
* Concrete witnesses and sharpness non-examples over $\mathbb{Q}$ under standard Lean axioms.
-/

public section

open scoped Polynomial PowerSeries

namespace PowerSeries

/-! ### 1. Two-point Frobenius and Baker Padé conditions -/

section TwoPointConditions

variable {R : Type*} [CommRing R]

/-- The two-point Frobenius $[m/n]$-Padé approximation condition for `(P, Q)` to formal power
series `f₁, f₂ : R⟦X⟧` at centers `x₁, x₂ : R` with orders `k₁, k₂ : ℕ`: `deg P ≤ m`,
`deg Q ≤ n`, `Q ≠ 0`, `(Q.taylor x₁) * f₁ - P.taylor x₁` vanishes in degrees `< k₁`, and
`(Q.taylor x₂) * f₂ - P.taylor x₂` vanishes in degrees `< k₂`. -/
def IsTwoPointPadeApprox (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) : Prop :=
  P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
    (∀ j < k₁, ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0) ∧
    (∀ j < k₂, ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0)

/-- Definitional unfolding of `IsTwoPointPadeApprox`. -/
theorem isTwoPointPadeApprox_def (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) :
    IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q =
      (P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
        (∀ j < k₁, ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0) ∧
        (∀ j < k₂, ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0)) := by
  rfl

/-- Characterization of `IsTwoPointPadeApprox`. -/
@[simp, grind =]
theorem isTwoPointPadeApprox_iff (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) :
    IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
        (∀ j < k₁, ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0) ∧
        (∀ j < k₂, ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0) :=
  Iff.rfl

/-- Numerator degree bound from `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.natDegree_num_le {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) : P.natDegree ≤ m := h.1

/-- Denominator degree bound from `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.natDegree_den_le {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) : Q.natDegree ≤ n := h.2.1

/-- Nonvanishing of the denominator from `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.den_ne_zero {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) : Q ≠ 0 := h.2.2.1

/-- Left-center residual vanishing from `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.coeff_sub_left_eq_zero {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) {j : ℕ} (hj : j < k₁) :
    ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0 := h.2.2.2.1 j hj

/-- Right-center residual vanishing from `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.coeff_sub_right_eq_zero {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) {j : ℕ} (hj : j < k₂) :
    ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0 := h.2.2.2.2 j hj

/-- Swapping the two expansion centers and series preserves `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.symm {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ} {P Q : R[X]}
    (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsTwoPointPadeApprox x₂ x₁ f₂ f₁ m n k₂ k₁ P Q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Monotonicity of `IsTwoPointPadeApprox` under relaxing degrees and reducing contact orders. -/
theorem IsTwoPointPadeApprox.mono {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m m' n n' k₁ k₁' k₂ k₂' : ℕ}
    {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q)
    (hm : m ≤ m') (hn : n ≤ n') (hk₁ : k₁' ≤ k₁) (hk₂ : k₂' ≤ k₂) :
    IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m' n' k₁' k₂' P Q :=
  ⟨h.1.trans hm, h.2.1.trans hn, h.2.2.1,
    fun j hj ↦ h.2.2.2.1 j (hj.trans_le hk₁), fun j hj ↦ h.2.2.2.2 j (hj.trans_le hk₂)⟩

/-- The two-point Baker $[m/n]$-Padé approximation condition for `(P, Q)` to formal power series
`f₁, f₂ : R⟦X⟧` at centers `x₁, x₂ : R` with orders `k₁, k₂ : ℕ`: `deg P ≤ m`, `deg Q ≤ n`,
`Q(x₁)` and `Q(x₂)` are units in `R`, and `(Q.taylor xᵢ) * fᵢ - P.taylor xᵢ` vanishes in degrees
`< kᵢ`. -/
def IsBakerTwoPointPadeApprox (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) :
    Prop :=
  P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval x₁) ∧ IsUnit (Q.eval x₂) ∧
    (∀ j < k₁, ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0) ∧
    (∀ j < k₂, ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0)

/-- Definitional unfolding of `IsBakerTwoPointPadeApprox`. -/
theorem isBakerTwoPointPadeApprox_def (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) :
    IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q =
      (P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval x₁) ∧ IsUnit (Q.eval x₂) ∧
        (∀ j < k₁, ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0) ∧
        (∀ j < k₂, ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0)) := by
  rfl

/-- Characterization of `IsBakerTwoPointPadeApprox`. -/
@[simp, grind =]
theorem isBakerTwoPointPadeApprox_iff (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) :
    IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ IsUnit (Q.eval x₁) ∧ IsUnit (Q.eval x₂) ∧
        (∀ j < k₁, ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0) ∧
        (∀ j < k₂, ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0) :=
  Iff.rfl

/-- Numerator degree bound from `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.natDegree_num_le {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    P.natDegree ≤ m := h.1

/-- Denominator degree bound from `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.natDegree_den_le {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    Q.natDegree ≤ n := h.2.1

/-- Left-center unit invertibility of `Q(x₁)` from `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.isUnit_eval_left {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsUnit (Q.eval x₁) := h.2.2.1

/-- Right-center unit invertibility of `Q(x₂)` from `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.isUnit_eval_right {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ}
    {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsUnit (Q.eval x₂) := h.2.2.2.1

/-- Left-center residual vanishing from `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.coeff_sub_left_eq_zero {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q)
    {j : ℕ} (hj : j < k₁) :
    ((Q.taylor x₁ : R⟦X⟧) * f₁ - (P.taylor x₁ : R⟦X⟧)).coeff j = 0 := h.2.2.2.2.1 j hj

/-- Right-center residual vanishing from `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.coeff_sub_right_eq_zero {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q)
    {j : ℕ} (hj : j < k₂) :
    ((Q.taylor x₂ : R⟦X⟧) * f₂ - (P.taylor x₂ : R⟦X⟧)).coeff j = 0 := h.2.2.2.2.2 j hj

/-- Swapping the two expansion centers and series preserves `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.symm {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ} {P Q : R[X]}
    (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsBakerTwoPointPadeApprox x₂ x₁ f₂ f₁ m n k₂ k₁ P Q :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- Over a nontrivial commutative ring, every two-point Baker Padé approximant is a two-point
Frobenius Padé approximant. -/
theorem IsBakerTwoPointPadeApprox.isTwoPointPadeApprox [Nontrivial R] {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P Q : R[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q := by
  refine ⟨h.1, h.2.1, fun hQ ↦ ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hu := h.2.2.1; rw [hQ, Polynomial.eval_zero] at hu; exact not_isUnit_zero hu

private lemma isUnit_and_coeff_taylor_iff_invOfUnit (x : R) (f : R⟦X⟧) (k : ℕ) (P Q : R[X]) :
    (IsUnit (Q.eval x) ∧
      ∀ j < k, ((Q.taylor x : R⟦X⟧) * f - (P.taylor x : R⟦X⟧)).coeff j = 0) ↔
      ∃ u : Rˣ, Q.eval x = u ∧
        ∀ j < k, (f - (P.taylor x : R⟦X⟧) *
          PowerSeries.invOfUnit (Q.taylor x : R⟦X⟧) u).coeff j = 0 := by
  have hQ : (Q.taylor x).eval 0 = Q.eval x := by rw [Polynomial.taylor_eval, zero_add]
  constructor
  · rintro ⟨hu, hc⟩
    exact ⟨hu.unit, hu.unit_spec.symm, (coeff_sub_mul_invOfUnit_eq_zero_iff f
      (P.taylor x) (Q.taylor x) k hu.unit (hQ.trans hu.unit_spec.symm)).mp hc⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨hu ▸ u.isUnit, (coeff_sub_mul_invOfUnit_eq_zero_iff f
      (P.taylor x) (Q.taylor x) k u (hQ.trans hu)).mpr hc⟩

/-- Equivalence between `PowerSeries.IsBakerTwoPointPadeApprox` over a commutative ring and the
rational power series error conditions using `PowerSeries.invOfUnit`. -/
theorem isBakerTwoPointPadeApprox_iff_invOfUnit (x₁ x₂ : R) (f₁ f₂ : R⟦X⟧) (m n k₁ k₂ : ℕ)
    (P Q : R[X]) :
    IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧
        (∃ u₁ : Rˣ, Q.eval x₁ = u₁ ∧
          ∀ j < k₁, (f₁ - (P.taylor x₁ : R⟦X⟧) *
            PowerSeries.invOfUnit (Q.taylor x₁ : R⟦X⟧) u₁).coeff j = 0) ∧
        (∃ u₂ : Rˣ, Q.eval x₂ = u₂ ∧
          ∀ j < k₂, (f₂ - (P.taylor x₂ : R⟦X⟧) *
            PowerSeries.invOfUnit (Q.taylor x₂ : R⟦X⟧) u₂).coeff j = 0) := by
  have e₁ := isUnit_and_coeff_taylor_iff_invOfUnit x₁ f₁ k₁ P Q
  have e₂ := isUnit_and_coeff_taylor_iff_invOfUnit x₂ f₂ k₂ P Q
  exact ⟨fun ⟨hP, hQ, hu₁, hu₂, h₁, h₂⟩ ↦ ⟨hP, hQ, e₁.mp ⟨hu₁, h₁⟩, e₂.mp ⟨hu₂, h₂⟩⟩,
    fun ⟨hP, hQ, h₁, h₂⟩ ↦ ⟨hP, hQ, (e₁.mpr h₁).1, (e₂.mpr h₂).1, (e₁.mpr h₁).2, (e₂.mpr h₂).2⟩⟩

end TwoPointConditions

section TwoPointConditionsField

variable {K : Type*} [Field K]

private lemma isUnit_and_coeff_taylor_iff_inv (x : K) (f : K⟦X⟧) (k : ℕ) (P Q : K[X]) :
    (IsUnit (Q.eval x) ∧
      ∀ j < k, ((Q.taylor x : K⟦X⟧) * f - (P.taylor x : K⟦X⟧)).coeff j = 0) ↔
      Q.eval x ≠ 0 ∧
        ∀ j < k, (f - (P.taylor x : K⟦X⟧) * (Q.taylor x : K⟦X⟧)⁻¹).coeff j = 0 := by
  have hconst : ∀ hq : Q.eval x ≠ 0,
      PowerSeries.constantCoeff (Q.taylor x : K⟦X⟧) = Units.mk0 _ hq := fun _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.taylor_eval, zero_add]; rfl
  constructor
  · rintro ⟨hu, hc⟩; refine ⟨hu.ne_zero, fun j hj ↦ ?_⟩
    rw [← PowerSeries.invOfUnit_eq' _ (Units.mk0 _ hu.ne_zero) (hconst hu.ne_zero)]
    exact (coeff_sub_mul_invOfUnit_eq_zero_iff f (P.taylor x) (Q.taylor x) k
      (Units.mk0 _ hu.ne_zero) (by rw [Polynomial.taylor_eval, zero_add]; rfl)).mp hc j hj
  · rintro ⟨hq, hc⟩
    refine ⟨hq.isUnit, (coeff_sub_mul_invOfUnit_eq_zero_iff f (P.taylor x) (Q.taylor x) k
      (Units.mk0 _ hq) (by rw [Polynomial.taylor_eval, zero_add]; rfl)).mpr fun j hj ↦ ?_⟩
    rw [PowerSeries.invOfUnit_eq' _ (Units.mk0 _ hq) (hconst hq)]; exact hc j hj

/-- Over a field, `IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q` is equivalent to the
degree bounds, `Q(x₁) ≠ 0`, `Q(x₂) ≠ 0`, and vanishing of `fᵢ - (P.taylor xᵢ) * (Q.taylor xᵢ)⁻¹`
in degrees `< kᵢ`. -/
theorem isBakerTwoPointPadeApprox_iff_inv (x₁ x₂ : K) (f₁ f₂ : K⟦X⟧) (m n k₁ k₂ : ℕ)
    (P Q : K[X]) :
    IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q.eval x₁ ≠ 0 ∧ Q.eval x₂ ≠ 0 ∧
        (∀ j < k₁, (f₁ - (P.taylor x₁ : K⟦X⟧) * (Q.taylor x₁ : K⟦X⟧)⁻¹).coeff j = 0) ∧
        (∀ j < k₂, (f₂ - (P.taylor x₂ : K⟦X⟧) * (Q.taylor x₂ : K⟦X⟧)⁻¹).coeff j = 0) := by
  have e₁ := isUnit_and_coeff_taylor_iff_inv x₁ f₁ k₁ P Q
  have e₂ := isUnit_and_coeff_taylor_iff_inv x₂ f₂ k₂ P Q
  exact ⟨fun ⟨hP, hQ, hu₁, hu₂, h₁, h₂⟩ ↦ ⟨hP, hQ, (e₁.mp ⟨hu₁, h₁⟩).1,
    (e₂.mp ⟨hu₂, h₂⟩).1, (e₁.mp ⟨hu₁, h₁⟩).2, (e₂.mp ⟨hu₂, h₂⟩).2⟩,
    fun ⟨hP, hQ, hq₁, hq₂, h₁, h₂⟩ ↦ ⟨hP, hQ, (e₁.mpr ⟨hq₁, h₁⟩).1,
      (e₂.mpr ⟨hq₂, h₂⟩).1, (e₁.mpr ⟨hq₁, h₁⟩).2, (e₂.mpr ⟨hq₂, h₂⟩).2⟩⟩

/-- For a two-point Baker Padé approximant over a field, `f₁ - (P.taylor x₁) * (Q.taylor x₁)⁻¹`
vanishes in degrees `< k₁`. -/
theorem IsBakerTwoPointPadeApprox.coeff_sub_mul_inv_left_eq_zero {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧}
    {m n k₁ k₂ : ℕ} {P Q : K[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q)
    {j : ℕ} (hj : j < k₁) :
    (f₁ - (P.taylor x₁ : K⟦X⟧) * (Q.taylor x₁ : K⟦X⟧)⁻¹).coeff j = 0 :=
  ((isBakerTwoPointPadeApprox_iff_inv x₁ x₂ f₁ f₂ m n k₁ k₂ P Q).mp h).2.2.2.2.1 j hj

/-- For a two-point Baker Padé approximant over a field, `f₂ - (P.taylor x₂) * (Q.taylor x₂)⁻¹`
vanishes in degrees `< k₂`. -/
theorem IsBakerTwoPointPadeApprox.coeff_sub_mul_inv_right_eq_zero {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧}
    {m n k₁ k₂ : ℕ} {P Q : K[X]} (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q)
    {j : ℕ} (hj : j < k₂) :
    (f₂ - (P.taylor x₂ : K⟦X⟧) * (Q.taylor x₂ : K⟦X⟧)⁻¹).coeff j = 0 :=
  ((isBakerTwoPointPadeApprox_iff_inv x₁ x₂ f₁ f₂ m n k₁ k₂ P Q).mp h).2.2.2.2.2 j hj

end TwoPointConditionsField

/-! ### 2. Scaling invariance and reduction to one-point Padé approximants -/

section ScalingAndOnePoint

private lemma coeff_taylor_smul_sub_eq_zero {R : Type*} [CommRing R] {c x : R} {f : R⟦X⟧}
    {P Q : R[X]} {k : ℕ}
    (h : ∀ j < k, ((Q.taylor x : R⟦X⟧) * f - (P.taylor x : R⟦X⟧)).coeff j = 0) :
    ∀ j < k, (((c • Q).taylor x : R⟦X⟧) * f - ((c • P).taylor x : R⟦X⟧)).coeff j = 0 := by
  intro j hj
  have hid : (((c • Q).taylor x : R⟦X⟧) * f - ((c • P).taylor x : R⟦X⟧)) =
      c • ((Q.taylor x : R⟦X⟧) * f - (P.taylor x : R⟦X⟧)) := by
    rw [LinearMap.map_smul, LinearMap.map_smul, Polynomial.coe_smul, Polynomial.coe_smul,
      smul_mul_assoc, smul_sub]
  rw [hid, map_smul, smul_eq_mul, h j hj, mul_zero]

section CommRing

variable {R : Type*} [CommRing R]

/-- Scaling `(P, Q)` by a unit scalar preserves `IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.smul_of_isUnit {c : R} (hc : IsUnit c) {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P Q : R[X]} (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ (c • P) (c • Q) := by
  refine ⟨(Polynomial.natDegree_smul_le c P).trans h.1,
    (Polynomial.natDegree_smul_le c Q).trans h.2.1, fun hQ ↦ ?_,
    coeff_taylor_smul_sub_eq_zero h.2.2.2.1, coeff_taylor_smul_sub_eq_zero h.2.2.2.2⟩
  apply h.2.2.1
  have hQ' : hc.unit • Q = 0 := by rwa [Units.smul_def, hc.unit_spec]
  exact (inv_smul_smul hc.unit Q).symm.trans (by rw [hQ', smul_zero])

/-- Scaling `(P, Q)` by a unit scalar preserves `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.smul_of_isUnit {c : R} (hc : IsUnit c) {x₁ x₂ : R}
    {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ} {P Q : R[X]}
    (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ (c • P) (c • Q) := by
  refine ⟨(Polynomial.natDegree_smul_le c P).trans h.1,
    (Polynomial.natDegree_smul_le c Q).trans h.2.1, ?_, ?_,
    coeff_taylor_smul_sub_eq_zero h.2.2.2.2.1, coeff_taylor_smul_sub_eq_zero h.2.2.2.2.2⟩
  · rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact hc.mul h.2.2.1
  · rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact hc.mul h.2.2.2.1

/-- Reduction of two-point Frobenius Padé approximation with `k₁ = m + n + 1` and `k₂ = 0` at
center `r` to one-point Frobenius Padé approximation of the Taylor-shifted polynomials. -/
theorem isTwoPointPadeApprox_right_zero_iff (r x₂ : R) (f₁ f₂ : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsTwoPointPadeApprox r x₂ f₁ f₂ m n (m + n + 1) 0 P Q ↔
      IsFrobeniusPadeApprox f₁ m n (P.taylor r) (Q.taylor r) := by
  simp [isTwoPointPadeApprox_iff, isFrobeniusPadeApprox_iff, Polynomial.natDegree_taylor,
    Polynomial.taylor_eq_zero]

/-- When `x₁ = 0` and `k₂ = 0` with `k₁ = m + n + 1`, `IsTwoPointPadeApprox` reduces to
`IsFrobeniusPadeApprox`. -/
theorem isTwoPointPadeApprox_zero_zero_iff (x₂ : R) (f₁ f₂ : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsTwoPointPadeApprox (0 : R) x₂ f₁ f₂ m n (m + n + 1) 0 P Q ↔
      IsFrobeniusPadeApprox f₁ m n P Q := by
  rw [isTwoPointPadeApprox_right_zero_iff, Polynomial.taylor_zero, Polynomial.taylor_zero]

/-- When `x₂ = 0` and `k₁ = 0` with `k₂ = m + n + 1`, `IsTwoPointPadeApprox` reduces to
`IsFrobeniusPadeApprox` for `f₂`. -/
theorem isTwoPointPadeApprox_left_zero_iff (x₁ : R) (f₁ f₂ : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsTwoPointPadeApprox x₁ (0 : R) f₁ f₂ m n 0 (m + n + 1) P Q ↔
      IsFrobeniusPadeApprox f₂ m n P Q :=
  ⟨fun h ↦ (isTwoPointPadeApprox_zero_zero_iff x₁ f₂ f₁ m n P Q).mp h.symm,
   fun h ↦ ((isTwoPointPadeApprox_zero_zero_iff x₁ f₂ f₁ m n P Q).mpr h).symm⟩

/-- When `x₁ = x₂ = 0` and `k₂ = 0` with `k₁ = m + n + 1`, `IsBakerTwoPointPadeApprox` reduces to
`IsBakerPadeApprox`. -/
theorem isBakerTwoPointPadeApprox_zero_zero_iff (f₁ f₂ : R⟦X⟧) (m n : ℕ) (P Q : R[X]) :
    IsBakerTwoPointPadeApprox (0 : R) 0 f₁ f₂ m n (m + n + 1) 0 P Q ↔
      IsBakerPadeApprox f₁ m n P Q := by
  simp [isBakerTwoPointPadeApprox_iff, isBakerPadeApprox_iff]

/-- When the two centers coincide (`x₁ = x₂`) and the two series coincide (`f₁ = f₂`), the two
order bounds collapse to `max k₁ k₂` at the single center. -/
theorem isTwoPointPadeApprox_same_point_iff (x : R) (f : R⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : R[X]) :
    IsTwoPointPadeApprox x x f f m n k₁ k₂ P Q ↔
      P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
        ∀ j < max k₁ k₂, ((Q.taylor x : R⟦X⟧) * f - (P.taylor x : R⟦X⟧)).coeff j = 0 := by
  rw [isTwoPointPadeApprox_iff]
  refine ⟨fun ⟨hP, hQ, hQ0, h₁, h₂⟩ ↦ ⟨hP, hQ, hQ0, fun j hj ↦
    (lt_max_iff.mp hj).elim (fun h ↦ h₁ j h) (fun h ↦ h₂ j h)⟩, fun ⟨hP, hQ, hQ0, hmax⟩ ↦
    ⟨hP, hQ, hQ0, fun j hj ↦ hmax j (lt_of_lt_of_le hj (le_max_left k₁ k₂)),
      fun j hj ↦ hmax j (lt_of_lt_of_le hj (le_max_right k₁ k₂))⟩⟩

end CommRing

/-- Over an integral domain, scaling `(P, Q)` by any nonzero scalar preserves
`IsTwoPointPadeApprox`. -/
theorem IsTwoPointPadeApprox.smul {R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧} {m n k₁ k₂ : ℕ} {P Q : R[X]}
    (h : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ (c • P) (c • Q) :=
  ⟨(Polynomial.natDegree_smul_le c P).trans h.1,
    (Polynomial.natDegree_smul_le c Q).trans h.2.1, smul_ne_zero hc h.2.2.1,
    coeff_taylor_smul_sub_eq_zero h.2.2.2.1, coeff_taylor_smul_sub_eq_zero h.2.2.2.2⟩

/-- Over a field, scaling `(P, Q)` by any nonzero scalar preserves `IsBakerTwoPointPadeApprox`. -/
theorem IsBakerTwoPointPadeApprox.smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {x₁ x₂ : K}
    {f₁ f₂ : K⟦X⟧} {m n k₁ k₂ : ℕ} {P Q : K[X]}
    (h : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q) :
    IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ (c • P) (c • Q) :=
  h.smul_of_isUnit hc.isUnit

end ScalingAndOnePoint

/-! ### 3. Taylor divisibility, cross-multiplication, and uniqueness -/

section DivisibilityAndUniqueness

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [CommRing R] {N : ℕ} (g h : R⟦X⟧)
    (hg : ∀ j < N, g.coeff j = 0) {j : ℕ} (hj : j < N) : (g * h).coeff j = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx; rw [hg x.1 (by omega), zero_mul]

section CommRing

variable {R : Type*} [CommRing R]

/-- A polynomial `P : R[X]` is divisible by `(X - C r) ^ k` if and only if the first `k`
coefficients of `P.taylor r` (viewed as a formal power series) vanish. -/
theorem X_sub_C_pow_dvd_iff_coeff_taylor (P : R[X]) (r : R) (k : ℕ) :
    (Polynomial.X - Polynomial.C r) ^ k ∣ P ↔
      ∀ j < k, (P.taylor r : R⟦X⟧).coeff j = 0 := by
  have hmap₁ : (Polynomial.taylorAlgHom r) ((Polynomial.X - Polynomial.C r) ^ k) =
      Polynomial.X ^ k := by
    rw [map_pow, Polynomial.taylorAlgHom_apply, map_sub, Polynomial.taylor_X, Polynomial.taylor_C,
      add_sub_cancel_right]
  have hmap₂ : (Polynomial.taylorAlgHom (-r)) (Polynomial.X ^ k) =
      (Polynomial.X - Polynomial.C r) ^ k := by
    rw [map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylor_X, Polynomial.C_neg,
      ← sub_eq_add_neg]
  have hinv : (Polynomial.taylorAlgHom (-r)) (P.taylor r) = P := by
    rw [Polynomial.taylorAlgHom_apply, Polynomial.taylor_taylor, neg_add_cancel,
      Polynomial.taylor_zero]
  constructor
  · intro hdvd j hj
    rw [Polynomial.coeff_coe]
    exact Polynomial.X_pow_dvd_iff.mp
      (by simpa [hmap₁] using map_dvd (Polynomial.taylorAlgHom r) hdvd) j hj
  · intro hcoeff
    have hX := Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ by
      simpa [Polynomial.coeff_coe] using hcoeff j hj
    simpa [hmap₂, hinv] using map_dvd (Polynomial.taylorAlgHom (-r)) hX

private lemma X_sub_C_pow_dvd_cross_mul {x : R} {f : R⟦X⟧} {k : ℕ} {P₁ Q₁ P₂ Q₂ : R[X]}
    (h₁ : ∀ j < k, ((Q₁.taylor x : R⟦X⟧) * f - (P₁.taylor x : R⟦X⟧)).coeff j = 0)
    (h₂ : ∀ j < k, ((Q₂.taylor x : R⟦X⟧) * f - (P₂.taylor x : R⟦X⟧)).coeff j = 0) :
    (Polynomial.X - Polynomial.C x) ^ k ∣ P₁ * Q₂ - P₂ * Q₁ := by
  rw [X_sub_C_pow_dvd_iff_coeff_taylor]; intro j hj
  let E₁ : R⟦X⟧ := (Q₁.taylor x : R⟦X⟧) * f - (P₁.taylor x : R⟦X⟧)
  let E₂ : R⟦X⟧ := (Q₂.taylor x : R⟦X⟧) * f - (P₂.taylor x : R⟦X⟧)
  have hid : ((P₁ * Q₂ - P₂ * Q₁).taylor x : R⟦X⟧) =
      E₂ * (Q₁.taylor x : R⟦X⟧) - E₁ * (Q₂.taylor x : R⟦X⟧) := by
    rw [map_sub, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_mul]
    dsimp [E₁, E₂]; ring
  rw [hid, map_sub, coeff_mul_eq_zero_of_lt E₂ (Q₁.taylor x : R⟦X⟧) h₂ hj,
    coeff_mul_eq_zero_of_lt E₁ (Q₂.taylor x : R⟦X⟧) h₁ hj, sub_zero]

/-- **Cross-multiplication identity** over a commutative ring: if `(P₁, Q₁)` and `(P₂, Q₂)` are
two-point Frobenius `[m/n]`-Padé approximants to `(f₁, f₂)` at `(x₁, x₂)` of orders `(k₁, k₂)`
with `IsUnit (x₁ - x₂)` and `m + n < k₁ + k₂`, then `P₁ * Q₂ = P₂ * Q₁`. -/
theorem IsTwoPointPadeApprox.cross_mul_eq_of_isUnit_sub {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P₁ Q₁ P₂ Q₂ : R[X]} (hsub : IsUnit (x₁ - x₂)) (hdeg : m + n < k₁ + k₂)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ * Q₂ = P₂ * Q₁ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let D : R[X] := P₁ * Q₂ - P₂ * Q₁
  have hdvd : (Polynomial.X - Polynomial.C x₁) ^ k₁ * (Polynomial.X - Polynomial.C x₂) ^ k₂ ∣ D :=
    ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub hsub).pow).mul_dvd
      (X_sub_C_pow_dvd_cross_mul h₁.2.2.2.1 h₂.2.2.2.1)
      (X_sub_C_pow_dvd_cross_mul h₁.2.2.2.2 h₂.2.2.2.2)
  by_contra hne
  have hm₁ := (Polynomial.monic_X_sub_C x₁).pow k₁
  have hm₂ := (Polynomial.monic_X_sub_C x₂).pow k₂
  have hdeg_prod : ((Polynomial.X - Polynomial.C x₁) ^ k₁ *
      (Polynomial.X - Polynomial.C x₂) ^ k₂).natDegree = k₁ + k₂ := by
    rw [hm₁.natDegree_mul hm₂, (Polynomial.monic_X_sub_C x₁).natDegree_pow k₁,
      (Polynomial.monic_X_sub_C x₂).natDegree_pow k₂,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one, mul_one]
  have hle_prod : k₁ + k₂ ≤ D.natDegree := by
    rw [← hdeg_prod]; exact (hm₁.mul hm₂).natDegree_le_of_dvd (sub_ne_zero.mpr hne) hdvd
  have hle_D : D.natDegree ≤ m + n := (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁.1 h₂.2.1))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₂.1 h₁.2.1)))
  omega

/-- Over a commutative ring, if `(P₁, Q₁)` and `(P₂, Q₂)` are coprime monic two-point Frobenius
`[m/n]`-Padé approximants with `IsUnit (x₁ - x₂)` and `m + n < k₁ + k₂`, then `P₁ = P₂` and
`Q₁ = Q₂`. -/
theorem IsTwoPointPadeApprox.eq_of_monic_isCoprime_of_isUnit_sub {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P₁ Q₁ P₂ Q₂ : R[X]} (hsub : IsUnit (x₁ - x₂)) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂) (hm₁ : Q₁.Monic) (hm₂ : Q₂.Monic)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hmul : P₁ * Q₂ = P₂ * Q₁ := h₁.cross_mul_eq_of_isUnit_sub hsub hdeg h₂
  have hdvd₁₂ : Q₁ ∣ Q₂ := hc₁.symm.dvd_of_dvd_mul_left (by rw [hmul]; exact dvd_mul_left Q₁ P₂)
  have hdvd₂₁ : Q₂ ∣ Q₁ := hc₂.symm.dvd_of_dvd_mul_left (by rw [← hmul]; exact dvd_mul_left Q₂ P₁)
  have hQ : Q₁ = Q₂ := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm₂ hm₁ hdvd₂₁
    (hm₁.natDegree_le_of_dvd h₂.2.2.1 hdvd₁₂)
  exact ⟨by rw [← hQ] at hmul; exact hm₁.isRegular.right hmul, hQ⟩

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain, two coprime two-point Frobenius `[m/n]`-Padé approximants with
`IsUnit (x₁ - x₂)` and `m + n < k₁ + k₂` differ by scaling by a unit in `R`. -/
theorem IsTwoPointPadeApprox.exists_unit_smul_eq_of_isCoprime {x₁ x₂ : R} {f₁ f₂ : R⟦X⟧}
    {m n k₁ k₂ : ℕ} {P₁ Q₁ P₂ Q₂ : R[X]} (hsub : IsUnit (x₁ - x₂)) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    ∃ u : Rˣ, P₂ = u • P₁ ∧ Q₂ = u • Q₁ := by
  have hmul : P₁ * Q₂ = P₂ * Q₁ := h₁.cross_mul_eq_of_isUnit_sub hsub hdeg h₂
  rcases hc₁.symm.dvd_of_dvd_mul_left (by rw [hmul]; exact dvd_mul_left Q₁ P₂) with ⟨A, hA⟩
  rcases hc₂.symm.dvd_of_dvd_mul_left (by rw [← hmul]; exact dvd_mul_left Q₂ P₁) with ⟨B, hB⟩
  have hAB : A * B = 1 := mul_left_cancel₀ h₁.2.2.1
    (by calc Q₁ * (A * B) = Q₂ * B := by rw [← mul_assoc, ← hA]
      _ = Q₁ * 1 := by rw [← hB, mul_one])
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨B, hAB⟩)
  refine ⟨hr.unit, ?_, by rw [hA, Units.smul_def, hr.unit_spec, Polynomial.smul_eq_C_mul, mul_comm]⟩
  have hP : P₂ * Q₁ = (hr.unit • P₁) * Q₁ := by
    calc P₂ * Q₁ = P₁ * Q₂ := hmul.symm
      _ = P₁ * (Q₁ * Polynomial.C r) := by rw [hA]
      _ = (Polynomial.C r * P₁) * Q₁ := by ring
      _ = (hr.unit • P₁) * Q₁ := by rw [Units.smul_def, hr.unit_spec, Polynomial.smul_eq_C_mul]
  exact mul_right_cancel₀ h₁.2.2.1 hP

end Domain

section Field

variable {K : Type*} [Field K]

/-- **Cross-multiplication uniqueness** over a field: if `(P₁, Q₁)` and `(P₂, Q₂)` are two-point
Frobenius `[m/n]`-Padé approximants at distinct centers `x₁ ≠ x₂` with `m + n < k₁ + k₂`, then
`P₁ * Q₂ = P₂ * Q₁`. -/
theorem IsTwoPointPadeApprox.cross_mul_eq {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧} {m n k₁ k₂ : ℕ}
    {P₁ Q₁ P₂ Q₂ : K[X]} (hx : x₁ ≠ x₂) (hdeg : m + n < k₁ + k₂)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ * Q₂ = P₂ * Q₁ :=
  h₁.cross_mul_eq_of_isUnit_sub (sub_ne_zero.mpr hx).isUnit hdeg h₂

/-- Over a field, any two coprime two-point Frobenius `[m/n]`-Padé approximants at distinct centers
`x₁ ≠ x₂` with `m + n < k₁ + k₂` differ by a nonzero scalar factor. -/
theorem IsTwoPointPadeApprox.exists_smul_eq_of_isCoprime {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧}
    {m n k₁ k₂ : ℕ} {P₁ Q₁ P₂ Q₂ : K[X]} (hx : x₁ ≠ x₂) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    ∃ c : K, c ≠ 0 ∧ P₂ = c • P₁ ∧ Q₂ = c • Q₁ := by
  obtain ⟨u, hP, hQ⟩ := h₁.exists_unit_smul_eq_of_isCoprime (sub_ne_zero.mpr hx).isUnit hdeg
    hc₁ hc₂ h₂
  exact ⟨(u : K), u.ne_zero, hP, hQ⟩

/-- Over a field, two coprime monic two-point Frobenius `[m/n]`-Padé approximants at distinct
centers `x₁ ≠ x₂` with `m + n < k₁ + k₂` are equal. -/
theorem IsTwoPointPadeApprox.eq_of_monic_isCoprime {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧} {m n k₁ k₂ : ℕ}
    {P₁ Q₁ P₂ Q₂ : K[X]} (hx : x₁ ≠ x₂) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂) (hm₁ : Q₁.Monic) (hm₂ : Q₂.Monic)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ = P₂ ∧ Q₁ = Q₂ :=
  h₁.eq_of_monic_isCoprime_of_isUnit_sub (sub_ne_zero.mpr hx).isUnit hdeg hc₁ hc₂ hm₁ hm₂ h₂

/-- Over a field, two coprime two-point Frobenius `[m/n]`-Padé approximants at distinct centers
`x₁ ≠ x₂` with `m + n < k₁ + k₂` and equal nonzero denominator value at a point `x₀` are equal.
-/
theorem IsTwoPointPadeApprox.eq_of_eval_eq {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧} {m n k₁ k₂ : ℕ}
    {P₁ Q₁ P₂ Q₂ : K[X]} (hx : x₁ ≠ x₂) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂) {x₀ : K}
    (heval : Q₁.eval x₀ = Q₂.eval x₀) (hne : Q₁.eval x₀ ≠ 0)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  obtain ⟨c, -, hP, hQ⟩ := h₁.exists_smul_eq_of_isCoprime hx hdeg hc₁ hc₂ h₂
  have hval : Q₁.eval x₀ = c * Q₁.eval x₀ := by
    calc Q₁.eval x₀ = Q₂.eval x₀ := heval
      _ = (c • Q₁).eval x₀ := by rw [hQ]
      _ = c * Q₁.eval x₀ := by rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hc1 : c = 1 := mul_right_cancel₀ hne (hval.symm.trans (one_mul _).symm)
  subst hc1; simp [hP, hQ]

/-- Over a field, two coprime two-point Frobenius `[m/n]`-Padé approximants at distinct centers
`x₁ ≠ x₂` with `m + n < k₁ + k₂` and equal denominator leading coefficients are equal. -/
theorem IsTwoPointPadeApprox.eq_of_isCoprime {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧} {m n k₁ k₂ : ℕ}
    {P₁ Q₁ P₂ Q₂ : K[X]} (hx : x₁ ≠ x₂) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂)
    (hle : Q₁.leadingCoeff = Q₂.leadingCoeff)
    (h₁ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  obtain ⟨c, -, hP, hQ⟩ := h₁.exists_smul_eq_of_isCoprime hx hdeg hc₁ hc₂ h₂
  have hlc : Q₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h₁.2.2.1
  have hval : Q₁.leadingCoeff = c * Q₁.leadingCoeff := by
    calc Q₁.leadingCoeff = Q₂.leadingCoeff := hle
      _ = (c • Q₁).leadingCoeff := by rw [hQ]
      _ = c * Q₁.leadingCoeff := by
          rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hc1 : c = 1 := mul_right_cancel₀ hlc (hval.symm.trans (one_mul _).symm)
  subst hc1; simp [hP, hQ]

/-- Over a field, two coprime two-point Baker `[m/n]`-Padé approximants at distinct centers
`x₁ ≠ x₂` with `m + n < k₁ + k₂` and equal denominator value at `x₁` are equal. -/
theorem IsBakerTwoPointPadeApprox.eq_of_eval_left_eq {x₁ x₂ : K} {f₁ f₂ : K⟦X⟧} {m n k₁ k₂ : ℕ}
    {P₁ Q₁ P₂ Q₂ : K[X]} (hx : x₁ ≠ x₂) (hdeg : m + n < k₁ + k₂)
    (hc₁ : IsCoprime P₁ Q₁) (hc₂ : IsCoprime P₂ Q₂) (heval : Q₁.eval x₁ = Q₂.eval x₁)
    (h₁ : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₁ Q₁)
    (h₂ : IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P₂ Q₂) :
    P₁ = P₂ ∧ Q₁ = Q₂ :=
  h₁.isTwoPointPadeApprox.eq_of_eval_eq hx hdeg hc₁ hc₂ heval h₁.2.2.1.ne_zero
    h₂.isTwoPointPadeApprox

end Field

end DivisibilityAndUniqueness

/-! ### 4. Under standard Lean axioms, concrete witnesses and sharpness non-examples -/

section Witnesses

private lemma coeff_lt_two_of_eq_neg_mul_X_sq {c A : ℚ[X]}
    (h : A = -(c * Polynomial.X ^ 2)) : ∀ j < 2, (A : ℚ⟦X⟧).coeff j = 0 := by
  intro j hj
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_neg, mul_comm, Polynomial.coeff_X_pow_mul']
  rcases j with _ | _ | j <;> simp at hj ⊢

private lemma isCoprime_one_add_two_X_one_sub_two_X :
    IsCoprime (1 + 2 * Polynomial.X : ℚ[X]) (1 - 2 * Polynomial.X) := by
  refine ⟨Polynomial.C (1 / 2 : ℚ), Polynomial.C (1 / 2 : ℚ), ?_⟩
  have h : Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) = 1 := by
    rw [← map_add]; norm_num
  linear_combination h

/-- Positive `[1/1]` two-point Baker Padé witness over `ℚ` at centers `0` and `1`:
`(1 + 2X, 1 - 2X)` approximates `(1 + 4X, -3 + 4X)` to orders `(k₁, k₂) = (2, 2)`. -/
theorem isBakerTwoPointPadeApprox_witness_one_one :
    IsBakerTwoPointPadeApprox (0 : ℚ) 1
      ((1 + 4 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧) ((-3 + 4 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧)
      1 1 2 2 (1 + 2 * Polynomial.X) (1 - 2 * Polynomial.X) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (by simp),
    (Polynomial.natDegree_sub_le _ _).trans (by simp), by simp,
    by norm_num [Polynomial.eval_sub, Polynomial.eval_mul], ?_, ?_⟩
  · rw [← Polynomial.coe_mul, ← Polynomial.coe_sub]
    exact coeff_lt_two_of_eq_neg_mul_X_sq (c := 8) (by
      rw [Polynomial.taylor_zero, Polynomial.taylor_zero]; ring)
  · have h1 : (1 - 2 * Polynomial.X : ℚ[X]).taylor 1 = -1 - 2 * Polynomial.X := by
      rw [Polynomial.taylor_apply]; simp; ring
    have h2 : (1 + 2 * Polynomial.X : ℚ[X]).taylor 1 = 3 + 2 * Polynomial.X := by
      rw [Polynomial.taylor_apply]; simp; ring
    rw [← Polynomial.coe_mul, ← Polynomial.coe_sub]
    exact coeff_lt_two_of_eq_neg_mul_X_sq (c := 8) (by rw [h1, h2]; ring)

/-- Positive `[1/1]` two-point Frobenius Padé witness over `ℚ` at centers `0` and `1`. -/
theorem isTwoPointPadeApprox_witness_one_one :
    IsTwoPointPadeApprox (0 : ℚ) 1
      ((1 + 4 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧) ((-3 + 4 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧)
      1 1 2 2 (1 + 2 * Polynomial.X) (1 - 2 * Polynomial.X) :=
  isBakerTwoPointPadeApprox_witness_one_one.isTwoPointPadeApprox

/-- Uniqueness on the concrete `[1/1]` two-point Padé witness: any coprime `[1/1]` two-point
Frobenius Padé approximant `(P, Q)` to `(1 + 4X, -3 + 4X)` at `(0, 1)` of orders `(2, 2)` with
`Q(0) = 1` equals `(1 + 2X, 1 - 2X)`. -/
theorem eq_witness_one_one_of_eval_zero_eq_one {P Q : ℚ[X]} (hc : IsCoprime P Q)
    (heval : Q.eval 0 = 1)
    (h : IsTwoPointPadeApprox (0 : ℚ) 1
      ((1 + 4 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧) ((-3 + 4 * Polynomial.X : ℚ[X]) : ℚ⟦X⟧)
      1 1 2 2 P Q) :
    P = 1 + 2 * Polynomial.X ∧ Q = 1 - 2 * Polynomial.X :=
  h.eq_of_eval_eq (by norm_num) (by decide) hc isCoprime_one_add_two_X_one_sub_two_X (x₀ := 0)
    (by simp [heval]) (by simp [heval]) isTwoPointPadeApprox_witness_one_one

/-- Non-vacuity witness for `PowerSeries.IsBakerTwoPointPadeApprox`. -/
theorem exists_isBakerTwoPointPadeApprox :
    ∃ (x₁ x₂ : ℚ) (f₁ f₂ : ℚ⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : ℚ[X]),
      IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q :=
  ⟨0, 1, _, _, 1, 1, 2, 2, _, _, isBakerTwoPointPadeApprox_witness_one_one⟩

/-- Non-vacuity witness for `PowerSeries.IsTwoPointPadeApprox`. -/
theorem exists_isTwoPointPadeApprox :
    ∃ (x₁ x₂ : ℚ) (f₁ f₂ : ℚ⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : ℚ[X]),
      IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q :=
  ⟨0, 1, _, _, 1, 1, 2, 2, _, _, isTwoPointPadeApprox_witness_one_one⟩

/-- Pathological witness separating two-point Frobenius and Baker Padé approximation: `(X, X)`
satisfies `IsTwoPointPadeApprox 0 1 1 1 1 1 1 1 X X`. -/
theorem isTwoPointPadeApprox_patho_X :
    IsTwoPointPadeApprox (0 : ℚ) 1 (1 : ℚ⟦X⟧) (1 : ℚ⟦X⟧) 1 1 1 1
      Polynomial.X Polynomial.X :=
  ⟨by simp, by simp, Polynomial.X_ne_zero, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- `(X, X)` is not a two-point Baker Padé approximant at `(0, 1)` because `X(0) = 0`. -/
theorem not_isBakerTwoPointPadeApprox_patho_X :
    ¬ IsBakerTwoPointPadeApprox (0 : ℚ) 1 (1 : ℚ⟦X⟧) (1 : ℚ⟦X⟧) 1 1 1 1
      Polynomial.X Polynomial.X := fun h ↦ by
  have hu := h.isUnit_eval_left; simp at hu

/-- Non-tautology witness for `PowerSeries.IsBakerTwoPointPadeApprox`. -/
theorem exists_not_isBakerTwoPointPadeApprox :
    ∃ (x₁ x₂ : ℚ) (f₁ f₂ : ℚ⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : ℚ[X]),
      ¬ IsBakerTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q :=
  ⟨0, 1, 1, 1, 1, 1, 1, 1, Polynomial.X, Polynomial.X, not_isBakerTwoPointPadeApprox_patho_X⟩

/-- Non-tautology witness for `PowerSeries.IsTwoPointPadeApprox`. -/
theorem exists_not_isTwoPointPadeApprox :
    ∃ (x₁ x₂ : ℚ) (f₁ f₂ : ℚ⟦X⟧) (m n k₁ k₂ : ℕ) (P Q : ℚ[X]),
      ¬ IsTwoPointPadeApprox x₁ x₂ f₁ f₂ m n k₁ k₂ P Q :=
  ⟨0, 1, 1, 1, 1, 1, 1, 1, 1, 2, fun h ↦ by
    have hc := h.coeff_sub_left_eq_zero (j := 0) (by decide); norm_num at hc⟩

/-- Sharpness non-example when the two centers coincide (`x₁ = x₂ = 0`): even with
`m + n = 2 < 4 = k₁ + k₂`, coprimality, and `Q(0) = 1`, `(1 + X, 1)` and `(1, 1 - X)` are both
two-point Baker `[1/1]`-Padé approximants to `(1 + X, 1 + X)` yet `(1 + X) * (1 - X) ≠ 1 * 1`. -/
theorem not_unique_of_same_point :
    let f : ℚ⟦X⟧ := ((1 + Polynomial.X : ℚ[X]) : ℚ⟦X⟧)
    IsBakerTwoPointPadeApprox (0 : ℚ) 0 f f 1 1 2 2 (1 + Polynomial.X) 1 ∧
      IsBakerTwoPointPadeApprox (0 : ℚ) 0 f f 1 1 2 2 1 (1 - Polynomial.X) ∧
      IsCoprime (1 + Polynomial.X : ℚ[X]) 1 ∧ IsCoprime (1 : ℚ[X]) (1 - Polynomial.X) ∧
      (1 + Polynomial.X : ℚ[X]) * (1 - Polynomial.X) ≠ 1 * 1 := by
  dsimp only
  have hb₁ : IsBakerTwoPointPadeApprox (0 : ℚ) 0 ((1 + Polynomial.X : ℚ[X]) : ℚ⟦X⟧)
      ((1 + Polynomial.X : ℚ[X]) : ℚ⟦X⟧) 1 1 2 2 (1 + Polynomial.X) 1 :=
    ⟨(Polynomial.natDegree_add_le _ _).trans (by simp), by simp, by simp, by simp,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hsub : ∀ j < 2, (((1 - Polynomial.X : ℚ[X]).taylor 0 : ℚ⟦X⟧) *
      ((1 + Polynomial.X : ℚ[X]) : ℚ⟦X⟧) - ((1 : ℚ[X]).taylor 0 : ℚ⟦X⟧)).coeff j = 0 := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_sub]
    exact coeff_lt_two_of_eq_neg_mul_X_sq (c := 1) (by
      rw [Polynomial.taylor_zero, Polynomial.taylor_zero]; ring)
  have hb₂ : IsBakerTwoPointPadeApprox (0 : ℚ) 0 ((1 + Polynomial.X : ℚ[X]) : ℚ⟦X⟧)
      ((1 + Polynomial.X : ℚ[X]) : ℚ⟦X⟧) 1 1 2 2 1 (1 - Polynomial.X) :=
    ⟨by simp, (Polynomial.natDegree_sub_le _ _).trans (by simp), by simp, by simp, hsub, hsub⟩
  refine ⟨hb₁, hb₂, isCoprime_one_right, isCoprime_one_left, fun h ↦ ?_⟩
  have hc := congr_arg (fun p : ℚ[X] ↦ p.coeff 2) (by linear_combination h :
    (1 - Polynomial.X ^ 2 : ℚ[X]) = 1)
  simp at hc

/-- Sharpness non-example for the order-sum threshold `m + n < k₁ + k₂` when `x₁ ≠ x₂`: at
centers `x₁ = 0`, `x₂ = 1` with `m = n = 1` and `k₁ = k₂ = 1` (`m + n = k₁ + k₂ = 2`), both
`(1 + X, 1)` and `(2, 2 - X)` are coprime two-point Baker `[1/1]`-Padé approximants to `(1, 2)`
normalized by `Q(1) = 1`, yet `(1 + X) * (2 - X) ≠ 2 * 1`. -/
theorem not_unique_of_le_order_sum :
    IsBakerTwoPointPadeApprox (0 : ℚ) 1 (1 : ℚ⟦X⟧) (2 : ℚ⟦X⟧) 1 1 1 1 (1 + Polynomial.X) 1 ∧
      IsBakerTwoPointPadeApprox (0 : ℚ) 1 (1 : ℚ⟦X⟧) (2 : ℚ⟦X⟧) 1 1 1 1 2 (2 - Polynomial.X) ∧
      IsCoprime (1 + Polynomial.X : ℚ[X]) 1 ∧ IsCoprime (2 : ℚ[X]) (2 - Polynomial.X) ∧
      (1 + Polynomial.X : ℚ[X]) * (2 - Polynomial.X) ≠ 2 * 1 := by
  have hb₁ : IsBakerTwoPointPadeApprox (0 : ℚ) 1 (1 : ℚ⟦X⟧) (2 : ℚ⟦X⟧) 1 1 1 1
      (1 + Polynomial.X) 1 := by
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (by simp), by simp, by simp, by simp, ?_, ?_⟩
    · intro j hj; obtain rfl : j = 0 := by omega
      rw [Polynomial.taylor_zero, Polynomial.taylor_zero, Polynomial.coe_one, one_mul,
        ← Polynomial.coe_one, ← Polynomial.coe_sub, Polynomial.coeff_coe]; simp
    · intro j hj; obtain rfl : j = 0 := by omega
      simp [Polynomial.taylor_X, map_ofNat]; norm_num
  have hb₂ : IsBakerTwoPointPadeApprox (0 : ℚ) 1 (1 : ℚ⟦X⟧) (2 : ℚ⟦X⟧) 1 1 1 1
      2 (2 - Polynomial.X) := by
    refine ⟨by simp, (Polynomial.natDegree_sub_le _ _).trans (by simp),
      by norm_num [Polynomial.eval_sub], by norm_num [Polynomial.eval_sub], ?_, ?_⟩
    · intro j hj; obtain rfl : j = 0 := by omega
      rw [Polynomial.taylor_zero, Polynomial.taylor_zero, mul_one, ← Polynomial.coe_sub,
        Polynomial.coeff_coe]; simp
    · intro j hj; obtain rfl : j = 0 := by omega
      simp [Polynomial.taylor_X, map_ofNat]; norm_num
  have hhalf : Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) = 1 := by
    rw [← map_add]; norm_num
  refine ⟨hb₁, hb₂, isCoprime_one_right,
    ⟨Polynomial.C (1 / 2 : ℚ), 0, by linear_combination hhalf⟩, fun h ↦ ?_⟩
  have hc := congr_arg (fun p : ℚ[X] ↦ p.coeff 2) (by linear_combination h :
    (2 + Polynomial.X - Polynomial.X ^ 2 : ℚ[X]) = 2)
  norm_num [Polynomial.coeff_X] at hc

end Witnesses

end PowerSeries
