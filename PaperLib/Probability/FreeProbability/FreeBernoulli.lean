module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.S.Free

import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Free Bernoulli Moments, Symmetric Rademacher Elements, and Free Arcsine Sums

This module defines algebraic Bernoulli moments and symmetric Rademacher elements in unital
algebras equipped with linear expectation functionals, computes the rational moment series and
Voiculescu $S$-series of Bernoulli variables, and proves that sums of two freely independent
symmetric Rademacher or symmetric Bernoulli idempotent elements have central-binomial moments
matching the rescaled arcsine distribution on $[0, 2]$.

## Main declarations

* `ProbabilityTheory.HasBernoulliMoments`: algebraic Bernoulli moment predicate
  $\varphi(1) = 1 \wedge \forall n \ne 0,\, \varphi(a^n) = \alpha c^n$, with
  `ProbabilityTheory.hasBernoulliMoments_iff`, `IsIdempotentElem.hasBernoulliMoments`,
  `ProbabilityTheory.HasBernoulliMoments.smul`, and
  `ProbabilityTheory.exists_hasBernoulliMoments_and_not`.
* `ProbabilityTheory.IsSymmetricRademacher`: algebraic symmetric Rademacher predicate
  $\varphi(1) = 1 \wedge u^2 = 1 \wedge \varphi(u) = 0$, with
  `ProbabilityTheory.isSymmetricRademacher_iff`, parity moment evaluations,
  `ProbabilityTheory.IsSymmetricRademacher.neg`,
  `ProbabilityTheory.isSymmetricRademacher_two_smul_sub_one`, and
  `ProbabilityTheory.exists_isSymmetricRademacher_and_not`.
* `ProbabilityTheory.HasBernoulliMoments.one_sub_C_mul_X_mul_momentSeries`,
  `ProbabilityTheory.HasBernoulliMoments.sSeries_eq`, and
  `ProbabilityTheory.HasBernoulliMoments.C_add_X_mul_sSeries`: rational moment series and $S$-series
  identities for Bernoulli elements.
* `ProbabilityTheory.IsSymmetricRademacher.apply_add_pow_two_mul_add_one`,
  `ProbabilityTheory.IsSymmetricRademacher.apply_add_pow_two_mul`,
  `ProbabilityTheory.apply_add_pow_of_isIdempotentElem_free`, and
  `ProbabilityTheory.integral_two_mul_pow_arcsineMeasure`: central-binomial moments for free
  Rademacher and symmetric Bernoulli sums and their arcsine integral realization over $\mathbb{R}$.
-/

public section

open Finset MeasureTheory PowerSeries TauCeti TauCeti.NoncrossingPartition

namespace ProbabilityTheory

section Bernoulli

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- An element `a : A` *has Bernoulli moments* of weight `α : R` and jump size `c : R` with respect
to an `R`-linear functional `φ : A →ₗ[R] R` if `φ 1 = 1` and `φ (a ^ n) = α * c ^ n` for every
nonzero exponent `n : ℕ`. -/
def HasBernoulliMoments (φ : A →ₗ[R] R) (a : A) (α c : R) : Prop :=
  φ 1 = 1 ∧ ∀ n : ℕ, n ≠ 0 → φ (a ^ n) = α * c ^ n

/-- Unfolds `HasBernoulliMoments φ a α c` into `φ 1 = 1` and `φ (a ^ n) = α * c ^ n` for `n ≠ 0`. -/
@[simp, grind =]
theorem hasBernoulliMoments_iff {φ : A →ₗ[R] R} {a : A} {α c : R} :
    HasBernoulliMoments φ a α c ↔ φ 1 = 1 ∧ ∀ n : ℕ, n ≠ 0 → φ (a ^ n) = α * c ^ n :=
  Iff.rfl

namespace HasBernoulliMoments

variable {φ : A →ₗ[R] R} {a : A} {α c : R}

/-- A functional admitting an element with Bernoulli moments is normalized (`φ 1 = 1`). -/
theorem apply_one (h : HasBernoulliMoments φ a α c) : φ 1 = 1 :=
  h.1

/-- Evaluation of positive-degree moments `φ (a ^ n) = α * c ^ n` for `n ≠ 0`. -/
theorem apply_pow_of_ne_zero (h : HasBernoulliMoments φ a α c) {n : ℕ} (hn : n ≠ 0) :
    φ (a ^ n) = α * c ^ n :=
  h.2 n hn

/-- Mean formula `φ a = α * c` for an element with Bernoulli moments of weight `α` and jump `c`. -/
theorem apply_self (h : HasBernoulliMoments φ a α c) : φ a = α * c := by
  simpa using h.apply_pow_of_ne_zero one_ne_zero

/-- Rescaling `a` by `d : R` multiplies the Bernoulli jump size `c` by `d`. -/
theorem smul (h : HasBernoulliMoments φ a α c) (d : R) :
    HasBernoulliMoments φ (d • a) α (d * c) :=
  ⟨h.1, fun n hn ↦ by
    rw [smul_pow, map_smul, h.2 n hn, smul_eq_mul, mul_pow, mul_left_comm]⟩

end HasBernoulliMoments

end Bernoulli

end ProbabilityTheory

/-- An idempotent element `p : A` (`IsIdempotentElem p`) in a unital `R`-algebra with a normalized
linear functional `φ` (`φ 1 = 1`) has Bernoulli moments of weight `φ p` and jump size `1`. -/
theorem IsIdempotentElem.hasBernoulliMoments {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {p : A} (hp : IsIdempotentElem p) {φ : A →ₗ[R] R} (hφ : φ 1 = 1) :
    ProbabilityTheory.HasBernoulliMoments φ p (φ p) 1 :=
  ⟨hφ, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hp.pow_succ_eq m, one_pow, mul_one]⟩

namespace ProbabilityTheory

section Rademacher

variable {R A : Type*}

section Semiring

variable [CommSemiring R] [Semiring A] [Algebra R A]

/-- An element `u : A` is a *symmetric Rademacher element* with respect to `φ : A →ₗ[R] R` if
`φ 1 = 1`, `u ^ 2 = 1`, and `φ u = 0`. -/
def IsSymmetricRademacher (φ : A →ₗ[R] R) (u : A) : Prop :=
  φ 1 = 1 ∧ u ^ 2 = 1 ∧ φ u = 0

/-- Unfolds `IsSymmetricRademacher φ u` into `φ 1 = 1`, `u ^ 2 = 1`, and `φ u = 0`. -/
@[simp, grind =]
theorem isSymmetricRademacher_iff {φ : A →ₗ[R] R} {u : A} :
    IsSymmetricRademacher φ u ↔ φ 1 = 1 ∧ u ^ 2 = 1 ∧ φ u = 0 :=
  Iff.rfl

namespace IsSymmetricRademacher

variable {φ : A →ₗ[R] R} {u : A}

/-- A functional admitting a symmetric Rademacher element is normalized (`φ 1 = 1`). -/
theorem apply_one (h : IsSymmetricRademacher φ u) : φ 1 = 1 :=
  h.1

/-- Square-one relation `u ^ 2 = 1` for a symmetric Rademacher element. -/
theorem sq_eq_one (h : IsSymmetricRademacher φ u) : u ^ 2 = 1 :=
  h.2.1

/-- Centering relation `φ u = 0` for a symmetric Rademacher element. -/
theorem apply_self (h : IsSymmetricRademacher φ u) : φ u = 0 :=
  h.2.2

/-- Every even power `u ^ (2 * k)` of a symmetric Rademacher element has expectation `1`. -/
theorem apply_pow_two_mul (h : IsSymmetricRademacher φ u) (k : ℕ) :
    φ (u ^ (2 * k)) = 1 := by
  rw [pow_mul, h.sq_eq_one, one_pow, h.apply_one]

/-- Every odd power `u ^ (2 * k + 1)` of a symmetric Rademacher element has expectation `0`. -/
theorem apply_pow_two_mul_add_one (h : IsSymmetricRademacher φ u) (k : ℕ) :
    φ (u ^ (2 * k + 1)) = 0 := by
  rw [pow_add, pow_mul, h.sq_eq_one, one_pow, one_mul, pow_one, h.apply_self]

/-- Unified parity formula for all moments of a symmetric Rademacher element. -/
theorem apply_pow (h : IsSymmetricRademacher φ u) (n : ℕ) :
    φ (u ^ n) = if Even n then 1 else 0 := by
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩ <;>
    simp [h.apply_pow_two_mul, h.apply_pow_two_mul_add_one]

end IsSymmetricRademacher

end Semiring

section Ring

variable [CommRing R] [Ring A] [Algebra R A]

/-- Negation preserves symmetric Rademacher elements. -/
theorem IsSymmetricRademacher.neg {φ : A →ₗ[R] R} {u : A} (h : IsSymmetricRademacher φ u) :
    IsSymmetricRademacher φ (-u) :=
  ⟨h.1, by rw [neg_sq, h.2.1], by rw [map_neg, h.2.2, neg_zero]⟩

/-- When `2` is a unit in `R` and `p : A` is an idempotent with expectation `φ p = Ring.inverse 2`
under a normalized functional `φ`, the centered involution `2 • p - 1` is a symmetric Rademacher
element. -/
theorem isSymmetricRademacher_two_smul_sub_one {φ : A →ₗ[R] R} {p : A} (hφ : φ 1 = 1)
    (h2 : IsUnit (2 : R)) (hp : IsIdempotentElem p) (hp_mean : φ p = Ring.inverse (2 : R)) :
    IsSymmetricRademacher φ ((2 : R) • p - 1) := by
  refine ⟨hφ, ?_, ?_⟩
  · have hp2 : p * p = p := hp
    calc ((2 : R) • p - 1) ^ 2
        = (p + p - 1) * (p + p - 1) := by rw [two_smul, sq]
      _ = (p * p + p * p + p * p + p * p) - (p + p) - (p + p) + 1 * 1 := by
          simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul]; abel
      _ = (p + p + p + p) - (p + p) - (p + p) + 1 := by rw [hp2, mul_one]
      _ = 1 := by abel
  · rw [map_sub, map_smul, hp_mean, hφ, smul_eq_mul, Ring.mul_inverse_cancel 2 h2, sub_self]

end Ring

private def ratPairAvg : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun x := (2 : ℚ)⁻¹ * (x.1 + x.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- Non-vacuity witness: on the nontrivial algebra `ℚ × ℚ`, there exist a normalized linear
functional and elements both satisfying and violating `HasBernoulliMoments` for `(1 / 2, 1)`. -/
theorem exists_hasBernoulliMoments_and_not :
    ∃ (φ : (ℚ × ℚ) →ₗ[ℚ] ℚ) (a b : ℚ × ℚ),
      HasBernoulliMoments φ a (1 / 2) 1 ∧ ¬ HasBernoulliMoments φ b (1 / 2) 1 := by
  refine ⟨ratPairAvg, (1, 0), (1, 1), ?_, ?_⟩
  · have hp : IsIdempotentElem ((1, 0) : ℚ × ℚ) := by ext <;> norm_num
    have h1 : ratPairAvg 1 = 1 := by norm_num [ratPairAvg]
    have hm : ratPairAvg (1, 0) = 1 / 2 := by norm_num [ratPairAvg]
    simpa [hm] using hp.hasBernoulliMoments h1
  · intro h
    have hm := h.apply_self
    norm_num [ratPairAvg] at hm

/-- Non-vacuity witness: on the nontrivial algebra `ℚ × ℚ`, there exist a normalized linear
functional and elements both satisfying and violating `IsSymmetricRademacher`. -/
theorem exists_isSymmetricRademacher_and_not :
    ∃ (φ : (ℚ × ℚ) →ₗ[ℚ] ℚ) (u v : ℚ × ℚ),
      IsSymmetricRademacher φ u ∧ ¬ IsSymmetricRademacher φ v := by
  refine ⟨ratPairAvg, (1, -1), (1, 1), ?_, ?_⟩
  · refine ⟨by norm_num [ratPairAvg], ?_, by norm_num [ratPairAvg]⟩
    ext <;> norm_num [sq]
  · intro h
    have hm := h.apply_self
    norm_num [ratPairAvg] at hm

end Rademacher

end ProbabilityTheory

namespace ProbabilityTheory

namespace HasBernoulliMoments

variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A} {α c : R}

/-- Rational moment-series identity `(1 - c X) M_{φ, a}(X) = 1 + (α - 1) c X` for an element with
Bernoulli moments of weight `α` and jump size `c`. -/
theorem one_sub_C_mul_X_mul_momentSeries (h : HasBernoulliMoments φ a α c) :
    (1 - C c * X) * momentSeries φ a = 1 + C ((α - 1) * c) * X := by
  ext (_ | _ | n)
  · simp [h.apply_one]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_momentSeries, h.apply_one,
      coeff_momentSeries, pow_one, h.apply_self]
    simp [sub_mul]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_momentSeries, coeff_momentSeries, h.apply_pow_of_ne_zero (by omega),
      h.apply_pow_of_ne_zero (by omega), map_add, coeff_one, ite_eq_right (by omega),
      zero_add, coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero]
    ring

/-- Explicit S-series `S_{φ, a}(X) = c⁻¹ (1 + X) (α + X)⁻¹` of an element with Bernoulli moments of
unit weight `α` and unit jump size `c`. -/
theorem sSeries_eq (h : HasBernoulliMoments φ a α c) (hα : IsUnit α) (hc : IsUnit c) :
    sSeries φ a (by rw [h.apply_self]; exact hα.mul hc) =
      C (Ring.inverse c) * (1 + X) * invOfUnit (C α + X) hα.unit := by
  have ha : IsUnit (φ a) := by rw [h.apply_self]; exact hα.mul hc
  have hΨ_eq : (1 - C c * X) * (momentSeries φ a - 1) = C (α * c) * X := by
    calc (1 - C c * X) * (momentSeries φ a - 1)
        = (1 - C c * X) * momentSeries φ a - (1 - C c * X) := by ring
      _ = 1 + (C (α * c) - C c) * X - (1 - C c * X) := by
          rw [h.one_sub_C_mul_X_mul_momentSeries, sub_mul, one_mul, map_sub]
      _ = C (α * c) * X := by ring
  set Q : R⟦X⟧ := X * (C (Ring.inverse c) * invOfUnit (C α + X) hα.unit)
  have hQ : HasSubst Q := .of_constantCoeff_zero' (by simp [Q])
  have hαX : invOfUnit (C α + X) hα.unit * (C α + X) = 1 :=
    invOfUnit_mul (C α + X) hα.unit (by simp)
  have h1cQ : (1 - C c * Q) * (C α + X) = C α := by
    have hc_inv : C c * C (Ring.inverse c) = (1 : R⟦X⟧) := by
      rw [← map_mul, Ring.mul_inverse_cancel c hc, map_one]
    calc (1 - C c * Q) * (C α + X)
        = (C α + X) - X * (C c * C (Ring.inverse c)) *
            (invOfUnit (C α + X) hα.unit * (C α + X)) := by dsimp only [Q]; ring
      _ = C α := by rw [hc_inv, hαX]; ring
  have hΨ_sub := congrArg (PowerSeries.subst Q) hΨ_eq
  rw [subst_mul hQ, subst_sub hQ, subst_one, subst_mul hQ, subst_C, subst_X hQ,
    subst_mul hQ, subst_C, subst_X hQ, ← C_apply, ← C_apply] at hΨ_sub
  have hαΨ : C α * (momentSeries φ a - 1).subst Q = C (α * c) * Q * (C α + X) := by
    calc C α * (momentSeries φ a - 1).subst Q
        = ((1 - C c * Q) * (C α + X)) * (momentSeries φ a - 1).subst Q := by rw [h1cQ]
      _ = ((1 - C c * Q) * (momentSeries φ a - 1).subst Q) * (C α + X) := by ring
      _ = C (α * c) * Q * (C α + X) := by rw [hΨ_sub]
  have hΨQ : (momentSeries φ a - 1).subst Q = X := by
    have hα_inv : C (Ring.inverse α) * C α = (1 : R⟦X⟧) := by
      rw [← map_mul, Ring.inverse_mul_cancel α hα, map_one]
    have hc_inv : C c * C (Ring.inverse c) = (1 : R⟦X⟧) := by
      rw [← map_mul, Ring.mul_inverse_cancel c hc, map_one]
    calc (momentSeries φ a - 1).subst Q
        = (C (Ring.inverse α) * C α) * (momentSeries φ a - 1).subst Q := by rw [hα_inv, one_mul]
      _ = C (Ring.inverse α) * (C α * (momentSeries φ a - 1).subst Q) := by ring
      _ = C (Ring.inverse α * α * c) * Q * (C α + X) := by
          rw [hαΨ, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc (Ring.inverse α) α c]
      _ = C c * Q * (C α + X) := by rw [Ring.inverse_mul_cancel α hα, one_mul]
      _ = X * (C c * C (Ring.inverse c)) * (invOfUnit (C α + X) hα.unit * (C α + X)) := by
          dsimp only [Q]; ring
      _ = X := by rw [hc_inv, hαX, mul_one, mul_one]
  have hQ_eq : Q = (momentSeries φ a - 1).substInvOfIsUnit
      (isUnit_coeff_one_momentSeries_sub_one φ a ha) :=
    (momentSeries φ a - 1).eq_substInvOfIsUnit_of_subst_eq_X (by simp [h.apply_one]) _ hQ hΨQ
  apply X_mul_injective
  dsimp only
  rw [X_mul_sSeries, ← hQ_eq]
  dsimp only [Q]
  ring

/-- Cleared-denominator S-series identity `(α + X) S_{φ, a}(X) = c⁻¹ (1 + X)` for an element with
Bernoulli moments of unit weight `α` and unit jump size `c`. -/
theorem C_add_X_mul_sSeries (h : HasBernoulliMoments φ a α c) (hα : IsUnit α) (hc : IsUnit c) :
    (C α + X) * sSeries φ a (by rw [h.apply_self]; exact hα.mul hc) =
      C (Ring.inverse c) * (1 + X) := by
  rw [h.sSeries_eq hα hc]
  calc (C α + X) * (C (Ring.inverse c) * (1 + X) * invOfUnit (C α + X) hα.unit)
      = C (Ring.inverse c) * (1 + X) * (invOfUnit (C α + X) hα.unit * (C α + X)) := by ring
    _ = C (Ring.inverse c) * (1 + X) := by
        rw [invOfUnit_mul (C α + X) hα.unit (by simp), mul_one]

end HasBernoulliMoments

section FreeArcsine

private noncomputable def altCatalanInt : ℤ⟦X⟧ :=
  (catalanSeries.map (Nat.castRingHom ℤ)).subst (-(X ^ 2 : ℤ⟦X⟧))

private noncomputable def centralBinomEvenInt : ℤ⟦X⟧ :=
  (mk fun k ↦ (Nat.centralBinom k : ℤ)).subst (X ^ 2 : ℤ⟦X⟧)

private noncomputable def halfCentralBinomEvenInt : ℤ⟦X⟧ :=
  mk fun n ↦ if n = 0 then 1 else coeff n centralBinomEvenInt / 2

private theorem constantCoeff_altCatalanInt : constantCoeff altCatalanInt = 1 := by
  rw [altCatalanInt, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero (by simp [← constantCoeff_eq]),
    Algebra.algebraMap_self, RingHom.id_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_map, catalanSeries_coeff, catalan_zero]; rfl

private theorem constantCoeff_halfCentralBinomEvenInt :
    constantCoeff halfCentralBinomEvenInt = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, halfCentralBinomEvenInt, coeff_mk, ite_eq_left rfl]

private theorem coeff_centralBinomEvenInt (n : ℕ) :
    coeff n centralBinomEvenInt = if Even n then (Nat.centralBinom (n / 2) : ℤ) else 0 := by
  rw [centralBinomEvenInt, coeff_subst_eq_sum_range _ (by simp)]
  simp only [coeff_mk, ← pow_mul, coeff_X_pow, smul_eq_mul]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    rw [sum_eq_single k (fun j _ hj ↦ by rw [ite_eq_right (by omega), mul_zero])
      (fun hk ↦ absurd (mem_range.2 (by omega)) hk), ite_eq_left rfl, mul_one]
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    exact sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), mul_zero]

private theorem two_mul_halfCentralBinomEvenInt :
    2 * halfCentralBinomEvenInt = centralBinomEvenInt + 1 := by
  have h2 : (2 * halfCentralBinomEvenInt : ℤ⟦X⟧) = C 2 * halfCentralBinomEvenInt := by simp
  ext n
  rw [h2, coeff_C_mul, map_add, halfCentralBinomEvenInt, coeff_mk, coeff_one]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [coeff_centralBinomEvenInt]
  · rw [ite_eq_right hn0, ite_eq_right hn0, add_zero, coeff_centralBinomEvenInt]
    split_ifs with he
    · obtain ⟨k, rfl⟩ := he
      have hk : k ≠ 0 := fun h ↦ hn0 (by simp [h])
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hdiv : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
      rw [hdiv]
      obtain ⟨q, hq⟩ := Nat.two_dvd_centralBinom_succ m
      rw [hq]; push_cast; omega
    · simp

private theorem one_sub_four_X_mul_centralBinom_sq :
    (1 - 4 * X) * (mk fun k ↦ (Nat.centralBinom k : ℤ)) ^ 2 = 1 := by
  set B : ℤ⟦X⟧ := mk fun k ↦ (Nat.centralBinom k : ℤ)
  have hderiv : rescale (-1 : ℤ) (d⁄dX sqrtOneAddFour) = 2 * B := by
    ext n
    rw [coeff_rescale, coeff_derivative, coeff_succ_sqrtOneAddFour]
    have h2B : (2 * B : ℤ⟦X⟧) = C 2 * B := by simp
    rw [h2B, coeff_C_mul, coeff_mk]
    have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hc : ((n + 1 : ℕ) * catalan n : ℤ) = (Nat.centralBinom n : ℤ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    push_cast at hc
    linear_combination 2 * (catalan n : ℤ) * ((n : ℤ) + 1) * hsign + 2 * hc
  have hd_sq : d⁄dX (sqrtOneAddFour ^ 2) = 4 := by
    rw [sqrtOneAddFour_sq, map_add, derivative_one, zero_add]
    have h4X : (4 * X : ℤ⟦X⟧) = C (4 : ℤ) * X := by simp
    rw [h4X, Derivation.leibniz, derivative_C, smul_zero, add_zero, derivative_X,
      Algebra.smul_def, mul_one]; rfl
  have hd_pow : d⁄dX (sqrtOneAddFour ^ 2) = 2 * sqrtOneAddFour * d⁄dX sqrtOneAddFour := by
    rw [sq, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have h2ne : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have hc := congrArg (constantCoeff (R := ℤ)) h; rw [map_ofNat, map_zero] at hc; omega
  have h4ne : (4 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have hc := congrArg (constantCoeff (R := ℤ)) h; rw [map_ofNat, map_zero] at hc; omega
  have hsq : sqrtOneAddFour ^ 2 * (d⁄dX sqrtOneAddFour) ^ 2 = 4 := by
    have hmul : 2 * (sqrtOneAddFour * d⁄dX sqrtOneAddFour) = 2 * 2 := by
      linear_combination hd_pow.symm.trans hd_sq
    have h2 : sqrtOneAddFour * d⁄dX sqrtOneAddFour = 2 := mul_left_cancel₀ h2ne hmul
    linear_combination (sqrtOneAddFour * d⁄dX sqrtOneAddFour + 2) * h2
  have hres := congrArg (rescale (-1 : ℤ)) hsq
  rw [sqrtOneAddFour_sq] at hres
  simp only [map_mul, map_add, map_pow, map_one, rescale_neg_one_X, hderiv, map_ofNat] at hres
  have h4 : (4 : ℤ⟦X⟧) * ((1 - 4 * X) * B ^ 2 - 1) = 0 := by linear_combination hres
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)

private theorem altCatalanInt_eq : altCatalanInt = 1 - X ^ 2 * altCatalanInt ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at h
  have hS : HasSubst (-(X ^ 2 : ℤ⟦X⟧)) := .of_constantCoeff_zero' (by simp)
  have hsub := congrArg (PowerSeries.subst (-(X ^ 2 : ℤ⟦X⟧))) h
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_one, ← altCatalanInt] at hsub
  linear_combination -hsub

private theorem halfCentralBinomEvenInt_mul_altCatalanInt_subst :
    halfCentralBinomEvenInt * altCatalanInt.subst (X * centralBinomEvenInt) = 1 := by
  have hS2 : HasSubst (X ^ 2 : ℤ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hMsq := congrArg (PowerSeries.subst (X ^ 2 : ℤ⟦X⟧)) one_sub_four_X_mul_centralBinom_sq
  rw [subst_mul hS2, subst_sub hS2, subst_one, subst_mul hS2,
    show (4 : ℤ⟦X⟧) = C 4 by simp, subst_C, subst_X hS2, subst_pow hS2,
    ← C_apply, show C (4 : ℤ) = 4 by simp, ← centralBinomEvenInt] at hMsq
  have h2H := two_mul_halfCentralBinomEvenInt
  have h4ne : (4 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have hc := congrArg (constantCoeff (R := ℤ)) h; rw [map_ofNat, map_zero] at hc; omega
  have hHrel : halfCentralBinomEvenInt ^ 2 - halfCentralBinomEvenInt =
      X ^ 2 * centralBinomEvenInt ^ 2 := by
    have hM_eq : centralBinomEvenInt = 2 * halfCentralBinomEvenInt - 1 := by
      linear_combination -h2H
    have h4 : (4 : ℤ⟦X⟧) *
        (halfCentralBinomEvenInt ^ 2 - halfCentralBinomEvenInt -
          X ^ 2 * centralBinomEvenInt ^ 2) = 0 := by
      have hMsq'' : (1 - 4 * X ^ 2) * (2 * halfCentralBinomEvenInt - 1) ^ 2 = 1 := by
        rw [← hM_eq]; exact hMsq
      linear_combination hMsq'' +
        4 * X ^ 2 * (2 * halfCentralBinomEvenInt - 1 + centralBinomEvenInt) * hM_eq.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)
  set D := invOfUnit halfCentralBinomEvenInt 1
  have hHD : halfCentralBinomEvenInt * D = 1 :=
    mul_comm D _ ▸ invOfUnit_mul halfCentralBinomEvenInt 1 constantCoeff_halfCentralBinomEvenInt
  have hD_eq : D = 1 - (X * centralBinomEvenInt) ^ 2 * D ^ 2 := by
    linear_combination (halfCentralBinomEvenInt * D - D + 1) * hHD - D ^ 2 * hHrel
  set Y := altCatalanInt.subst (X * centralBinomEvenInt)
  have hXM : HasSubst (X * centralBinomEvenInt) := .of_constantCoeff_zero' (by simp)
  have hY_eq : Y = 1 - (X * centralBinomEvenInt) ^ 2 * Y ^ 2 := by
    have hsub := congrArg (PowerSeries.subst (X * centralBinomEvenInt)) altCatalanInt_eq
    rw [subst_sub hXM, subst_one, subst_mul hXM, subst_pow hXM, subst_pow hXM, subst_X hXM] at hsub
    exact hsub
  have hdiff : (1 + (X * centralBinomEvenInt) ^ 2 * (Y + D)) * (Y - D) = 0 := by
    linear_combination hY_eq - hD_eq
  have hunit : IsUnit (1 + (X * centralBinomEvenInt) ^ 2 * (Y + D)) := by
    rw [isUnit_iff_constantCoeff]; simp
  have hYD : Y = D := sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hdiff)
  rw [hYD, hHD]

private theorem sum_choose_two_pow_centralBinom (n : ℕ) :
    (∑ m ∈ range (n + 1), n.choose m * 2 ^ (n - m) *
      if Even m then (m / 2).centralBinom else 0) = n.centralBinom := by
  have h1 : ((X + 1 : ℕ⟦X⟧) ^ 2) ^ n = (X + 1) ^ (2 * n) := by rw [← pow_mul]
  have h2 : ((X + 1 : ℕ⟦X⟧) ^ 2) = (X ^ 2 + 1) + 2 * X := by ring
  have hcoeff_rhs : coeff n ((X + 1 : ℕ⟦X⟧) ^ (2 * n)) = n.centralBinom := by
    rw [add_pow, map_sum]
    simp only [one_pow, mul_one, ← map_natCast C, mul_comm _ (C _), coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single n (fun j _ hj ↦ by simp [hj.symm])
      (fun hn' ↦ absurd (mem_range.2 (by omega)) hn')]
    simp [Nat.centralBinom_eq_two_mul_choose]
  have hcoeff_inner (m : ℕ) :
      coeff m ((X ^ 2 + 1 : ℕ⟦X⟧) ^ m) = if Even m then (m / 2).centralBinom else 0 := by
    rw [add_pow, map_sum]
    simp only [one_pow, mul_one, ← pow_mul, ← map_natCast C, mul_comm _ (C _), coeff_C_mul,
      coeff_X_pow]
    rcases m.even_or_odd' with ⟨k, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
      rw [sum_eq_single k (fun j _ hj ↦ by rw [ite_eq_right (by omega), mul_zero])
        (fun hk ↦ absurd (mem_range.2 (by omega)) hk), ite_eq_left rfl, mul_one,
        Nat.centralBinom_eq_two_mul_choose]
      rfl
    · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
      exact sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), mul_zero]
  rw [← hcoeff_rhs, ← h1, h2, add_pow, map_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hterm : ((X ^ 2 + 1 : ℕ⟦X⟧) ^ m * (2 * X) ^ (n - m) * (n.choose m : ℕ⟦X⟧)) =
      C (n.choose m * 2 ^ (n - m)) * (X ^ (n - m) * (X ^ 2 + 1) ^ m) := by
    rw [mul_pow, ← map_natCast C (n.choose m), Nat.cast_id, map_mul, map_pow, map_ofNat]
    ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le n m),
    Nat.sub_sub_self hmn, hcoeff_inner]

section FreeSum

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] {φ : A →ₗ[R] R}

private theorem one_sub_X_sq_mul_momentSeries_rademacher {u : A}
    (hu : IsSymmetricRademacher φ u) :
    (1 - X ^ 2) * momentSeries φ u = 1 := by
  ext (_ | _ | m)
  · simp [hu.apply_one]
  · rw [sub_mul, one_mul, map_sub, sq X, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul, sub_zero,
      coeff_momentSeries, pow_one, hu.apply_self, coeff_one, ite_eq_right (Nat.succ_ne_zero 0)]
  · have hp : u ^ (m + 2) = u ^ m := by rw [pow_add, hu.sq_eq_one, mul_one]
    rw [sub_mul, one_mul, map_sub, sq X, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_momentSeries, coeff_momentSeries, hp, sub_self, coeff_one,
      ite_eq_right (Nat.succ_ne_zero (m + 1))]

private theorem freeCumulantSeries_rademacher {u : A} (hu : IsSymmetricRademacher φ u) :
    freeCumulantSeries φ u =
      invOfUnit (altCatalanInt.map (Int.castRingHom R)) 1 := by
  set A_R : R⟦X⟧ := altCatalanInt.map (Int.castRingHom R)
  have hA0 : constantCoeff A_R = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_altCatalanInt, map_one]
  have hA_eq : A_R = 1 - X ^ 2 * A_R ^ 2 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) altCatalanInt_eq
    simpa only [A_R, map_sub, map_one, map_mul, map_pow, map_X] using hm
  have hXA_rel : 1 - (X * A_R) ^ 2 = A_R := by linear_combination -hA_eq
  have hXA_sub : HasSubst (X * A_R) := .of_constantCoeff_zero' (by simp)
  have hM_sub := congrArg (PowerSeries.subst (X * A_R))
    (one_sub_X_sq_mul_momentSeries_rademacher hu)
  rw [subst_mul hXA_sub, subst_sub hXA_sub, subst_one, subst_pow hXA_sub, subst_X hXA_sub,
    hXA_rel] at hM_sub
  have hA_inv : invOfUnit A_R 1 * A_R = 1 := invOfUnit_mul A_R 1 hA0
  have hM_inv : (momentSeries φ u).subst (X * A_R) = invOfUnit A_R 1 := by
    calc (momentSeries φ u).subst (X * A_R)
        = (invOfUnit A_R 1 * A_R) * (momentSeries φ u).subst (X * A_R) := by rw [hA_inv, one_mul]
      _ = invOfUnit A_R 1 * (A_R * (momentSeries φ u).subst (X * A_R)) := by ring
      _ = invOfUnit A_R 1 := by rw [hM_sub, mul_one]
  have hXMA : (X * momentSeries φ u).subst (X * A_R) = X := by
    rw [subst_mul hXA_sub, subst_X hXA_sub, hM_inv]
    calc X * A_R * invOfUnit A_R 1 = X * (invOfUnit A_R 1 * A_R) := by ring
      _ = X := by rw [hA_inv, mul_one]
  have hinv_eq : (X * momentSeries φ u).substInvOfIsUnit
      (isUnit_coeff_one_X_mul_momentSeries u hu.apply_one) = X * A_R :=
    ((X * momentSeries φ u).eq_substInvOfIsUnit_of_subst_eq_X (by simp) _ hXA_sub hXMA).symm
  rw [freeCumulantSeries_eq_subst_substInvOfIsUnit u hu.apply_one, hinv_eq, hM_inv]

private theorem momentSeries_add_rademacher {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j) {u v : A}
    (huB : u ∈ B i) (hvB : v ∈ B j) (hu : IsSymmetricRademacher φ u)
    (hv : IsSymmetricRademacher φ v) :
    momentSeries φ (u + v) = centralBinomEvenInt.map (Int.castRingHom R) := by
  have hφ : φ 1 = 1 := hu.apply_one
  set A_R : R⟦X⟧ := altCatalanInt.map (Int.castRingHom R)
  set M_R : R⟦X⟧ := centralBinomEvenInt.map (Int.castRingHom R)
  set H_R : R⟦X⟧ := halfCentralBinomEvenInt.map (Int.castRingHom R)
  have hA0 : constantCoeff A_R = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_altCatalanInt, map_one]
  have hC_uv : freeCumulantSeries φ (u + v) = 2 * invOfUnit A_R 1 - 1 := by
    rw [freeCumulantSeries_eq_one_add_X_mul_rSeries, h.rSeries_add hφ hij huB hvB]
    have hCu := freeCumulantSeries_eq_one_add_X_mul_rSeries φ u
    have hCv := freeCumulantSeries_eq_one_add_X_mul_rSeries φ v
    rw [freeCumulantSeries_rademacher hu] at hCu
    rw [freeCumulantSeries_rademacher hv] at hCv
    linear_combination -hCu - hCv
  have hHA_R : H_R * A_R.subst (X * M_R) = 1 := by
    have hXM_int : HasSubst (X * centralBinomEvenInt) := .of_constantCoeff_zero' (by simp)
    have hm := congrArg (PowerSeries.map (Int.castRingHom R))
      halfCentralBinomEvenInt_mul_altCatalanInt_subst
    have hsub_map : PowerSeries.map (Int.castRingHom R)
        (altCatalanInt.subst (X * centralBinomEvenInt)) = A_R.subst (X * M_R) := by
      change MvPowerSeries.map (Int.castRingHom R) _ = _
      rw [PowerSeries.map_subst hXM_int altCatalanInt, map_mul]
      change A_R.subst (PowerSeries.map (Int.castRingHom R) X * M_R) = _
      rw [PowerSeries.map_X]
    rwa [map_mul, map_one, hsub_map] at hm
  have h2H_R : 2 * H_R = M_R + 1 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) two_mul_halfCentralBinomEvenInt
    simpa only [H_R, M_R, map_mul, map_ofNat, map_add, map_one] using hm
  have hXM_sub : HasSubst (X * M_R) := .of_constantCoeff_zero' (by simp)
  have hinv_sub : (invOfUnit A_R 1).subst (X * M_R) = H_R := by
    have hprod := congrArg (PowerSeries.subst (X * M_R)) (invOfUnit_mul A_R 1 hA0)
    rw [subst_mul hXM_sub, subst_one] at hprod
    calc (invOfUnit A_R 1).subst (X * M_R)
        = (invOfUnit A_R 1).subst (X * M_R) * (H_R * A_R.subst (X * M_R)) := by
          rw [hHA_R, mul_one]
      _ = ((invOfUnit A_R 1).subst (X * M_R) * A_R.subst (X * M_R)) * H_R := by ring
      _ = H_R := by rw [hprod, one_mul]
  have h2_sub : (2 : R⟦X⟧).subst (X * M_R) = 2 := by
    have h12 : (2 : R⟦X⟧) = 1 + 1 := one_add_one_eq_two.symm
    rw [h12, subst_add hXM_sub, subst_one]
  have hC_sub : (freeCumulantSeries φ (u + v)).subst (X * M_R) = M_R := by
    rw [hC_uv, subst_sub hXM_sub, subst_mul hXM_sub, h2_sub, subst_one, hinv_sub]
    linear_combination h2H_R
  ext n
  rw [coeff_momentSeries]
  have hpow := apply_pow_eq_sum_prod_coeff_freeCumulantSeries (u + v) hφ (univ : Finset (Fin n))
  have hsum := sum_prod_coeff_eq_coeff_of_subst_eq
    (constantCoeff_freeCumulantSeries φ (u + v)) hC_sub (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at hpow hsum
  rw [hpow, hsum]

/-- Odd moments `φ ((u + v) ^ (2 * k + 1))` of the sum of two freely independent symmetric
Rademacher elements vanish. -/
theorem IsSymmetricRademacher.apply_add_pow_two_mul_add_one {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j) {u v : A}
    (huB : u ∈ B i) (hvB : v ∈ B j) (hu : IsSymmetricRademacher φ u)
    (hv : IsSymmetricRademacher φ v) (k : ℕ) :
    φ ((u + v) ^ (2 * k + 1)) = 0 := by
  have hm := congrArg (coeff (2 * k + 1)) (momentSeries_add_rademacher h hij huB hvB hu hv)
  simpa [coeff_centralBinomEvenInt, Nat.not_even_two_mul_add_one] using hm

/-- Even moments `φ ((u + v) ^ (2 * k))` of the sum of two freely independent symmetric Rademacher
elements equal the central binomial coefficients `Nat.centralBinom k`. -/
theorem IsSymmetricRademacher.apply_add_pow_two_mul {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j) {u v : A}
    (huB : u ∈ B i) (hvB : v ∈ B j) (hu : IsSymmetricRademacher φ u)
    (hv : IsSymmetricRademacher φ v) (k : ℕ) :
    φ ((u + v) ^ (2 * k)) = (Nat.centralBinom k : R) := by
  have hm := congrArg (coeff (2 * k)) (momentSeries_add_rademacher h hij huB hvB hu hv)
  simpa [coeff_centralBinomEvenInt] using hm

/-- **Free symmetric Bernoulli arcsine moments**: when `2` is a unit in `R` and `p ∈ B i`, `q ∈ B j`
(`i ≠ j`) are freely independent idempotents of expectation `2⁻¹` under a normalized functional `φ`,
every moment `φ ((p + q) ^ n)` equals `2⁻ⁿ * Nat.centralBinom n`. -/
theorem apply_add_pow_of_isIdempotentElem_free {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) (hφ : φ 1 = 1) (h2 : IsUnit (2 : R))
    {i j : ι} (hij : i ≠ j) {p q : A} (hpB : p ∈ B i) (hqB : q ∈ B j)
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hp_mean : φ p = Ring.inverse (2 : R)) (hq_mean : φ q = Ring.inverse (2 : R)) (n : ℕ) :
    φ ((p + q) ^ n) = (Ring.inverse (2 : R)) ^ n * (Nat.centralBinom n : R) := by
  set u := (2 : R) • p - 1
  set v := (2 : R) • q - 1
  have huB : u ∈ B i := sub_mem (Subalgebra.smul_mem (B i) hpB 2) (B i).one_mem
  have hvB : v ∈ B j := sub_mem (Subalgebra.smul_mem (B j) hqB 2) (B j).one_mem
  have hu : IsSymmetricRademacher φ u := isSymmetricRademacher_two_smul_sub_one hφ h2 hp hp_mean
  have hv : IsSymmetricRademacher φ v := isSymmetricRademacher_two_smul_sub_one hφ h2 hq hq_mean
  have hpq : p + q = Ring.inverse (2 : R) • (u + v + 2) := by
    have h2u : u + v + 2 = (2 : R) • (p + q) := by
      dsimp only [u, v]
      rw [two_smul, two_smul, two_smul, ← one_add_one_eq_two]
      abel
    rw [h2u, smul_smul, Ring.inverse_mul_cancel 2 h2, one_smul]
  have hcomm : Commute (u + v) (2 : A) := by
    rw [← one_add_one_eq_two]
    exact (Commute.one_right (u + v)).add_right (Commute.one_right (u + v))
  rw [hpq, smul_pow, map_smul, smul_eq_mul]
  congr 1
  rw [hcomm.add_pow, map_sum]
  have hterm (m : ℕ) :
      φ ((u + v) ^ m * (2 : A) ^ (n - m) * (n.choose m : A)) =
        ((n.choose m * 2 ^ (n - m) *
          if Even m then (m / 2).centralBinom else 0 : ℕ) : R) := by
    have h1 : (u + v) ^ m * (2 : A) ^ (n - m) = (2 : A) ^ (n - m) * (u + v) ^ m :=
      (hcomm.pow_pow m (n - m)).eq
    have hscalar : (u + v) ^ m * (2 : A) ^ (n - m) * (n.choose m : A) =
        ((n.choose m * 2 ^ (n - m) : ℕ) : R) • (u + v) ^ m := by
      rw [Algebra.smul_def, map_natCast, h1,
        ← (Nat.cast_commute (n.choose m) ((2 : A) ^ (n - m) * (u + v) ^ m)).eq]
      push_cast; rw [mul_assoc]
    rw [hscalar, map_smul, smul_eq_mul]
    rcases m.even_or_odd' with ⟨k, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos, Nat.cast_mul]
      congr 1
      simpa only [two_mul] using hu.apply_add_pow_two_mul h hij huB hvB hv k
    · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, mul_zero, Nat.cast_zero,
        hu.apply_add_pow_two_mul_add_one h hij huB hvB hv k]
  simp_rw [hterm]
  rw [← Nat.cast_sum, sum_choose_two_pow_centralBinom]

end FreeSum

/-- Over `ℝ`, the `n`-th moment `∫ (2 * t) ^ n ∂arcsineMeasure` of the rescaled arcsine law on
`[0, 2]` equals `2⁻ⁿ * Nat.centralBinom n`, matching the moments of the sum of two free symmetric
Bernoulli idempotents. -/
theorem integral_two_mul_pow_arcsineMeasure (n : ℕ) :
    ∫ t, (2 * t) ^ n ∂TauCeti.Probability.arcsineMeasure =
      (2 : ℝ)⁻¹ ^ n * (Nat.centralBinom n : ℝ) := by
  have hpull : (fun t : ℝ ↦ (2 * t) ^ n) = fun t : ℝ ↦ (2 : ℝ) ^ n * t ^ n := by
    ext t; exact mul_pow 2 t n
  rw [hpull, integral_const_mul, TauCeti.Probability.integral_pow_arcsineMeasure]
  have h1 : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
  rw [h1, Real.Gamma_one, mul_one]
  clear hpull h1
  induction n with
  | zero =>
    have hG2 : Real.Gamma (2 : ℝ)⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    simp [hG2]
  | succ k ih =>
    have hpos_half : (1 / 2 + (k : ℝ)) ≠ 0 := by positivity
    have hpos_one : (1 + (k : ℝ)) ≠ 0 := by positivity
    have hG1 : Real.Gamma (1 / 2 + ↑(k + 1)) = (1 / 2 + (k : ℝ)) * Real.Gamma (1 / 2 + k) := by
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos_half]
    have hG2 : Real.Gamma (1 + ↑(k + 1)) = (1 + (k : ℝ)) * Real.Gamma (1 + k) := by
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos_one]
    have hcb : ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hGhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG1k : Real.Gamma (1 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hratio : (2 : ℝ) ^ (k + 1) *
        (Real.Gamma (1 / 2 + ↑(k + 1)) / (Real.Gamma (1 / 2) * Real.Gamma (1 + ↑(k + 1)))) =
        ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) *
          ((2 : ℝ) ^ k * (Real.Gamma (1 / 2 + k) / (Real.Gamma (1 / 2) * Real.Gamma (1 + k)))) := by
      rw [hG1, hG2, pow_succ]
      field_simp
      ring
    rw [hratio, ih]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hk1]
    push_cast at hcb ⊢
    linear_combination -(2 : ℝ)⁻¹ ^ (k + 1) * hcb

end FreeArcsine

end ProbabilityTheory
