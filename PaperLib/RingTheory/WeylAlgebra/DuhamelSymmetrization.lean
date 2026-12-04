module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.NatCast
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Noncommutative Duhamel--Bernoulli Identities and PBW Symmetrization

This module proves two foundational identities connecting noncommutative Duhamel differentiation,
Bernoulli numbers, and Poincaré--Birkhoff--Witt (PBW) symmetrization over rational algebras:

1. **Noncommutative Duhamel--Bernoulli identities** (`LieAlgebra.duhamel_diff_pow`,
   `LieAlgebra.duhamel_bernoulli`, `LieAlgebra.duhamel_bernoulli'`): in any associative algebra
   `A` over `ℚ` equipped with the commutator Lie bracket, the normalized divided difference
   `((N + 1)!)⁻¹ • ∑ j + k = N, u^j * v * u^k` expands in iterated adjoint powers `ad u ^ p`, and
   its Bernoulli-weighted convolution with `ad u ^ m` collapses to `(N!)⁻¹ • (v * u^N)`.
2. **Universe-polymorphic PBW symmetrization equivalence**
   (`UniversalEnvelopingAlgebra.symmetrizationLinearMap`,
   `UniversalEnvelopingAlgebra.symmetrizationEquiv`): for any Lie algebra `L` with basis `b`
   over a commutative `ℚ`-algebra `R` (with arbitrary universes `R : Type u`, `L : Type v`,
   `ι : Type w`), symmetrization defines an `R`-linear isomorphism `MvPolynomial ι R ≃ₗ[R] U(L)`,
   sending linear powers `(∑ tᵢ Xᵢ)^n` to `(∑ tᵢ ι(bᵢ))^n` and products `Xₐ (∑ tᵢ Xᵢ)^n` to the
   normalized Duhamel sum `(n + 1)⁻¹ • ∑ j + k = n, u^j ι(bₐ) u^k`.

## Main declarations

- `LieAlgebra.duhamel_diff_pow`: noncommutative Duhamel divided-difference expansion in `ad u`.
- `LieAlgebra.duhamel_bernoulli`: Bernoulli inversion identity for Duhamel sums.
- `LieAlgebra.duhamel_bernoulli'`: symmetric variant using `bernoulli'` and `-ad u`.
- `UniversalEnvelopingAlgebra.symmetrizationLinearMap`: permutation-averaged PBW symmetrization
  linear map `MvPolynomial ι R →ₗ[R] UniversalEnvelopingAlgebra R L`.
- `UniversalEnvelopingAlgebra.symmetrizationLinearMap_pow_linear`,
  `UniversalEnvelopingAlgebra.symmetrizationLinearMap_X_mul_pow_linear`: symmetrization of linear
  powers and degree-one shifted linear powers.
- `UniversalEnvelopingAlgebra.symmetrizationLinearMap_bijective`,
  `UniversalEnvelopingAlgebra.symmetrizationEquiv`: universe-polymorphic PBW symmetrization
  linear equivalence and its `_apply` / `_symm_apply` API.
-/

public section

universe u v w

/-! ### Noncommutative Duhamel--Bernoulli identities -/

namespace LieAlgebra

section DuhamelBernoulli

attribute [local instance 100] LieRing.ofAssociativeRing

private def commuteMonoidHom {E : Type u} [Monoid E] {a b : E} (hab : Commute a b) :
    Multiplicative (Fin 2 →₀ ℕ) →* E where
  toFun d := a ^ d.toAdd 0 * b ^ d.toAdd 1
  map_one' := by simp
  map_mul' d₁ d₂ := by
    change a ^ (d₁.toAdd 0 + d₂.toAdd 0) * b ^ (d₁.toAdd 1 + d₂.toAdd 1) =
      (a ^ d₁.toAdd 0 * b ^ d₁.toAdd 1) * (a ^ d₂.toAdd 0 * b ^ d₂.toAdd 1)
    rw [pow_add, pow_add, mul_assoc (a ^ d₁.toAdd 0), ← mul_assoc (a ^ d₂.toAdd 0),
      (hab.pow_pow _ _).eq, mul_assoc, mul_assoc]

private noncomputable def commuteEval₂ (R : Type*) {E : Type u} [CommRing R] [Ring E]
    [Algebra R E] {a b : E} (hab : Commute a b) : MvPolynomial (Fin 2) R →ₐ[R] E :=
  AddMonoidAlgebra.lift R E (Fin 2 →₀ ℕ) (commuteMonoidHom hab)

private lemma commuteEval₂_X_zero (R : Type*) {E : Type u} [CommRing R] [Ring E]
    [Algebra R E] {a b : E} (hab : Commute a b) :
    commuteEval₂ R hab (MvPolynomial.X 0) = a := by
  rw [commuteEval₂, AddMonoidAlgebra.lift_apply]
  change (Finsupp.single (Finsupp.single (0 : Fin 2) 1) (1 : R)).sum
    (fun m r ↦ r • commuteMonoidHom hab (Multiplicative.ofAdd m)) = a
  rw [Finsupp.sum_single_index (by simp)]
  simp [commuteMonoidHom]

private lemma commuteEval₂_X_one (R : Type*) {E : Type u} [CommRing R] [Ring E]
    [Algebra R E] {a b : E} (hab : Commute a b) :
    commuteEval₂ R hab (MvPolynomial.X 1) = b := by
  rw [commuteEval₂, AddMonoidAlgebra.lift_apply]
  change (Finsupp.single (Finsupp.single (1 : Fin 2) 1) (1 : R)).sum
    (fun m r ↦ r • commuteMonoidHom hab (Multiplicative.ofAdd m)) = b
  rw [Finsupp.sum_single_index (by simp)]
  simp [commuteMonoidHom]

private lemma mvPoly_X_zero_sub_X_one_ne_zero :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![1, 0]) h
  simp at h0

private lemma mvPoly_duhamel_diff_pow (N : ℕ) :
    let x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    ((N + 1).factorial : ℚ)⁻¹ • ∑ k ∈ Finset.antidiagonal N, x ^ k.1 * y ^ k.2 =
      ∑ k ∈ Finset.antidiagonal N,
        (((k.1 + 1).factorial : ℚ)⁻¹ * (k.2.factorial : ℚ)⁻¹) • ((x - y) ^ k.1 * y ^ k.2) := by
  intro x y
  apply mul_left_cancel₀ mvPoly_X_zero_sub_X_one_ne_zero
  rw [Algebra.mul_smul_comm]
  have hlhs : (x - y) * ∑ k ∈ Finset.antidiagonal N, x ^ k.1 * y ^ k.2 =
      x ^ (N + 1) - y ^ (N + 1) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ x ^ j * y ^ k)]
    simpa [Nat.add_sub_cancel] using (Commute.all x y).mul_geom_sum₂ (N + 1)
  have hbinom : x ^ (N + 1) - y ^ (N + 1) =
      (x - y) * ∑ p ∈ Finset.range (N + 1),
        (((N + 1).choose (p + 1) : ℚ) • ((x - y) ^ p * y ^ (N - p))) := by
    conv_lhs => rw [show x = (x - y) + y by ring, add_pow]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : p + 1 ≤ N + 1 := Finset.mem_range.mp hp
    rw [show N + 1 - (p + 1) = N - p by omega, pow_succ', Algebra.mul_smul_comm]
    simp only [Algebra.smul_def, map_natCast]
    ring
  rw [hlhs, hbinom, ← Algebra.mul_smul_comm, Finset.smul_sum, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ (((p + 1).factorial : ℚ)⁻¹ * (q.factorial : ℚ)⁻¹) • ((x - y) ^ p * y ^ q)),
    Nat.succ_eq_add_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq : (((N + 1).factorial : ℚ)⁻¹ * ((N + 1).choose (p + 1) : ℚ)) =
      ((p + 1).factorial : ℚ)⁻¹ * ((N - p).factorial : ℚ)⁻¹ := by
    have hch : ((N + 1).choose (p + 1) : ℚ) =
        ((N + 1).factorial : ℚ) / (((p + 1).factorial : ℚ) * ((N - p).factorial : ℚ)) := by
      rw [Nat.choose_eq_factorial_div_factorial (Nat.succ_le_succ hp_le),
        Nat.succ_sub_succ, Nat.cast_div_charZero]
      · norm_cast
      · simpa only [Nat.succ_sub_succ] using
          Nat.factorial_mul_factorial_dvd_factorial (Nat.succ_le_succ hp_le)
    rw [hch]
    have hN : ((N + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hN]
  have hq' := congrArg (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) hq
  rw [map_mul, map_mul] at hq'
  simp only [Algebra.smul_def]
  calc
    (x - y) * (algebraMap ℚ _ ((N + 1).factorial : ℚ)⁻¹ *
        (algebraMap ℚ _ ((N + 1).choose (p + 1) : ℚ) * ((x - y) ^ p * y ^ (N - p))))
      = (x - y) * ((algebraMap ℚ _ ((N + 1).factorial : ℚ)⁻¹ *
          algebraMap ℚ _ ((N + 1).choose (p + 1) : ℚ)) * ((x - y) ^ p * y ^ (N - p))) := by ring
    _ = (x - y) * ((algebraMap ℚ _ ((p + 1).factorial : ℚ)⁻¹ *
          algebraMap ℚ _ ((N - p).factorial : ℚ)⁻¹) * ((x - y) ^ p * y ^ (N - p))) := by rw [hq']
    _ = (MvPolynomial.X 0 - MvPolynomial.X 1) *
          (algebraMap ℚ _ (((p + 1).factorial : ℚ)⁻¹ * ((N - p).factorial : ℚ)⁻¹) *
            ((x - y) ^ p * y ^ (N - p))) := by
        simp only [x, y, map_mul]

private lemma mvPoly_duhamel_bernoulli (N : ℕ) :
    let x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    ∑ p ∈ Finset.antidiagonal N,
        (bernoulli p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹) •
          ((∑ k ∈ Finset.antidiagonal p.2, x ^ k.1 * y ^ k.2) * (x - y) ^ p.1) =
      (N.factorial : ℚ)⁻¹ • y ^ N := by
  intro x y
  let δ := x - y
  have hps :
      PowerSeries.rescale δ (_root_.bernoulliPowerSeries (MvPolynomial (Fin 2) ℚ)) *
          (PowerSeries.rescale x (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) -
            PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) =
        (PowerSeries.C δ * PowerSeries.X) *
          PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) := by
    have h0 := congrArg (PowerSeries.rescale δ)
      (_root_.bernoulliPowerSeries_mul_exp_sub_one (MvPolynomial (Fin 2) ℚ))
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h0
    have h1 := congrArg (· * PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) h0
    rw [mul_assoc, sub_mul, one_mul, PowerSeries.exp_mul_exp_eq_exp_add δ y,
      show δ + y = x by simp [δ]] at h1
    exact h1
  have hcoeff := congrArg (PowerSeries.coeff (N + 1)) hps
  have hrhs : PowerSeries.coeff (N + 1) ((PowerSeries.C δ * PowerSeries.X) *
      PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) =
      δ * ((N.factorial : ℚ)⁻¹ • y ^ N) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one]
    simp [one_div]
  have hdiff : ∀ n : ℕ, PowerSeries.coeff (n + 1)
      (PowerSeries.rescale x (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) -
        PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) =
      δ * (((n + 1).factorial : ℚ)⁻¹ • ∑ k ∈ Finset.antidiagonal n, x ^ k.1 * y ^ k.2) := by
    intro n
    simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_eq_smul_one, one_div, ← smul_sub, Algebra.mul_smul_comm]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ x ^ j * y ^ k)]
    simpa [Nat.add_sub_cancel] using ((Commute.all x y).mul_geom_sum₂ (n + 1)).symm
  have hlhs : PowerSeries.coeff (N + 1)
      (PowerSeries.rescale δ (_root_.bernoulliPowerSeries (MvPolynomial (Fin 2) ℚ)) *
        (PowerSeries.rescale x (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) -
          PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)))) =
      δ * ∑ p ∈ Finset.antidiagonal N,
        (bernoulli p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹) •
          ((∑ k ∈ Finset.antidiagonal p.2, x ^ k.1 * y ^ k.2) * δ ^ p.1) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ', Finset.mul_sum]
    have hzero : PowerSeries.coeff 0
        (PowerSeries.rescale x (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) -
          PowerSeries.rescale y (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) = 0 := by
      rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, pow_zero, one_mul,
        pow_zero, one_mul, sub_self]
    rw [hzero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_rescale, _root_.bernoulliPowerSeries, PowerSeries.coeff_mk,
      hdiff p.2, Algebra.algebraMap_eq_smul_one]
    simp only [Algebra.smul_def, mul_one, map_mul]
    ring
  rw [hlhs, hrhs] at hcoeff
  exact mul_left_cancel₀ mvPoly_X_zero_sub_X_one_ne_zero hcoeff

private lemma mulLeft_commute_mulRight {A : Type u} [Ring A] [Algebra ℚ A] (u : A) :
    Commute (LinearMap.mulLeft ℚ u) (LinearMap.mulRight ℚ u) := by
  ext x
  exact (mul_assoc u x u).symm

private lemma mulLeft_pow_mul_mulRight_pow_apply {A : Type u} [Ring A] [Algebra ℚ A]
    (u v : A) (j k : ℕ) :
    (LinearMap.mulLeft ℚ u ^ j * LinearMap.mulRight ℚ u ^ k) v = u ^ j * v * u ^ k := by
  have hR : ∀ n (w : A), (LinearMap.mulRight ℚ u ^ n) w = w * u ^ n := fun n w ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply, mul_assoc,
        ← pow_succ]
  have hL : ∀ n (w : A), (LinearMap.mulLeft ℚ u ^ n) w = u ^ n * w := fun n w ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, ← mul_assoc,
        ← pow_succ']
  rw [mul_apply_eq_comp, hR k v, hL j (v * u ^ k), mul_assoc]

private lemma mulLeft_sub_mulRight_eq_ad {A : Type u} [Ring A] [Algebra ℚ A] (u : A) :
    LinearMap.mulLeft ℚ u - LinearMap.mulRight ℚ u = ad ℚ A u := by
  ext x
  simp [LieRing.of_associative_ring_bracket]

private lemma ad_mul_mulRight_pow_apply {A : Type u} [Ring A] [Algebra ℚ A] (u v : A) (p q : ℕ) :
    (ad ℚ A u ^ p * LinearMap.mulRight ℚ u ^ q) v = (ad ℚ A u ^ p) v * u ^ q := by
  have hcomm : Commute (ad ℚ A u) (LinearMap.mulRight ℚ u) := by
    rw [← mulLeft_sub_mulRight_eq_ad]
    exact (mulLeft_commute_mulRight u).sub_left (Commute.refl _)
  rw [(hcomm.pow_pow p q).eq, mul_apply_eq_comp]
  have h := mulLeft_pow_mul_mulRight_pow_apply u ((ad ℚ A u ^ p) v) 0 q
  simp only [pow_zero, one_mul] at h
  exact h

variable {A : Type u} [Ring A] [Algebra ℚ A]

/-- **Noncommutative Duhamel divided-difference expansion**: in any associative `ℚ`-algebra `A`,
`((N + 1)!)⁻¹ • ∑ j + k = N, u ^ j * v * u ^ k` expands in iterated adjoint powers `(ad ℚ A u) ^ p`
as `∑ p + q = N, ((p + 1)! * q!)⁻¹ • ((ad ℚ A u ^ p) v * u ^ q)`. -/
theorem duhamel_diff_pow (N : ℕ) (u v : A) :
    ((N + 1).factorial : ℚ)⁻¹ • ∑ k ∈ Finset.antidiagonal N, u ^ k.1 * v * u ^ k.2 =
      ∑ k ∈ Finset.antidiagonal N,
        (((k.1 + 1).factorial : ℚ)⁻¹ * (k.2.factorial : ℚ)⁻¹) • ((ad ℚ A u ^ k.1) v * u ^ k.2) := by
  let φ := commuteEval₂ ℚ (mulLeft_commute_mulRight u)
  have h := congrArg (fun f ↦ f v) (congrArg φ (mvPoly_duhamel_diff_pow N))
  simp only [φ, map_smul, map_sum, map_mul, map_pow, map_sub, commuteEval₂_X_zero,
    commuteEval₂_X_one, mulLeft_sub_mulRight_eq_ad] at h
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, mulLeft_pow_mul_mulRight_pow_apply,
    ad_mul_mulRight_pow_apply] at h
  exact h

/-- **Noncommutative Duhamel--Bernoulli identity**: in any associative `ℚ`-algebra `A`,
convolving the divided-difference sums of iterated adjoints `(ad ℚ A u ^ m) v` against
`bernoulli m / m!` recovers `(N!)⁻¹ • (v * u ^ N)`. -/
theorem duhamel_bernoulli (N : ℕ) (u v : A) :
    ∑ p ∈ Finset.antidiagonal N,
        (bernoulli p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹) •
          ∑ k ∈ Finset.antidiagonal p.2, u ^ k.1 * (ad ℚ A u ^ p.1) v * u ^ k.2 =
      (N.factorial : ℚ)⁻¹ • (v * u ^ N) := by
  let φ := commuteEval₂ ℚ (mulLeft_commute_mulRight u)
  have h := congrArg (fun f ↦ f v) (congrArg φ (mvPoly_duhamel_bernoulli N))
  simp only [φ, map_smul, map_sum, map_mul, map_pow, map_sub, commuteEval₂_X_zero,
    commuteEval₂_X_one, mulLeft_sub_mulRight_eq_ad] at h
  have hrhs : (LinearMap.mulRight ℚ u ^ N) v = v * u ^ N := by
    have h0 := mulLeft_pow_mul_mulRight_pow_apply u v 0 N
    simp only [pow_zero, one_mul] at h0
    exact h0
  have hmul : ∀ p : ℕ × ℕ,
      ((∑ k ∈ Finset.antidiagonal p.2, LinearMap.mulLeft ℚ u ^ k.1 * LinearMap.mulRight ℚ u ^ k.2) *
        ad ℚ A u ^ p.1) v =
      ∑ k ∈ Finset.antidiagonal p.2, u ^ k.1 * (ad ℚ A u ^ p.1) v * u ^ k.2 := by
    intro p
    rw [mul_apply_eq_comp, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact mulLeft_pow_mul_mulRight_pow_apply u ((ad ℚ A u ^ p.1) v) k.1 k.2
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, hmul, hrhs] at h
  exact h

/-- **Symmetric right-action Duhamel--Bernoulli identity**: replacing `bernoulli m` by
`bernoulli' m = (-1) ^ m * bernoulli m` and `ad ℚ A u` by `-ad ℚ A u` yields the same
identity `∑ m + n = N, (B'ₘ / m! / (n + 1)!) • ∑ j + k = n, u ^ j * ((-ad u)^m v) * u ^ k =
(N!)⁻¹ • (v * u ^ N)`. -/
theorem duhamel_bernoulli' (N : ℕ) (u v : A) :
    ∑ p ∈ Finset.antidiagonal N,
        (bernoulli' p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹) •
          ∑ k ∈ Finset.antidiagonal p.2, u ^ k.1 * ((-ad ℚ A u) ^ p.1) v * u ^ k.2 =
      (N.factorial : ℚ)⁻¹ • (v * u ^ N) := by
  rw [← duhamel_bernoulli N u v]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hneg : ((-ad ℚ A u) ^ p.1) v = (-1 : ℚ) ^ p.1 • (ad ℚ A u ^ p.1) v := by
    rw [← neg_one_smul ℚ (ad ℚ A u), smul_pow, LinearMap.smul_apply]
  simp_rw [hneg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Finset.smul_sum, smul_smul,
    bernoulli'_eq_bernoulli]
  congr 1
  have hsq : ((-1 : ℚ) ^ p.1) * ((-1 : ℚ) ^ p.1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (-1 : ℚ) ^ p.1 * bernoulli p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹ *
        (-1 : ℚ) ^ p.1 =
      ((-1 : ℚ) ^ p.1 * (-1 : ℚ) ^ p.1) *
        (bernoulli p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹) := by ring
    _ = bernoulli p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹ := by
      rw [hsq, one_mul]

end DuhamelBernoulli

end LieAlgebra

/-! ### Universe-polymorphic PBW symmetrization -/

namespace UniversalEnvelopingAlgebra

section Symmetrization

open MvPolynomial
open TauCeti.UniversalEnvelopingAlgebra

private lemma list_ofFn_congr_len {α : Type*} {n m : ℕ} (h : n = m)
    (f : Fin n → α) (g : Fin m → α) (hf : ∀ i : Fin n, f i = g (Fin.cast h i)) :
    List.ofFn f = List.ofFn g := by
  subst h
  exact congrArg List.ofFn (funext hf)

private lemma exists_perm_of_list_perm {ι : Type w} {w₁ w₂ : List ι} (h : w₁.Perm w₂) :
    ∃ (hl : w₁.length = w₂.length) (p : Equiv.Perm (Fin w₁.length)),
      ∀ i : Fin w₁.length, w₂[(Fin.cast hl (p i)).1]'((Fin.cast hl (p i)).2) = w₁[i.1]'i.2 := by
  induction h with
  | nil => exact ⟨rfl, 1, fun i ↦ Fin.elim0 i⟩
  | cons x h ih =>
    rcases ih with ⟨hl, p, hp⟩
    refine ⟨congrArg (· + 1) hl, Equiv.Perm.decomposeFin.symm (0, p), fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
      exact hp j
  | swap x y l =>
    refine ⟨rfl, Equiv.swap 0 1, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        have hk0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
        have hk1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := by
          intro he
          exact Fin.succ_ne_zero k (Fin.succ_injective _ he)
        simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  | trans h₁ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨hl₁, p₁, hp₁⟩
    rcases ih₂ with ⟨hl₂, p₂, hp₂⟩
    let p₂' : Equiv.Perm (Fin _) := Equiv.permCongr (Fin.castOrderIso hl₁.symm).toEquiv p₂
    refine ⟨hl₁.trans hl₂, p₁.trans p₂', fun i ↦ ?_⟩
    have hstep := hp₂ (Fin.cast hl₁ (p₁ i))
    have hprev := hp₁ i
    simpa [p₂', Equiv.permCongr_apply] using hstep.trans hprev

private noncomputable def symWord {R : Type u} {L : Type v} {ι : Type w}
    [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (w : List ι) : UniversalEnvelopingAlgebra R L :=
  algebraMap ℚ R (w.length.factorial : ℚ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin w.length),
      (List.ofFn fun j : Fin w.length ↦
        UniversalEnvelopingAlgebra.ι R (b (w[(σ j).1]'(σ j).2))).prod

private lemma symWord_perm {R : Type u} {L : Type v} {ι : Type w}
    [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) {w₁ w₂ : List ι} (h : w₁.Perm w₂) :
    symWord b w₁ = symWord b w₂ := by
  rcases exists_perm_of_list_perm h with ⟨hl, p, hp⟩
  let Φ : Equiv.Perm (Fin w₁.length) ≃ Equiv.Perm (Fin w₂.length) :=
    (Equiv.mulLeft p).trans (Equiv.permCongr (Fin.castOrderIso hl).toEquiv)
  rw [symWord, symWord]
  have hsc : (algebraMap ℚ R (w₁.length.factorial : ℚ)⁻¹ : R) =
      algebraMap ℚ R (w₂.length.factorial : ℚ)⁻¹ := by
    rw [hl]
  rw [hsc]
  congr 1
  refine Fintype.sum_equiv Φ _ _ fun σ ↦ ?_
  apply congrArg List.prod
  refine list_ofFn_congr_len hl _ _ fun j ↦ ?_
  congr 2
  have hΦ : (Φ σ) (Fin.cast hl j) = Fin.cast hl (p (σ j)) := by
    simp [Φ, Equiv.permCongr_apply]
  exact (congrArg (fun k : Fin w₂.length ↦ w₂[k.1]'k.2) hΦ).symm.trans (hp (σ j)) |>.symm

private noncomputable def symMultiset {R : Type u} {L : Type v} {ι : Type w}
    [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (m : Multiset ι) : UniversalEnvelopingAlgebra R L :=
  Quotient.liftOn m (symWord b) (fun _ _ h ↦ symWord_perm b h)

private lemma symMultiset_coe {R : Type u} {L : Type v} {ι : Type w}
    [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (w : List ι) :
    symMultiset b (w : Multiset ι) = symWord b w :=
  rfl

private lemma mvPoly_prod_X_eq_monomial {R : Type u} {ι : Type w} [CommSemiring R] :
    ∀ (d : ℕ) (g : Fin d → ι),
      (∏ j : Fin d, (X (g j) : MvPolynomial ι R)) =
        monomial (∑ j : Fin d, Finsupp.single (g j) 1) 1 := by
  intro d g
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun j ↦ g j.succ), MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma toMultiset_sum_single {ι : Type w} :
    ∀ (d : ℕ) (g : Fin d → ι),
      (∑ j : Fin d, Finsupp.single (g j) 1).toMultiset = ((List.ofFn g : List ι) : Multiset ι) := by
  intro d g
  induction d with
  | zero => simp [Finsupp.toMultiset_zero]
  | succ d ih =>
    rw [Fin.sum_univ_succ, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
      ih (fun j ↦ g j.succ), List.ofFn_succ]
    exact Multiset.singleton_add _ _

private lemma toMultiset_single_replicate {ι : Type w} (i : ι) (d : ℕ) :
    (Finsupp.single i d).toMultiset = ((List.replicate d i : List ι) : Multiset ι) := by
  induction d with
  | zero => simp [Finsupp.toMultiset_zero]
  | succ d ih =>
    rw [Finsupp.toMultiset_single, succ_nsmul', ← Finsupp.toMultiset_single, ih,
      List.replicate_succ]
    exact Multiset.singleton_add _ _

private lemma sum_pi_list_prod_eq_pow {α M : Type*} [Fintype α] [Ring M]
    (h : α → M) :
    ∀ d : ℕ, (∑ f : Fin d → α, (List.ofFn fun j : Fin d ↦ h (f j)).prod) = (∑ x : α, h x) ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    let e : (Fin (d + 1) → α) ≃ α × (Fin d → α) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ Prod.ext rfl rfl }
    have heq : ∀ f : Fin (d + 1) → α,
        (List.ofFn fun j : Fin (d + 1) ↦ h (f j)).prod =
          h (f 0) * (List.ofFn fun j : Fin d ↦ h (f j.succ)).prod := by
      intro f
      rw [List.ofFn_succ, List.prod_cons]
    rw [Fintype.sum_equiv e (fun f ↦ (List.ofFn fun j ↦ h (f j)).prod)
        (fun p ↦ h p.1 * (List.ofFn fun j : Fin d ↦ h (p.2 j)).prod)
        (fun f ↦ heq f),
      Fintype.sum_prod_type]
    have hmul : (∑ x : α, ∑ y : Fin d → α,
        h x * (List.ofFn fun j : Fin d ↦ h (y j)).prod) =
        (∑ x : α, h x) * ∑ y : Fin d → α, (List.ofFn fun j : Fin d ↦ h (y j)).prod := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hmul, ih, pow_succ']

private lemma sum_pi_smul_list_prod_eq_pow {S α M : Type*} [Fintype α] [CommRing S]
    [Ring M] [Algebra S M] (t : α → S) (h : α → M) (d : ℕ) :
    (∑ f : Fin d → α, (∏ j : Fin d, t (f j)) • (List.ofFn fun j : Fin d ↦ h (f j)).prod) =
      (∑ x : α, t x • h x) ^ d := by
  have hterm : ∀ (n : ℕ) (f : Fin n → α),
      (∏ j : Fin n, t (f j)) • (List.ofFn fun j : Fin n ↦ h (f j)).prod =
        (List.ofFn fun j : Fin n ↦ t (f j) • h (f j)).prod := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Fin.prod_univ_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        ← ih (fun j ↦ f j.succ), Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [← sum_pi_list_prod_eq_pow (fun x ↦ t x • h x) d]
  exact Finset.sum_congr rfl fun f _ ↦ hterm d f

private lemma prod_list_ofFn_add {M : Type*} [Monoid M] :
    ∀ (m n : ℕ) (g : Fin (m + n) → M),
      (List.ofFn g).prod =
        (List.ofFn fun i : Fin m ↦ g (Fin.castAdd n i)).prod *
          (List.ofFn fun i : Fin n ↦ g (Fin.natAdd m i)).prod := by
  intro m
  induction m with
  | zero =>
    intro n g
    simp only [List.ofFn_zero, List.prod_nil, one_mul]
    exact congrArg List.prod (list_ofFn_congr_len (Nat.zero_add n) g
      (fun i : Fin n ↦ g (Fin.natAdd 0 i)) fun i ↦ congrArg g (Fin.ext (by simp)))
  | succ m ih =>
    intro n g
    have hsucc : m + n + 1 = m + 1 + n := (Nat.succ_add m n).symm
    have hcast : ∀ (i : Fin m),
        g (Fin.cast hsucc (Fin.castAdd n i).succ) = g (Fin.castAdd n i.succ) :=
      fun _ ↦ congrArg g (Fin.ext rfl)
    have hnat : ∀ (i : Fin n),
        g (Fin.cast hsucc (Fin.natAdd m i).succ) = g (Fin.natAdd (m + 1) i) :=
      fun _ ↦ congrArg g (Fin.ext (by simp; omega))
    have h0 : g 0 = g (Fin.castAdd n 0) := congrArg g (Fin.ext rfl)
    have hL : (List.ofFn g).prod =
        (List.ofFn fun i : Fin (m + n + 1) ↦ g (Fin.cast hsucc i)).prod :=
      congrArg List.prod (list_ofFn_congr_len hsucc.symm g _ fun i ↦
        congrArg g (Fin.ext (by simp)))
    rw [hL, List.ofFn_succ, List.prod_cons]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    have htail := ih n (fun i : Fin (m + n) ↦ g (Fin.cast hsucc i.succ))
    have h0' : g (Fin.cast hsucc 0) = g 0 := congrArg g (Fin.ext rfl)
    rw [htail, h0']
    simp_rw [hcast, hnat]
    rw [← h0, mul_assoc]

private lemma prod_list_ofFn_split {M : Type*} [Monoid M] {d : ℕ}
    (k : Fin (d + 1)) (g : Fin (d + 1) → M) :
    (List.ofFn g).prod =
      (List.ofFn fun i : Fin k.1 ↦ g ⟨i.1, by omega⟩).prod * g k *
        (List.ofFn fun i : Fin (d - k.1) ↦ g ⟨k.1 + 1 + i.1, by omega⟩).prod := by
  have hk : k.1 + (1 + (d - k.1)) = d + 1 := by omega
  have h1 : (List.ofFn g).prod =
      (List.ofFn fun i : Fin (k.1 + (1 + (d - k.1))) ↦ g (Fin.cast hk i)).prod :=
    congrArg List.prod (list_ofFn_congr_len hk.symm g _ fun i ↦ congrArg g (Fin.ext (by simp)))
  rw [h1, prod_list_ofFn_add k.1 (1 + (d - k.1))]
  have hleft : (List.ofFn fun i : Fin k.1 ↦ g (Fin.cast hk (Fin.castAdd (1 + (d - k.1)) i))).prod =
      (List.ofFn fun i : Fin k.1 ↦ g ⟨i.1, by omega⟩).prod :=
    congrArg List.prod (list_ofFn_congr_len rfl _ _ fun i ↦ congrArg g (Fin.ext rfl))
  have h2 : (List.ofFn fun i : Fin (1 + (d - k.1)) ↦
      g (Fin.cast hk (Fin.natAdd k.1 i))).prod =
      g k * (List.ofFn fun i : Fin (d - k.1) ↦ g ⟨k.1 + 1 + i.1, by omega⟩).prod := by
    rw [prod_list_ofFn_add 1 (d - k.1)]
    congr 1
    · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact congrArg g (Fin.ext (by simp))
    · exact congrArg List.prod (list_ofFn_congr_len rfl _ _ fun i ↦
        congrArg g (Fin.ext (by simp; omega)))
  rw [hleft, h2, ← mul_assoc]

private noncomputable def insZeroPermEquiv (d : ℕ) :
    Fin (d + 1) × Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin (d + 1)) :=
  ((Equiv.refl (Fin (d + 1))).prodCongr (Equiv.inv (Equiv.Perm (Fin d)))).trans
    (Equiv.Perm.decomposeFin.symm.trans (Equiv.inv (Equiv.Perm (Fin (d + 1)))))

private def liftZeroPerm {d : ℕ} (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

private lemma decomposeFin_symm_eq_mul_lift {d : ℕ} (k : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm.decomposeFin.symm (k, τ) =
      Equiv.Perm.decomposeFin.symm (k, 1) * liftZeroPerm τ := by
  ext x
  cases x using Fin.cases with
  | zero =>
    simp [liftZeroPerm, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
  | succ y =>
    simp [liftZeroPerm, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self]

private lemma liftZeroPerm_inv {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    (liftZeroPerm τ)⁻¹ = liftZeroPerm τ⁻¹ := by
  apply Equiv.Perm.ext
  intro x
  rw [Equiv.Perm.inv_eq_iff_eq]
  cases x using Fin.cases with
  | zero => simp [liftZeroPerm, Equiv.Perm.decomposeFin_symm_apply_zero]
  | succ y =>
    simp [liftZeroPerm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]

private lemma insZeroPermEquiv_apply {d : ℕ} (k : Fin (d + 1)) (τ : Equiv.Perm (Fin d))
    (j : Fin (d + 1)) :
    insZeroPermEquiv d (k, τ) j =
      liftZeroPerm τ ((Equiv.Perm.decomposeFin.symm (k, 1)).symm j) := by
  simp only [insZeroPermEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id_eq, Equiv.inv_apply]
  rw [decomposeFin_symm_eq_mul_lift k τ⁻¹, mul_inv_rev, liftZeroPerm_inv, inv_inv]
  rfl

private lemma list_ofFn_perm_self {α : Type*} {n : ℕ} (f : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : (List.ofFn fun j : Fin n ↦ f (σ j)).Perm (List.ofFn f) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have hcomp : List.map (fun j ↦ f (σ j)) (List.finRange n) =
      List.map f (List.map σ (List.finRange n)) := by
    simp [List.map_map]
  rw [hcomp]
  refine List.Perm.map f ?_
  refine List.perm_of_nodup_nodup_toFinset_eq
    ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n) ?_
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, iff_true]
  exact ⟨σ.symm x, trivial, by simp⟩

variable {R : Type u} {L : Type v} {ι : Type w}
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] (b : Module.Basis ι R L)

/-- The PBW symmetrization `R`-linear map `MvPolynomial ι R →ₗ[R] UniversalEnvelopingAlgebra R L`,
sending each monomial `X^n` to the average over all permutations of the product of generators
`ι R (b i)`. Defined universe-polymorphically without requiring a linear order on `ι`. -/
noncomputable def symmetrizationLinearMap :
    MvPolynomial ι R →ₗ[R] UniversalEnvelopingAlgebra R L :=
  (MvPolynomial.basisMonomials ι R).constr R (fun n : ι →₀ ℕ ↦ symMultiset b n.toMultiset)

private lemma symmetrizationLinearMap_def :
    symmetrizationLinearMap b =
      (MvPolynomial.basisMonomials ι R).constr R (fun n : ι →₀ ℕ ↦ symMultiset b n.toMultiset) :=
  rfl

/-- Evaluation of `symmetrizationLinearMap` on a monomial `monomial n 1` represented by any word
`w : List ι` whose underlying multiset equals `n.toMultiset`. -/
theorem symmetrizationLinearMap_monomial_of_coe (n : ι →₀ ℕ) (w : List ι)
    (hw : n.toMultiset = (w : Multiset ι)) :
    symmetrizationLinearMap b (monomial n 1) =
      algebraMap ℚ R (w.length.factorial : ℚ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin w.length),
          (List.ofFn fun j : Fin w.length ↦
            UniversalEnvelopingAlgebra.ι R (b (w[(σ j).1]'(σ j).2))).prod := by
  have hbas : MvPolynomial.basisMonomials ι R n = monomial n (1 : R) :=
    congrFun (MvPolynomial.coe_basisMonomials ι R) n
  rw [symmetrizationLinearMap_def, ← hbas, Module.Basis.constr_basis, hw, symMultiset_coe,
    symWord]

private lemma symmetrizationLinearMap_monomial_ofFn (n : ι →₀ ℕ) {d : ℕ} (g : Fin d → ι)
    (hw : n.toMultiset = ((List.ofFn g : List ι) : Multiset ι)) :
    symmetrizationLinearMap b (monomial n 1) =
      algebraMap ℚ R (d.factorial : ℚ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin d),
          (List.ofFn fun j : Fin d ↦ UniversalEnvelopingAlgebra.ι R (b (g (σ j)))).prod := by
  have hmon := symmetrizationLinearMap_monomial_of_coe b n (List.ofFn g) hw
  have hlen : (List.ofFn g).length = d := List.length_ofFn
  have hsc : (algebraMap ℚ R ((List.ofFn g).length.factorial : ℚ)⁻¹ : R) =
      algebraMap ℚ R (d.factorial : ℚ)⁻¹ := by
    rw [hlen]
  rw [hmon, hsc]
  congr 1
  let e : Equiv.Perm (Fin (List.ofFn g).length) ≃ Equiv.Perm (Fin d) :=
    Equiv.permCongr (Fin.castOrderIso hlen).toEquiv
  refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
  apply congrArg List.prod
  refine list_ofFn_congr_len hlen _ _ fun j ↦ ?_
  rw [List.getElem_ofFn]
  refine congrArg (fun x : Fin d ↦ UniversalEnvelopingAlgebra.ι R (b (g x))) ?_
  have he : e σ (Fin.cast hlen j) = Fin.cast hlen (σ j) := by
    simp [e, Equiv.permCongr_apply]
  exact he.symm.trans (Fin.ext rfl)

/-- Evaluation of `symmetrizationLinearMap` on a basis monomial `monomial n 1` using an ordered
word `n.toMultiset.sort (· ≤ ·)`. -/
theorem symmetrizationLinearMap_monomial [LinearOrder ι] (n : ι →₀ ℕ) :
    symmetrizationLinearMap b (monomial n 1) =
      let w := n.toMultiset.sort (· ≤ ·)
      algebraMap ℚ R (w.length.factorial : ℚ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin w.length),
          (List.ofFn fun j : Fin w.length ↦
            UniversalEnvelopingAlgebra.ι R (b (w[(σ j).1]'(σ j).2))).prod :=
  symmetrizationLinearMap_monomial_of_coe b n (n.toMultiset.sort (· ≤ ·))
    (Multiset.sort_eq _ _).symm

@[simp]
theorem symmetrizationLinearMap_one : symmetrizationLinearMap b 1 = 1 := by
  have hm : (1 : MvPolynomial ι R) = monomial 0 1 := rfl
  have h := symmetrizationLinearMap_monomial_of_coe b 0 ([] : List ι)
    (by simp [Finsupp.toMultiset_zero])
  rw [hm, h]
  simp

@[simp]
theorem symmetrizationLinearMap_C (r : R) :
    symmetrizationLinearMap b (C r) = algebraMap R (UniversalEnvelopingAlgebra R L) r := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, symmetrizationLinearMap_one, Algebra.smul_def, mul_one]

@[simp]
theorem symmetrizationLinearMap_X (i : ι) :
    symmetrizationLinearMap b (X i) = UniversalEnvelopingAlgebra.ι R (b i) := by
  have h := symmetrizationLinearMap_monomial_of_coe b (Finsupp.single i 1) [i]
    (by simp [Finsupp.toMultiset_single])
  simpa [MvPolynomial.X] using h

@[simp]
theorem symmetrizationLinearMap_X_pow (i : ι) (d : ℕ) :
    symmetrizationLinearMap b (X i ^ d) = UniversalEnvelopingAlgebra.ι R (b i) ^ d := by
  have h := symmetrizationLinearMap_monomial_of_coe b (Finsupp.single i d) (List.replicate d i)
    (toMultiset_single_replicate i d)
  rw [← MvPolynomial.X_pow_eq_monomial] at h
  rw [h]
  have hprod : ∀ σ : Equiv.Perm (Fin (List.replicate d i).length),
      (List.ofFn fun j : Fin (List.replicate d i).length ↦
        UniversalEnvelopingAlgebra.ι R
          (b ((List.replicate d i)[(σ j).1]'(σ j).2))).prod =
        UniversalEnvelopingAlgebra.ι R (b i) ^ d := by
    intro σ
    have hlist : (List.ofFn fun j : Fin (List.replicate d i).length ↦
        UniversalEnvelopingAlgebra.ι R
          (b ((List.replicate d i)[(σ j).1]'(σ j).2))) =
        List.replicate d (UniversalEnvelopingAlgebra.ι R (b i)) := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        rw [List.getElem_ofFn, List.getElem_replicate, List.getElem_replicate]
    rw [hlist, List.prod_replicate]
  have hinv : (d.factorial : ℚ)⁻¹ * (d.factorial : ℚ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    List.length_replicate]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    hinv, map_one, one_smul]

/-- Symmetrization sends powers of finite linear combinations `(∑ i ∈ s, tᵢ Xᵢ)^d` directly to
powers `(∑ i ∈ s, tᵢ ι(bᵢ))^d`. -/
theorem symmetrizationLinearMap_sum_smul_X_pow (s : Finset ι) (t : ι → R) (d : ℕ) :
    symmetrizationLinearMap b ((∑ i ∈ s, t i • X i) ^ d) =
      (∑ i ∈ s, t i • UniversalEnvelopingAlgebra.ι R (b i)) ^ d := by
  rw [← Finset.sum_coe_sort s, Fintype.sum_pow]
  have hpow : (∑ f : Fin d → ↥s, ∏ j : Fin d, t (f j).1 • (X (f j).1 : MvPolynomial ι R)) =
      ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
        monomial (∑ j : Fin d, Finsupp.single (f j).1 1) 1 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hprod : (∏ j : Fin d, t (f j).1 • (X (f j).1 : MvPolynomial ι R)) =
        (∏ j : Fin d, t (f j).1) • (∏ j : Fin d, (X (f j).1 : MvPolynomial ι R)) := by
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    rw [hprod, mvPoly_prod_X_eq_monomial (R := R) d (fun j ↦ (f j).1)]
  rw [hpow, map_sum]
  have hterm : ∀ f : Fin d → ↥s,
      symmetrizationLinearMap b (monomial (∑ j : Fin d, Finsupp.single (f j).1 1) 1) =
        algebraMap ℚ R (d.factorial : ℚ)⁻¹ •
          ∑ σ : Equiv.Perm (Fin d),
            (List.ofFn fun j : Fin d ↦
              UniversalEnvelopingAlgebra.ι R (b (f (σ j)).1)).prod := by
    intro f
    exact symmetrizationLinearMap_monomial_ofFn b (∑ j : Fin d, Finsupp.single (f j).1 1)
      (fun j ↦ (f j).1) (toMultiset_sum_single d (fun j ↦ (f j).1))
  simp_rw [map_smul, hterm]
  have hswap : (∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
      (algebraMap ℚ R (d.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin d),
        (List.ofFn fun j : Fin d ↦
          UniversalEnvelopingAlgebra.ι R (b (f (σ j)).1)).prod)) =
      algebraMap ℚ R (d.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin d),
        ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
          (List.ofFn fun j : Fin d ↦
            UniversalEnvelopingAlgebra.ι R (b (f (σ j)).1)).prod := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [smul_comm]
  rw [hswap]
  have hinner : ∀ σ : Equiv.Perm (Fin d),
      (∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
        (List.ofFn fun j : Fin d ↦ UniversalEnvelopingAlgebra.ι R (b (f (σ j)).1)).prod) =
      (∑ i : ↥s, t i.1 • UniversalEnvelopingAlgebra.ι R (b i.1)) ^ d := by
    intro σ
    let e : (Fin d → ↥s) ≃ (Fin d → ↥s) :=
      { toFun := fun f j ↦ f (σ j)
        invFun := fun f j ↦ f (σ.symm j)
        left_inv := fun f ↦ funext fun j ↦ by simp
        right_inv := fun f ↦ funext fun j ↦ by simp }
    rw [Fintype.sum_equiv e _ (fun g ↦ (∏ j : Fin d, t (g j).1) •
        (List.ofFn fun j : Fin d ↦ UniversalEnvelopingAlgebra.ι R (b (g j).1)).prod)
      (fun f ↦ by
        congr 1
        exact (Fintype.prod_equiv σ (fun j ↦ t (f (σ j)).1) (fun j ↦ t (f j).1)
          fun _ ↦ rfl).symm)]
    exact sum_pi_smul_list_prod_eq_pow (fun i : ↥s ↦ t i.1)
      (fun i : ↥s ↦ UniversalEnvelopingAlgebra.ι R (b i.1)) d
  have hinv : (d.factorial : ℚ)⁻¹ * (d.factorial : ℚ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    hinv, map_one, one_smul]
  rw [Finset.sum_coe_sort s (fun i ↦ t i • UniversalEnvelopingAlgebra.ι R (b i))]

/-- Finite-index linear-power formula
`symmetrizationLinearMap b ((∑ i, tᵢ Xᵢ)^d) = (∑ i, tᵢ ι(bᵢ))^d`. -/
theorem symmetrizationLinearMap_pow_linear [Fintype ι] (t : ι → R) (d : ℕ) :
    symmetrizationLinearMap b ((∑ i : ι, t i • X i) ^ d) =
      (∑ i : ι, t i • UniversalEnvelopingAlgebra.ι R (b i)) ^ d := by
  simpa using symmetrizationLinearMap_sum_smul_X_pow b Finset.univ t d

/-- Symmetrization sends `Xₐ (∑ i ∈ s, tᵢ Xᵢ)^d` to the normalized Duhamel divided difference
`(d + 1)⁻¹ • ∑ j + k = d, u^j ι(bₐ) u^k`. -/
theorem symmetrizationLinearMap_X_mul_sum_smul_X_pow (a : ι) (s : Finset ι) (t : ι → R)
    (d : ℕ) :
    let u := ∑ i ∈ s, t i • UniversalEnvelopingAlgebra.ι R (b i)
    symmetrizationLinearMap b (X a * (∑ i ∈ s, t i • X i) ^ d) =
      algebraMap ℚ R ((d + 1 : ℚ)⁻¹) •
        ∑ k ∈ Finset.antidiagonal d, u ^ k.1 * UniversalEnvelopingAlgebra.ι R (b a) * u ^ k.2 := by
  intro u
  rw [← Finset.sum_coe_sort s, Fintype.sum_pow]
  have hpow : X a * (∑ f : Fin d → ↥s, ∏ j : Fin d, t (f j).1 • (X (f j).1 : MvPolynomial ι R)) =
      ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
        monomial (Finsupp.single a 1 + ∑ j : Fin d, Finsupp.single (f j).1 1) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hprod : (∏ j : Fin d, t (f j).1 • (X (f j).1 : MvPolynomial ι R)) =
        (∏ j : Fin d, t (f j).1) • (∏ j : Fin d, (X (f j).1 : MvPolynomial ι R)) := by
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    rw [hprod, Algebra.mul_smul_comm, mvPoly_prod_X_eq_monomial (R := R) d (fun j ↦ (f j).1),
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hpow, map_sum]
  let gFun : (Fin d → ↥s) → Fin (d + 1) → ι :=
    fun f ↦ Fin.cons (α := fun _ ↦ ι) a (fun i : Fin d ↦ (f i).1)
  have hterm0 : ∀ f : Fin d → ↥s,
      symmetrizationLinearMap b
          (monomial (Finsupp.single a 1 + ∑ j : Fin d, Finsupp.single (f j).1 1) 1) =
        algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin (d + 1)),
          (List.ofFn fun j : Fin (d + 1) ↦
            UniversalEnvelopingAlgebra.ι R (b (gFun f (σ j)))).prod := by
    intro f
    have hmg : (Finsupp.single a 1 + ∑ j : Fin d, Finsupp.single (f j).1 1).toMultiset =
        ((List.ofFn (gFun f) : List ι) : Multiset ι) := by
      rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
        toMultiset_sum_single d (fun j ↦ (f j).1), List.ofFn_succ]
      exact Multiset.singleton_add _ _
    exact symmetrizationLinearMap_monomial_ofFn b
      (Finsupp.single a 1 + ∑ j : Fin d, Finsupp.single (f j).1 1) (gFun f) hmg
  simp_rw [map_smul, hterm0]
  have hsplit : (∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
      (algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin (d + 1)),
        (List.ofFn fun j : Fin (d + 1) ↦
          UniversalEnvelopingAlgebra.ι R (b (gFun f (σ j)))).prod)) =
      algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ •
        ∑ k : Fin (d + 1), ∑ τ : Equiv.Perm (Fin d), ∑ f : Fin d → ↥s,
          (∏ j : Fin d, t (f j).1) •
            (List.ofFn fun j : Fin (d + 1) ↦
              UniversalEnvelopingAlgebra.ι R
                (b (gFun f (insZeroPermEquiv d (k, τ) j)))).prod := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    have hpermSum :
        (∑ σ : Equiv.Perm (Fin (d + 1)), ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
            (algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • (List.ofFn fun j : Fin (d + 1) ↦
              UniversalEnvelopingAlgebra.ι R (b (gFun f (σ j)))).prod)) =
          ∑ p : Fin (d + 1) × Equiv.Perm (Fin d), ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
            (algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • (List.ofFn fun j : Fin (d + 1) ↦
              UniversalEnvelopingAlgebra.ι R
                (b (gFun f (insZeroPermEquiv d p j)))).prod) :=
      (Fintype.sum_equiv (insZeroPermEquiv d)
        (fun p ↦ ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
          (algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • (List.ofFn fun j : Fin (d + 1) ↦
            UniversalEnvelopingAlgebra.ι R
              (b (gFun f (insZeroPermEquiv d p j)))).prod))
        (fun σ ↦ ∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
          (algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • (List.ofFn fun j : Fin (d + 1) ↦
            UniversalEnvelopingAlgebra.ι R (b (gFun f (σ j)))).prod))
        fun _ ↦ rfl).symm
    rw [hpermSum, Fintype.sum_prod_type]
    have hpull : ∀ (k : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) (f : Fin d → ↥s),
        (∏ j : Fin d, t (f j).1) • (algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ •
          (List.ofFn fun j : Fin (d + 1) ↦ UniversalEnvelopingAlgebra.ι R
            (b (gFun f (insZeroPermEquiv d (k, τ) j)))).prod) =
          algebraMap ℚ R ((d + 1).factorial : ℚ)⁻¹ • ((∏ j : Fin d, t (f j).1) •
            (List.ofFn fun j : Fin (d + 1) ↦ UniversalEnvelopingAlgebra.ι R
              (b (gFun f (insZeroPermEquiv d (k, τ) j)))).prod) :=
      fun _ _ _ ↦ smul_comm _ _ _
    simp_rw [hpull]
  rw [hsplit]
  have hterm : ∀ (k : Fin (d + 1)) (τ : Equiv.Perm (Fin d)),
      (∑ f : Fin d → ↥s, (∏ j : Fin d, t (f j).1) •
        (List.ofFn fun j : Fin (d + 1) ↦
          UniversalEnvelopingAlgebra.ι R (b (gFun f (insZeroPermEquiv d (k, τ) j)))).prod) =
      u ^ k.1 * UniversalEnvelopingAlgebra.ι R (b a) * u ^ (d - k.1) := by
    intro k τ
    let πk := Equiv.Perm.decomposeFin.symm (k, (1 : Equiv.Perm (Fin d)))
    have hπk0 : πk.symm k = 0 := by
      rw [Equiv.symm_apply_eq]
      exact (Equiv.Perm.decomposeFin_symm_apply_zero k (1 : Equiv.Perm (Fin d))).symm
    have hne : ∀ {j : Fin (d + 1)}, j ≠ k → πk.symm j ≠ 0 := by
      intro j hj h0
      apply hj
      have := congrArg πk h0
      rw [Equiv.apply_symm_apply, ← hπk0, Equiv.apply_symm_apply] at this
      exact this
    let q : {j : Fin (d + 1) // j ≠ k} → Fin d :=
      fun j ↦ (πk.symm j.1).pred (hne j.2)
    have hq_inj : Function.Injective q := by
      intro x y hxy
      have h1 : Fin.succ (q x) = Fin.succ (q y) := congrArg Fin.succ hxy
      simp only [q, Fin.succ_pred] at h1
      exact Subtype.ext (πk.symm.injective h1)
    let eSide : Fin k.1 ⊕ Fin (d - k.1) → Fin d :=
      Sum.elim (fun i ↦ q ⟨⟨i.1, by omega⟩, Fin.ne_of_lt i.isLt⟩)
        (fun i ↦ q ⟨⟨k.1 + 1 + i.1, by omega⟩, Fin.ne_of_gt (by simp [Fin.lt_def]; omega)⟩)
    have heSide_inj : Function.Injective eSide := by
      intro x y hxy
      rcases x with i | i <;> rcases y with j | j
      · have := hq_inj hxy
        exact congrArg Sum.inl (Fin.ext (by simpa using congrArg (fun z : {m // _} ↦ z.1.1) this))
      · have h := congrArg (fun z : {m // _} ↦ z.1.1) (hq_inj hxy)
        dsimp at h; omega
      · have h := congrArg (fun z : {m // _} ↦ z.1.1) (hq_inj hxy)
        dsimp at h; omega
      · have := hq_inj hxy
        exact congrArg Sum.inr (Fin.ext (by simpa using congrArg (fun z : {m // _} ↦ z.1.1) this))
    let eIdx : Fin k.1 ⊕ Fin (d - k.1) ≃ Fin d :=
      Equiv.ofBijective eSide ((Fintype.bijective_iff_injective_and_card eSide).mpr
        ⟨heSide_inj, by simp; omega⟩)
    let eFun : (Fin d → ↥s) ≃ (Fin k.1 → ↥s) × (Fin (d - k.1) → ↥s) :=
      { toFun := fun f ↦ (fun i ↦ f (τ (eIdx (Sum.inl i))), fun i ↦ f (τ (eIdx (Sum.inr i))))
        invFun := fun p j ↦ Sum.elim p.1 p.2 (eIdx.symm (τ.symm j))
        left_inv := fun f ↦ funext fun j ↦ by
          dsimp only
          have hsub : ∀ x : Fin k.1 ⊕ Fin (d - k.1),
              Sum.elim (fun i ↦ f (τ (eIdx (Sum.inl i))))
                (fun i ↦ f (τ (eIdx (Sum.inr i)))) x = f (τ (eIdx x)) := by
            rintro (i | i) <;> rfl
          rw [hsub, eIdx.apply_symm_apply, τ.apply_symm_apply]
        right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp) }
    rw [Fintype.sum_equiv eFun _ (fun p ↦
        ((∏ i : Fin k.1, t (p.1 i).1) * (∏ i : Fin (d - k.1), t (p.2 i).1)) •
          ((List.ofFn fun i : Fin k.1 ↦
              UniversalEnvelopingAlgebra.ι R (b (p.1 i).1)).prod *
            UniversalEnvelopingAlgebra.ι R (b a) *
            (List.ofFn fun i : Fin (d - k.1) ↦
              UniversalEnvelopingAlgebra.ι R (b (p.2 i).1)).prod))
      (fun f ↦ by
        have hprodT : (∏ j : Fin d, t (f j).1) =
            (∏ i : Fin k.1, t (f (τ (eIdx (Sum.inl i)))).1) *
              (∏ i : Fin (d - k.1), t (f (τ (eIdx (Sum.inr i)))).1) := by
          rw [← Fintype.prod_sum_type (fun x ↦ t (f (τ (eIdx x))).1)]
          exact (Fintype.prod_equiv (eIdx.trans τ) (fun x ↦ t (f (τ (eIdx x))).1)
            (fun j ↦ t (f j).1) fun _ ↦ rfl).symm
        rw [hprodT]
        congr 1
        rw [prod_list_ofFn_split k]
        have hkMid : gFun f (insZeroPermEquiv d (k, τ) k) = a := by
          simp [gFun, insZeroPermEquiv_apply, liftZeroPerm,
            Equiv.Perm.decomposeFin_symm_apply_zero]
        have hL : (List.ofFn fun i : Fin k.1 ↦ UniversalEnvelopingAlgebra.ι R (b
            (gFun f (insZeroPermEquiv d (k, τ) ⟨i.1, by omega⟩)))).prod =
            (List.ofFn fun i : Fin k.1 ↦
              UniversalEnvelopingAlgebra.ι R (b (f (τ (eIdx (Sum.inl i)))).1)).prod := by
          apply congrArg List.prod
          apply congrArg List.ofFn
          funext i
          congr 2
          have hj := insZeroPermEquiv_apply k τ ⟨i.1, by omega⟩
          have hsuc : πk.symm ⟨i.1, by omega⟩ = (eIdx (Sum.inl i)).succ := by
            simp [eIdx, eSide, q, Fin.succ_pred]
          rw [hj, hsuc]
          simp [gFun, liftZeroPerm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
        have hR : (List.ofFn fun i : Fin (d - k.1) ↦ UniversalEnvelopingAlgebra.ι R (b
            (gFun f (insZeroPermEquiv d (k, τ) ⟨k.1 + 1 + i.1, by omega⟩)))).prod =
            (List.ofFn fun i : Fin (d - k.1) ↦
              UniversalEnvelopingAlgebra.ι R (b (f (τ (eIdx (Sum.inr i)))).1)).prod := by
          apply congrArg List.prod
          apply congrArg List.ofFn
          funext i
          congr 2
          have hj := insZeroPermEquiv_apply k τ ⟨k.1 + 1 + i.1, by omega⟩
          have hsuc : πk.symm ⟨k.1 + 1 + i.1, by omega⟩ = (eIdx (Sum.inr i)).succ := by
            simp [eIdx, eSide, q, Fin.succ_pred]
          rw [hj, hsuc]
          simp [gFun, liftZeroPerm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
        rw [hkMid, hL, hR]
        rfl)]
    rw [Fintype.sum_prod_type]
    have hsplitProd : ∀ (p₁ : Fin k.1 → ↥s) (p₂ : Fin (d - k.1) → ↥s),
        ((∏ i : Fin k.1, t (p₁ i).1) * (∏ i : Fin (d - k.1), t (p₂ i).1)) •
          ((List.ofFn fun i : Fin k.1 ↦ UniversalEnvelopingAlgebra.ι R (b (p₁ i).1)).prod *
            UniversalEnvelopingAlgebra.ι R (b a) *
            (List.ofFn fun i : Fin (d - k.1) ↦ UniversalEnvelopingAlgebra.ι R (b (p₂ i).1)).prod) =
        ((∏ i : Fin k.1, t (p₁ i).1) •
            (List.ofFn fun i : Fin k.1 ↦ UniversalEnvelopingAlgebra.ι R (b (p₁ i).1)).prod) *
          UniversalEnvelopingAlgebra.ι R (b a) *
          ((∏ i : Fin (d - k.1), t (p₂ i).1) •
            (List.ofFn fun i : Fin (d - k.1) ↦
              UniversalEnvelopingAlgebra.ι R (b (p₂ i).1)).prod) := by
      intro p₁ p₂
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
        mul_comm (∏ i : Fin (d - k.1), t (p₂ i).1)]
    simp_rw [hsplitProd, ← Finset.mul_sum, mul_assoc, ← Finset.sum_mul, ← mul_assoc]
    have huL : (∑ p₁ : Fin k.1 → ↥s, (∏ i : Fin k.1, t (p₁ i).1) •
        (List.ofFn fun i : Fin k.1 ↦ UniversalEnvelopingAlgebra.ι R (b (p₁ i).1)).prod) =
        u ^ k.1 := by
      rw [sum_pi_smul_list_prod_eq_pow (fun i : ↥s ↦ t i.1)
        (fun i : ↥s ↦ UniversalEnvelopingAlgebra.ι R (b i.1)) k.1,
        Finset.sum_coe_sort s (fun i ↦ t i • UniversalEnvelopingAlgebra.ι R (b i))]
    have huR : (∑ p₂ : Fin (d - k.1) → ↥s, (∏ i : Fin (d - k.1), t (p₂ i).1) •
        (List.ofFn fun i : Fin (d - k.1) ↦ UniversalEnvelopingAlgebra.ι R (b (p₂ i).1)).prod) =
        u ^ (d - k.1) := by
      rw [sum_pi_smul_list_prod_eq_pow (fun i : ↥s ↦ t i.1)
        (fun i : ↥s ↦ UniversalEnvelopingAlgebra.ι R (b i.1)) (d - k.1),
        Finset.sum_coe_sort s (fun i ↦ t i • UniversalEnvelopingAlgebra.ι R (b i))]
    rw [huL, huR]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul,
    ← map_mul]
  have hfrac : (((d + 1).factorial : ℚ)⁻¹ * (d.factorial : ℚ)) = ((d + 1 : ℚ)⁻¹) := by
    rw [Nat.factorial_succ]
    have hd : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    push_cast
    field_simp [hd, hd1]
  rw [hfrac, Fin.sum_univ_eq_sum_range (fun j ↦ u ^ j * UniversalEnvelopingAlgebra.ι R (b a) *
    u ^ (d - j))]
  conv_rhs =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ u ^ i * UniversalEnvelopingAlgebra.ι R (b a) * u ^ j) d]

/-- Finite-index degree-one shifted linear-power symmetrization formula. -/
theorem symmetrizationLinearMap_X_mul_pow_linear [Fintype ι] (a : ι) (t : ι → R) (d : ℕ) :
    let u := ∑ i : ι, t i • UniversalEnvelopingAlgebra.ι R (b i)
    symmetrizationLinearMap b (X a * (∑ i : ι, t i • X i) ^ d) =
      algebraMap ℚ R ((d + 1 : ℚ)⁻¹) •
        ∑ k ∈ Finset.antidiagonal d, u ^ k.1 * UniversalEnvelopingAlgebra.ι R (b a) * u ^ k.2 := by
  simpa using symmetrizationLinearMap_X_mul_sum_smul_X_pow b a Finset.univ t d

private lemma finsupp_degree_eq_zero_iff (n : ι →₀ ℕ) : Finsupp.degree n = 0 ↔ n = 0 := by
  constructor
  · intro h
    rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at h
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact Finsupp.mem_support_iff.mp hi (h i hi)
  · rintro rfl
    simp

private lemma symmetrizationLinearMap_monomial_sub_pbwBasis_mem [LinearOrder ι] (n : ι →₀ ℕ) :
    symmetrizationLinearMap b (monomial n 1) - b.pbwBasis n ∈
      pbwFiltrationPrevious R L (Finsupp.degree n) := by
  let w := n.toMultiset.sort (· ≤ ·)
  have hlen : w.length = Finsupp.degree n := by
    simp only [w, Multiset.length_sort, Finsupp.card_toMultiset, Finsupp.degree_apply]
    rfl
  have hinv : (w.length.factorial : ℚ)⁻¹ * (w.length.factorial : ℚ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w.length))
  have hsum1 : (algebraMap ℚ R (w.length.factorial : ℚ)⁻¹ • ∑ _σ : Equiv.Perm (Fin w.length),
      pbwMonomial R L (⇑b) w) = b.pbwBasis n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
      hinv, map_one, one_smul, b.pbwBasis_apply n]
  rw [← hlen]
  rw [symmetrizationLinearMap_monomial, ← hsum1, ← smul_sub, ← Finset.sum_sub_distrib]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  have hperm : (List.ofFn fun j : Fin w.length ↦ w[(σ j).1]'(σ j).2).Perm w := by
    have hp := list_ofFn_perm_self (fun j : Fin w.length ↦ w[j.1]'j.2) σ
    simpa [List.ofFn_getElem] using hp
  have hmem := pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm R L (⇑b) hperm
  rw [pbwMonomial_def, pbwMonomial_def, List.map_ofFn, List.map_ofFn, List.length_ofFn,
    ← pbwMonomial_def] at hmem
  exact hmem

omit [Algebra ℚ R] in
private lemma pbwEquiv_pbwBasis_repr_coeff [LinearOrder ι]
    (x : UniversalEnvelopingAlgebra R L) (m : ι →₀ ℕ) :
    (b.pbwEquiv x).coeff m = b.pbwBasis.repr x m := by
  conv_lhs => rw [← b.pbwBasis.linearCombination_repr x, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, map_sum, MvPolynomial.coeff_sum]
  simp only [map_smul, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hm).symm

private lemma pbwEquiv_symm_diff_deg_lt [LinearOrder ι] (n : ι →₀ ℕ) :
    ∀ m ∈ (b.pbwEquiv (symmetrizationLinearMap b (monomial n 1)) - monomial n 1).support,
      Finsupp.degree m < Finsupp.degree n := by
  intro m hm
  have hsub : b.pbwEquiv (symmetrizationLinearMap b (monomial n 1)) - monomial n 1 =
      b.pbwEquiv (symmetrizationLinearMap b (monomial n 1) - b.pbwBasis n) := by
    rw [map_sub, Module.Basis.pbwEquiv_apply b (b.pbwBasis n), Module.Basis.pbwEval_pbwBasis]
  rw [hsub, MvPolynomial.mem_support_iff, pbwEquiv_pbwBasis_repr_coeff] at hm
  have hmem := symmetrizationLinearMap_monomial_sub_pbwBasis_mem b n
  cases hd : Finsupp.degree n with
  | zero =>
    have hn0 : n = 0 := (finsupp_degree_eq_zero_iff n).mp hd
    subst hn0
    have hzero : symmetrizationLinearMap b (monomial 0 1) - b.pbwBasis 0 = 0 := by
      have hm0 : (monomial (0 : ι →₀ ℕ) (1 : R) : MvPolynomial ι R) = 1 := rfl
      rw [hm0, symmetrizationLinearMap_one, b.pbwBasis_zero, sub_self]
    rw [hzero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hm
    exact absurd rfl hm
  | succ k =>
    rw [hd, pbwFiltrationPrevious_succ] at hmem
    have hle := (b.mem_pbwFiltration_iff_pbwBasis_repr).mp hmem m (Finsupp.mem_support_iff.mpr hm)
    omega

/-- **PBW symmetrization bijectivity** (universe-polymorphic): for any Lie algebra `L` with basis
`b` over a commutative `ℚ`-algebra `R`, `symmetrizationLinearMap b` is bijective. -/
theorem symmetrizationLinearMap_bijective :
    Function.Bijective (symmetrizationLinearMap b) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let F : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
    b.pbwEquiv.toLinearMap.comp (symmetrizationLinearMap b)
  have hF_diff : ∀ n : ι →₀ ℕ, ∀ m ∈ (F (monomial n 1) - monomial n 1).support,
      Finsupp.degree m < Finsupp.degree n := fun n ↦ pbwEquiv_symm_diff_deg_lt b n
  have hF_coeff_self : ∀ n : ι →₀ ℕ, (F (monomial n 1)).coeff n = 1 := by
    intro n
    by_contra hne
    have hlt : Finsupp.degree n < Finsupp.degree n := by
      refine hF_diff n n ?_
      rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        MvPolynomial.coeff_monomial]
      simp [sub_ne_zero.mpr hne]
    exact lt_irrefl _ hlt
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
    obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup p.support hsupp Finsupp.degree
    have hp_sum : p = ∑ m ∈ p.support, p.coeff m • (monomial m 1 : MvPolynomial ι R) := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hcoeff : (F p).coeff n = p.coeff n := by
      conv_lhs => rw [hp_sum, map_sum]
      simp only [map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single n]
      · rw [hF_coeff_self n, mul_one]
      · intro m hm hmn
        have hm0 : (F (monomial m 1)).coeff n = 0 := by
          by_contra hc
          have hlt : Finsupp.degree n < Finsupp.degree m := hF_diff m n <| by
            rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
              MvPolynomial.coeff_monomial]
            simp [hmn, hc]
          have hle : Finsupp.degree m ≤ Finsupp.degree n := by
            rw [← hmax]
            exact Finset.le_sup hm
          omega
        rw [hm0, mul_zero]
      · intro hnot
        exact absurd hn hnot
    have h0 : (F p).coeff n = 0 := by
      rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [hcoeff] at h0
    exact (MvPolynomial.mem_support_iff.mp hn) h0
  have hmem_deg : ∀ d : ℕ, ∀ n : ι →₀ ℕ, Finsupp.degree n ≤ d →
      monomial n (1 : R) ∈ LinearMap.range F := by
    intro d
    induction d with
    | zero =>
      intro n hn
      have hn0 : n = 0 := (finsupp_degree_eq_zero_iff n).mp (Nat.le_zero.mp hn)
      subst hn0
      refine ⟨1, ?_⟩
      change b.pbwEquiv (symmetrizationLinearMap b 1) = monomial 0 1
      rw [symmetrizationLinearMap_one, ← b.pbwBasis_zero, Module.Basis.pbwEquiv_apply,
        Module.Basis.pbwEval_pbwBasis]
    | succ d ih =>
      intro n hn
      let r : MvPolynomial ι R := monomial n 1 - F (monomial n 1)
      have hr_mem : r ∈ LinearMap.range F := by
        have hr_sum : r = ∑ m ∈ r.support, r.coeff m • (monomial m 1 : MvPolynomial ι R) := by
          conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff r]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hr_sum]
        refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (ih m ?_)
        have hm' : m ∈ (F (monomial n 1) - monomial n 1).support := by
          rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
          rw [MvPolynomial.mem_support_iff] at hm
          change (monomial n 1 - F (monomial n 1)).coeff m ≠ 0 at hm
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hm
          exact sub_ne_zero.mpr (ne_comm.mp (sub_ne_zero.mp hm))
        have hlt := hF_diff n m hm'
        omega
      have heq : monomial n (1 : R) = F (monomial n 1) + r := by simp [r]
      rw [heq]
      exact Submodule.add_mem _ ⟨monomial n 1, rfl⟩ hr_mem
  have hF_surj : Function.Surjective F := by
    intro q
    have hq_sum : q = ∑ m ∈ q.support, q.coeff m • (monomial m 1 : MvPolynomial ι R) := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hq_mem : q ∈ LinearMap.range F := by
      rw [hq_sum]
      exact Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ (hmem_deg (Finsupp.degree m) m le_rfl)
    exact hq_mem
  have hcomp : symmetrizationLinearMap b = b.pbwEquiv.symm.toLinearMap.comp F := by
    ext x
    simp [F]
  rw [hcomp]
  exact b.pbwEquiv.symm.bijective.comp ⟨hF_inj, hF_surj⟩

/-- **PBW symmetrization equivalence** (universe-polymorphic): for any Lie algebra `L` with basis
`b` over a commutative `ℚ`-algebra `R`, symmetrization defines an `R`-linear isomorphism
`MvPolynomial ι R ≃ₗ[R] UniversalEnvelopingAlgebra R L`. -/
noncomputable def symmetrizationEquiv :
    MvPolynomial ι R ≃ₗ[R] UniversalEnvelopingAlgebra R L :=
  LinearEquiv.ofBijective (symmetrizationLinearMap b) (symmetrizationLinearMap_bijective b)

/-- Definitional characterization of `symmetrizationEquiv`. -/
theorem symmetrizationEquiv_def :
    symmetrizationEquiv b =
      LinearEquiv.ofBijective (symmetrizationLinearMap b) (symmetrizationLinearMap_bijective b) :=
  (rfl)

@[simp]
theorem symmetrizationEquiv_apply (p : MvPolynomial ι R) :
    symmetrizationEquiv b p = symmetrizationLinearMap b p :=
  (rfl)

@[simp]
theorem symmetrizationEquiv_symm_apply (p : MvPolynomial ι R) :
    (symmetrizationEquiv b).symm (symmetrizationLinearMap b p) = p :=
  (symmetrizationEquiv b).symm_apply_apply p

@[simp]
theorem symmetrizationLinearMap_symmetrizationEquiv_symm
    (x : UniversalEnvelopingAlgebra R L) :
    symmetrizationLinearMap b ((symmetrizationEquiv b).symm x) = x :=
  (symmetrizationEquiv b).apply_symm_apply x

end Symmetrization

end UniversalEnvelopingAlgebra

end
