module

public import PaperLib.RingTheory.Localization.PrimeInt
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.FormalGroup.Rescale.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Factorization
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.FormalGroup.Rescale.Hom
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import Mathlib.Algebra.Polynomial.Basic

/-!
# Multiplicative $[m]$-Series, Prime-Power Binomial Valuations, and Cyclotomic Factorizations

Reusable arithmetic and formal-group-law infrastructure built on `TauCeti`'s rescaled formal group
laws, `TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow`, and
`PaperLib.RingTheory.Localization.PrimeInt`:

1. **Rescaled multiplicative $[m]$-series and sign involutions (`FormalGroup`)**: exact
   coefficients and finite-sum expansion of $[m]_{\mathbb{G}_m^s}(X)$, sign isomorphism
   `FormalGroup.negRescaleIso` ($F^{-s} \simeq F^s$), and `Polynomial.aeval (-X)`.
2. **Prime-power binomial $p$-adic valuations and congruences (`Nat`)**: explicit-`hp : p.Prime`
   Kummer valuation `Nat.padicValNat_choose_prime_pow_eq` (complementing
   `PaperLib.NumberTheory.NewtonPolygon.CyclotomicExponential`'s
   `Nat.padicValNat_choose_prime_pow`), prime-power divisibility, $p$-coprime quotient
   factorization, alternating `ZMod p` congruence, and $\binom{p^n}{p^r} / p^{n - r} \equiv 1
   \pmod{p}$.
3. **Shifted binomial and cyclotomic polynomials (`Polynomial`)**: `Polynomial.shiftedBinomPoly`,
   `Polynomial.shiftedCycloPoly`, telescopic factorization, identification with
   `(cyclotomic (p ^ m) ℤ).comp (X + 1)`, and explicit Eisenstein remainder
   `Polynomial.shiftedCycloRestPoly`.
4. **Unit factorizations in prime localizations (`IsLocalization.AtPrime`)**:
   `IsLocalization.AtPrime.chooseUnit`, invertibility in any localization $R_0$ of $\mathbb{Z}$ at
   $(p)$, semiring factorization, ideal/associatedness identities, congruence modulo $p$, and
   `toZModPowRingHom` evaluation, with concrete nontrivial witnesses.

## Main declarations

* `FormalGroup.coeff_nsmulSeries_rescale_𝔾ₘ`, `FormalGroup.nsmulSeries_rescale_𝔾ₘ_eq_sum`,
  `FormalGroup.negRescaleIso`, `FormalGroup.map_aeval_neg_X_rescale_𝔾ₘ`,
  `FormalGroup.aeval_neg_X_coeff_nsmulSeries_rescale_𝔾ₘ`.
* `Nat.padicValNat_choose_prime_pow_eq`, `Nat.prime_pow_dvd_choose_prime_pow_iff`,
  `Nat.choose_prime_pow_eq_mul_pow`, `Nat.not_prime_dvd_choose_prime_pow_div`,
  `Nat.choose_prime_pow_sub_one_zmod`, `Nat.choose_prime_pow_prime_pow_div_modEq`.
* `Polynomial.shiftedBinomPoly`, `Polynomial.shiftedCycloPoly`, `Polynomial.shiftedCycloRestPoly`,
  `Polynomial.X_mul_shiftedBinomPoly`, `Polynomial.shiftedBinomPoly_eq_prod_shiftedCycloPoly`,
  `Polynomial.shiftedCycloPoly_eq_prime_mul_rest_add_X_pow`.
* `IsLocalization.AtPrime.chooseUnit`, `IsLocalization.AtPrime.isUnit_chooseUnit`,
  `IsLocalization.AtPrime.natCast_choose_prime_pow_eq`,
  `IsLocalization.AtPrime.prime_dvd_chooseUnit_prime_pow_sub_one`,
  `IsLocalization.AtPrime.toZModPowRingHom_chooseUnit_prime_pow`.
-/

@[expose] public section

/-! ### Section 1: Rescaled multiplicative formal group law $[m]$-series and sign isomorphism -/

section RescaledMultiplicative
namespace FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]

/-- On $\mathbb{G}_m^s(X, Y) = X + Y + s X Y$, $[m + 1](X) = [m](X) + X + s [m](X) X$. -/
theorem nsmulSeries_rescale_𝔾ₘ_succ (s : R) (m : ℕ) :
    ((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries (m + 1) =
      ((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m + PowerSeries.X +
        s • (((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m * PowerSeries.X) := by
  have ha := ((𝔾ₘ : FormalGroup R).rescale s).hasSubst_nsmulSeries_X m
  rw [nsmulSeries_succ, rescale_𝔾ₘ_toPowerSeries, subst_add ha, subst_add ha, subst_smul ha,
    subst_mul ha, subst_X ha, subst_X ha]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The constant coefficient of $[m]_{\mathbb{G}_m^s}(X)$ vanishes. -/
theorem coeff_zero_nsmulSeries_rescale_𝔾ₘ (s : R) (m : ℕ) :
    PowerSeries.coeff 0 (((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_nsmulSeries]

/-- Over any commutative ring $R$, $[X^{j + 1}][m]_{\mathbb{G}_m^s}(X) = s^j \binom{m}{j + 1}$. -/
theorem coeff_nsmulSeries_rescale_𝔾ₘ (s : R) (m j : ℕ) :
    PowerSeries.coeff (j + 1) (((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m) =
      s ^ j * (m.choose (j + 1) : R) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [nsmulSeries_rescale_𝔾ₘ_succ, map_add, map_add, PowerSeries.coeff_smul, smul_eq_mul]
    cases j with
    | zero =>
      have hmul : PowerSeries.coeff 1
          (((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m * PowerSeries.X) = 0 := by
        rw [PowerSeries.coeff_succ_mul_X, coeff_zero_nsmulSeries_rescale_𝔾ₘ]
      have hih := ih 0; simp only [pow_zero, one_mul] at hih
      simp [hih, hmul, Nat.choose_one_right]
    | succ j =>
      rw [ih (j + 1), show PowerSeries.coeff (j + 2) (PowerSeries.X : PowerSeries R) = 0 by
        simp [PowerSeries.coeff_X], _root_.add_zero, PowerSeries.coeff_succ_mul_X (j + 1), ih j,
        Nat.choose_succ_succ m (j + 1), Nat.cast_add]; ring

/-- For $m \le j$, the degree-$(j + 1)$ coefficient of $[m]_{\mathbb{G}_m^s}(X)$ vanishes. -/
theorem coeff_nsmulSeries_rescale_𝔾ₘ_eq_zero (s : R) {m j : ℕ} (h : m ≤ j) :
    PowerSeries.coeff (j + 1) (((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m) = 0 := by
  rw [coeff_nsmulSeries_rescale_𝔾ₘ, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Explicit finite-sum expansion of $[m]_{\mathbb{G}_m^s}(X)$ over any commutative ring $R$. -/
theorem nsmulSeries_rescale_𝔾ₘ_eq_sum (s : R) (m : ℕ) :
    ((𝔾ₘ : FormalGroup R).rescale s).nsmulSeries m =
      ∑ j ∈ Finset.range m, (s ^ j * (m.choose (j + 1) : R)) • PowerSeries.X ^ (j + 1) := by
  ext n; rw [map_sum]
  cases n with
  | zero =>
    rw [coeff_zero_nsmulSeries_rescale_𝔾ₘ]
    exact (Finset.sum_eq_zero fun _ _ ↦ by simp [PowerSeries.coeff_X_pow]).symm
  | succ j =>
    rw [coeff_nsmulSeries_rescale_𝔾ₘ]; symm
    by_cases hjm : j < m
    · rw [Finset.sum_eq_single j]
      · simp [PowerSeries.coeff_X_pow]
      · intro k _ hkj; simp [PowerSeries.coeff_X_pow, hkj.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hjm) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hne : j ≠ k := by omega
        simp [PowerSeries.coeff_X_pow, hne]

/-- The degree-$(j + 1)$ coefficient of $[m]_{\mathbb{G}_m}(X)$ is $\binom{m}{j + 1}$. -/
theorem coeff_nsmulSeries_𝔾ₘ (m j : ℕ) :
    PowerSeries.coeff (j + 1) ((𝔾ₘ : FormalGroup R).nsmulSeries m) = (m.choose (j + 1) : R) := by
  simpa only [rescale_one, one_pow, one_mul] using coeff_nsmulSeries_rescale_𝔾ₘ (R := R) 1 m j

/-- At $s = -v$, $[X^{j + 1}][m]_{\mathbb{G}_m^{-v}}(X) = (-1)^j v^j \binom{m}{j + 1}$. -/
theorem coeff_nsmulSeries_rescale_𝔾ₘ_neg (v : R) (m j : ℕ) :
    PowerSeries.coeff (j + 1) (((𝔾ₘ : FormalGroup R).rescale (-v)).nsmulSeries m) =
      (-1 : R) ^ j * v ^ j * (m.choose (j + 1) : R) := by
  rw [coeff_nsmulSeries_rescale_𝔾ₘ, neg_eq_neg_one_mul, mul_pow]

/-- Transporting `F.rescale s` along the sign homothety $X \mapsto -X$ yields `F.rescale (-s)`. -/
theorem homothety_neg_one_smul_rescale (F : FormalGroup R) (s : R) :
    TauCeti.FormalCoordinate.homothety (-1 : Rˣ) • (F.rescale s) = F.rescale (-s) := by
  rw [homothety_smul, rescale_rescale,
    show ((-1 : Rˣ)⁻¹ : Rˣ) = (-1 : Rˣ) by ext; simp, Units.val_neg, Units.val_one, mul_neg_one]

/-- Canonical sign isomorphism `F.rescale (-s) ≃ F.rescale s` given in both directions by $-X$. -/
noncomputable def negRescaleIso (F : FormalGroup R) (s : R) :
    TauCeti.FormalGroupIso (F.rescale (-s)) (F.rescale s) := by
  have h1 : (F.rescale s).rescale (-1) = F.rescale (-s) := by rw [rescale_rescale, mul_neg_one]
  have h2 : (F.rescale (-s)).rescale (-1) = F.rescale s := by
    rw [rescale_rescale, mul_neg_one, neg_neg]
  have h0 : PowerSeries.constantCoeff (-(PowerSeries.X : PowerSeries R)) = 0 := by
    rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]
  let f : TauCeti.FormalGroupHom (F.rescale (-s)) (F.rescale s) :=
    ⟨-PowerSeries.X, h0, by
      have hf := ((F.rescale s).rescaleHom (-1)).hom
      rwa [rescaleHom_toPowerSeries, neg_one_smul, h1] at hf⟩
  let g : TauCeti.FormalGroupHom (F.rescale s) (F.rescale (-s)) :=
    ⟨-PowerSeries.X, h0, by
      have hg := ((F.rescale (-s)).rescaleHom (-1)).hom
      rwa [rescaleHom_toPowerSeries, neg_one_smul, h2] at hg⟩
  have hsubst : PowerSeries.subst (-(PowerSeries.X : PowerSeries R))
      (-(PowerSeries.X : PowerSeries R)) = PowerSeries.X := by
    have hs : PowerSeries.HasSubst (-(PowerSeries.X : PowerSeries R)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero
        (by rw [map_neg, PowerSeries.X, constantCoeff_X, neg_zero])
    conv_lhs => arg 2; rw [← neg_one_smul R PowerSeries.X]
    rw [PowerSeries.subst_smul hs, PowerSeries.subst_X hs, neg_one_smul, neg_neg]
  exact TauCeti.FormalGroupIso.ofSubstEqX f g hsubst hsubst

/-- The forward series of `negRescaleIso F s` is `-X`. -/
@[simp] theorem negRescaleIso_toHom_toPowerSeries (F : FormalGroup R) (s : R) :
    (negRescaleIso F s).toHom.toPowerSeries = -PowerSeries.X := by
  rw [negRescaleIso, TauCeti.FormalGroupIso.ofSubstEqX_toHom]

/-- The inverse series of `negRescaleIso F s` is `-X`. -/
@[simp] theorem negRescaleIso_invHom_toPowerSeries (F : FormalGroup R) (s : R) :
    (negRescaleIso F s).invHom.toPowerSeries = -PowerSeries.X := by
  rw [negRescaleIso, TauCeti.FormalGroupIso.ofSubstEqX_invHom]

/-- The linear coefficient of `negRescaleIso F s` is `-1`. -/
theorem coeff_one_negRescaleIso (F : FormalGroup R) (s : R) :
    PowerSeries.coeff 1 (negRescaleIso F s).toHom.toPowerSeries = -1 := by simp

/-- Base-changing $\mathbb{G}_m^{-X}$ over $R[X]$ along $X \mapsto -X$ yields $\mathbb{G}_m^X$. -/
theorem map_aeval_neg_X_rescale_𝔾ₘ :
    ((𝔾ₘ : FormalGroup (Polynomial R)).rescale (-Polynomial.X)).map
        (Polynomial.aeval (-Polynomial.X : Polynomial R)).toRingHom =
      (𝔾ₘ : FormalGroup (Polynomial R)).rescale Polynomial.X := by
  rw [map_rescale, map_𝔾ₘ]; simp

/-- Base-changing $[m]_{\mathbb{G}_m^{-X}}$ along $X \mapsto -X$ yields $[m]_{\mathbb{G}_m^X}$. -/
theorem map_aeval_neg_X_nsmulSeries_rescale_𝔾ₘ (m : ℕ) :
    (((𝔾ₘ : FormalGroup (Polynomial R)).rescale (-Polynomial.X)).nsmulSeries m).map
        (Polynomial.aeval (-Polynomial.X : Polynomial R)).toRingHom =
      ((𝔾ₘ : FormalGroup (Polynomial R)).rescale Polynomial.X).nsmulSeries m := by
  rw [FormalGroup.map_nsmulSeries, map_aeval_neg_X_rescale_𝔾ₘ]

/-- `Polynomial.aeval (-X)` sends $[m]_{\mathbb{G}_m^{-X}}$ coeffs to $[m]_{\mathbb{G}_m^X}$. -/
theorem aeval_neg_X_coeff_nsmulSeries_rescale_𝔾ₘ (m j : ℕ) :
    Polynomial.aeval (-Polynomial.X : Polynomial R)
        (PowerSeries.coeff (j + 1)
          (((𝔾ₘ : FormalGroup (Polynomial R)).rescale (-Polynomial.X)).nsmulSeries m)) =
      PowerSeries.coeff (j + 1)
        (((𝔾ₘ : FormalGroup (Polynomial R)).rescale Polynomial.X).nsmulSeries m) := by
  rw [coeff_nsmulSeries_rescale_𝔾ₘ, coeff_nsmulSeries_rescale_𝔾ₘ, map_mul, map_pow, map_neg,
    Polynomial.aeval_X, neg_neg, map_natCast]

/-- Equivalently, `Polynomial.aeval (-X)` scales $[X^{j + 1}][m]_{\mathbb{G}_m^X}$ by $(-1)^j$. -/
theorem aeval_neg_X_coeff_nsmulSeries_rescale_𝔾ₘ_pos (m j : ℕ) :
    Polynomial.aeval (-Polynomial.X : Polynomial R)
        (PowerSeries.coeff (j + 1)
          (((𝔾ₘ : FormalGroup (Polynomial R)).rescale Polynomial.X).nsmulSeries m)) =
      (-1 : Polynomial R) ^ j *
        PowerSeries.coeff (j + 1)
          (((𝔾ₘ : FormalGroup (Polynomial R)).rescale Polynomial.X).nsmulSeries m) := by
  rw [coeff_nsmulSeries_rescale_𝔾ₘ, map_mul, map_pow, Polynomial.aeval_X, map_natCast,
    neg_eq_neg_one_mul, mul_pow, mul_assoc]

/-- Nontrivial witness: over $\mathbb{Z}[X]$, $-X \ne X$ in degree $2$ of $[2]$. -/
theorem coeff_nsmulSeries_rescale_neg_two_ne_pos :
    PowerSeries.coeff 2
        (((𝔾ₘ : FormalGroup (Polynomial ℤ)).rescale (-Polynomial.X)).nsmulSeries 2) ≠
      PowerSeries.coeff 2
        (((𝔾ₘ : FormalGroup (Polynomial ℤ)).rescale Polynomial.X).nsmulSeries 2) := by
  rw [coeff_nsmulSeries_rescale_𝔾ₘ, coeff_nsmulSeries_rescale_𝔾ₘ]
  intro h; have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h; norm_num at h1

/-- Nontrivial witness: over $\mathbb{Z}$, `negRescaleIso 𝔾ₘ 1` is not a strict isomorphism. -/
theorem negRescaleIso_not_isStrict_int :
    ¬ (negRescaleIso (𝔾ₘ : FormalGroup ℤ) 1).IsStrict := by
  intro h
  have h1 : PowerSeries.coeff 1 (negRescaleIso (𝔾ₘ : FormalGroup ℤ) 1).toHom.toPowerSeries = 1 :=
    h.coeff_one
  rw [coeff_one_negRescaleIso] at h1; norm_num at h1

end FormalGroup
end RescaledMultiplicative

/-! ### Section 2: Prime-power binomial $p$-adic valuations and congruences -/

section PrimePowerBinomial

private lemma coeff_one_add_X_pow {R : Type*} [CommSemiring R] (m k : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ m).coeff k = (m.choose k : R) := by
  rw [add_comm (1 : Polynomial R) Polynomial.X, add_pow, Polynomial.finsetSum_coeff]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp [one_pow, Polynomial.coeff_X_pow]
    · intro b _ hbk; simp [one_pow, Polynomial.coeff_X_pow, hbk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have hb_lt : b < m + 1 := Finset.mem_range.mp hb
      have hne : k ≠ b := by omega
      simp [one_pow, Polynomial.coeff_X_pow, hne]

namespace Nat

/-- Additive Kummer valuation: $v_p\!\left(\binom{p^n}{j}\right) + v_p(j) = n$ for prime $p$. -/
theorem padicValNat_choose_prime_pow_add {p n j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    padicValNat p ((p ^ n).choose j) + padicValNat p j = n := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp]
  exact Nat.factorization_choose_prime_pow_add_factorization hp hjn (by omega)

/-- Explicit-`hp` Kummer formula: $v_p\!\left(\binom{p^n}{j}\right) = n - v_p(j)$. -/
theorem padicValNat_choose_prime_pow_eq {p n j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    padicValNat p ((p ^ n).choose j) = n - padicValNat p j := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_eq_factorization hp, Nat.multiplicity_eq_factorization hp]
  exact Nat.factorization_choose_prime_pow hp hjn (by omega)

/-- For any prime $p$ and $1 \le j \le p^n$, one has $v_p(j) \le n$. -/
theorem padicValNat_le_of_le_prime_pow {p n j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) : padicValNat p j ≤ n := by
  have h := padicValNat_choose_prime_pow_add hp hj1 hjn; omega

/-- Prime-power divisibility: $p^r \mid \binom{p^n}{j} \iff r \le n - v_p(j)$. -/
theorem prime_pow_dvd_choose_prime_pow_iff {p n j r : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    p ^ r ∣ (p ^ n).choose j ↔ r ≤ n - padicValNat p j := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hjn).ne',
    ← Nat.multiplicity_eq_factorization hp, ← Nat.padicValNat_def,
    padicValNat_choose_prime_pow_eq hp hj1 hjn]

/-- Factorization $\binom{p^n}{j} = (\binom{p^n}{j} / p^{n - v_p(j)}) \cdot p^{n - v_p(j)}$. -/
theorem choose_prime_pow_eq_mul_pow {p n j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    (p ^ n).choose j =
      ((p ^ n).choose j / p ^ (n - padicValNat p j)) * p ^ (n - padicValNat p j) :=
  (Nat.div_mul_cancel ((prime_pow_dvd_choose_prime_pow_iff hp hj1 hjn).mpr le_rfl)).symm

/-- For prime $p$ and $1 \le j \le p^n$, $p \nmid \binom{p^n}{j} / p^{n - v_p(j)}$. -/
theorem not_prime_dvd_choose_prime_pow_div {p n j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    ¬ p ∣ ((p ^ n).choose j / p ^ (n - padicValNat p j)) := by
  intro ⟨q, hq⟩
  have hmul : p ^ (n - padicValNat p j + 1) ∣ (p ^ n).choose j := ⟨q, by
    rw [choose_prime_pow_eq_mul_pow hp hj1 hjn, hq, pow_succ]; ring⟩
  have hle := (prime_pow_dvd_choose_prime_pow_iff hp hj1 hjn).mp hmul; omega

/-- For prime $p$ and $r \le n$, $\binom{p^n}{p^r} / p^{n - r} = \binom{p^n - 1}{p^r - 1}$. -/
theorem choose_prime_pow_prime_pow_div_eq_choose_pred {p n r : ℕ} (hp : p.Prime)
    (hrn : r ≤ n) :
    (p ^ n).choose (p ^ r) / p ^ (n - r) = (p ^ n - 1).choose (p ^ r - 1) := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hchoose : (p ^ n).choose (p ^ r) * p ^ r = p ^ n * (p ^ n - 1).choose (p ^ r - 1) := by
    have h := Nat.add_one_mul_choose_eq (p ^ n - 1) (p ^ r - 1)
    rw [Nat.sub_add_cancel (pow_pos hp.pos n), Nat.sub_add_cancel hpr_pos] at h; linarith
  have hpow : p ^ n = p ^ (n - r) * p ^ r := by rw [← pow_add, Nat.sub_add_cancel hrn]
  have hmul : (p ^ n).choose (p ^ r) = (p ^ n - 1).choose (p ^ r - 1) * p ^ (n - r) :=
    Nat.eq_of_mul_eq_mul_right hpr_pos (by rw [hchoose, hpow]; ring)
  rw [hmul, Nat.mul_div_cancel _ (pow_pos hp.pos (n - r))]

/-- In $\mathbb{Z}/p\mathbb{Z}$, for prime $p$ and $k < p^n$, $\binom{p^n - 1}{k} = (-1)^k$. -/
theorem choose_prime_pow_sub_one_zmod {p n k : ℕ} (hp : p.Prime) (hk : k < p ^ n) :
    (((p ^ n - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg : (-1 : ZMod p) ^ (p ^ n) = -1 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
    · exact Odd.neg_one_pow hodd.pow
  have hgeom : (1 + Polynomial.X : Polynomial (ZMod p)) *
      ∑ i ∈ Finset.range (p ^ n), (-Polynomial.X : Polynomial (ZMod p)) ^ i =
      1 + Polynomial.X ^ (p ^ n) := by
    have hg := geom_sum_mul_neg (-Polynomial.X : Polynomial (ZMod p)) (p ^ n)
    rw [mul_comm, show (1 - (-Polynomial.X : Polynomial (ZMod p))) = 1 + Polynomial.X by ring] at hg
    have hnp : (-1 : Polynomial (ZMod p)) ^ (p ^ n) = -1 := by
      rw [show (-1 : Polynomial (ZMod p)) = Polynomial.C (-1 : ZMod p) by simp, ← map_pow, hneg,
        map_neg, map_one]
    rw [hg, neg_eq_neg_one_mul, mul_pow, hnp]; ring
  have hfac : (1 + Polynomial.X : Polynomial (ZMod p)) *
      (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n - 1) =
      (1 + Polynomial.X : Polynomial (ZMod p)) *
        ∑ i ∈ Finset.range (p ^ n), (-Polynomial.X : Polynomial (ZMod p)) ^ i := by
    rw [show (1 + Polynomial.X : Polynomial (ZMod p)) *
        (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n - 1) =
        (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n) by
      rw [← _root_.pow_succ', Nat.sub_add_cancel (pow_pos hp.pos n)],
      add_pow_char_pow, one_pow, hgeom]
  have hne : (1 + Polynomial.X : Polynomial (ZMod p)) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff k) (mul_left_cancel₀ hne hfac)
  rw [coeff_one_add_X_pow] at hcoeff; refine hcoeff.trans ?_
  have hterm (b : ℕ) : ((-Polynomial.X : Polynomial (ZMod p)) ^ b).coeff k =
      if k = b then (-1 : ZMod p) ^ b else 0 := by
    rw [neg_eq_neg_one_mul, mul_pow,
      show (-1 : Polynomial (ZMod p)) ^ b = Polynomial.C ((-1 : ZMod p) ^ b) by simp,
      Polynomial.coeff_C_mul_X_pow]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp [hterm]
  · intro b _ hbk; simp [hterm, hbk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

/-- For prime $p$ and $r \le n$, $\binom{p^n}{p^r} / p^{n - r} \equiv 1 \pmod{p}$. -/
theorem choose_prime_pow_prime_pow_div_modEq {p n r : ℕ} (hp : p.Prime) (hrn : r ≤ n) :
    (p ^ n).choose (p ^ r) / p ^ (n - r) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [choose_prime_pow_prime_pow_div_eq_choose_pred hp hrn, ← ZMod.natCast_eq_natCast_iff]
  have hlt : p ^ r - 1 < p ^ n := by
    have h1 := Nat.pow_le_pow_right hp.pos hrn; have h2 := pow_pos hp.pos r; omega
  rw [choose_prime_pow_sub_one_zmod hp hlt, Nat.cast_one]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
  · obtain ⟨m, hm⟩ := hodd.pow (n := r); exact Even.neg_one_pow ⟨m, by omega⟩

/-- Concrete witness: $v_3\!\left(\binom{3^2}{6}\right) = 1 \ne 2$. -/
theorem padicValNat_choose_nine_six :
    padicValNat 3 ((3 ^ 2).choose 6) = 1 ∧ padicValNat 3 ((3 ^ 2).choose 6) ≠ 2 := by
  have h6 : padicValNat 3 6 = 1 := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization (by decide),
      show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self (by decide),
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have h := padicValNat_choose_prime_pow_eq (p := 3) (n := 2) (j := 6)
    (by decide) (by decide) (by decide)
  rw [h6] at h; exact ⟨h, by omega⟩

end Nat

end PrimePowerBinomial

/-! ### Section 3: Shifted binomial and cyclotomic polynomials over $\mathbb{Z}$ -/

section ShiftedPolynomials

namespace Polynomial

private lemma coeff_sum_range_smul_X_pow (N : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    (∑ j ∈ Finset.range N, (f j) • (X : Polynomial ℤ) ^ j).coeff k =
      if k < N then f k else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp [coeff_X_pow]
    · intro b _ hbk; simp [coeff_X_pow, hbk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · exact Finset.sum_eq_zero fun b hb ↦ by
      have hb_lt : b < N := Finset.mem_range.mp hb
      have hne : k ≠ b := by omega
      simp [coeff_X_pow, hne]

private lemma natDegree_one_add_X_pow_le (k : ℕ) :
    ((1 + X : Polynomial ℤ) ^ k).natDegree ≤ k := by
  have h1 : (1 + X : Polynomial ℤ).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C 1
  calc ((1 + X : Polynomial ℤ) ^ k).natDegree
      ≤ k * (1 + X : Polynomial ℤ).natDegree := natDegree_pow_le
    _ = k := by rw [h1, mul_one]

/-- Shifted binomial polynomial $B_{p, n}(X) = \sum_{t < p^n} \binom{p^n}{t + 1} X^t$. -/
noncomputable def shiftedBinomPoly (p n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (p ^ n), ((p ^ n).choose (t + 1) : ℤ) • X ^ t

/-- Defining formula for `shiftedBinomPoly`. -/
theorem shiftedBinomPoly_def (p n : ℕ) :
    shiftedBinomPoly p n =
      ∑ t ∈ Finset.range (p ^ n), ((p ^ n).choose (t + 1) : ℤ) • X ^ t := rfl

/-- The degree-$t$ coefficient of `shiftedBinomPoly p n` is $\binom{p^n}{t + 1}$ for all $t$. -/
@[simp] theorem coeff_shiftedBinomPoly (p n t : ℕ) :
    (shiftedBinomPoly p n).coeff t = ((p ^ n).choose (t + 1) : ℤ) := by
  rw [shiftedBinomPoly_def, coeff_sum_range_smul_X_pow]
  split_ifs with ht
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The constant coefficient of `shiftedBinomPoly p n` is $p^n$. -/
theorem coeff_zero_shiftedBinomPoly (p n : ℕ) :
    (shiftedBinomPoly p n).coeff 0 = (p ^ n : ℤ) := by simp

/-- At $n = 0$, `shiftedBinomPoly p 0 = 1`. -/
@[simp] theorem shiftedBinomPoly_zero (p : ℕ) : shiftedBinomPoly p 0 = 1 := by
  ext t; cases t with
  | zero => simp
  | succ t => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < t + 2), coeff_one]

/-- Fundamental identity $X \cdot B_{p, n}(X) = (1 + X)^{p^n} - 1$ in $\mathbb{Z}[X]$. -/
theorem X_mul_shiftedBinomPoly (p n : ℕ) :
    X * shiftedBinomPoly p n = (1 + X) ^ (p ^ n) - 1 := by
  ext k; cases k with
  | zero =>
    have h0 : ((1 + X : Polynomial ℤ) ^ (p ^ n)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow]
    simp [h0]
  | succ t =>
    rw [coeff_X_mul, coeff_shiftedBinomPoly, coeff_sub, coeff_one_add_X_pow]; simp [coeff_one]

/-- Over any commutative ring $R$, $[X^{t + 1}][p^n]_{\mathbb{G}_m^s}(X) = s^t ([X^t] B_{p, n})$. -/
theorem coeff_nsmulSeries_rescale_𝔾ₘ_prime_pow {R : Type*} [CommRing R] (s : R) (p n t : ℕ) :
    PowerSeries.coeff (t + 1)
        (((FormalGroup.𝔾ₘ : FormalGroup R).rescale s).nsmulSeries (p ^ n)) =
      s ^ t * (((shiftedBinomPoly p n).coeff t : ℤ) : R) := by
  rw [FormalGroup.coeff_nsmulSeries_rescale_𝔾ₘ, coeff_shiftedBinomPoly, Int.cast_natCast]

/-- Shifted cyclotomic polynomial: $1$ for $m = 0$, $\sum_{r < p} (1 + X)^{r p^{m - 1}}$ else. -/
noncomputable def shiftedCycloPoly (p m : ℕ) : Polynomial ℤ :=
  if m = 0 then 1 else ∑ r ∈ Finset.range p, (1 + X) ^ (r * p ^ (m - 1))

/-- Defining formula for `shiftedCycloPoly` at $m \ge 1$. -/
theorem shiftedCycloPoly_def {p m : ℕ} (hm : 1 ≤ m) :
    shiftedCycloPoly p m = ∑ r ∈ Finset.range p, (1 + X) ^ (r * p ^ (m - 1)) := by
  have : m ≠ 0 := by omega
  simp [shiftedCycloPoly, this]

/-- At $m = 0$, `shiftedCycloPoly p 0 = 1`. -/
@[simp] theorem shiftedCycloPoly_zero (p : ℕ) : shiftedCycloPoly p 0 = 1 := by
  simp [shiftedCycloPoly]

/-- Telescoping step identity: $B_{p, n + 1}(X) = B_{p, n}(X) \cdot \Phi_{p^{n + 1}}(1 + X)$. -/
theorem shiftedBinomPoly_succ (p n : ℕ) :
    shiftedBinomPoly p (n + 1) = shiftedBinomPoly p n * shiftedCycloPoly p (n + 1) := by
  apply Polynomial.isRegular_X.left; dsimp only
  rw [← mul_assoc, X_mul_shiftedBinomPoly, X_mul_shiftedBinomPoly,
    shiftedCycloPoly_def (Nat.succ_pos n)]
  set u : Polynomial ℤ := (1 + X) ^ (p ^ n)
  have hsum : ∑ r ∈ Finset.range p, (1 + X) ^ (r * p ^ (n + 1 - 1)) =
      ∑ r ∈ Finset.range p, u ^ r :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_sub_cancel, ← pow_mul, mul_comm]
  rw [hsum, mul_comm, geom_sum_mul u p]; simp only [u, ← pow_mul, pow_succ]

/-- At $m = 1$, `shiftedCycloPoly p 1 = shiftedBinomPoly p 1`. -/
theorem shiftedCycloPoly_one (p : ℕ) : shiftedCycloPoly p 1 = shiftedBinomPoly p 1 := by
  have h := shiftedBinomPoly_succ p 0; rw [shiftedBinomPoly_zero, one_mul] at h; exact h.symm

/-- Full telescopic product factorization $B_{p, n}(X) = \prod_{m = 1}^n \Phi_{p^m}(1 + X)$. -/
theorem shiftedBinomPoly_eq_prod_shiftedCycloPoly (p n : ℕ) :
    shiftedBinomPoly p n = ∏ m ∈ Finset.Icc 1 n, shiftedCycloPoly p m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [shiftedBinomPoly_succ, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Divisibility monotonicity: $m \le n \implies B_{p, m} \mid B_{p, n}$ in $\mathbb{Z}[X]$. -/
theorem shiftedBinomPoly_dvd_of_le (p : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    shiftedBinomPoly p m ∣ shiftedBinomPoly p n := by
  rw [shiftedBinomPoly_eq_prod_shiftedCycloPoly, shiftedBinomPoly_eq_prod_shiftedCycloPoly]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hmn)

/-- Explicit two-step factorization: $B_{p, 2} = \Phi_p(1 + X) \cdot \Phi_{p^2}(1 + X)$. -/
theorem shiftedBinomPoly_two_eq (p : ℕ) :
    shiftedBinomPoly p 2 = shiftedCycloPoly p 1 * shiftedCycloPoly p 2 := by
  rw [shiftedBinomPoly_succ p 1, ← shiftedCycloPoly_one p]

/-- For $m \ge 1$, the constant coefficient of `shiftedCycloPoly p m` is $p$. -/
theorem coeff_zero_shiftedCycloPoly (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (shiftedCycloPoly p m).coeff 0 = (p : ℤ) := by
  rw [shiftedCycloPoly_def hm, coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_sum]; simp

/-- When $p$ is prime and $m \ge 1$, `shiftedCycloPoly p m` equals $\Phi_{p^m}(X + 1)$. -/
theorem shiftedCycloPoly_eq_cyclotomic_comp_X_add_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    shiftedCycloPoly p m = (cyclotomic (p ^ m) ℤ).comp (X + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [shiftedCycloPoly_def (by omega), Nat.add_sub_cancel]
  exact (cyclotomic_prime_pow_comp_X_add_one_eq_sum p k).symm

/-- For $1 \le p, m$, coefficients of `shiftedCycloPoly p m` above $p^{m - 1}(p - 1)$ vanish. -/
theorem coeff_shiftedCycloPoly_eq_zero_of_lt {p m j : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hj : p ^ (m - 1) * (p - 1) < j) : (shiftedCycloPoly p m).coeff j = 0 := by
  rw [shiftedCycloPoly_def hm, finsetSum_coeff]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr_lt := Finset.mem_range.mp hr
  have h1 := natDegree_one_add_X_pow_le (r * p ^ (m - 1))
  have h2 : r * p ^ (m - 1) ≤ (p - 1) * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
  exact coeff_eq_zero_of_natDegree_lt (by rw [mul_comm (p - 1)] at h2; omega)

/-- For $1 \le p, m$, the degree-$p^{m - 1}(p - 1)$ coefficient of `shiftedCycloPoly p m` is $1$. -/
theorem coeff_shiftedCycloPoly_top {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (shiftedCycloPoly p m).coeff (p ^ (m - 1) * (p - 1)) = 1 := by
  rw [shiftedCycloPoly_def hm, finsetSum_coeff, Finset.sum_eq_single (p - 1)]
  · have hm1 : (1 + X : Polynomial ℤ).Monic := by rw [add_comm]; exact monic_X_add_C 1
    have hdeg1 : (1 + X : Polynomial ℤ).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C 1
    have hpow : ((1 + X : Polynomial ℤ) ^ ((p - 1) * p ^ (m - 1))).natDegree =
        (p - 1) * p ^ (m - 1) := by rw [hm1.natDegree_pow, hdeg1, mul_one]
    rw [mul_comm (p ^ (m - 1)) (p - 1)]
    have hlc := (hm1.pow ((p - 1) * p ^ (m - 1))).leadingCoeff; rwa [leadingCoeff, hpow] at hlc
  · intro r hr hne
    have hr_lt := Finset.mem_range.mp hr; have h1 := natDegree_one_add_X_pow_le (r * p ^ (m - 1))
    have h2 : r * p ^ (m - 1) < (p - 1) * p ^ (m - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) (m - 1))
    exact coeff_eq_zero_of_natDegree_lt (by rw [mul_comm (p - 1)] at h2; omega)
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- For prime $p$, $m \ge 1$, and $j < p^{m - 1}(p - 1)$, $p \mid [X^j]\Phi_{p^m}(1 + X)$. -/
theorem prime_dvd_coeff_shiftedCycloPoly {p m j : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hj : j < p ^ (m - 1) * (p - 1)) : (p : ℤ) ∣ (shiftedCycloPoly p m).coeff j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [shiftedCycloPoly_eq_cyclotomic_comp_X_add_one hp hm]
  have hdist := cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : ℤ)) m
  have hdeg : ((cyclotomic (p ^ m) ℤ).comp (X + 1)).natDegree = p ^ (m - 1) * (p - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h1 : (X + 1 : Polynomial ℤ).natDegree = 1 := by rw [← C_1]; exact natDegree_X_add_C 1
    rw [natDegree_comp, h1, mul_one, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hp k, Nat.add_sub_cancel]
  exact Ideal.mem_span_singleton.mp (hdist.mem (by rw [hdeg]; exact hj))

/-- Explicit Eisenstein remainder $W_m(X) \in \mathbb{Z}[X]$ of `shiftedCycloPoly p m` at $p$. -/
noncomputable def shiftedCycloRestPoly (p m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (p ^ (m - 1) * (p - 1)),
    ((shiftedCycloPoly p m).coeff j / (p : ℤ)) • X ^ j

/-- Defining formula for `shiftedCycloRestPoly`. -/
theorem shiftedCycloRestPoly_def (p m : ℕ) :
    shiftedCycloRestPoly p m =
      ∑ j ∈ Finset.range (p ^ (m - 1) * (p - 1)),
        ((shiftedCycloPoly p m).coeff j / (p : ℤ)) • X ^ j := rfl

/-- Explicit coefficient formula for `shiftedCycloRestPoly`. -/
theorem coeff_shiftedCycloRestPoly (p m j : ℕ) :
    (shiftedCycloRestPoly p m).coeff j =
      if j < p ^ (m - 1) * (p - 1) then (shiftedCycloPoly p m).coeff j / (p : ℤ) else 0 := by
  rw [shiftedCycloRestPoly_def, coeff_sum_range_smul_X_pow]

/-- Coefficients of `shiftedCycloRestPoly p m` in degree $j \ge p^{m - 1}(p - 1)$ vanish. -/
theorem coeff_shiftedCycloRestPoly_eq_zero_of_le (p m : ℕ) {j : ℕ}
    (hj : p ^ (m - 1) * (p - 1) ≤ j) : (shiftedCycloRestPoly p m).coeff j = 0 := by
  rw [coeff_shiftedCycloRestPoly]
  have hnot : ¬ j < p ^ (m - 1) * (p - 1) := by omega
  simp [hnot]

/-- For prime $p$ and $m \ge 1$, the constant coefficient of `shiftedCycloRestPoly p m` is $1$. -/
theorem coeff_zero_shiftedCycloRestPoly {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (shiftedCycloRestPoly p m).coeff 0 = 1 := by
  have hpos := Nat.mul_pos (pow_pos hp.pos (m - 1)) (Nat.sub_pos_of_lt hp.one_lt)
  rw [coeff_shiftedCycloRestPoly]; simp only [hpos, ↓reduceIte]
  rw [coeff_zero_shiftedCycloPoly p hm, Int.ediv_self (Nat.cast_ne_zero.mpr hp.ne_zero)]

/-- For prime $p$ and $m \ge 1$, `(shiftedCycloRestPoly p m).natDegree < p ^ (m - 1) * (p - 1)`. -/
theorem natDegree_shiftedCycloRestPoly_lt {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (shiftedCycloRestPoly p m).natDegree < p ^ (m - 1) * (p - 1) := by
  have hne : shiftedCycloRestPoly p m ≠ 0 := fun h0 ↦ by
    have hc := coeff_zero_shiftedCycloRestPoly hp hm; rw [h0, coeff_zero] at hc; norm_num at hc
  by_contra hge; push Not at hge
  exact leadingCoeff_ne_zero.mpr hne (by
    rw [leadingCoeff]; exact coeff_shiftedCycloRestPoly_eq_zero_of_le p m hge)

/-- Eisenstein decomposition $\Phi_{p^m}(1 + X) = p \cdot W_m(X) + X^{p^{m - 1}(p - 1)}$. -/
theorem shiftedCycloPoly_eq_prime_mul_rest_add_X_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    shiftedCycloPoly p m =
      (p : Polynomial ℤ) * shiftedCycloRestPoly p m + X ^ (p ^ (m - 1) * (p - 1)) := by
  ext j
  rw [coeff_add, show (p : Polynomial ℤ) = C (p : ℤ) by simp, coeff_C_mul, coeff_X_pow]
  rcases lt_trichotomy j (p ^ (m - 1) * (p - 1)) with hlt | rfl | hgt
  · rw [coeff_shiftedCycloRestPoly]; simp only [hlt.ne, hlt, ↓reduceIte, add_zero]
    exact (Int.mul_ediv_cancel' (prime_dvd_coeff_shiftedCycloPoly hp hm hlt)).symm
  · rw [coeff_shiftedCycloRestPoly_eq_zero_of_le p m le_rfl]
    simp only [↓reduceIte, mul_zero, zero_add]; exact coeff_shiftedCycloPoly_top hp.pos hm
  · rw [coeff_shiftedCycloRestPoly_eq_zero_of_le p m hgt.le]
    simp only [hgt.ne', ↓reduceIte, mul_zero, add_zero]
    exact coeff_shiftedCycloPoly_eq_zero_of_lt hp.pos hm hgt

/-- Divisibility form: $p \mid (\Phi_{p^m}(1 + X) - X^{p^{m - 1}(p - 1)})$ in $\mathbb{Z}[X]$. -/
theorem shiftedCycloPoly_sub_pow_dvd_prime {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (p : Polynomial ℤ) ∣ shiftedCycloPoly p m - X ^ (p ^ (m - 1) * (p - 1)) :=
  ⟨shiftedCycloRestPoly p m, by
    rw [shiftedCycloPoly_eq_prime_mul_rest_add_X_pow hp hm, add_sub_cancel_right]⟩

/-- Concrete witness: `shiftedCycloPoly 3 1 = 3 + 3 X + X ^ 2`. -/
theorem shiftedCycloPoly_three_one : shiftedCycloPoly 3 1 = 3 + 3 * X + X ^ 2 := by
  rw [shiftedCycloPoly_def (by decide)]
  simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]; ring

/-- Concrete witness: `shiftedCycloRestPoly 3 1 = 1 + X`. -/
theorem shiftedCycloRestPoly_three_one : shiftedCycloRestPoly 3 1 = 1 + X := by
  have h := shiftedCycloPoly_eq_prime_mul_rest_add_X_pow (p := 3) (m := 1) (by decide) (by decide)
  rw [shiftedCycloPoly_three_one] at h
  simp only [Nat.sub_self, pow_zero, one_mul, show (3 : ℕ) - 1 = 2 by decide] at h
  refine mul_left_cancel₀ (by norm_num : ((3 : ℕ) : Polynomial ℤ) ≠ 0) ?_
  calc ((3 : ℕ) : Polynomial ℤ) * shiftedCycloRestPoly 3 1
      = ((3 : ℕ) : Polynomial ℤ) * shiftedCycloRestPoly 3 1 + X ^ 2 - X ^ 2 := by ring
    _ = 3 + 3 * X + X ^ 2 - X ^ 2 := by rw [← h]
    _ = ((3 : ℕ) : Polynomial ℤ) * (1 + X) := by norm_num; ring

end Polynomial

end ShiftedPolynomials

/-! ### Section 4: Unit factorizations in prime localizations of $\mathbb{Z}$ -/

section PrimeLocalizationUnits

namespace IsLocalization.AtPrime

/-- The $p$-coprime quotient $\binom{p^n}{j} / p^{n - v_p(j)} \in \mathbb{N}$. -/
def chooseUnit (p n j : ℕ) : ℕ :=
  (p ^ n).choose j / p ^ (n - padicValNat p j)

/-- Defining formula for `chooseUnit`. -/
theorem chooseUnit_def (p n j : ℕ) :
    chooseUnit p n j = (p ^ n).choose j / p ^ (n - padicValNat p j) := rfl

/-- Natural-number factorization of $\binom{p^n}{j}$ in terms of `chooseUnit`. -/
theorem chooseUnit_mul_pow_eq {p n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    chooseUnit p n j * p ^ (n - padicValNat p j) = (p ^ n).choose j :=
  (Nat.choose_prime_pow_eq_mul_pow hp hj1 hjn).symm

/-- For prime $p$ and $1 \le j \le p^n$, `chooseUnit p n j` is not divisible by $p$. -/
theorem not_prime_dvd_chooseUnit {p n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    ¬ p ∣ chooseUnit p n j := Nat.not_prime_dvd_choose_prime_pow_div hp hj1 hjn

/-- For prime $p$ and $r \le n$, `chooseUnit p n (p ^ r) ≡ 1 [MOD p]`. -/
theorem chooseUnit_prime_pow_modEq {p n r : ℕ} (hp : p.Prime) (hrn : r ≤ n) :
    chooseUnit p n (p ^ r) ≡ 1 [MOD p] := by
  have hv : padicValNat p (p ^ r) = r := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp,
      hp.factorization_pow, Finsupp.single_eq_same]
  rw [chooseUnit_def, hv]; exact Nat.choose_prime_pow_prime_pow_div_modEq hp hrn

/-- Cast factorization in any semiring $R$: $\binom{p^n}{j} = u_{p, n, j} \cdot p^{n - v_p(j)}$. -/
theorem natCast_choose_prime_pow_eq (R : Type*) [Semiring R] {p n j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    (((p ^ n).choose j : ℕ) : R) =
      (chooseUnit p n j : R) * (p : R) ^ (n - padicValNat p j) := by
  rw [← Nat.cast_pow, ← Nat.cast_mul, chooseUnit_mul_pow_eq hp hj1 hjn]

/-- Congruence in any ring $R$: for prime $p$ and $r \le n$, $(p : R) \mid u_{p, n, p^r} - 1$. -/
theorem prime_dvd_chooseUnit_prime_pow_sub_one (R : Type*) [Ring R] {p n r : ℕ}
    (hp : p.Prime) (hrn : r ≤ n) : (p : R) ∣ ((chooseUnit p n (p ^ r) : R) - 1) := by
  have hzdvd : (p : ℤ) ∣ (chooseUnit p n (p ^ r) : ℤ) - 1 := by
    rw [← Int.modEq_iff_dvd]
    exact (Int.natCast_modEq_iff.mpr (chooseUnit_prime_pow_modEq hp hrn)).symm
  rcases hzdvd with ⟨k, hk⟩
  exact ⟨(k : R), by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_mul] using
      congrArg (Int.cast (R := R)) hk⟩

section LocalizationAtPrime

variable (R₀ : Type*) [CommRing R₀] [Algebra ℤ R₀]

/-- In any localization $R_0$ of $\mathbb{Z}$ at $(p)$, `chooseUnit p n j` is a unit in $R_0$. -/
theorem isUnit_chooseUnit {p n j : ℕ} [hp : Fact p.Prime]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    IsUnit ((chooseUnit p n j : ℕ) : R₀) :=
  isUnit_natCast_of_not_dvd (p := p) R₀ (not_prime_dvd_chooseUnit hp.out hj1 hjn)

/-- In $R_0$, $\binom{p^n}{j}$ and $p^{n - v_p(j)}$ are associated for $1 \le j \le p^n$. -/
theorem associated_choose_prime_pow {p n j : ℕ} [hp : Fact p.Prime]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    Associated (((p ^ n).choose j : ℕ) : R₀) ((p : R₀) ^ (n - padicValNat p j)) := by
  obtain ⟨u, hu⟩ := isUnit_chooseUnit (p := p) R₀ hj1 hjn
  refine ⟨u⁻¹, ?_⟩
  rw [natCast_choose_prime_pow_eq R₀ hp.out hj1 hjn, ← hu]
  calc (u : R₀) * (p : R₀) ^ (n - padicValNat p j) * ((u⁻¹ : R₀ˣ) : R₀)
      = ((u : R₀) * ((u⁻¹ : R₀ˣ) : R₀)) * (p : R₀) ^ (n - padicValNat p j) := by ring
    _ = (p : R₀) ^ (n - padicValNat p j) := by simp

/-- In $R_0$, the principal ideals generated by $\binom{p^n}{j}$ and $p^{n - v_p(j)}$ coincide. -/
theorem span_choose_prime_pow_eq_span_prime_pow {p n j : ℕ} [hp : Fact p.Prime]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (hj1 : 1 ≤ j) (hjn : j ≤ p ^ n) :
    Ideal.span {(((p ^ n).choose j : ℕ) : R₀)} =
      Ideal.span {(p : R₀) ^ (n - padicValNat p j)} :=
  Ideal.span_singleton_eq_of_associated (associated_choose_prime_pow (p := p) R₀ hj1 hjn)

/-- Under $R_0 \to \mathbb{Z}/p\mathbb{Z}$, `chooseUnit p n (p ^ r)` maps to $1$ for $r \le n$. -/
theorem toZModPowRingHom_chooseUnit_prime_pow {p n r : ℕ} [hp : Fact p.Prime]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (hrn : r ≤ n) :
    toZModPowRingHom R₀ (p := p) 1 (chooseUnit p n (p ^ r) : R₀) = 1 := by
  rw [toZModPowRingHom_natCast, pow_one, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  exact chooseUnit_prime_pow_modEq hp.out hrn

end LocalizationAtPrime

/-- Concrete witness: `chooseUnit 3 2 3 = 28 ≡ 1 [MOD 3]`, a unit in $\mathbb{Z}_{(3)}$. -/
theorem chooseUnit_three_two_three :
    chooseUnit 3 2 3 = 28 ∧ chooseUnit 3 2 3 ≡ 1 [MOD 3] ∧
      IsUnit ((chooseUnit 3 2 3 : ℕ) : Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) := by
  have hv : padicValNat 3 3 = 1 := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization (by decide),
      Nat.Prime.factorization_self (by decide)]
  have hval : chooseUnit 3 2 3 = 28 := by rw [chooseUnit_def, hv]; decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨hval, by rw [hval]; decide, isUnit_chooseUnit (p := 3) _ (by decide) (by decide)⟩

end IsLocalization.AtPrime
end PrimeLocalizationUnits
