module

public import PaperLib.RingTheory.FormalGroup.Honda
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Ideal.Int

import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.FormalGroup.Logarithm.Rescale
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Brown–Peterson, Morava $K(n)_*$, and Johnson–Wilson $E(n)_*$ Algebras and Formal Group Laws

Over $\mathbb{Z}_{(p)}$, this module establishes weighted homogeneity of
`TauCeti.universalHazewinkelIntegralFormalGroup` and its $[k]$-series coefficients, constructs
the Brown–Peterson coefficient ring $BP_* = \mathbb{Z}_{(p)}[v_1, v_2, \dots]$ with Hazewinkel's
universal $p$-typical formal group law $F_{BP}$ and chromatic generator ideals
$I_{p, n}^{\mathrm{gen}}$, and defines the Morava $K$-theory Laurent algebras
$K(n)_* = \mathbb{F}_p[v_n, v_n^{-1}]$ (with their embedding into $\mathbb{F}_p(v_n)$) and the
Johnson–Wilson localized algebras $E(n)_* = \mathbb{Z}_{(p)}[v_1, \dots, v_n][v_n^{-1}]$ together
with their base-changed $p$-typical formal group laws.

## Main declarations

- `TauCeti.hazewinkelGenWeight`, `TauCeti.hazewinkelGenWeight_pos`,
  `TauCeti.isWeightedHomogeneous_coeff_universalHazewinkelIntegralFormalGroup`,
  `TauCeti.isWeightedHomogeneous_coeff_nsmulSeries_universalHazewinkel`: reduced weights and
  weighted homogeneity of Hazewinkel's universal integral $p$-typical formal group law.
- `BrownPeterson.IntLocalAtPrime`, `BrownPeterson.intLocalAtPrimeToZMod`,
  `BrownPeterson.intLocalAtPrimeQuotientSpanEquivZMod`,
  `BrownPeterson.isUnit_sub_pow_in_intLocalAtPrime`,
  `BrownPeterson.isUnit_natCast_intLocalAtPrime_of_ne`: $\mathbb{Z}_{(p)}$, residue isomorphism
  $\mathbb{Z}_{(p)} / (p) \cong \mathbb{F}_p$, and local unit criteria.
- `BrownPeterson.BrownPetersonRing`, `BrownPeterson.brownPetersonFormalGroup`,
  `BrownPeterson.brownPetersonGenIdeal`, `BrownPeterson.brownPetersonGenIdeal_zero`,
  `BrownPeterson.brownPetersonGenIdeal_one`, `BrownPeterson.brownPetersonGenIdeal_succ`:
  $BP_*$, $F_{BP}$, and chromatic generator ideals $I_{p, n}^{\mathrm{gen}}$.
- `BrownPeterson.MoravaKRing`, `BrownPeterson.brownPetersonToMoravaK`,
  `BrownPeterson.moravaKFormalGroup`, `BrownPeterson.moravaKToRatFunc`,
  `BrownPeterson.moravaKRatFuncFormalGroup`, `BrownPeterson.JohnsonWilsonPolyRing`,
  `BrownPeterson.JohnsonWilsonRing`, `BrownPeterson.nontrivial_johnsonWilsonRing`,
  `BrownPeterson.brownPetersonToJohnsonWilsonPoly`,
  `BrownPeterson.brownPetersonToJohnsonWilson`, `BrownPeterson.johnsonWilsonFormalGroup`,
  `BrownPeterson.coeff_nsmulSeries_single_hazewinkel`,
  `BrownPeterson.coeff_pow_nsmulSeries_single_hazewinkel`: $K(n)_*$ and $E(n)_*$ algebras, formal
  group laws, and single-variable Hazewinkel $[p]$-series evaluations.
-/

public section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

namespace TauCeti

/-- Reduced weight `p ^ j - 1` assigned to the `j`-th Hazewinkel polynomial variable `v_j`. -/
def hazewinkelGenWeight (p : ℕ) (j : ℕ+) : ℕ := p ^ (j : ℕ) - 1

/-- Evaluating `hazewinkelGenWeight p j` gives `p ^ (j : ℕ) - 1`. -/
@[simp, grind =]
theorem hazewinkelGenWeight_apply (p : ℕ) (j : ℕ+) :
    hazewinkelGenWeight p j = p ^ (j : ℕ) - 1 := by rw [hazewinkelGenWeight]

/-- For every `p ≥ 2` and `j : ℕ+`, `hazewinkelGenWeight p j` is strictly positive. -/
theorem hazewinkelGenWeight_pos {p : ℕ} (hp : 2 ≤ p) (j : ℕ+) :
    0 < hazewinkelGenWeight p j := by
  have hpow : 2 ≤ p ^ (j : ℕ) := hp.trans (Nat.le_self_pow j.ne_zero p)
  rw [hazewinkelGenWeight_apply]; omega

private theorem hazewinkelLogCoeff_rescale_two (p : ℕ) [Fact p.Prime] (n : ℕ) :
    hazewinkelLogCoeff p
      (fun j : ℕ+ ↦ MvPolynomial.C ((2 : ℚ) ^ hazewinkelGenWeight p j) * MvPolynomial.X j) n =
      MvPolynomial.C ((2 : ℚ) ^ (p ^ n - 1)) *
        hazewinkelLogCoeff p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℚ) n := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [hazewinkelLogCoeff_succ, hazewinkelLogCoeff_succ, Algebra.smul_def,
        Algebra.smul_def, mul_left_comm (MvPolynomial.C _)]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
      rw [ih i hi_lt, mul_pow, ← map_pow]
      have hexp : (p ^ i - 1) + hazewinkelGenWeight p (n - i).succPNat * p ^ i =
          p ^ (n + 1) - 1 := by
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsucc : ((n - i).succPNat : ℕ) = n + 1 - i := by simp [Nat.succPNat_coe]; omega
        have hpi : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
        have hpni : 1 ≤ p ^ (n + 1 - i) := Nat.one_le_pow _ p hp.pos
        have hprod : p ^ (n + 1 - i) * p ^ i = p ^ (n + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ n + 1)]
        have hge : p ^ i ≤ p ^ (n + 1) := hprod ▸ Nat.le_mul_of_pos_left _ hpni
        rw [hazewinkelGenWeight_apply, hsucc, Nat.sub_one_mul, hprod]; omega
      rw [← pow_mul, mul_mul_mul_comm, ← map_mul, ← pow_add, hexp]

private theorem hazewinkelFormalGroup_rescale_two (p : ℕ) [Fact p.Prime] :
    (hazewinkelFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℚ)).rescale
      (MvPolynomial.C (2 : ℚ)) =
      hazewinkelFormalGroup p
        (fun j : ℕ+ ↦ MvPolynomial.C ((2 : ℚ) ^ hazewinkelGenWeight p j) * MvPolynomial.X j) := by
  have hp : p.Prime := Fact.out
  rw [eq_hazewinkelFormalGroup_iff]
  have hsmul := FormalGroup.smul_log_rescale
    (hazewinkelFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℚ)) (MvPolynomial.C (2 : ℚ))
  refine PowerSeries.ext fun k ↦ mul_left_cancel₀
    (by simp : (MvPolynomial.C (2 : ℚ) : MvPolynomial ℕ+ ℚ) ≠ 0) ?_
  have hk := congrArg (PowerSeries.coeff k) hsmul
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, smul_eq_mul,
    log_hazewinkelFormalGroup] at hk
  rw [hk]
  by_cases hpow : ∃ n : ℕ, p ^ n = k
  · obtain ⟨n, rfl⟩ := hpow
    rw [coeff_hazewinkelLog_pow _ hp.one_lt, coeff_hazewinkelLog_pow _ hp.one_lt,
      hazewinkelLogCoeff_rescale_two, ← mul_assoc, ← map_pow, ← map_mul, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos)]
  · push Not at hpow
    rw [coeff_hazewinkelLog_eq_zero _ hpow, coeff_hazewinkelLog_eq_zero _ hpow, mul_zero, mul_zero]

/-- Every coefficient `MvPowerSeries.coeff d` of Hazewinkel's universal integral `p`-typical formal
group law over `ℤ[v₁, v₂, …]` is weighted homogeneous of weight `d.degree - 1`. -/
theorem isWeightedHomogeneous_coeff_universalHazewinkelIntegralFormalGroup
    (p : ℕ) [Fact p.Prime] (d : Fin 2 →₀ ℕ) :
    MvPolynomial.IsWeightedHomogeneous (hazewinkelGenWeight p)
      (MvPowerSeries.coeff d (universalHazewinkelIntegralFormalGroup p).toPowerSeries)
      (d.degree - 1) := by
  have hℚ : MvPolynomial.IsWeightedHomogeneous (hazewinkelGenWeight p)
      (MvPowerSeries.coeff d
        (hazewinkelFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℚ)).toPowerSeries)
      (d.degree - 1) := by
    refine MvPolynomial.isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq
      (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)) ?_
    have h := congrArg
      (fun F : FormalGroup (MvPolynomial ℕ+ ℚ) ↦ MvPowerSeries.coeff d F.toPowerSeries)
      (hazewinkelFormalGroup_rescale_two p)
    simp only [FormalGroup.coeff_rescale, ← map_pow] at h
    rw [h, ← AlgHom.coe_toRingHom, ← MvPowerSeries.coeff_map, ← FormalGroup.map_toPowerSeries,
      map_hazewinkelFormalGroup]
    simp [Function.comp_def]
  intro e he
  refine hℚ ?_
  rw [← map_intCast_universalHazewinkelIntegralFormalGroup p,
    FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map, MvPolynomial.coeff_map, eq_intCast]
  exact Int.cast_ne_zero.mpr he

/-- For every `k, m : ℕ`, the degree-`m` coefficient of `[k](X)` for Hazewinkel's universal
integral `p`-typical formal group law over `ℤ[v₁, v₂, …]` is weighted homogeneous of weight
`m - 1` with respect to `hazewinkelGenWeight p`. -/
theorem isWeightedHomogeneous_coeff_nsmulSeries_universalHazewinkel
    (p : ℕ) [Fact p.Prime] (k m : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (hazewinkelGenWeight p)
      (PowerSeries.coeff m ((universalHazewinkelIntegralFormalGroup p).nsmulSeries k))
      (m - 1) := by
  have hF : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d (universalHazewinkelIntegralFormalGroup p).toPowerSeries ∈
        MvPolynomial.weightedHomogeneousSubmodule ℤ (hazewinkelGenWeight p)
          (1 * (d.degree - 1)) := fun d ↦ by
    rw [one_mul, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_coeff_universalHazewinkelIntegralFormalGroup p d
  have hm := FormalGroup.coeff_nsmulSeries_mem (universalHazewinkelIntegralFormalGroup p) hF k m
  rwa [one_mul, MvPolynomial.mem_weightedHomogeneousSubmodule] at hm

private lemma eval₂_single_of_isWeightedHomogeneous {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : ℕ+) {q : MvPolynomial ℕ+ ℤ} {w : ℕ}
    (hq : q.IsWeightedHomogeneous (hazewinkelGenWeight p) w) (s : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun j : ℕ+ ↦ if j = h then s else 0) q =
      if hazewinkelGenWeight p h ∣ w then
        MvPolynomial.eval₂ (Int.castRingHom R) (FormalGroup.hondaParam h R) q *
          s ^ (w / hazewinkelGenWeight p h)
      else 0 := by
  have hp : p.Prime := Fact.out
  have hwh_pos : 0 < hazewinkelGenWeight p h := hazewinkelGenWeight_pos hp.two_le h
  induction hq using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f g _ _ ihf ihg =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ihf, ihg]
    split_ifs <;> [ring; simp]
  | monomial d c hc =>
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    by_cases hsupp : ∀ j ∈ d.support, j = h
    · have hwt : Finsupp.weight (hazewinkelGenWeight p) d = d h * hazewinkelGenWeight p h := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        by_cases hdh : h ∈ d.support
        · rw [Finset.sum_eq_single h (fun j hj hjh ↦ (hjh (hsupp j hj)).elim)
            (fun hnot ↦ (hnot hdh).elim), smul_eq_mul]
        · rw [Finset.sum_eq_zero (fun j hj ↦ (hdh (hsupp j hj ▸ hj)).elim),
            Finsupp.notMem_support_iff.mp hdh, zero_mul]
      have hw_eq : w = d h * hazewinkelGenWeight p h := hc.symm.trans hwt
      rw [ite_eq_left ⟨d h, by rw [hw_eq, mul_comm]⟩, hw_eq, Nat.mul_div_cancel _ hwh_pos]
      have hprod1 : d.prod (fun j e ↦ (if j = h then s else 0) ^ e) = s ^ d h := by
        rw [Finsupp.prod]
        by_cases hdh : h ∈ d.support
        · rw [Finset.prod_eq_single h (fun j hj hjh ↦ (hjh (hsupp j hj)).elim)
            (fun hnot ↦ (hnot hdh).elim), ite_eq_left rfl]
        · rw [Finset.prod_eq_one (fun j hj ↦ (hdh (hsupp j hj ▸ hj)).elim),
            Finsupp.notMem_support_iff.mp hdh, pow_zero]
      have hprod2 : d.prod (fun j e ↦ FormalGroup.hondaParam h R j ^ e) = 1 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_one fun j hj ↦ by
          rw [hsupp j hj, FormalGroup.hondaParam_apply, ite_eq_left rfl, one_pow]
      rw [hprod1, hprod2, mul_one]
    · push Not at hsupp
      obtain ⟨j, hj, hjh⟩ := hsupp
      have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hprod1 : d.prod (fun i e ↦ (if i = h then s else 0) ^ e) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero hj (by rw [ite_eq_right hjh, zero_pow hdj])
      have hprod2 : d.prod (fun i e ↦ FormalGroup.hondaParam h R i ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hj
          (by rw [FormalGroup.hondaParam_apply, ite_eq_right hjh, zero_pow hdj])
      rw [hprod1, hprod2, mul_zero]; split_ifs <;> ring

end TauCeti

namespace BrownPeterson

/-! ### $p$-local integers, Brown–Peterson ring, Morava $K(n)_*$, and Johnson–Wilson $E(n)_*$ -/

/-- The localization $\mathbb{Z}_{(p)}$ of $\mathbb{Z}$ at the prime ideal $(p)$. -/
abbrev IntLocalAtPrime (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- `IntLocalAtPrime p` has characteristic zero. -/
scoped instance instCharZeroIntLocalAtPrime (p : ℕ) [Fact p.Prime] : CharZero (IntLocalAtPrime p) :=
  charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ (IntLocalAtPrime p))

/-- Canonical residue ring homomorphism $\mathbb{Z}_{(p)} \to \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def intLocalAtPrimeToZMod (p : ℕ) [Fact p.Prime] :
    IntLocalAtPrime p →+* ZMod p :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom (ZMod p)) <| by
    rintro ⟨y, hy⟩
    rw [isUnit_iff_ne_zero, Int.coe_castRingHom]
    exact fun h0 ↦ hy (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0))

/-- Unfold `BrownPeterson.intLocalAtPrimeToZMod`. -/
theorem intLocalAtPrimeToZMod_def (p : ℕ) [Fact p.Prime] :
    intLocalAtPrimeToZMod p =
      IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom (ZMod p))
        (fun ⟨y, hy⟩ ↦ by
          rw [isUnit_iff_ne_zero, Int.coe_castRingHom]
          exact fun h0 ↦ hy (Ideal.mem_span_singleton.mpr
            ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0))) := by rw [intLocalAtPrimeToZMod]

/-- Evaluation of `intLocalAtPrimeToZMod p` on `algebraMap ℤ (IntLocalAtPrime p) a`. -/
theorem intLocalAtPrimeToZMod_algebraMap (p : ℕ) [Fact p.Prime] (a : ℤ) :
    intLocalAtPrimeToZMod p (algebraMap ℤ (IntLocalAtPrime p) a) = (a : ZMod p) := by
  simp [intLocalAtPrimeToZMod_def]

/-- The residue homomorphism `intLocalAtPrimeToZMod p` kills `(p : IntLocalAtPrime p)`. -/
theorem intLocalAtPrimeToZMod_prime (p : ℕ) [Fact p.Prime] :
    intLocalAtPrimeToZMod p (p : IntLocalAtPrime p) = 0 := by
  rw [← map_natCast (algebraMap ℤ (IntLocalAtPrime p)) p, intLocalAtPrimeToZMod_algebraMap]; simp

/-- Canonical residue-field ring isomorphism
$\mathbb{Z}_{(p)} / p\mathbb{Z}_{(p)} \xrightarrow{\sim} \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def intLocalAtPrimeQuotientSpanEquivZMod (p : ℕ) [Fact p.Prime] :
    (IntLocalAtPrime p ⧸ Ideal.span {(p : IntLocalAtPrime p)}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq <| by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {(p : ℤ)}), Ideal.map_span]
    simp).trans <|
    (IsLocalization.AtPrime.equivQuotMaximalIdeal (Ideal.span {(p : ℤ)})
      (IntLocalAtPrime p)).symm.toRingEquiv.trans (Int.quotientSpanNatEquivZMod p)

/-- Evaluating `intLocalAtPrimeQuotientSpanEquivZMod p` on a quotient class agrees with
`intLocalAtPrimeToZMod p`. -/
@[simp, grind =]
theorem intLocalAtPrimeQuotientSpanEquivZMod_mk (p : ℕ) [Fact p.Prime] (x : IntLocalAtPrime p) :
    intLocalAtPrimeQuotientSpanEquivZMod p
        (Ideal.Quotient.mk (Ideal.span {(p : IntLocalAtPrime p)}) x) =
      intLocalAtPrimeToZMod p x := by
  have h : (intLocalAtPrimeQuotientSpanEquivZMod p).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {(p : IntLocalAtPrime p)})) = intLocalAtPrimeToZMod p := by
    refine IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      intLocalAtPrimeToZMod_algebraMap]
    rw [intLocalAtPrimeQuotientSpanEquivZMod, RingEquiv.trans_apply, RingEquiv.trans_apply,
      Ideal.quotEquivOfEq_mk,
      ← IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk (Ideal.span {(p : ℤ)})
        (IntLocalAtPrime p),
      AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]
    exact RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk p) a
  exact RingHom.congr_fun h x

/-- Inverse of `intLocalAtPrimeQuotientSpanEquivZMod p` on integer residue classes. -/
theorem intLocalAtPrimeQuotientSpanEquivZMod_symm_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (intLocalAtPrimeQuotientSpanEquivZMod p).symm (a : ZMod p) =
      Ideal.Quotient.mk (Ideal.span {(p : IntLocalAtPrime p)}) (a : IntLocalAtPrime p) := by
  apply (intLocalAtPrimeQuotientSpanEquivZMod p).injective
  have hcast : (a : IntLocalAtPrime p) = algebraMap ℤ (IntLocalAtPrime p) a :=
    (map_intCast (algebraMap ℤ (IntLocalAtPrime p)) a).symm
  rw [RingEquiv.apply_symm_apply, intLocalAtPrimeQuotientSpanEquivZMod_mk, hcast,
    intLocalAtPrimeToZMod_algebraMap]

/-- For every prime $p$ and exponent $m \ge 1$, $1 - p^m$ is a unit in $\mathbb{Z}_{(p)}$. -/
theorem isUnit_sub_pow_in_intLocalAtPrime (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    IsUnit ((1 : IntLocalAtPrime p) - (p : IntLocalAtPrime p) ^ m) := by
  have hp : p.Prime := Fact.out
  have hcast : ((1 : IntLocalAtPrime p) - (p : IntLocalAtPrime p) ^ m) =
      algebraMap ℤ (IntLocalAtPrime p) (1 - (p : ℤ) ^ m) := by simp
  rw [hcast, IsLocalization.AtPrime.isUnit_to_map_iff (IntLocalAtPrime p) (Ideal.span {(p : ℤ)}),
    Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
  exact fun hdvd ↦ hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
    (by simpa using dvd_add hdvd (dvd_pow_self (p : ℤ) (by omega : m ≠ 0)))))

/-- Every prime $q \ne p$ is invertible in $\mathbb{Z}_{(p)}$. -/
theorem isUnit_natCast_intLocalAtPrime_of_ne (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : q.Prime)
    (hqp : q ≠ p) : IsUnit (q : IntLocalAtPrime p) := by
  have hp : p.Prime := Fact.out
  rw [← map_natCast (algebraMap ℤ (IntLocalAtPrime p)) q,
    IsLocalization.AtPrime.isUnit_to_map_iff (IntLocalAtPrime p) (Ideal.span {(p : ℤ)}),
    Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm

/-- The **Brown–Peterson coefficient algebra** $BP_* = \mathbb{Z}_{(p)}[v_1, v_2, \dots]$. -/
abbrev BrownPetersonRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial ℕ+ (IntLocalAtPrime p)

/-- `BrownPetersonRing p` has characteristic zero. -/
theorem charZero_brownPetersonRing (p : ℕ) [Fact p.Prime] : CharZero (BrownPetersonRing p) :=
  inferInstance

/-- Hazewinkel's universal $p$-typical commutative formal group law $F_{BP}$ over $BP_*$. -/
noncomputable def brownPetersonFormalGroup (p : ℕ) [Fact p.Prime] :
    FormalGroup (BrownPetersonRing p) :=
  TauCeti.hazewinkelIntegralFormalGroup p MvPolynomial.X

/-- Unfold `BrownPeterson.brownPetersonFormalGroup`. -/
theorem brownPetersonFormalGroup_def (p : ℕ) [Fact p.Prime] :
    brownPetersonFormalGroup p =
      TauCeti.hazewinkelIntegralFormalGroup p
        (MvPolynomial.X : ℕ+ → BrownPetersonRing p) := by rw [brownPetersonFormalGroup]

/-- `brownPetersonFormalGroup p` is a commutative formal group law. -/
instance instIsCommBrownPetersonFormalGroup (p : ℕ) [Fact p.Prime] :
    (brownPetersonFormalGroup p).IsComm := by rw [brownPetersonFormalGroup_def]; infer_instance

/-- Base-changing `brownPetersonFormalGroup p` along $\varphi : BP_* \to R$. -/
@[simp, grind =]
theorem map_brownPetersonFormalGroup {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (φ : BrownPetersonRing p →+* R) :
    (brownPetersonFormalGroup p).map φ =
      TauCeti.hazewinkelIntegralFormalGroup p (φ ∘ MvPolynomial.X) := by
  rw [brownPetersonFormalGroup_def, TauCeti.map_hazewinkelIntegralFormalGroup]

/-- The $n$-th **chromatic generator ideal** $I_{p, n}^{\mathrm{gen}} \trianglelefteq BP_*$:
$(0)$ for $n = 0$, and $(p, v_1, \dots, v_{n - 1})$ for $n \ge 1$. -/
noncomputable def brownPetersonGenIdeal (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Ideal (BrownPetersonRing p) :=
  if n = 0 then ⊥
  else Ideal.span ({(p : BrownPetersonRing p)} ∪
    (fun j : {k : ℕ+ // (k : ℕ) < n} ↦ MvPolynomial.X j.1) '' Set.univ)

/-- Unfold `BrownPeterson.brownPetersonGenIdeal`. -/
theorem brownPetersonGenIdeal_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    brownPetersonGenIdeal p n =
      if n = 0 then ⊥
      else Ideal.span ({(p : BrownPetersonRing p)} ∪
        (fun j : {k : ℕ+ // (k : ℕ) < n} ↦ MvPolynomial.X j.1) '' Set.univ) := by
  rw [brownPetersonGenIdeal]

/-- The $0$-th chromatic generator ideal $I_{p, 0}^{\mathrm{gen}}$ is the zero ideal $\bot$. -/
@[simp, grind =]
theorem brownPetersonGenIdeal_zero (p : ℕ) [Fact p.Prime] :
    brownPetersonGenIdeal p 0 = ⊥ := by simp [brownPetersonGenIdeal_def]

/-- The $1$-st chromatic generator ideal $I_{p, 1}^{\mathrm{gen}}$ is the principal ideal $(p)$. -/
@[simp, grind =]
theorem brownPetersonGenIdeal_one (p : ℕ) [Fact p.Prime] :
    brownPetersonGenIdeal p 1 = Ideal.span {(p : BrownPetersonRing p)} := by
  rw [brownPetersonGenIdeal_def, ite_eq_right one_ne_zero]
  congr 1; ext f
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.image_univ, Set.mem_range,
    or_iff_left_iff_imp]
  rintro ⟨⟨k, hk⟩, rfl⟩; exact absurd hk (not_lt_of_ge k.pos)

/-- Step identity $I_{p, k + 1}^{\mathrm{gen}} = I_{p, k}^{\mathrm{gen}} \sqcup (v_k)$
for $k \ge 1$. -/
theorem brownPetersonGenIdeal_succ (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    brownPetersonGenIdeal p (k + 1) =
      brownPetersonGenIdeal p k ⊔ Ideal.span {MvPolynomial.X ⟨k, hk⟩} := by
  rw [brownPetersonGenIdeal_def, brownPetersonGenIdeal_def, ite_eq_right (by omega),
    ite_eq_right (by omega), ← Ideal.span_union]
  congr 1; ext f
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.image_univ, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨⟨j, hj⟩, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl (Or.inr ⟨⟨j, hlt⟩, rfl⟩)
      · exact Or.inr (congrArg MvPolynomial.X (PNat.eq (heq : (j : ℕ) = (⟨k, hk⟩ : ℕ+))))
  · rintro ((rfl | ⟨⟨j, hj⟩, rfl⟩) | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨j, Nat.lt_succ_of_lt hj⟩, rfl⟩
    · exact Or.inr ⟨⟨⟨k, hk⟩, Nat.lt_succ_self k⟩, rfl⟩

/-- The **Morava $K$-theory coefficient ring** $K(n)_* = \mathbb{F}_p[v_n, v_n^{-1}]$. -/
abbrev MoravaKRing (p : ℕ) [Fact p.Prime] : ℕ+ → Type := fun _ ↦
  LaurentPolynomial (ZMod p)

/-- `MoravaKRing p n` is nontrivial for every prime $p$ and $n \in \mathbb{N}_+$. -/
theorem nontrivial_moravaKRing (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Nontrivial (MoravaKRing p n) := inferInstance

/-- Canonical ring projection $BP_* \to K(n)_*$ sending $p \mapsto 0$, $v_n \mapsto T^1$, and
$v_j \mapsto 0$ for $j \ne n$. -/
noncomputable def brownPetersonToMoravaK (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    BrownPetersonRing p →+* MoravaKRing p n :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (intLocalAtPrimeToZMod p))
    fun j ↦ if j = n then LaurentPolynomial.T 1 else 0

/-- Unfold `BrownPeterson.brownPetersonToMoravaK`. -/
theorem brownPetersonToMoravaK_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    brownPetersonToMoravaK p n =
      MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (intLocalAtPrimeToZMod p))
        (fun j ↦ if j = n then LaurentPolynomial.T 1 else 0) := by rw [brownPetersonToMoravaK]

/-- The projection `brownPetersonToMoravaK p n` sends a constant polynomial `C r` to the constant
Laurent polynomial of its residue `intLocalAtPrimeToZMod p r`. -/
@[simp, grind =]
theorem brownPetersonToMoravaK_C (p : ℕ) [Fact p.Prime] (n : ℕ+) (r : IntLocalAtPrime p) :
    brownPetersonToMoravaK p n (MvPolynomial.C r) =
      LaurentPolynomial.C (intLocalAtPrimeToZMod p r) := by simp [brownPetersonToMoravaK_def]

/-- The projection `brownPetersonToMoravaK p n` sends `X n` to `T 1` and all other generators `X j`
to `0`. -/
@[simp, grind =]
theorem brownPetersonToMoravaK_X (p : ℕ) [Fact p.Prime] (n j : ℕ+) :
    brownPetersonToMoravaK p n (MvPolynomial.X j) =
      if j = n then LaurentPolynomial.T 1 else 0 := by simp [brownPetersonToMoravaK_def]

/-- The **Morava formal group law** $F_{K(n)}$ over `MoravaKRing p n`. -/
noncomputable def moravaKFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    FormalGroup (MoravaKRing p n) :=
  (brownPetersonFormalGroup p).map (brownPetersonToMoravaK p n)

/-- Unfold `BrownPeterson.moravaKFormalGroup`. -/
theorem moravaKFormalGroup_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    moravaKFormalGroup p n =
      (brownPetersonFormalGroup p).map (brownPetersonToMoravaK p n) := by rw [moravaKFormalGroup]

/-- `moravaKFormalGroup p n` is a commutative formal group law. -/
instance instIsCommMoravaKFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (moravaKFormalGroup p n).IsComm := by rw [moravaKFormalGroup_def]; infer_instance

/-- Canonical ring embedding $K(n)_* \hookrightarrow \mathrm{RatFunc}(\mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def moravaKToRatFunc (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    MoravaKRing p n →+* RatFunc (ZMod p) :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- Unfold `BrownPeterson.moravaKToRatFunc`. -/
theorem moravaKToRatFunc_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    moravaKToRatFunc p n =
      LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) := by
  rw [moravaKToRatFunc]

/-- The embedding `moravaKToRatFunc p n` sends the Laurent monomial `T z` to `RatFunc.X ^ z`. -/
@[simp, grind =]
theorem moravaKToRatFunc_T (p : ℕ) [Fact p.Prime] (n : ℕ+) (z : ℤ) :
    moravaKToRatFunc p n (LaurentPolynomial.T z) = RatFunc.X ^ z := by simp [moravaKToRatFunc_def]

/-- The Morava formal group law over
$\mathbb{F}_p(v_n) = \mathrm{RatFunc}(\mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def moravaKRatFuncFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    FormalGroup (RatFunc (ZMod p)) :=
  (moravaKFormalGroup p n).map (moravaKToRatFunc p n)

/-- Unfold `BrownPeterson.moravaKRatFuncFormalGroup`. -/
theorem moravaKRatFuncFormalGroup_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    moravaKRatFuncFormalGroup p n =
      (moravaKFormalGroup p n).map (moravaKToRatFunc p n) := by rw [moravaKRatFuncFormalGroup]

/-- `moravaKRatFuncFormalGroup p n` is a commutative formal group law. -/
instance instIsCommMoravaKRatFuncFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (moravaKRatFuncFormalGroup p n).IsComm := by rw [moravaKRatFuncFormalGroup_def]; infer_instance

/-- Truncated polynomial subring $\mathbb{Z}_{(p)}[v_1, \dots, v_n]$ underlying $E(n)_*$. -/
abbrev JohnsonWilsonPolyRing (p : ℕ) [Fact p.Prime] (n : ℕ+) : Type :=
  MvPolynomial {k : ℕ+ // k ≤ n} (IntLocalAtPrime p)

/-- The **Johnson–Wilson coefficient ring**
$E(n)_* = \mathbb{Z}_{(p)}[v_1, \dots, v_n][v_n^{-1}]$. -/
abbrev JohnsonWilsonRing (p : ℕ) [Fact p.Prime] (n : ℕ+) : Type :=
  Localization.Away
    (MvPolynomial.X (⟨n, le_rfl⟩ : {k : ℕ+ // k ≤ n}) : JohnsonWilsonPolyRing p n)

/-- Canonical truncation homomorphism $BP_* \to \mathbb{Z}_{(p)}[v_1, \dots, v_n]$ killing
$v_j$ for $j > n$. -/
noncomputable def brownPetersonToJohnsonWilsonPoly (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    BrownPetersonRing p →+* JohnsonWilsonPolyRing p n :=
  (MvPolynomial.killCompl (R := IntLocalAtPrime p)
    (f := (Subtype.val : {k : ℕ+ // k ≤ n} → ℕ+)) Subtype.val_injective).toRingHom

/-- Unfold `BrownPeterson.brownPetersonToJohnsonWilsonPoly`. -/
theorem brownPetersonToJohnsonWilsonPoly_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    brownPetersonToJohnsonWilsonPoly p n =
      (MvPolynomial.killCompl (R := IntLocalAtPrime p)
        (f := (Subtype.val : {k : ℕ+ // k ≤ n} → ℕ+)) Subtype.val_injective).toRingHom := by
  rw [brownPetersonToJohnsonWilsonPoly]

/-- Canonical truncation-and-localization homomorphism $BP_* \to E(n)_*$. -/
noncomputable def brownPetersonToJohnsonWilson (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    BrownPetersonRing p →+* JohnsonWilsonRing p n :=
  (algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)).comp
    (brownPetersonToJohnsonWilsonPoly p n)

/-- Unfold `BrownPeterson.brownPetersonToJohnsonWilson`. -/
theorem brownPetersonToJohnsonWilson_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    brownPetersonToJohnsonWilson p n =
      (algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)).comp
        ((MvPolynomial.killCompl (R := IntLocalAtPrime p)
          (f := (Subtype.val : {k : ℕ+ // k ≤ n} → ℕ+)) Subtype.val_injective).toRingHom) := by
  rw [brownPetersonToJohnsonWilson, brownPetersonToJohnsonWilsonPoly]

/-- For $j \le n$, `brownPetersonToJohnsonWilson p n` sends $v_j$ to the image of $v_j$ in
$E(n)_*$. -/
@[simp, grind =]
theorem brownPetersonToJohnsonWilson_X_of_le (p : ℕ) [Fact p.Prime] (n j : ℕ+) (hj : j ≤ n) :
    brownPetersonToJohnsonWilson p n (MvPolynomial.X j) =
      algebraMap (JohnsonWilsonPolyRing p n) (JohnsonWilsonRing p n)
        (MvPolynomial.X ⟨j, hj⟩) := by
  rw [brownPetersonToJohnsonWilson_def, RingHom.comp_apply]; congr 1
  simpa using MvPolynomial.killCompl_rename_app (R := IntLocalAtPrime p)
    (f := (Subtype.val : {k : ℕ+ // k ≤ n} → ℕ+)) Subtype.val_injective (MvPolynomial.X ⟨j, hj⟩)

/-- For $j > n$, `brownPetersonToJohnsonWilson p n` sends $v_j$ to $0$. -/
@[simp, grind =]
theorem brownPetersonToJohnsonWilson_X_of_gt (p : ℕ) [Fact p.Prime] (n j : ℕ+) (hj : n < j) :
    brownPetersonToJohnsonWilson p n (MvPolynomial.X j) = 0 := by
  rw [brownPetersonToJohnsonWilson_def, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.killCompl_X_of_notMem_range Subtype.val_injective
      (fun ⟨s, hs⟩ ↦ not_le_of_gt hj (hs ▸ s.2)), map_zero]

/-- The **Johnson–Wilson formal group law** $F_{E(n)}$ over `JohnsonWilsonRing p n`. -/
noncomputable def johnsonWilsonFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    FormalGroup (JohnsonWilsonRing p n) :=
  (brownPetersonFormalGroup p).map (brownPetersonToJohnsonWilson p n)

/-- Unfold `BrownPeterson.johnsonWilsonFormalGroup`. -/
theorem johnsonWilsonFormalGroup_def (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    johnsonWilsonFormalGroup p n =
      (brownPetersonFormalGroup p).map (brownPetersonToJohnsonWilson p n) := by
  rw [johnsonWilsonFormalGroup]

/-- `johnsonWilsonFormalGroup p n` is a commutative formal group law. -/
instance instIsCommJohnsonWilsonFormalGroup (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (johnsonWilsonFormalGroup p n).IsComm := by rw [johnsonWilsonFormalGroup_def]; infer_instance

/-- The $n$-th Johnson–Wilson coefficient ring $E(n)_*$ is nontrivial for every prime $p$ and
height $n \ge 1$. -/
theorem nontrivial_johnsonWilsonRing (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Nontrivial (JohnsonWilsonRing p n) := by
  let x : JohnsonWilsonPolyRing p n := MvPolynomial.X ⟨n, le_rfl⟩
  let g : JohnsonWilsonPolyRing p n →+* IntLocalAtPrime p :=
    MvPolynomial.eval (fun _ ↦ (1 : IntLocalAtPrime p))
  have hx : IsUnit (g x) := by simp [g, x]
  let f : JohnsonWilsonRing p n →+* IntLocalAtPrime p :=
    IsLocalization.Away.lift (S := JohnsonWilsonRing p n) x hx
  exact f.domain_nontrivial

/-- Evaluating the degree-`m` coefficient of `[p](X)` for the single-variable Hazewinkel formal
group law (`v_h ↦ s`, `v_j ↦ 0` for `j ≠ h`) via Honda's height-`h` formal group law. -/
theorem coeff_nsmulSeries_single_hazewinkel {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : ℕ+) (s : R) (m : ℕ) :
    PowerSeries.coeff m
        ((TauCeti.hazewinkelIntegralFormalGroup p
          (fun j : ℕ+ ↦ if j = h then s else 0)).nsmulSeries p) =
      if TauCeti.hazewinkelGenWeight p h ∣ m - 1 then
        PowerSeries.coeff m ((FormalGroup.hondaFormalGroup p h R).nsmulSeries p) *
          s ^ ((m - 1) / TauCeti.hazewinkelGenWeight p h)
      else 0 := by
  have hmap1 := (TauCeti.universalHazewinkelIntegralFormalGroup p).coeff_nsmulSeries_map
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun j : ℕ+ ↦ if j = h then s else 0)) p m
  rw [← TauCeti.hazewinkelIntegralFormalGroup_def] at hmap1
  have hmap2 := (TauCeti.universalHazewinkelIntegralFormalGroup p).coeff_nsmulSeries_map
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (FormalGroup.hondaParam h R)) p m
  rw [← TauCeti.hazewinkelIntegralFormalGroup_def, ← FormalGroup.hondaFormalGroup_def] at hmap2
  rw [hmap1, hmap2, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  exact TauCeti.eval₂_single_of_isWeightedHomogeneous p h
    (TauCeti.isWeightedHomogeneous_coeff_nsmulSeries_universalHazewinkel p p m) s

/-- At degree `p ^ h`, the `[p]`-series coefficient of the single-variable Hazewinkel formal
group law (`v_h ↦ s`) equals `(1 - p ^ (p ^ h - 1)) * s`. -/
theorem coeff_pow_nsmulSeries_single_hazewinkel {R : Type*} [CommRing R] (p : ℕ)
    [Fact p.Prime] (h : ℕ+) (s : R) :
    PowerSeries.coeff (p ^ (h : ℕ))
        ((TauCeti.hazewinkelIntegralFormalGroup p
          (fun j : ℕ+ ↦ if j = h then s else 0)).nsmulSeries p) =
      (1 - (p : R) ^ (p ^ (h : ℕ) - 1)) * s := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ (h : ℕ) - 1 := by simpa using TauCeti.hazewinkelGenWeight_pos hp.two_le h
  rw [coeff_nsmulSeries_single_hazewinkel, ite_eq_left (by simp), TauCeti.hazewinkelGenWeight_apply,
    Nat.div_self hpos, pow_one, FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup]

end BrownPeterson
