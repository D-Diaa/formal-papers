module

public import PaperLib.NumberTheory.Padics.ModifiedMahler
public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import PaperLib.NumberTheory.Analytic.FermatQuotient.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Fermat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.NumberTheory.Padics.Division
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic
import TauCeti.RingTheory.Henselian.Teichmuller

/-!
# Iterated Fermat-Quotient Maps, $p$-Adic Valuation Dynamics, and Wieferich Criteria

This module bridges the continuous iterated Fermat-quotient (Artin--Schreier) maps
`PadicInt.fermatIterStep` and `PadicInt.fermatIterMap` on $\mathbb{Z}_p$ with the $p$-adic
Fermat quotient `PadicInt.fermatQuotient`, integer and modular Fermat quotients
`Int.fermatQuotient` and `ZMod.fermatQuotient`, Teichm\"uller unit decompositions, and classical
Wieferich primality criteria for Mersenne and Fermat numbers:

1. **Exact bridge to `PadicInt.fermatQuotient`**: identifying
   $\mathrm{fermatIterStep}_p(u) = u \cdot q_p(u)$ and
   $\mathrm{fermatIterMap}_p(1, u) = u \cdot q_p(u)$ for every unit $u \in \mathbb{Z}_p^\times$,
   together with fixed values at $0$ and $1$ and integer-cast compatibility.
2. **$p$-Adic valuation and norm dynamics**: exact norm and valuation identities at units and on
   $p\mathbb{Z}_p$, iterated divisibility and norm expansion under $\mathrm{fermatIterMap}_p(j, x)$
   for $p^k \mid x$, full orbit valuation tracking up to the unit arrival index
   $k + 1 = v_p(q_p(u)) + 1$, and Wieferich characterizations via `fermatIterStep`, `fermatIterMap`,
   norms, and `PadicInt.wieferichSubgroup`.
3. **Teichm\"uller fixed-point equivalences**: characterizing $\mathrm{fermatIterMap}_p(1, u) = 0$
   as $u^{p-1} = 1$, i.e., $u \in \mu_{p-1}(\mathbb{Z}_p)$ and trivial principal-unit factor in
   the Teichm\"uller--principal decomposition $\mathbb{Z}_p^\times \simeq \mu_{p-1}(\mathbb{Z}_p)
   \times U^{(1)}$, as well as $W_p$-membership via level-$2$ principal units.
4. **Logarithmic-derivative and Taylor $p$-shift laws**: the full non-reduced multiplicative rule
   for `fermatIterStep` on $\mathbb{Z}_p$, its modulo-$p$ Leibniz derivation and power rules, the
   unit logarithmic-derivative homomorphism modulo $p$, and the uniform Taylor $p$-shift law
   $\mathrm{fermatIterStep}_p(x + p z) \equiv \mathrm{fermatIterStep}_p(x) - z \pmod{p}$ valid
   for every prime $p$ including $p = 2$.
5. **Mersenne and Fermat base-$2$ Wieferich criteria and explicit witnesses**: defining
   `twoUnit p hp2 : ℤ_[p]ˣ`, proving $p^2 \mid 2^q - 1 \iff \mathrm{IsWieferichUnit}(2)$ for prime
   factors $p \mid M_q$ and $p^2 \mid F_n \iff \mathrm{IsWieferichUnit}(2)$ for odd prime factors
   $p \mid F_n$, non-Wieferich witnesses at $p \in \{3, 5, 7\}$, the positive Wieferich witness at
   $p = 1093$, and an explicit non-$\pm 1$ Teichm\"uller fixed point in $\mathbb{Z}_5^\times$.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.NumberTheory.Padics.fermatIterStep_unit_eq_mul_fermatQuotient`
- `PaperLib.NumberTheory.Padics.norm_fermatIterStep_of_dvd`
- `PaperLib.NumberTheory.Padics.norm_fermatIterMap_unit_orbit`
- `PaperLib.NumberTheory.Padics.isWieferichUnit_iff_dvd_fermatIterStep`
- `PaperLib.NumberTheory.Padics.fermatIterMap_teichmullerFixedPoint_iff`
- `PaperLib.NumberTheory.Padics.fermatIterMap_teichmuller_prod_fst`
- `PaperLib.NumberTheory.Padics.fermatIterStep_mul`
- `PaperLib.NumberTheory.Padics.toZMod_fermatIterStep_add_mul_prime`
- `PaperLib.NumberTheory.Padics.isWieferichUnit_two_iff_sq_dvd_mersenne`
- `PaperLib.NumberTheory.Padics.isWieferichUnit_two_iff_sq_dvd_fermatNumber`
- `PaperLib.NumberTheory.Padics.isWieferichUnit_two_1093`
- `PaperLib.NumberTheory.Padics.exists_teichmuller_fixedPoint_five`

## References

- P. Ribenboim, *The New Book of Prime Number Records*, Springer, 1996,
  `doi:10.1007/978-1-4612-0759-7`.
- N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Springer, 1977,
  `doi:10.1007/978-1-4684-0047-2`.
- J. H. Silverman, *Wieferich's criterion and the $abc$-conjecture*, J. Number Theory **30**
  (1988), 226--237, `doi:10.1016/0022-314x(88)90019-4`.
- R. Crandall, K. Dilcher, and C. Pomerance, *A search for Wieferich and Wilson primes*, Math.
  Comp. **66** (1997), 433--449, `doi:10.1090/s0025-5718-97-00791-6`.
- Y. Amice, *Interpolation $p$-adique*, Bull. Soc. Math. France **92** (1964), 117--180,
  `doi:10.24033/bsmf.1606`.

## Tags

p-adic integers, Fermat quotient, iterated Fermat quotient, Wieferich prime, Teichmüller lift
-/

public section

namespace PaperLib.NumberTheory.Padics

section Bridge

variable {p : ℕ} [hp : Fact p.Prime]

private lemma prime_cast_ne_zero : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

private lemma pow_prime_eq_mul_pow_pred (x : ℤ_[p]) :
    x ^ p = x * x ^ (p - 1) := by
  conv_lhs =>
    arg 2
    rw [← Nat.sub_add_cancel hp.out.one_lt.le]
  rw [pow_add, pow_one, mul_comm]

/-- One-step evaluation identity: `fermatIterMap p 1` agrees pointwise with `fermatIterStep p`. -/
theorem fermatIterMap_one_apply (x : ℤ_[p]) :
    PadicInt.fermatIterMap p 1 x = PadicInt.fermatIterStep p x := by
  simp

/-- Additive composition identity `fermatIterMap p (m + n) x = f_m(f_n(x))` on `ℤ_[p]`. -/
theorem fermatIterMap_add (m n : ℕ) (x : ℤ_[p]) :
    PadicInt.fermatIterMap p (m + n) x =
      PadicInt.fermatIterMap p m (PadicInt.fermatIterMap p n x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, PadicInt.fermatIterMap_succ, PadicInt.fermatIterMap_succ,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply, ih]

/-- Defining `p`-adic integer multiplication identity `p * fermatIterStep p x = x ^ p - x`. -/
theorem mul_prime_fermatIterStep (x : ℤ_[p]) :
    (p : ℤ_[p]) * PadicInt.fermatIterStep p x = x ^ p - x := by
  simpa using PadicInt.mul_prime_fermatIterMap_succ p 0 x

private lemma dvd_pow_sub_self (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ^ p - x := by
  rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_pow, ZMod.pow_card, sub_self]

/-- Exact division characterization `fermatIterStep p x = divideByP p (x ^ p - x)` on `ℤ_[p]`. -/
theorem fermatIterStep_eq_divideByP (x : ℤ_[p]) :
    PadicInt.fermatIterStep p x = PadicInt.divideByP p (x ^ p - x) := by
  apply mul_left_cancel₀ (prime_cast_ne_zero (p := p))
  rw [mul_prime_fermatIterStep, PadicInt.mul_divideByP p (dvd_pow_sub_self x)]

/-- Exact bridge at units: `fermatIterStep p u = u * fermatQuotient u` in `ℤ_[p]`. -/
theorem fermatIterStep_unit_eq_mul_fermatQuotient (u : ℤ_[p]ˣ) :
    PadicInt.fermatIterStep p (u : ℤ_[p]) = (u : ℤ_[p]) * PadicInt.fermatQuotient u := by
  apply mul_left_cancel₀ (prime_cast_ne_zero (p := p))
  rw [mul_prime_fermatIterStep, mul_left_comm, PadicInt.mul_fermatQuotient,
    pow_prime_eq_mul_pow_pred]
  ring

/-- First iterate bridge at units: `fermatIterMap p 1 u = u * fermatQuotient u` in `ℤ_[p]`. -/
theorem fermatIterMap_one_unit_eq_mul_fermatQuotient (u : ℤ_[p]ˣ) :
    PadicInt.fermatIterMap p 1 (u : ℤ_[p]) = (u : ℤ_[p]) * PadicInt.fermatQuotient u := by
  rw [fermatIterMap_one_apply, fermatIterStep_unit_eq_mul_fermatQuotient]

/-- Logarithmic recovery of `fermatQuotient u` from `fermatIterStep p u`. -/
theorem inv_mul_fermatIterStep_unit (u : ℤ_[p]ˣ) :
    ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PadicInt.fermatIterStep p (u : ℤ_[p]) =
      PadicInt.fermatQuotient u := by
  rw [fermatIterStep_unit_eq_mul_fermatQuotient, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

/-- Logarithmic recovery of `fermatQuotient u` from `fermatIterMap p 1 u`. -/
theorem inv_mul_fermatIterMap_one_unit (u : ℤ_[p]ˣ) :
    ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PadicInt.fermatIterMap p 1 (u : ℤ_[p]) =
      PadicInt.fermatQuotient u := by
  rw [fermatIterMap_one_apply, inv_mul_fermatIterStep_unit]

/-- Vanishing of `fermatIterStep` at `0 : ℤ_[p]`. -/
theorem fermatIterStep_zero : PadicInt.fermatIterStep p (0 : ℤ_[p]) = 0 := by
  apply mul_left_cancel₀ (prime_cast_ne_zero (p := p))
  rw [mul_prime_fermatIterStep, zero_pow hp.out.ne_zero, sub_self, mul_zero]

/-- Vanishing of `fermatIterStep` at `1 : ℤ_[p]`. -/
theorem fermatIterStep_one : PadicInt.fermatIterStep p (1 : ℤ_[p]) = 0 := by
  simpa using fermatIterStep_unit_eq_mul_fermatQuotient (1 : ℤ_[p]ˣ)

/-- All iterates of `fermatIterMap` fix `0 : ℤ_[p]`. -/
theorem fermatIterMap_zero_val (i : ℕ) : PadicInt.fermatIterMap p i (0 : ℤ_[p]) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [PadicInt.fermatIterMap_succ, ContinuousMap.comp_apply, ih, fermatIterStep_zero]

/-- Positive successor iterates of `fermatIterMap` send `1 : ℤ_[p]` to `0`. -/
theorem fermatIterMap_succ_one (i : ℕ) : PadicInt.fermatIterMap p (i + 1) (1 : ℤ_[p]) = 0 := by
  rw [fermatIterMap_add, fermatIterMap_one_apply, fermatIterStep_one, fermatIterMap_zero_val]

/-- Every positive iterate `i ≥ 1` of `fermatIterMap` sends `1 : ℤ_[p]` to `0`. -/
theorem fermatIterMap_one_val {i : ℕ} (hi : 1 ≤ i) :
    PadicInt.fermatIterMap p i (1 : ℤ_[p]) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact fermatIterMap_succ_one k

/-- Compatibility between `fermatIterStep p (n : ℤ_[p])` and `Int.fermatQuotient p n`
when `p ∤ n`. -/
theorem fermatIterStep_intCast_eq_mul_fermatQuotient {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    PadicInt.fermatIterStep p (n : ℤ_[p]) =
      (n : ℤ_[p]) * (Int.fermatQuotient p n : ℤ_[p]) := by
  have hu : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hn
  rcases hu with ⟨u, hu_eq⟩
  have hcast : (Int.fermatQuotient p n : ℤ_[p]) = PadicInt.fermatQuotient u :=
    Int.cast_fermatQuotient_eq_padicInt u hu_eq
  rw [← hu_eq, fermatIterStep_unit_eq_mul_fermatQuotient, hcast]

/-- Modulo-`p` bridge between `fermatIterStep p (n : ℤ_[p])` and `ZMod.fermatQuotient p n`
when `p ∤ n`. -/
theorem toZMod_fermatIterStep_intCast_of_not_dvd {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    PadicInt.toZMod (PadicInt.fermatIterStep p (n : ℤ_[p])) =
      (n : ZMod p) * ZMod.fermatQuotient p n := by
  have hu : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hn
  rcases hu with ⟨u, hu_eq⟩
  rw [← hu_eq, fermatIterStep_unit_eq_mul_fermatQuotient, map_mul,
    ← PadicInt.fermatQuotientMod_def,
    ← ZMod.fermatQuotient_eq_padicInt_fermatQuotientMod u hu_eq, hu_eq, map_intCast]

end Bridge

section Dynamics

variable {p : ℕ} [hp : Fact p.Prime]

/-- Norm preservation at units: `‖fermatIterStep p u‖ = ‖fermatQuotient u‖`. -/
theorem norm_fermatIterStep_unit (u : ℤ_[p]ˣ) :
    ‖PadicInt.fermatIterStep p (u : ℤ_[p])‖ = ‖PadicInt.fermatQuotient u‖ := by
  rw [fermatIterStep_unit_eq_mul_fermatQuotient, PadicInt.norm_def, PadicInt.coe_mul, norm_mul,
    ← PadicInt.norm_def, ← PadicInt.norm_def, PadicInt.norm_units, one_mul]

/-- Valuation preservation at units:
`(fermatIterStep p u).valuation = (fermatQuotient u).valuation`. -/
theorem valuation_fermatIterStep_unit (u : ℤ_[p]ˣ) :
    (PadicInt.fermatIterStep p (u : ℤ_[p])).valuation = (PadicInt.fermatQuotient u).valuation := by
  rw [fermatIterStep_unit_eq_mul_fermatQuotient]
  by_cases hq : PadicInt.fermatQuotient u = 0
  · simp [hq]
  · rw [PadicInt.valuation_mul u.ne_zero hq, PadicInt.valuation_eq_zero_of_isUnit u.isUnit,
      zero_add]

/-- For `p ∣ x` in `ℤ_[p]`, the cofactor `x ^ (p - 1) - 1` is a `p`-adic unit. -/
theorem isUnit_pow_sub_one_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    IsUnit (x ^ (p - 1) - 1) := by
  have hdvd : (p : ℤ_[p]) ∣ -(x ^ (p - 1)) := by
    have hpow : (p : ℤ_[p]) ∣ x ^ (p - 1) :=
      dvd_pow hx (Nat.sub_ne_zero_of_lt hp.out.one_lt)
    exact dvd_neg.mpr hpow
  have hu : IsUnit (1 + -(x ^ (p - 1))) := PadicInt.isUnit_one_add_of_dvd hdvd
  simpa [sub_eq_add_neg] using hu.neg

private lemma mul_prime_fermatIterStep_eq_mul_pow_pred (x : ℤ_[p]) :
    (p : ℤ_[p]) * PadicInt.fermatIterStep p x = x * (x ^ (p - 1) - 1) := by
  rw [mul_prime_fermatIterStep, pow_prime_eq_mul_pow_pred]
  ring

/-- On nonzero multiples of `p`, `fermatIterStep p x ≠ 0`. -/
theorem fermatIterStep_ne_zero_of_dvd {x : ℤ_[p]} (hx0 : x ≠ 0) (hx : (p : ℤ_[p]) ∣ x) :
    PadicInt.fermatIterStep p x ≠ 0 := by
  intro h0
  have hmul := mul_prime_fermatIterStep_eq_mul_pow_pred x
  rw [h0, mul_zero] at hmul
  have hu : x ^ (p - 1) - 1 ≠ 0 := (isUnit_pow_sub_one_of_dvd hx).ne_zero
  rcases mul_eq_zero.mp hmul.symm with h | h
  · exact hx0 h
  · exact hu h

/-- Norm expansion on `pℤ_[p]`: if `p ∣ x`, then `‖fermatIterStep p x‖ = p * ‖x‖`. -/
theorem norm_fermatIterStep_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    ‖PadicInt.fermatIterStep p x‖ = (p : ℝ) * ‖x‖ := by
  have hnorm := congrArg (‖·‖) (mul_prime_fermatIterStep_eq_mul_pow_pred x)
  have hunit_norm : ‖((x ^ (p - 1) - 1 : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]
    exact isUnit_pow_sub_one_of_dvd hx
  have hp_norm : ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← PadicInt.norm_def, PadicInt.norm_p]
  rw [PadicInt.norm_def, PadicInt.coe_mul, norm_mul,
    PadicInt.norm_def, PadicInt.coe_mul, norm_mul, hp_norm, hunit_norm, mul_one] at hnorm
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  calc
    ‖PadicInt.fermatIterStep p x‖
      = ‖((PadicInt.fermatIterStep p x : ℤ_[p]) : ℚ_[p])‖ := PadicInt.norm_def
    _ = (p : ℝ) * ((p : ℝ)⁻¹ * ‖((PadicInt.fermatIterStep p x : ℤ_[p]) : ℚ_[p])‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpR, one_mul]
    _ = (p : ℝ) * ‖(x : ℚ_[p])‖ := by rw [hnorm]
    _ = (p : ℝ) * ‖x‖ := by rw [PadicInt.norm_def]

/-- Valuation drop on `pℤ_[p]`: if `x ≠ 0` and `p ∣ x`, then
`(fermatIterStep p x).valuation = x.valuation - 1`. -/
theorem valuation_fermatIterStep_of_dvd {x : ℤ_[p]} (hx0 : x ≠ 0) (hx : (p : ℤ_[p]) ∣ x) :
    (PadicInt.fermatIterStep p x).valuation = x.valuation - 1 := by
  have hstep0 : PadicInt.fermatIterStep p x ≠ 0 := fermatIterStep_ne_zero_of_dvd hx0 hx
  have hval := congrArg PadicInt.valuation (mul_prime_fermatIterStep_eq_mul_pow_pred x)
  have hu := isUnit_pow_sub_one_of_dvd hx
  rw [PadicInt.valuation_mul (prime_cast_ne_zero (p := p)) hstep0,
    PadicInt.valuation_mul hx0 hu.ne_zero, PadicInt.valuation_p,
    PadicInt.valuation_eq_zero_of_isUnit hu, add_zero] at hval
  omega

private lemma pow_dvd_fermatIterStep_of_pow_succ_dvd {x : ℤ_[p]} {m : ℕ}
    (hx : (p : ℤ_[p]) ^ (m + 1) ∣ x) :
    (p : ℤ_[p]) ^ m ∣ PadicInt.fermatIterStep p x := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨c * (((p : ℤ_[p]) ^ (m + 1) * c) ^ (p - 1) - 1), ?_⟩
  apply mul_left_cancel₀ (prime_cast_ne_zero (p := p))
  rw [mul_prime_fermatIterStep, pow_prime_eq_mul_pow_pred, pow_succ']
  ring

/-- Iterated divisibility drop: if `p ^ k ∣ x`, then `p ^ (k - j) ∣ fermatIterMap p j x` for all
`j ≤ k`. -/
theorem pow_sub_dvd_fermatIterMap {x : ℤ_[p]} {k j : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x) (hj : j ≤ k) :
    (p : ℤ_[p]) ^ (k - j) ∣ PadicInt.fermatIterMap p j x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    have ih' := ih hj'
    have hsplit : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsplit] at ih'
    rw [PadicInt.fermatIterMap_succ, ContinuousMap.comp_apply]
    exact pow_dvd_fermatIterStep_of_pow_succ_dvd ih'

/-- Iterated norm expansion: if `p ^ k ∣ x`, then `‖fermatIterMap p j x‖ = p ^ j * ‖x‖` for all
`j ≤ k`. -/
theorem norm_fermatIterMap_of_pow_dvd {x : ℤ_[p]} {k j : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hj : j ≤ k) :
    ‖PadicInt.fermatIterMap p j x‖ = (p : ℝ) ^ j * ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    have hdvd_j : (p : ℤ_[p]) ^ (k - j) ∣ PadicInt.fermatIterMap p j x :=
      pow_sub_dvd_fermatIterMap hx hj'
    have hdvd_one : (p : ℤ_[p]) ∣ PadicInt.fermatIterMap p j x := by
      have hk_pos : 1 ≤ k - j := by omega
      exact dvd_trans (by simpa using pow_dvd_pow (p : ℤ_[p]) hk_pos) hdvd_j
    rw [PadicInt.fermatIterMap_succ, ContinuousMap.comp_apply, norm_fermatIterStep_of_dvd hdvd_one,
      ih hj', pow_succ']
    ring

/-- Iterated valuation drop: if `x ≠ 0` and `p ^ k ∣ x`, then
`(fermatIterMap p j x).valuation = x.valuation - j` and `fermatIterMap p j x ≠ 0` for all
`j ≤ k`. -/
theorem valuation_fermatIterMap_of_pow_dvd {x : ℤ_[p]} {k j : ℕ} (hx0 : x ≠ 0)
    (hx : (p : ℤ_[p]) ^ k ∣ x) (hj : j ≤ k) :
    (PadicInt.fermatIterMap p j x).valuation = x.valuation - j ∧
      PadicInt.fermatIterMap p j x ≠ 0 := by
  induction j with
  | zero => simp [hx0]
  | succ j ih =>
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    obtain ⟨hval_j, hne_j⟩ := ih hj'
    have hdvd_j : (p : ℤ_[p]) ^ (k - j) ∣ PadicInt.fermatIterMap p j x :=
      pow_sub_dvd_fermatIterMap hx hj'
    have hdvd_one : (p : ℤ_[p]) ∣ PadicInt.fermatIterMap p j x := by
      have hk_pos : 1 ≤ k - j := by omega
      exact dvd_trans (by simpa using pow_dvd_pow (p : ℤ_[p]) hk_pos) hdvd_j
    rw [PadicInt.fermatIterMap_succ, ContinuousMap.comp_apply]
    refine ⟨?_, fermatIterStep_ne_zero_of_dvd hne_j hdvd_one⟩
    rw [valuation_fermatIterStep_of_dvd hne_j hdvd_one, hval_j]
    omega

/-- Exact norm trajectory along a non-Teichm\"uller unit orbit up to the unit arrival index
`k + 1 = v_p(q_p(u)) + 1`. -/
theorem norm_fermatIterMap_unit_orbit {u : ℤ_[p]ˣ} (hu : PadicInt.fermatQuotient u ≠ 0) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ (PadicInt.fermatQuotient u).valuation + 1) :
    ‖PadicInt.fermatIterMap p i (u : ℤ_[p])‖ =
      (p : ℝ) ^ (-(((PadicInt.fermatQuotient u).valuation + 1 - i : ℕ) : ℤ)) := by
  set k := (PadicInt.fermatQuotient u).valuation
  set x₁ := PadicInt.fermatIterMap p 1 (u : ℤ_[p])
  have hx₁_eq : x₁ = (u : ℤ_[p]) * PadicInt.fermatQuotient u :=
    fermatIterMap_one_unit_eq_mul_fermatQuotient u
  have hx₁_ne : x₁ ≠ 0 := by
    rw [hx₁_eq]
    exact mul_ne_zero u.ne_zero hu
  have hx₁_val : x₁.valuation = k := by
    rw [hx₁_eq, PadicInt.valuation_mul u.ne_zero hu,
      PadicInt.valuation_eq_zero_of_isUnit u.isUnit, zero_add]
  have hx₁_dvd : (p : ℤ_[p]) ^ k ∣ x₁ := by
    have hmem : x₁ ∈ (Ideal.span {(p : ℤ_[p]) ^ k} : Ideal ℤ_[p]) :=
      (PadicInt.mem_span_pow_iff_le_valuation x₁ hx₁_ne k).mpr hx₁_val.ge
    exact Ideal.mem_span_singleton.mp hmem
  have hx₁_norm : ‖x₁‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hx₁_ne, hx₁_val]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hj : j ≤ k := by omega
  have hshift : PadicInt.fermatIterMap p (j + 1) (u : ℤ_[p]) = PadicInt.fermatIterMap p j x₁ :=
    fermatIterMap_add j 1 (u : ℤ_[p])
  rw [hshift, norm_fermatIterMap_of_pow_dvd hx₁_dvd hj, hx₁_norm]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [← zpow_natCast (p : ℝ) j, ← zpow_add₀ hpR]
  congr 1
  omega

/-- At step `v_p(q_p(u)) + 1`, the iterated Fermat quotient of a non-Teichm\"uller unit lands
in `ℤ_[p]ˣ`. -/
theorem isUnit_fermatIterMap_succ_valuation {u : ℤ_[p]ˣ} (hu : PadicInt.fermatQuotient u ≠ 0) :
    IsUnit (PadicInt.fermatIterMap p ((PadicInt.fermatQuotient u).valuation + 1) (u : ℤ_[p])) := by
  rw [PadicInt.isUnit_iff, norm_fermatIterMap_unit_orbit hu (by omega) le_rfl]
  simp

/-- Wieferich criterion via `fermatIterStep`: `IsWieferichUnit u ↔ p ∣ fermatIterStep p u`. -/
theorem isWieferichUnit_iff_dvd_fermatIterStep (u : ℤ_[p]ˣ) :
    PadicInt.IsWieferichUnit u ↔ (p : ℤ_[p]) ∣ PadicInt.fermatIterStep p (u : ℤ_[p]) := by
  rw [PadicInt.isWieferichUnit_iff, fermatIterStep_unit_eq_mul_fermatQuotient]
  exact u.isUnit.dvd_mul_left.symm

/-- Wieferich criterion via `fermatIterMap`: `IsWieferichUnit u ↔ p ∣ fermatIterMap p 1 u`. -/
theorem isWieferichUnit_iff_dvd_fermatIterMap_one (u : ℤ_[p]ˣ) :
    PadicInt.IsWieferichUnit u ↔ (p : ℤ_[p]) ∣ PadicInt.fermatIterMap p 1 (u : ℤ_[p]) := by
  simpa using isWieferichUnit_iff_dvd_fermatIterStep u

/-- Norm characterization of Wieferich units: `IsWieferichUnit u ↔ ‖fermatIterStep p u‖ < 1`. -/
theorem isWieferichUnit_iff_norm_fermatIterStep_lt_one (u : ℤ_[p]ˣ) :
    PadicInt.IsWieferichUnit u ↔ ‖PadicInt.fermatIterStep p (u : ℤ_[p])‖ < 1 := by
  rw [isWieferichUnit_iff_dvd_fermatIterStep, PadicInt.norm_lt_one_iff_dvd]

/-- Norm characterization via `fermatIterMap`: `IsWieferichUnit u ↔ ‖fermatIterMap p 1 u‖ < 1`. -/
theorem isWieferichUnit_iff_norm_fermatIterMap_one_lt_one (u : ℤ_[p]ˣ) :
    PadicInt.IsWieferichUnit u ↔ ‖PadicInt.fermatIterMap p 1 (u : ℤ_[p])‖ < 1 := by
  simpa using isWieferichUnit_iff_norm_fermatIterStep_lt_one u

/-- Non-Wieferich units are precisely those where `fermatIterStep p u` is a unit. -/
theorem not_isWieferichUnit_iff_isUnit_fermatIterStep (u : ℤ_[p]ˣ) :
    ¬ PadicInt.IsWieferichUnit u ↔ IsUnit (PadicInt.fermatIterStep p (u : ℤ_[p])) := by
  rw [isWieferichUnit_iff_dvd_fermatIterStep, ← PadicInt.not_isUnit_iff_dvd, not_not]

/-- Non-Wieferich units are precisely those where `‖fermatIterStep p u‖ = 1`. -/
theorem not_isWieferichUnit_iff_norm_fermatIterStep_eq_one (u : ℤ_[p]ˣ) :
    ¬ PadicInt.IsWieferichUnit u ↔ ‖PadicInt.fermatIterStep p (u : ℤ_[p])‖ = 1 := by
  rw [not_isWieferichUnit_iff_isUnit_fermatIterStep, PadicInt.isUnit_iff]

/-- Wieferich subgroup membership via `toZMod (fermatIterStep p u) = 0`. -/
theorem mem_wieferichSubgroup_iff_toZMod_fermatIterStep_eq_zero (u : ℤ_[p]ˣ) :
    u ∈ PadicInt.wieferichSubgroup p ↔
      PadicInt.toZMod (PadicInt.fermatIterStep p (u : ℤ_[p])) = 0 := by
  rw [PadicInt.mem_wieferichSubgroup_iff, isWieferichUnit_iff_dvd_fermatIterStep,
    PadicInt.toZMod_eq_zero_iff_dvd]

/-- Residue modulo `p` of `fermatIterStep p u` for a unit `u : ℤ_[p]ˣ`. -/
theorem toZMod_fermatIterStep_unit (u : ℤ_[p]ˣ) :
    PadicInt.toZMod (PadicInt.fermatIterStep p (u : ℤ_[p])) =
      PadicInt.toZMod (u : ℤ_[p]) * PadicInt.fermatQuotientMod u := by
  rw [fermatIterStep_unit_eq_mul_fermatQuotient, map_mul, PadicInt.fermatQuotientMod_def]

end Dynamics

section Teichmuller

variable {p : ℕ} [hp : Fact p.Prime]

/-- Characterization of `fermatIterStep p x = 0` as the Frobenius equation `x ^ p = x` in `ℤ_[p]`.
-/
theorem fermatIterStep_eq_zero_iff_pow_eq_self (x : ℤ_[p]) :
    PadicInt.fermatIterStep p x = 0 ↔ x ^ p = x := by
  rw [← mul_right_inj' (prime_cast_ne_zero (p := p)), mul_prime_fermatIterStep, mul_zero,
    sub_eq_zero]

/-- On units, `fermatIterStep p u = 0` if and only if `fermatQuotient u = 0`. -/
theorem fermatIterStep_eq_zero_iff_fermatQuotient_eq_zero (u : ℤ_[p]ˣ) :
    PadicInt.fermatIterStep p (u : ℤ_[p]) = 0 ↔ PadicInt.fermatQuotient u = 0 := by
  rw [fermatIterStep_unit_eq_mul_fermatQuotient, mul_eq_zero, or_iff_right u.ne_zero]

/-- **Teichm\"uller fixed-point equivalence**: for every unit `u : ℤ_[p]ˣ`,
`fermatIterMap p 1 u = 0 ↔ (u : ℤ_[p]) ^ (p - 1) = 1`. -/
theorem fermatIterMap_teichmullerFixedPoint_iff (u : ℤ_[p]ˣ) :
    PadicInt.fermatIterMap p 1 (u : ℤ_[p]) = 0 ↔ (u : ℤ_[p]) ^ (p - 1) = 1 := by
  rw [fermatIterMap_one_apply, fermatIterStep_eq_zero_iff_fermatQuotient_eq_zero,
    PadicInt.fermatQuotient_eq_zero_iff_pow_eq_one]

/-- All positive iterates `fermatIterMap p i u` vanish if and only if `u ∈ μ_{p-1}(ℤ_[p])`. -/
theorem fermatIterMap_forall_pos_eq_zero_iff_mem_rootsOfUnity (u : ℤ_[p]ˣ) :
    (∀ i, 1 ≤ i → PadicInt.fermatIterMap p i (u : ℤ_[p]) = 0) ↔
      u ∈ rootsOfUnity (p - 1) ℤ_[p] := by
  constructor
  · intro h
    rw [← PadicInt.fermatQuotient_eq_zero_iff_mem_rootsOfUnity,
      ← fermatIterStep_eq_zero_iff_fermatQuotient_eq_zero, ← fermatIterMap_one_apply]
    exact h 1 le_rfl
  · intro hu i hi
    have h1 : PadicInt.fermatIterMap p 1 (u : ℤ_[p]) = 0 := by
      rw [fermatIterMap_one_apply, fermatIterStep_eq_zero_iff_fermatQuotient_eq_zero]
      exact PadicInt.fermatQuotient_eq_zero_iff_mem_rootsOfUnity.mpr hu
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [fermatIterMap_add, h1, fermatIterMap_zero_val]

/-- If `u` lies in the Teichm\"uller subgroup `μ_{p-1}(ℤ_[p])`, all successor iterates vanish, and
in any Teichm\"uller--principal decomposition `u = t * η` (`t ∈ μ_{p-1}`, `η ∈ U^(1)`),
`fermatIterMap p 1 u = 0` holds if and only if the principal-unit factor `η` equals `1`. -/
theorem fermatIterMap_teichmuller_prod_fst (u : ℤ_[p]ˣ) :
    (u ∈ rootsOfUnity (p - 1) ℤ_[p] →
      ∀ i : ℕ, PadicInt.fermatIterMap p (i + 1) (u : ℤ_[p]) = 0) ∧
    (∀ t ∈ rootsOfUnity (p - 1) ℤ_[p], ∀ η ∈ TauCeti.unitsPrincipal p 1,
      u = t * η → (PadicInt.fermatIterMap p 1 (u : ℤ_[p]) = 0 ↔ η = 1)) := by
  refine ⟨?_, ?_⟩
  · intro hu i
    exact (fermatIterMap_forall_pos_eq_zero_iff_mem_rootsOfUnity u).mpr hu (i + 1) (by omega)
  · intro t ht η hη huv
    constructor
    · intro hzero
      have hu_mem : u ∈ rootsOfUnity (p - 1) ℤ_[p] := by
        rw [← PadicInt.fermatQuotient_eq_zero_iff_mem_rootsOfUnity,
          ← fermatIterStep_eq_zero_iff_fermatQuotient_eq_zero, ← fermatIterMap_one_apply]
        exact hzero
      have hη_mem : η ∈ rootsOfUnity (p - 1) ℤ_[p] := by
        have hη_eq : η = t⁻¹ * u := eq_inv_mul_of_mul_eq huv.symm
        rw [hη_eq]
        exact (rootsOfUnity (p - 1) ℤ_[p]).mul_mem
          ((rootsOfUnity (p - 1) ℤ_[p]).inv_mem ht) hu_mem
      have h1 : TauCeti.padicIntUnitsEquivProd p η = (⟨η, hη_mem⟩, 1) := by
        apply (TauCeti.padicIntUnitsEquivProd p).symm.injective
        rw [(TauCeti.padicIntUnitsEquivProd p).symm_apply_apply η,
          TauCeti.padicIntUnitsEquivProd_symm_apply]
        simp
      have h2 : TauCeti.padicIntUnitsEquivProd p η = (1, ⟨η, hη⟩) := by
        apply (TauCeti.padicIntUnitsEquivProd p).symm.injective
        rw [(TauCeti.padicIntUnitsEquivProd p).symm_apply_apply η,
          TauCeti.padicIntUnitsEquivProd_symm_apply]
        simp
      have hsnd := congrArg Prod.snd (h1.symm.trans h2)
      exact congrArg Subtype.val hsnd.symm
    · intro hη1
      subst hη1
      rw [huv, mul_one]
      exact (fermatIterMap_forall_pos_eq_zero_iff_mem_rootsOfUnity t).mpr ht 1 le_rfl

private lemma one_add_mul_pow_eq_linear_add_sq (R : Type*) [CommRing R] (a b : R) (k : ℕ) :
    ∃ w : R, (1 + a * b) ^ k = 1 + (k : R) * a * b + a ^ 2 * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + (k : R) * b ^ 2 + a * b * w, ?_⟩
    rw [pow_succ, hw]
    push_cast
    ring

private lemma mem_unitsPrincipal_two_iff_isWieferichUnit_of_mem_one {η : ℤ_[p]ˣ}
    (hη : η ∈ TauCeti.unitsPrincipal p 1) :
    PadicInt.IsWieferichUnit η ↔ η ∈ TauCeti.unitsPrincipal p 2 := by
  rw [← PadicInt.mem_wieferichSubgroup_iff,
    PadicInt.mem_wieferichSubgroup_iff_pow_mem_unitsPrincipal,
    TauCeti.mem_unitsPrincipal_iff, TauCeti.mem_unitsPrincipal_iff,
    Units.val_pow_eq_pow_val]
  rw [TauCeti.mem_unitsPrincipal_iff, pow_one] at hη
  rcases hη with ⟨z, hz⟩
  have hη_eq : (η : ℤ_[p]) = 1 + (p : ℤ_[p]) * z := eq_add_of_sub_eq' hz
  obtain ⟨w, hw⟩ := one_add_mul_pow_eq_linear_add_sq ℤ_[p] (p : ℤ_[p]) z (p - 1)
  rw [hη_eq, hw]
  have hsub : 1 + ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) * z + (p : ℤ_[p]) ^ 2 * w - 1 =
      (p : ℤ_[p]) * ((p : ℤ_[p]) * (z + w) - z) := by
    have hcast : ((p - 1 : ℕ) : ℤ_[p]) = (p : ℤ_[p]) - 1 := by
      rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
    rw [hcast]
    ring
  rw [hsub, sq, mul_dvd_mul_iff_left (prime_cast_ne_zero (p := p))]
  constructor
  · intro hdvd
    have hpdvd_z : (p : ℤ_[p]) ∣ z := by
      have h1 : (p : ℤ_[p]) ∣ (p : ℤ_[p]) * (z + w) := dvd_mul_right _ _
      exact (dvd_sub_right h1).mp hdvd
    rcases hpdvd_z with ⟨c, rfl⟩
    exact ⟨c, by ring⟩
  · intro hdvd
    have hpdvd_z : (p : ℤ_[p]) ∣ z := by
      rcases hdvd with ⟨c, hc⟩
      exact ⟨c, mul_left_cancel₀ (prime_cast_ne_zero (p := p)) (by linear_combination hc)⟩
    exact dvd_sub (dvd_mul_right _ _) hpdvd_z

/-- Canonical Teichm\"uller--principal decomposition of every unit `u : ℤ_[p]ˣ`, exhibiting the
Teichm\"uller factor `t`, principal factor `η`, exact `fermatQuotient` invariance, fixed-point
equivalence, and Wieferich level-`2` characterization. -/
theorem exists_teichmuller_decomposition_fermatIterMap (u : ℤ_[p]ˣ) :
    ∃ t ∈ rootsOfUnity (p - 1) ℤ_[p], ∃ η ∈ TauCeti.unitsPrincipal p 1,
      u = t * η ∧
      PadicInt.toZMod (t : ℤ_[p]) = PadicInt.toZMod (u : ℤ_[p]) ∧
      PadicInt.fermatQuotient u = PadicInt.fermatQuotient η ∧
      (PadicInt.fermatIterMap p 1 (u : ℤ_[p]) = 0 ↔ η = 1) ∧
      (PadicInt.IsWieferichUnit u ↔ η ∈ TauCeti.unitsPrincipal p 2) := by
  let pair := TauCeti.padicIntUnitsEquivProd p u
  have huv : u = (pair.1 : ℤ_[p]ˣ) * (pair.2 : ℤ_[p]ˣ) := by
    have hsymm' : (pair.1 : ℤ_[p]ˣ) * (pair.2 : ℤ_[p]ˣ) = u := by simp [pair]
    exact hsymm'.symm
  have ht0 : PadicInt.fermatQuotient (pair.1 : ℤ_[p]ˣ) = 0 :=
    PadicInt.fermatQuotient_eq_zero_iff_mem_rootsOfUnity.mpr pair.1.2
  have hq : PadicInt.fermatQuotient u = PadicInt.fermatQuotient (pair.2 : ℤ_[p]ˣ) := by
    rw [huv, PadicInt.fermatQuotient_mul, ht0, zero_add, mul_zero, zero_mul, add_zero]
  refine ⟨pair.1, pair.1.2, pair.2, pair.2.2, huv,
    TauCeti.toZMod_padicIntUnitsEquivProd_apply_fst u, hq,
    (fermatIterMap_teichmuller_prod_fst u).2 pair.1 pair.1.2 pair.2 pair.2.2 huv, ?_⟩
  rw [PadicInt.isWieferichUnit_iff, hq, ← PadicInt.isWieferichUnit_iff]
  exact mem_unitsPrincipal_two_iff_isWieferichUnit_of_mem_one pair.2.2

end Teichmuller

section LogarithmicAndTaylor

variable {p : ℕ} [hp : Fact p.Prime]

/-- Exact multiplicative rule for `fermatIterStep` across all `x, y : ℤ_[p]`. -/
theorem fermatIterStep_mul (x y : ℤ_[p]) :
    PadicInt.fermatIterStep p (x * y) =
      y * PadicInt.fermatIterStep p x + x * PadicInt.fermatIterStep p y +
        (p : ℤ_[p]) * PadicInt.fermatIterStep p x * PadicInt.fermatIterStep p y := by
  apply mul_left_cancel₀ (prime_cast_ne_zero (p := p))
  have hx : x ^ p = x + (p : ℤ_[p]) * PadicInt.fermatIterStep p x := by
    linear_combination -(mul_prime_fermatIterStep x)
  have hy : y ^ p = y + (p : ℤ_[p]) * PadicInt.fermatIterStep p y := by
    linear_combination -(mul_prime_fermatIterStep y)
  rw [mul_prime_fermatIterStep, mul_pow, hx, hy]
  ring

/-- Modulo-`p` Leibniz derivation rule for `fermatIterStep` on all `x, y : ℤ_[p]`. -/
theorem toZMod_fermatIterStep_mul (x y : ℤ_[p]) :
    PadicInt.toZMod (PadicInt.fermatIterStep p (x * y)) =
      PadicInt.toZMod y * PadicInt.toZMod (PadicInt.fermatIterStep p x) +
        PadicInt.toZMod x * PadicInt.toZMod (PadicInt.fermatIterStep p y) := by
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr dvd_rfl
  rw [fermatIterStep_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, hp0,
    zero_mul, zero_mul, add_zero]

/-- Modulo-`p` power-derivative rule for `fermatIterStep` on all `x : ℤ_[p]` and `k : ℕ`. -/
theorem toZMod_fermatIterStep_pow (x : ℤ_[p]) (k : ℕ) :
    PadicInt.toZMod (PadicInt.fermatIterStep p (x ^ k)) =
      (k : ZMod p) * (PadicInt.toZMod x) ^ (k - 1) *
        PadicInt.toZMod (PadicInt.fermatIterStep p x) := by
  induction k with
  | zero => simp [fermatIterStep_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, toZMod_fermatIterStep_mul, ih]
      simp only [Nat.add_sub_cancel, map_pow]
      rw [pow_succ' (PadicInt.toZMod x) k]
      push_cast
      ring

/-- Unit logarithmic-derivative law modulo `p` via `u⁻¹ * fermatIterStep p u`. -/
theorem toZMod_inv_mul_fermatIterStep_mul (u v : ℤ_[p]ˣ) :
    PadicInt.toZMod
        ((((u * v)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
          PadicInt.fermatIterStep p ((u * v : ℤ_[p]ˣ) : ℤ_[p])) =
      PadicInt.toZMod
          (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PadicInt.fermatIterStep p (u : ℤ_[p])) +
        PadicInt.toZMod
          (((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PadicInt.fermatIterStep p (v : ℤ_[p])) := by
  rw [inv_mul_fermatIterStep_unit, inv_mul_fermatIterStep_unit, inv_mul_fermatIterStep_unit,
    ← PadicInt.fermatQuotientMod_def, ← PadicInt.fermatQuotientMod_def,
    ← PadicInt.fermatQuotientMod_def, PadicInt.fermatQuotientMod_mul]

/-- Exact congruence `q_p(u v) ≡ q_p(u) + q_p(v) (mod p)` in `ℤ_[p]`. -/
theorem dvd_fermatQuotient_mul_sub_add (u v : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ∣
      PadicInt.fermatQuotient (u * v) -
        (PadicInt.fermatQuotient u + PadicInt.fermatQuotient v) := by
  refine ⟨PadicInt.fermatQuotient u * PadicInt.fermatQuotient v, ?_⟩
  rw [PadicInt.fermatQuotient_mul]
  ring

private lemma pow_sq_dvd_add_mul_prime_pow_sub_pow (x z : ℤ_[p]) :
    (p : ℤ_[p]) ^ 2 ∣ (x + (p : ℤ_[p]) * z) ^ p - x ^ p := by
  rw [add_pow, Finset.sum_range_succ]
  have hlast : x ^ p * ((p : ℤ_[p]) * z) ^ (p - p) * (p.choose p : ℤ_[p]) = x ^ p := by
    simp
  rw [hlast, add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  have hk_lt : k < p := Finset.mem_range.mp hk
  by_cases hlastk : k = p - 1
  · subst hlastk
    have hp_sub : p - (p - 1) = 1 := by
      have := hp.out.pos
      omega
    have hchoose : p.choose (p - 1) = p := by
      rw [Nat.choose_symm hp.out.one_lt.le, Nat.choose_one_right]
    rw [hp_sub, hchoose, pow_one]
    refine ⟨x ^ (p - 1) * z, ?_⟩
    ring
  · have hge2 : 2 ≤ p - k := by omega
    rw [mul_pow]
    have hdvd_p : (p : ℤ_[p]) ^ 2 ∣ (p : ℤ_[p]) ^ (p - k) := pow_dvd_pow _ hge2
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd_p _) _) _

/-- Exact `p`-divisibility of the Taylor `p`-shift remainder
`fermatIterStep p (x + p * z) - (fermatIterStep p x - z)` for every prime `p` (including `p = 2`).
-/
theorem dvd_fermatIterStep_add_mul_prime_sub (x z : ℤ_[p]) :
    (p : ℤ_[p]) ∣
      PadicInt.fermatIterStep p (x + (p : ℤ_[p]) * z) - (PadicInt.fermatIterStep p x - z) := by
  rw [← mul_dvd_mul_iff_left (prime_cast_ne_zero (p := p)), ← sq]
  have hid :
      (p : ℤ_[p]) *
          (PadicInt.fermatIterStep p (x + (p : ℤ_[p]) * z) -
            (PadicInt.fermatIterStep p x - z)) =
        (x + (p : ℤ_[p]) * z) ^ p - x ^ p := by
    rw [mul_sub, mul_sub, mul_prime_fermatIterStep, mul_prime_fermatIterStep]
    ring
  rw [hid]
  exact pow_sq_dvd_add_mul_prime_pow_sub_pow x z

/-- Uniform Taylor `p`-shift law modulo `p` for `fermatIterStep` across all primes `p`
(including `p = 2`):
`toZMod (fermatIterStep p (x + p * z)) = toZMod (fermatIterStep p x) - toZMod z`. -/
theorem toZMod_fermatIterStep_add_mul_prime (x z : ℤ_[p]) :
    PadicInt.toZMod (PadicInt.fermatIterStep p (x + (p : ℤ_[p]) * z)) =
      PadicInt.toZMod (PadicInt.fermatIterStep p x) - PadicInt.toZMod z := by
  have h0 :
      PadicInt.toZMod
          (PadicInt.fermatIterStep p (x + (p : ℤ_[p]) * z) -
            (PadicInt.fermatIterStep p x - z)) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (dvd_fermatIterStep_add_mul_prime_sub x z)
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0

/-- Specialization of the Taylor `p`-shift law at `x = 0`:
`toZMod (fermatIterStep p (p * z)) = -toZMod z`. -/
theorem toZMod_fermatIterStep_mul_prime (z : ℤ_[p]) :
    PadicInt.toZMod (PadicInt.fermatIterStep p ((p : ℤ_[p]) * z)) = -PadicInt.toZMod z := by
  simpa [fermatIterStep_zero] using toZMod_fermatIterStep_add_mul_prime (0 : ℤ_[p]) z

/-- `p^2`-periodicity of `toZMod ∘ fermatIterStep` on `ℤ_[p]`. -/
theorem toZMod_fermatIterStep_add_mul_sq (x z : ℤ_[p]) :
    PadicInt.toZMod (PadicInt.fermatIterStep p (x + (p : ℤ_[p]) ^ 2 * z)) =
      PadicInt.toZMod (PadicInt.fermatIterStep p x) := by
  have h : x + (p : ℤ_[p]) ^ 2 * z = x + (p : ℤ_[p]) * ((p : ℤ_[p]) * z) := by ring
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr dvd_rfl
  rw [h, toZMod_fermatIterStep_add_mul_prime, map_mul, hp0, zero_mul, sub_zero]

/-- Taylor `p`-shift law for `PadicInt.fermatQuotientMod` on units. -/
theorem fermatQuotientMod_add_mul_prime {u v : ℤ_[p]ˣ} (z : ℤ_[p])
    (h : (v : ℤ_[p]) = (u : ℤ_[p]) + (p : ℤ_[p]) * z) :
    PadicInt.fermatQuotientMod v =
      PadicInt.fermatQuotientMod u - PadicInt.toZMod z * (PadicInt.toZMod (u : ℤ_[p]))⁻¹ := by
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr dvd_rfl
  have hstep :
      PadicInt.toZMod (PadicInt.fermatIterStep p (v : ℤ_[p])) =
        PadicInt.toZMod (PadicInt.fermatIterStep p (u : ℤ_[p])) - PadicInt.toZMod z := by
    rw [h, toZMod_fermatIterStep_add_mul_prime]
  rw [toZMod_fermatIterStep_unit, toZMod_fermatIterStep_unit] at hstep
  have huv : PadicInt.toZMod (v : ℤ_[p]) = PadicInt.toZMod (u : ℤ_[p]) := by
    rw [h, map_add, map_mul, hp0, zero_mul, add_zero]
  rw [huv] at hstep
  have hu0 : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := by
    rw [ne_eq, PadicInt.toZMod_eq_zero_iff_dvd]
    exact PadicInt.irreducible_p.not_dvd_isUnit u.isUnit
  have hmul :
      PadicInt.toZMod (u : ℤ_[p]) * PadicInt.fermatQuotientMod v =
        PadicInt.toZMod (u : ℤ_[p]) *
          (PadicInt.fermatQuotientMod u -
            PadicInt.toZMod z * (PadicInt.toZMod (u : ℤ_[p]))⁻¹) := by
    rw [mul_sub, hstep, mul_left_comm, mul_inv_cancel₀ hu0, mul_one]
  exact mul_left_cancel₀ hu0 hmul

end LogarithmicAndTaylor

section WieferichMersenneFermat

/-- The canonical unit `2 ∈ ℤ_[p]ˣ` for an odd prime `p ≠ 2`. -/
noncomputable def twoUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ℤ_[p]ˣ :=
  (PadicInt.isUnit_two hp2).unit

/-- Definitional characterization of `twoUnit p hp2` for any proof of `IsUnit (2 : ℤ_[p])`. -/
theorem twoUnit_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h : IsUnit (2 : ℤ_[p])) :
    twoUnit p hp2 = h.unit := by
  ext
  rfl

/-- Underlying `ℤ_[p]` coercion of `twoUnit p hp2`. -/
@[simp, grind =]
theorem coe_twoUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((twoUnit p hp2 : ℤ_[p]ˣ) : ℤ_[p]) = 2 := by
  rw [twoUnit_def p hp2 (PadicInt.isUnit_two hp2), IsUnit.unit_spec]

/-- Characterization of `IsWieferichUnit (twoUnit p hp2)` as `p ^ 2 ∣ 2 ^ (p - 1) - 1`. -/
theorem isWieferichUnit_two_iff_sq_dvd_pow_sub_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    PadicInt.IsWieferichUnit (twoUnit p hp2) ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  rw [PadicInt.isWieferichUnit_iff_sq_dvd, coe_twoUnit]
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  have hcast : ((2 ^ (p - 1) - 1 : ℕ) : ℤ_[p]) = (2 : ℤ_[p]) ^ (p - 1) - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  rw [← hcast, PadicInt.pow_p_dvd_natCast_iff]

/-- Characterization of `IsWieferichUnit (twoUnit p hp2)` as `ZMod.fermatQuotient p 2 = 0`. -/
theorem isWieferichUnit_two_iff_zmod_fermatQuotient_eq_zero {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    PadicInt.IsWieferichUnit (twoUnit p hp2) ↔ ZMod.fermatQuotient p 2 = 0 := by
  have hq : ZMod.fermatQuotient p (2 : ℤ) = PadicInt.fermatQuotientMod (twoUnit p hp2) :=
    ZMod.fermatQuotient_eq_padicInt_fermatQuotientMod (twoUnit p hp2) (by simp)
  rw [hq, PadicInt.fermatQuotientMod_def, PadicInt.toZMod_eq_zero_iff_dvd,
    ← PadicInt.isWieferichUnit_iff]

/-- Characterization of `IsWieferichUnit (twoUnit p hp2)` as `p ∣ fermatIterMap p 1 2`. -/
theorem isWieferichUnit_two_iff_dvd_fermatIterMap_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PadicInt.IsWieferichUnit (twoUnit p hp2) ↔
      (p : ℤ_[p]) ∣ PadicInt.fermatIterMap p 1 (2 : ℤ_[p]) := by
  rw [isWieferichUnit_iff_dvd_fermatIterMap_one, coe_twoUnit]

/-- Modular characterization `IsWieferichUnit (twoUnit p hp2) ↔ (2 : ZMod (p ^ 2)) ^ (p - 1) = 1`.
-/
theorem isWieferichUnit_two_iff_zmod_pow_sq_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PadicInt.IsWieferichUnit (twoUnit p hp2) ↔ (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  rw [isWieferichUnit_two_iff_sq_dvd_pow_sub_one, ← ZMod.natCast_eq_zero_iff]
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

private lemma one_add_mul_pow_modEq_sq (p a : ℤ) (k : ℕ) :
    (1 + p * a) ^ k ≡ 1 + (k : ℤ) * p * a [ZMOD p ^ 2] := by
  obtain ⟨w, hw⟩ := one_add_mul_pow_eq_linear_add_sq ℤ p a k
  rw [Int.modEq_iff_dvd]
  exact ⟨-w, by linear_combination -hw⟩

private lemma two_zmod_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)

private lemma orderOf_two_zmod_eq_of_dvd_mersenne {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hdvd : p ∣ mersenne q) :
    orderOf (2 : ZMod p) = q := by
  have hpow : (2 : ZMod p) ^ q = 1 := by
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
    have hm : (mersenne q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [mersenne, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hm
    exact hm
  have hdvd_ord : orderOf (2 : ZMod p) ∣ q := orderOf_dvd_of_pow_eq_one hpow
  rcases hq.eq_one_or_self_of_dvd _ hdvd_ord with h1 | hq_eq
  · exfalso
    have h2 : (2 : ZMod p) = 1 := by
      have := pow_orderOf_eq_one (2 : ZMod p)
      rwa [h1, pow_one] at this
    have hp1 : p ∣ 1 := by
      have hsub : ((1 : ℕ) : ZMod p) = 0 := by
        calc ((1 : ℕ) : ZMod p) = (2 : ZMod p) - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr h2
      exact (ZMod.natCast_eq_zero_iff 1 p).mp hsub
    exact Nat.Prime.not_dvd_one Fact.out hp1
  · exact hq_eq

private lemma not_dvd_cofactor_of_mul_eq_pred {p d k : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hk : p - 1 = d * k) : ¬ p ∣ k := by
  have hk_pos : 0 < k := by
    rcases k with _ | k
    · have : p - 1 = 0 := by simp [hk]
      have := hp.one_lt
      omega
    · exact Nat.succ_pos k
  have hk_lt : k < p := by
    have : k ≤ d * k := Nat.le_mul_of_pos_left k hd
    have hp_pos := hp.pos
    omega
  exact Nat.not_dvd_of_pos_of_lt hk_pos hk_lt

/-- **Mersenne base-`2` Wieferich criterion**: if `q` is prime and `p` is an odd prime dividing
`mersenne q = 2 ^ q - 1`, then `p ^ 2 ∣ mersenne q` if and only if `twoUnit p hp2` is a `p`-adic
Wieferich unit. -/
theorem isWieferichUnit_two_iff_sq_dvd_mersenne {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime)
    (hp2 : p ≠ 2) (hdvd : p ∣ mersenne q) :
    p ^ 2 ∣ mersenne q ↔ PadicInt.IsWieferichUnit (twoUnit p hp2) := by
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (two_zmod_ne_zero hp2)
  have hord : orderOf (2 : ZMod p) = q := orderOf_two_zmod_eq_of_dvd_mersenne hq hdvd
  have hq_dvd : q ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hflt
  rcases hq_dvd with ⟨k, hk⟩
  have hnot_dvd_k : ¬ p ∣ k := not_dvd_cofactor_of_mul_eq_pred hp.out hq.pos hk
  rw [isWieferichUnit_two_iff_sq_dvd_pow_sub_one]
  rcases hdvd with ⟨m, hm⟩
  have hmZ : (2 : ℤ) ^ q = 1 + (p : ℤ) * (m : ℤ) := by
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
    have hm' : 2 ^ q - 1 = p * m := by simpa [mersenne] using hm
    zify [h1] at hm'
    linarith
  have hpowZ : (2 : ℤ) ^ (p - 1) ≡ 1 + (k : ℤ) * (p : ℤ) * (m : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [hk, pow_mul, hmZ]
    exact one_add_mul_pow_modEq_sq (p : ℤ) (m : ℤ) k
  have hdvd_iff : p ^ 2 ∣ 2 ^ (p - 1) - 1 ↔ p ∣ m := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub h1]
    push_cast
    have hmod' : (2 : ℤ) ^ (p - 1) - 1 ≡ (k : ℤ) * (p : ℤ) * (m : ℤ) [ZMOD (p : ℤ) ^ 2] := by
      simpa using hpowZ.sub_right 1
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod'
    constructor
    · intro hdvd_lhs
      have hdvd_rhs : (p : ℤ) ^ 2 ∣ (k : ℤ) * (p : ℤ) * (m : ℤ) := by
        obtain ⟨c, hc⟩ := hdvd_lhs
        exact ⟨c + d, by linear_combination hc + hd⟩
      have hdvd_km : (p : ℤ) ∣ (k : ℤ) * (m : ℤ) := by
        rw [sq, mul_comm (k : ℤ) (p : ℤ), mul_assoc (p : ℤ) (k : ℤ) (m : ℤ),
          mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hdvd_rhs
        exact hdvd_rhs
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      rcases hpZ.dvd_or_dvd hdvd_km with hpk | hpm
      · exact absurd (Int.natCast_dvd_natCast.mp hpk) hnot_dvd_k
      · exact Int.natCast_dvd_natCast.mp hpm
    · rintro ⟨c, hc⟩
      have hdvd_rhs : (p : ℤ) ^ 2 ∣ (k : ℤ) * (p : ℤ) * (m : ℤ) :=
        ⟨(k : ℤ) * (c : ℤ), by rw [hc]; push_cast; ring⟩
      obtain ⟨e, he⟩ := hdvd_rhs
      exact ⟨e - d, by linear_combination he - hd⟩
  rw [hdvd_iff, hm, sq, mul_dvd_mul_iff_left hp.out.ne_zero]

/-- Unconditional Mersenne implication: `p ^ 2 ∣ mersenne q → IsWieferichUnit (twoUnit p hp2)`
for prime `q` and odd prime `p`. -/
theorem isWieferichUnit_two_of_sq_dvd_mersenne {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hp2 : p ≠ 2) (hdvd2 : p ^ 2 ∣ mersenne q) :
    PadicInt.IsWieferichUnit (twoUnit p hp2) :=
  (isWieferichUnit_two_iff_sq_dvd_mersenne hq hp2
    (dvd_trans (dvd_pow_self p (by decide)) hdvd2)).mp hdvd2

private lemma orderOf_two_zmod_eq_of_dvd_fermatNumber {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hdvd : p ∣ Nat.fermatNumber n) :
    orderOf (2 : ZMod p) = 2 ^ (n + 1) := by
  have hfn : (Nat.fermatNumber n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have h2n : (2 : ZMod p) ^ (2 ^ n) = -1 := by
    rw [Nat.fermatNumber] at hfn
    push_cast at hfn
    exact eq_neg_of_add_eq_zero_left hfn
  have h2n1 : (2 : ZMod p) ^ (2 ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul, h2n]
    norm_num
  have hdvd_ord : orderOf (2 : ZMod p) ∣ 2 ^ (n + 1) := orderOf_dvd_of_pow_eq_one h2n1
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  have hr_eq' : r = n + 1 := by
    by_contra hne
    have hr_le_n : r ≤ n := by omega
    have hpow_n : (2 : ZMod p) ^ (2 ^ n) = 1 := by
      have hd : 2 ^ r ∣ 2 ^ n := Nat.pow_dvd_pow 2 hr_le_n
      rcases hd with ⟨c, hc⟩
      rw [hc, pow_mul, ← hr_eq, pow_orderOf_eq_one, one_pow]
    rw [h2n] at hpow_n
    have h2zero : (2 : ZMod p) = 0 := by linear_combination -hpow_n
    exact two_zmod_ne_zero hp2 h2zero
  rw [hr_eq, hr_eq']

/-- **Fermat-number base-`2` Wieferich criterion**: if `p` is an odd prime dividing the `n`-th
Fermat number `F_n = 2 ^ (2 ^ n) + 1`, then `p ^ 2 ∣ F_n` if and only if `twoUnit p hp2` is a
`p`-adic Wieferich unit. -/
theorem isWieferichUnit_two_iff_sq_dvd_fermatNumber {p : ℕ} [hp : Fact p.Prime] (n : ℕ)
    (hp2 : p ≠ 2) (hdvd : p ∣ Nat.fermatNumber n) :
    p ^ 2 ∣ Nat.fermatNumber n ↔ PadicInt.IsWieferichUnit (twoUnit p hp2) := by
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (two_zmod_ne_zero hp2)
  have hord : orderOf (2 : ZMod p) = 2 ^ (n + 1) :=
    orderOf_two_zmod_eq_of_dvd_fermatNumber hp2 hdvd
  have hdvd_p1 : 2 ^ (n + 1) ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hflt
  rcases hdvd_p1 with ⟨k, hk⟩
  have hnot_dvd_k : ¬ p ∣ k := not_dvd_cofactor_of_mul_eq_pred hp.out (by positivity) hk
  rw [isWieferichUnit_two_iff_sq_dvd_pow_sub_one]
  rcases hdvd with ⟨m, hm⟩
  have hmZ : (2 : ℤ) ^ (2 ^ n) = (p : ℤ) * (m : ℤ) - 1 := by
    have hm' : 2 ^ 2 ^ n + 1 = p * m := by simpa [Nat.fermatNumber] using hm
    zify at hm'
    linarith
  have hsqZ : (2 : ℤ) ^ (2 ^ (n + 1)) =
      1 + (p : ℤ) * (-2 * (m : ℤ) + (p : ℤ) * (m : ℤ) ^ 2) := by
    rw [pow_succ, pow_mul, hmZ]
    ring
  have hpowZ :
      (2 : ℤ) ^ (p - 1) ≡
        1 + (k : ℤ) * (p : ℤ) * (-2 * (m : ℤ) + (p : ℤ) * (m : ℤ) ^ 2) [ZMOD (p : ℤ) ^ 2] := by
    rw [hk, pow_mul, hsqZ]
    exact one_add_mul_pow_modEq_sq (p : ℤ) (-2 * (m : ℤ) + (p : ℤ) * (m : ℤ) ^ 2) k
  have hdvd_iff : p ^ 2 ∣ 2 ^ (p - 1) - 1 ↔ p ∣ m := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub h1]
    push_cast
    have hmod' :
        (2 : ℤ) ^ (p - 1) - 1 ≡ -2 * (k : ℤ) * (p : ℤ) * (m : ℤ) [ZMOD (p : ℤ) ^ 2] := by
      have hsub := hpowZ.sub_right 1
      have hid :
          (1 + (k : ℤ) * (p : ℤ) * (-2 * (m : ℤ) + (p : ℤ) * (m : ℤ) ^ 2)) - 1 =
            -2 * (k : ℤ) * (p : ℤ) * (m : ℤ) + (p : ℤ) ^ 2 * ((k : ℤ) * (m : ℤ) ^ 2) := by
        ring
      rw [hid] at hsub
      exact hsub.trans (Int.modEq_iff_dvd.mpr ⟨-(k : ℤ) * (m : ℤ) ^ 2, by ring⟩)
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod'
    constructor
    · intro hdvd_lhs
      have hdvd_rhs : (p : ℤ) ^ 2 ∣ -2 * (k : ℤ) * (p : ℤ) * (m : ℤ) := by
        obtain ⟨c, hc⟩ := hdvd_lhs
        exact ⟨c + d, by linear_combination hc + hd⟩
      have hdvd_2km : (p : ℤ) ∣ (2 * (k : ℤ)) * (m : ℤ) := by
        have hdvd_pos : (p : ℤ) ^ 2 ∣ (p : ℤ) * (2 * (k : ℤ) * (m : ℤ)) := by
          have : (p : ℤ) * (2 * (k : ℤ) * (m : ℤ)) = -(-2 * (k : ℤ) * (p : ℤ) * (m : ℤ)) := by
            ring
          rw [this]
          exact dvd_neg.mpr hdvd_rhs
        rwa [sq, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)] at hdvd_pos
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      rcases hpZ.dvd_or_dvd hdvd_2km with hp2k | hpm
      · rcases hpZ.dvd_or_dvd hp2k with hp2_dvd | hpk
        · exact absurd (Int.natCast_dvd_natCast.mp hp2_dvd)
            (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.out.two_le hp2.symm))
        · exact absurd (Int.natCast_dvd_natCast.mp hpk) hnot_dvd_k
      · exact Int.natCast_dvd_natCast.mp hpm
    · rintro ⟨c, hc⟩
      have hdvd_rhs : (p : ℤ) ^ 2 ∣ -2 * (k : ℤ) * (p : ℤ) * (m : ℤ) :=
        ⟨-2 * (k : ℤ) * (c : ℤ), by rw [hc]; push_cast; ring⟩
      obtain ⟨e, he⟩ := hdvd_rhs
      exact ⟨e - d, by linear_combination he - hd⟩
  rw [hdvd_iff, hm, sq, mul_dvd_mul_iff_left hp.out.ne_zero]

/-- Unconditional Fermat-number implication:
`p ^ 2 ∣ Nat.fermatNumber n → IsWieferichUnit (twoUnit p hp2)` for an odd prime `p`. -/
theorem isWieferichUnit_two_of_sq_dvd_fermatNumber {p : ℕ} [Fact p.Prime] (n : ℕ) (hp2 : p ≠ 2)
    (hdvd2 : p ^ 2 ∣ Nat.fermatNumber n) :
    PadicInt.IsWieferichUnit (twoUnit p hp2) :=
  (isWieferichUnit_two_iff_sq_dvd_fermatNumber n hp2
    (dvd_trans (dvd_pow_self p (by decide)) hdvd2)).mp hdvd2

end WieferichMersenneFermat

section ConcreteWitnesses

private lemma not_isWieferichUnit_two_of_not_sq_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hndvd : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    ¬ PadicInt.IsWieferichUnit (twoUnit p hp2) := by
  rwa [isWieferichUnit_two_iff_sq_dvd_pow_sub_one]

private lemma norm_fermatIterMap_one_two_eq_one_of_not_isWieferichUnit {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hnot : ¬ PadicInt.IsWieferichUnit (twoUnit p hp2)) :
    ‖PadicInt.fermatIterMap p 1 (2 : ℤ_[p])‖ = 1 := by
  have h1 : ‖PadicInt.fermatIterStep p ((twoUnit p hp2 : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 :=
    (not_isWieferichUnit_iff_norm_fermatIterStep_eq_one (twoUnit p hp2)).mp hnot
  simpa using h1

private lemma fermatIterMap_one_two_ne_zero_of_norm_eq_one {p : ℕ} [Fact p.Prime]
    (hnorm : ‖PadicInt.fermatIterMap p 1 (2 : ℤ_[p])‖ = 1) :
    PadicInt.fermatIterMap p 1 (2 : ℤ_[p]) ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- Non-Wieferich witness at `p = 3`: `¬ IsWieferichUnit (twoUnit 3 _)`. -/
theorem not_isWieferichUnit_two_three :
    ¬ PadicInt.IsWieferichUnit (twoUnit 3 (by decide)) :=
  not_isWieferichUnit_two_of_not_sq_dvd (p := 3) (by decide) (by decide)

/-- Unit-norm witness at `p = 3`: `‖fermatIterMap 3 1 2‖ = 1`. -/
theorem norm_fermatIterMap_one_two_three :
    ‖PadicInt.fermatIterMap 3 1 (2 : ℤ_[3])‖ = 1 :=
  norm_fermatIterMap_one_two_eq_one_of_not_isWieferichUnit (by decide) not_isWieferichUnit_two_three

/-- Nonvanishing witness at `p = 3`: `fermatIterMap 3 1 2 ≠ 0`. -/
theorem fermatIterMap_one_two_three_ne_zero :
    PadicInt.fermatIterMap 3 1 (2 : ℤ_[3]) ≠ 0 :=
  fermatIterMap_one_two_ne_zero_of_norm_eq_one norm_fermatIterMap_one_two_three

/-- Non-Wieferich witness at `p = 5`: `¬ IsWieferichUnit (twoUnit 5 _)`. -/
theorem not_isWieferichUnit_two_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ PadicInt.IsWieferichUnit (twoUnit 5 (by decide)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_isWieferichUnit_two_of_not_sq_dvd (p := 5) (by decide) (by decide)

/-- Unit-norm witness at `p = 5`: `‖fermatIterMap 5 1 2‖ = 1`. -/
theorem norm_fermatIterMap_one_two_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ‖PadicInt.fermatIterMap 5 1 (2 : ℤ_[5])‖ = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact norm_fermatIterMap_one_two_eq_one_of_not_isWieferichUnit (by decide)
    not_isWieferichUnit_two_five

/-- Nonvanishing witness at `p = 5`: `fermatIterMap 5 1 2 ≠ 0`. -/
theorem fermatIterMap_one_two_five_ne_zero :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    PadicInt.fermatIterMap 5 1 (2 : ℤ_[5]) ≠ 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact fermatIterMap_one_two_ne_zero_of_norm_eq_one norm_fermatIterMap_one_two_five

/-- Non-Wieferich witness at `p = 7`: `¬ IsWieferichUnit (twoUnit 7 _)`. -/
theorem not_isWieferichUnit_two_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ¬ PadicInt.IsWieferichUnit (twoUnit 7 (by decide)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact not_isWieferichUnit_two_of_not_sq_dvd (p := 7) (by decide) (by decide)

/-- Unit-norm witness at `p = 7`: `‖fermatIterMap 7 1 2‖ = 1`. -/
theorem norm_fermatIterMap_one_two_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ‖PadicInt.fermatIterMap 7 1 (2 : ℤ_[7])‖ = 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact norm_fermatIterMap_one_two_eq_one_of_not_isWieferichUnit (by decide)
    not_isWieferichUnit_two_seven

/-- Nonvanishing witness at `p = 7`: `fermatIterMap 7 1 2 ≠ 0`. -/
theorem fermatIterMap_one_two_seven_ne_zero :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    PadicInt.fermatIterMap 7 1 (2 : ℤ_[7]) ≠ 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact fermatIterMap_one_two_ne_zero_of_norm_eq_one norm_fermatIterMap_one_two_seven

private lemma zmod_1093_sq_step {a b : ℕ} {c : ZMod (1093 ^ 2)}
    (h1 : (2 : ZMod (1093 ^ 2)) ^ a = c) (h2 : c ^ 2 = (b : ZMod (1093 ^ 2))) :
    (2 : ZMod (1093 ^ 2)) ^ (a * 2) = (b : ZMod (1093 ^ 2)) := by
  rw [pow_mul, h1, h2]

private lemma two_pow_1092_zmod_sq_eq_one : (2 : ZMod (1093 ^ 2)) ^ 1092 = 1 := by
  have h16 : (2 : ZMod (1093 ^ 2)) ^ 16 = (65536 : ℕ) := by decide
  have h32 := zmod_1093_sq_step h16 (by decide : ((65536 : ℕ) : ZMod (1093 ^ 2)) ^ 2 = (204141 : ℕ))
  have h64 := zmod_1093_sq_step h32 (by decide : ((204141 : ℕ) : ZMod (1093 ^ 2)) ^ 2 =
    (606814 : ℕ))
  have h128 := zmod_1093_sq_step h64 (by decide : ((606814 : ℕ) : ZMod (1093 ^ 2)) ^ 2 =
    (153273 : ℕ))
  have h256 := zmod_1093_sq_step h128 (by decide : ((153273 : ℕ) : ZMod (1093 ^ 2)) ^ 2 =
    (1034593 : ℕ))
  have h512 := zmod_1093_sq_step h256 (by decide : ((1034593 : ℕ) : ZMod (1093 ^ 2)) ^ 2 =
    (1064629 : ℕ))
  have h1024 := zmod_1093_sq_step h512 (by decide : ((1064629 : ℕ) : ZMod (1093 ^ 2)) ^ 2 =
    (917050 : ℕ))
  have hpow : (2 : ZMod (1093 ^ 2)) ^ 1092 =
      (2 : ZMod (1093 ^ 2)) ^ 1024 * (2 : ZMod (1093 ^ 2)) ^ 64 *
        (2 : ZMod (1093 ^ 2)) ^ 4 := by
    rw [← pow_add, ← pow_add]
  have h4 : (2 : ZMod (1093 ^ 2)) ^ 4 = (16 : ℕ) := by decide
  calc (2 : ZMod (1093 ^ 2)) ^ 1092
      = (2 : ZMod (1093 ^ 2)) ^ 1024 * (2 : ZMod (1093 ^ 2)) ^ 64 *
          (2 : ZMod (1093 ^ 2)) ^ 4 := hpow
    _ = ((917050 : ℕ) : ZMod (1093 ^ 2)) * (606814 : ℕ) * (16 : ℕ) := by rw [h1024, h64, h4]
    _ = 1 := by decide

/-- Positive Wieferich prime witness at `p = 1093`: `IsWieferichUnit (twoUnit 1093 _)`. -/
theorem isWieferichUnit_two_1093 :
    let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
    PadicInt.IsWieferichUnit (twoUnit 1093 (by decide)) := by
  let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
  exact (isWieferichUnit_two_iff_zmod_pow_sq_eq_one (p := 1093) (by decide)).mpr
    two_pow_1092_zmod_sq_eq_one

/-- Exact divisibility witness at `p = 1093`: `1093 ∣ fermatIterStep 1093 2`. -/
theorem dvd_fermatIterStep_two_1093 :
    let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
    (1093 : ℤ_[1093]) ∣ PadicInt.fermatIterStep 1093 (2 : ℤ_[1093]) := by
  let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
  simpa using (isWieferichUnit_iff_dvd_fermatIterStep (twoUnit 1093 (by decide))).mp
    isWieferichUnit_two_1093

/-- Strict norm contraction witness at `p = 1093`: `‖fermatIterMap 1093 1 2‖ < 1`. -/
theorem norm_fermatIterMap_one_two_1093_lt_one :
    let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
    ‖PadicInt.fermatIterMap 1093 1 (2 : ℤ_[1093])‖ < 1 := by
  let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
  simpa using (isWieferichUnit_iff_norm_fermatIterMap_one_lt_one (twoUnit 1093 (by decide))).mp
    isWieferichUnit_two_1093

/-- Fixed-point witness at `-1` for every odd prime `p`: `fermatIterMap p 1 (-1) = 0`. -/
theorem fermatIterMap_neg_one_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    PadicInt.fermatIterMap p 1 (-1 : ℤ_[p]) = 0 := by
  have heven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  simpa using (fermatIterMap_teichmullerFixedPoint_iff (-1 : ℤ_[p]ˣ)).mpr heven.neg_one_pow

/-- Concrete non-`±1` Teichm\"uller fixed-point witness at `p = 5`: lifting `2 ∈ (ZMod 5)ˣ` via
`TauCeti.teichmuller` yields `u : ℤ_[5]ˣ` with `u ≠ 1`, `u ^ 2 ≠ 1`, and
`fermatIterMap 5 1 u = 0`. -/
theorem exists_teichmuller_fixedPoint_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ u : ℤ_[5]ˣ, u ≠ 1 ∧ u ^ 2 ≠ 1 ∧ PadicInt.fermatIterMap 5 1 (u : ℤ_[5]) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let x : (IsLocalRing.ResidueField ℤ_[5])ˣ :=
    Units.map (IsLocalRing.residue ℤ_[5] : ℤ_[5] →* IsLocalRing.ResidueField ℤ_[5])
      (twoUnit 5 (by decide))
  let u : ℤ_[5]ˣ := TauCeti.teichmuller ℤ_[5] x
  refine ⟨u, ?_, ?_, ?_⟩
  · intro hu1
    have hx1 : x = 1 := by
      have hres := TauCeti.unitsMap_residue_teichmuller ℤ_[5] x
      change Units.map (IsLocalRing.residue ℤ_[5] : ℤ_[5] →* IsLocalRing.ResidueField ℤ_[5]) u = x
        at hres
      rw [hu1, map_one] at hres
      exact hres.symm
    have h2eq1 : IsLocalRing.residue ℤ_[5] (2 : ℤ_[5]) = 1 := by
      have := congrArg Units.val hx1
      simpa [x] using this
    have h1zero : IsLocalRing.residue ℤ_[5] (1 : ℤ_[5]) = 0 := by
      calc IsLocalRing.residue ℤ_[5] (1 : ℤ_[5])
          = IsLocalRing.residue ℤ_[5] ((2 : ℤ_[5]) - 1) := by norm_num
        _ = IsLocalRing.residue ℤ_[5] (2 : ℤ_[5]) - 1 := by rw [map_sub, map_one]
        _ = 0 := by rw [h2eq1, sub_self]
    rw [map_one] at h1zero
    exact one_ne_zero h1zero
  · intro hu2
    have hx2 : x ^ 2 = 1 := by
      have hres := TauCeti.unitsMap_residue_teichmuller ℤ_[5] x
      change Units.map (IsLocalRing.residue ℤ_[5] : ℤ_[5] →* IsLocalRing.ResidueField ℤ_[5]) u = x
        at hres
      rw [← hres, ← map_pow, hu2, map_one]
    have h2sq : IsLocalRing.residue ℤ_[5] (2 : ℤ_[5]) * IsLocalRing.residue ℤ_[5] (2 : ℤ_[5]) =
        1 := by
      have := congrArg Units.val hx2
      simpa [x, pow_two] using this
    have h4eq1 : IsLocalRing.residue ℤ_[5] (4 : ℤ_[5]) = 1 := by
      calc IsLocalRing.residue ℤ_[5] (4 : ℤ_[5])
          = IsLocalRing.residue ℤ_[5] ((2 : ℤ_[5]) * (2 : ℤ_[5])) := by norm_num
        _ = IsLocalRing.residue ℤ_[5] (2 : ℤ_[5]) * IsLocalRing.residue ℤ_[5] (2 : ℤ_[5]) := by
            rw [map_mul]
        _ = 1 := h2sq
    have h3zero : IsLocalRing.residue ℤ_[5] (3 : ℤ_[5]) = 0 := by
      calc IsLocalRing.residue ℤ_[5] (3 : ℤ_[5])
          = IsLocalRing.residue ℤ_[5] ((4 : ℤ_[5]) - 1) := by norm_num
        _ = IsLocalRing.residue ℤ_[5] (4 : ℤ_[5]) - 1 := by rw [map_sub, map_one]
        _ = 0 := by rw [h4eq1, sub_self]
    have h3unit : IsUnit (3 : ℤ_[5]) := PadicInt.isUnit_natCast_iff.mpr (by decide)
    have h3ne0 : IsLocalRing.residue ℤ_[5] (3 : ℤ_[5]) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit (3 : ℤ_[5])).mpr h3unit
    exact h3ne0 h3zero
  · have hpow : u ^ 4 = 1 := by
      have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[5]) = 5 := PadicInt.card_residueField 5
      have ht := TauCeti.teichmuller_pow_card_sub_one ℤ_[5] x
      simpa [u, hcard] using ht
    rw [fermatIterMap_teichmullerFixedPoint_iff]
    simpa [Units.ext_iff] using hpow

end ConcreteWitnesses

end PaperLib.NumberTheory.Padics
