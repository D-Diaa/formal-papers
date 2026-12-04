/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stickelberger Integrality, Kummer–Bernoulli Congruences, and Leopoldt–Spiegelung Duality

Textbook foundations for the rational and integral Stickelberger ideal, generalized first Bernoulli
numbers $B_{1, \chi}$, Voronoï–Kummer–Stickelberger modulo-$\ell$ Bernoulli congruences,
Teichmüller $\omega^k$ eigenspace idempotents modulo $\ell^m$, Herbrand–Stickelberger odd-component
vanishing, and Leopoldt's Spiegelungssatz (Kummer reflection rank inequality) (L. C. Washington,
*Introduction to Cyclotomic Fields*, Graduate Texts in Math., Vol. 83, 2nd ed., Springer, 1997,
Chapters 6 and 10; C. Soulé, *Invent. Math.* **55** (1979), 251–295; J. Herbrand, *J. Math. Pures
Appl.* (9) **11** (1932), 417–441; K. A. Ribet, *Invent. Math.* **34** (1976), 151–162).

Building upon `CircularUnitIndex`, we formalize:
1. Rational and integral Stickelberger elements $\theta(n) \in
   \mathbb{Q}[(\mathbb{Z}/n\mathbb{Z})^\times]$ and $(c - \sigma_c)\theta(n) \in
   \mathbb{Z}[(\mathbb{Z}/n\mathbb{Z})^\times]$ for $\gcd(c, n) = 1$ with explicit Euclidean floor
   coefficients $\lfloor c \cdot r(\sigma^{-1}) / n \rfloor \in \mathbb{Z}$ (Washington Lemma 6.9)
   and conjugation plus-part identity $\langle a/n \rangle + \langle -a/n \rangle = 1$.
2. Generalized first Bernoulli numbers $B_{1, \chi} = \sum_{a \in G_n} \chi(a) (\langle a/n \rangle
   - 1/2)$, the exact modulo-$n^2$ Voronoï–Stickelberger power-moment congruence, Kummer's
   $\ell$-integrality $\ell \nmid \mathrm{den}(B_{2i})$ for $(\ell - 1) \nmid 2i$ (from von
   Staudt–Clausen), and the exact equivalence $\ell \mid \mathrm{num}(B_{2i}) \iff \ell^2 \mid
   \sum_{a=1}^{\ell-1} a^{2i} \iff \ell \mid M_{\ell, c, 2i}$ for $2 \le 2i \le \ell - 3$.
3. Orthogonal Teichmüller $\omega^k$ idempotents $e_k = (\ell - 1)^{-1} \sum_{\delta \in \Delta}
   \omega(\delta)^{-k} \delta$ modulo $\ell^m$ and Herbrand–Stickelberger vanishing
   $M[\omega^{1-2i}] = 0$ whenever $\Theta_c$ annihilates $M$ and the Stickelberger eigenvalue is
   invertible.
4. Leopoldt's Spiegelung Kummer duality pairing between odd $\ell$-torsion $A[\omega^{1-i}]$ and
   unramified Kummer radicals over even $A[\omega^i]$, proving the reflection rank inequality
   $\mathrm{rk}_\ell(A[\omega^{1-i}]) \le \mathrm{rk}_\ell(A[\omega^i]) + d$ and bridging global
   unit Kummer quotients to circular $S_\ell$-units via `CircularUnitIndex.circularKummerMulEquiv`.
5. Concrete regular prime producers ($\ell = 5, 2i = 2$ and $\ell = 7, 2i \in \{2, 4\}$), Kummer's
   first irregular prime pair $(\ell = 37, 2i = 32)$ proving $37 \mid \mathrm{num}(B_{32})$ directly
   on Mathlib's `bernoulli 32 : ℚ` with a tight rank-$1$ Spiegelung witness, and three drop-one
   sharpness counterexamples.

## Main definitions

* `unitModRep`, `fractionalStickelbergerTerm`, `stickelbergerRatCoeff`, `stickelbergerRatElement`,
  `galoisFrobUnit`, `integralStickelbergerQuot`, `integralStickelbergerElement`: rational and
  integral Stickelberger elements in `MonoidAlgebra ℚ (ZMod n)ˣ` and `MonoidAlgebra ℤ (ZMod n)ˣ`.
* `bernoulliOneLinear`, `generalizedBernoulliOne`, `unitPowerSum`, `stickelbergerPowerMoment`:
  generalized first Bernoulli numbers $B_{1, \chi}$ and Voronoï–Stickelberger power moments.
* `TeichmullerModuleAction`, `IsMultiplicativeDeltaAction`, `teichmullerEigenspace`,
  `teichmullerSumEndo`, `degreeInvertibleUnit`, `teichmullerIdempotent`, `stickelbergerEndo`,
  `stickelbergerOddEigenvalue`: Teichmüller projectors modulo $\ell^m$ and Stickelberger operators.
* `KummerSpiegelungPairing`, `IsExactSpiegelungPairing`: Kummer–Spiegelung reflection bridges.
* `scalarTeichmullerAction`, `regularFiveTrivialSpiegelung`, `irregular37SpiegelungPairing`: closed
  ground producers at $\ell \in \{5, 7, 37\}$.

## Main results

* `unitModRep_pos_and_lt`, `fractionalStickelbergerTerm_add_neg`, `stickelberger_integrality_coeff`,
  `stickelberger_integrality_groupRing`: Washington Lemma 6.9 integrality and conjugation symmetry.
* `generalizedBernoulliOne_of_sum_zero`, `voronoi_stickelberger_mod_sq_congruence`,
  `bernoulli_even_den_not_dvd_of_nonKummerPole`, `prime_dvd_bernoulli_num_iff_powerSum_mod_sq`,
  `prime_dvd_bernoulli_num_iff_stickelbergerMoment`: Kummer–Bernoulli–Stickelberger congruences.
* `teichmullerIdempotent_idem`, `stickelbergerEndo_eq_eigenvalue_on_odd_component`,
  `herbrand_stickelberger_vanishing_of_unit_eigenvalue`: eigenspace projection and vanishing.
* `leopoldt_spiegelung_rank_inequality`, `spiegelung_rank_le_of_subsingleton_defect`,
  `spiegelung_circular_unit_kummer_card`: Leopoldt's Spiegelungssatz and circular Kummer bridge.
* `ground_regular_primes_five_and_seven`, `ground_irregular_prime_thirty_seven_bernoulli_32`,
  `ground_irregular_thirty_seven_spiegelung`,
  `kummer_pole_and_trivial_multiplier_sharpness`, `spiegelung_drop_defect_sharpness`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, GTM 83, 2nd ed., Springer, 1997, Ch. 6 &
  Ch. 10.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295.
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section
noncomputable section

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex

namespace PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger

/-! ### 1. Rational and Integral Stickelberger Elements in $\mathbb{Q}[G_n]$ and $\mathbb{Z}[G_n]$
-/

/-- Canonical integer representative $r(a) \in \{1, \dots, n - 1\}$ of $a \in
(\mathbb{Z}/n\mathbb{Z})^\times$ (`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def unitModRep (n : ℕ) (a : (ZMod n)ˣ) : ℕ :=
  (a : ZMod n).val

/-- For $n \ge 2$ and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, $1 \le r(a) < n$
(`\label{thm:scu-hrs-stickelberger}`). -/
theorem unitModRep_pos_and_lt {n : ℕ} (hn : 2 ≤ n) (a : (ZMod n)ˣ) :
    1 ≤ unitModRep n a ∧ unitModRep n a < n := by
  have hne0 : NeZero n := ⟨by omega⟩
  dsimp only [unitModRep]
  refine ⟨?_, ZMod.val_lt (a : ZMod n)⟩
  have hval_ne : (a : ZMod n).val ≠ 0 := by
    intro h0
    have ha0 : (a : ZMod n) = 0 := (ZMod.val_eq_zero (a : ZMod n)).mp h0
    have h10 : ((a * a⁻¹ : (ZMod n)ˣ) : ZMod n) = 0 := by
      rw [Units.val_mul, ha0, zero_mul]
    rw [mul_inv_cancel, Units.val_one] at h10
    have hn1 : n = 1 := ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10.symm)
    omega
  omega

/-- Every unit representative $r(a)$ is coprime to $n$ (`\label{thm:scu-hrs-stickelberger}`). -/
theorem unitModRep_coprime {n : ℕ} (a : (ZMod n)ˣ) :
    (unitModRep n a).Coprime n :=
  ZMod.val_coe_unit_coprime a

/-- Fractional part $\langle a / n \rangle = r(a) / n \in \mathbb{Q}$ for $a \in
(\mathbb{Z}/n\mathbb{Z})^\times$ (`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def fractionalStickelbergerTerm (n : ℕ) (a : (ZMod n)ˣ) : ℚ :=
  (unitModRep n a : ℚ) / (n : ℚ)

/-- Rational Stickelberger coefficient $\theta(n)_\sigma = \langle \sigma^{-1} / n \rangle \in
\mathbb{Q}$ (`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def stickelbergerRatCoeff (n : ℕ) (σ : (ZMod n)ˣ) : ℚ :=
  fractionalStickelbergerTerm n σ⁻¹

/-- Rational Stickelberger group-ring element $\theta(n) = \sum_{\sigma \in G_n}
\langle \sigma^{-1} / n \rangle \sigma \in \mathbb{Q}[(\mathbb{Z}/n\mathbb{Z})^\times]$
(`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def stickelbergerRatElement (n : ℕ) [NeZero n] : MonoidAlgebra ℚ (ZMod n)ˣ :=
  ∑ σ : (ZMod n)ˣ, MonoidAlgebra.single σ (stickelbergerRatCoeff n σ)

/-- Strict interval bounds $0 < \langle a / n \rangle < 1$ for $n \ge 2$
(`\label{thm:scu-hrs-stickelberger}`). -/
theorem fractionalStickelbergerTerm_bounds {n : ℕ} (hn : 2 ≤ n) (a : (ZMod n)ˣ) :
    0 < fractionalStickelbergerTerm n a ∧ fractionalStickelbergerTerm n a < 1 := by
  obtain ⟨hge1, hlt⟩ := unitModRep_pos_and_lt hn a
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℚ) < (unitModRep n a : ℚ) := Nat.cast_pos.mpr (by omega)
  have hr_lt : (unitModRep n a : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hlt
  dsimp only [fractionalStickelbergerTerm]
  exact ⟨div_pos hr_pos hn_pos, (div_lt_one hn_pos).mpr hr_lt⟩

/-- Complex-conjugation identity $\langle a / n \rangle + \langle -a / n \rangle = 1$ for $n \ge 2$
(`\label{thm:scu-hrs-stickelberger}`). -/
theorem fractionalStickelbergerTerm_add_neg {n : ℕ} (hn : 2 ≤ n) (a : (ZMod n)ˣ) :
    fractionalStickelbergerTerm n a + fractionalStickelbergerTerm n (-a) = 1 := by
  have hne0 : NeZero n := ⟨by omega⟩
  obtain ⟨hge1, hlt⟩ := unitModRep_pos_and_lt hn a
  have ha_ne0 : (a : ZMod n) ≠ 0 := by
    intro h0
    have hv : unitModRep n a = 0 := by
      dsimp only [unitModRep]
      rw [h0, ZMod.val_zero]
    omega
  have hneg_val : unitModRep n (-a) = n - unitModRep n a := by
    dsimp only [unitModRep]
    rw [Units.val_neg, ZMod.neg_val]
    simp [ha_ne0]
  dsimp only [fractionalStickelbergerTerm]
  rw [hneg_val, Nat.cast_sub hlt.le]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]
  ring

/-- Plus-part norm identity $\theta(n)_\sigma + \theta(n)_{-\sigma} = 1$
(`(1 + \sigma_{-1})\theta(n) = N_{G_n}`) (`\label{thm:scu-hrs-stickelberger}`). -/
theorem stickelbergerRatCoeff_plus_part {n : ℕ} (hn : 2 ≤ n) (σ : (ZMod n)ˣ) :
    stickelbergerRatCoeff n σ + stickelbergerRatCoeff n (-σ) = 1 := by
  dsimp only [stickelbergerRatCoeff]
  have hinv_neg : (-σ)⁻¹ = -(σ⁻¹) := Units.ext (by simp)
  rw [hinv_neg]
  exact fractionalStickelbergerTerm_add_neg hn σ⁻¹

/-- Galois Frobenius automorphism $\sigma_c \in (\mathbb{Z}/n\mathbb{Z})^\times$ attached to $c$
coprime to $n$ (`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def galoisFrobUnit (n c : ℕ) (hc : c.Coprime n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime c hc

/-- Explicit integer Stickelberger floor coefficient $q_{c, \sigma} = \lfloor c \cdot
r(\sigma^{-1}) / n \rfloor \in \mathbb{Z}$ (`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def integralStickelbergerQuot (n c : ℕ) (σ : (ZMod n)ˣ) : ℤ :=
  (((c * unitModRep n σ⁻¹) / n : ℕ) : ℤ)

/-- Integral Stickelberger element $\Theta_c(n) = (c - \sigma_c)\theta(n) \in
\mathbb{Z}[(\mathbb{Z}/n\mathbb{Z})^\times]$ (`\label{def:scu-hrs-stickelberger}`). -/
@[expose] def integralStickelbergerElement (n c : ℕ) [NeZero n] : MonoidAlgebra ℤ (ZMod n)ˣ :=
  ∑ σ : (ZMod n)ˣ, MonoidAlgebra.single σ (integralStickelbergerQuot n c σ)

private theorem unitModRep_mul_frob {n c : ℕ} (hc : c.Coprime n) (b : (ZMod n)ˣ) :
    unitModRep n (b * galoisFrobUnit n c hc) = (c * unitModRep n b) % n := by
  dsimp only [unitModRep, galoisFrobUnit]
  rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

/-- **Stickelberger Coefficient Integrality Lemma** (Washington Lemma 6.9):
for $n \ge 2$ and $\gcd(c, n) = 1$, $c \cdot \theta(n)_\sigma - \theta(n)_{\sigma_c^{-1} \sigma} =
\lfloor c \cdot r(\sigma^{-1}) / n \rfloor \in \mathbb{Z}$ (`\label{thm:scu-hrs-stickelberger}`). -/
theorem stickelberger_integrality_coeff {n c : ℕ} (hn : 2 ≤ n) (hc : c.Coprime n)
    (σ : (ZMod n)ˣ) :
    (c : ℚ) * stickelbergerRatCoeff n σ -
      stickelbergerRatCoeff n ((galoisFrobUnit n c hc)⁻¹ * σ) =
      (integralStickelbergerQuot n c σ : ℚ) := by
  have hinv_eq : ((galoisFrobUnit n c hc)⁻¹ * σ)⁻¹ = σ⁻¹ * galoisFrobUnit n c hc := by
    rw [mul_inv_rev, inv_inv, mul_comm]
  dsimp only [stickelbergerRatCoeff, fractionalStickelbergerTerm, integralStickelbergerQuot]
  rw [hinv_eq, unitModRep_mul_frob hc σ⁻¹]
  have hdiv := (Nat.div_add_mod (c * unitModRep n σ⁻¹) n).symm
  have hdiv_q : ((c : ℚ) * (unitModRep n σ⁻¹ : ℚ)) =
      (n : ℚ) * (((c * unitModRep n σ⁻¹) / n : ℕ) : ℚ) +
        (((c * unitModRep n σ⁻¹) % n : ℕ) : ℚ) := by
    exact_mod_cast hdiv
  rw [Int.cast_natCast]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ hn_ne
  rw [sub_mul, mul_assoc (c : ℚ), div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne, hdiv_q]
  ring

private theorem finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert hat]

/-- **Group-Ring Integrality of $(c - \sigma_c)\theta(n)$ in $\mathbb{Q}[G_n]$**:
$(c - \sigma_c) \theta(n)$ equals the canonical image of `integralStickelbergerElement n c` inside
`MonoidAlgebra ℚ (ZMod n)ˣ` (`\label{thm:scu-hrs-stickelberger}`). -/
theorem stickelberger_integrality_groupRing {n c : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hc : c.Coprime n) :
    (c : ℚ) • stickelbergerRatElement n -
      MonoidAlgebra.single (galoisFrobUnit n c hc) (1 : ℚ) * stickelbergerRatElement n =
      MonoidAlgebra.ofCoeff
        (Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
          (integralStickelbergerElement n c).coeff) := by
  ext τ
  have hcoeff_rat : ∀ x : (ZMod n)ˣ,
      (stickelbergerRatElement n).coeff x = stickelbergerRatCoeff n x := by
    intro x
    dsimp only [stickelbergerRatElement]
    rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply, Finset.sum_eq_single x]
    · simp
    · intro b _ hbx
      simp [hbx]
    · exact fun habs ↦ absurd (Finset.mem_univ x) habs
  have hcoeff_int : (integralStickelbergerElement n c).coeff τ =
      integralStickelbergerQuot n c τ := by
    dsimp only [integralStickelbergerElement]
    rw [MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply, Finset.sum_eq_single τ]
    · simp
    · intro b _ hbτ
      simp [hbτ]
    · exact fun habs ↦ absurd (Finset.mem_univ τ) habs
  rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, MonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single_mul_apply, one_mul,
    MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, hcoeff_rat τ, hcoeff_rat _, hcoeff_int]
  exact stickelberger_integrality_coeff hn hc τ

/-! ### 2. Generalized Bernoulli Numbers $B_{1, \chi}$, Voronoï Congruence, and Integrality -/

/-- First Bernoulli linear polynomial $B_1(X) = X + B_1 = X - \frac{1}{2}$
(`\label{def:scu-hrs-bernoulli}`). -/
@[expose] def bernoulliOneLinear (x : ℚ) : ℚ :=
  x + bernoulli 1

/-- Odd reflection identity $B_1(1 - x) = -B_1(x)$ (`\label{thm:scu-hrs-bernoulli}`). -/
@[simp]
theorem bernoulliOneLinear_symm (x : ℚ) :
    bernoulliOneLinear (1 - x) = -bernoulliOneLinear x := by
  dsimp only [bernoulliOneLinear]
  rw [bernoulli_one]
  ring

/-- Generalized first Bernoulli number $B_{1, \chi} = \sum_{a \in G_n} \chi(a) B_1(\langle a / n
\rangle)$ in any $\mathbb{Q}$-algebra $R$ (`\label{def:scu-hrs-bernoulli}`). -/
@[expose] def generalizedBernoulliOne {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) [NeZero n] (χ : (ZMod n)ˣ → R) : R :=
  ∑ a : (ZMod n)ˣ, χ a * algebraMap ℚ R (bernoulliOneLinear (fractionalStickelbergerTerm n a))

/-- For any non-trivial character satisfying $\sum_{a \in G_n} \chi(a) = 0$, $B_{1, \chi}$ equals
the unshifted Stickelberger evaluation $\sum_{a \in G_n} \chi(a) \langle a / n \rangle$
(`\label{thm:scu-hrs-bernoulli}`). -/
theorem generalizedBernoulliOne_of_sum_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} [NeZero n] {χ : (ZMod n)ˣ → R} (hsum : ∑ a : (ZMod n)ˣ, χ a = 0) :
    generalizedBernoulliOne n χ =
      ∑ a : (ZMod n)ˣ, χ a * algebraMap ℚ R (fractionalStickelbergerTerm n a) := by
  dsimp only [generalizedBernoulliOne, bernoulliOneLinear]
  trans ∑ a : (ZMod n)ˣ, (χ a * algebraMap ℚ R (fractionalStickelbergerTerm n a) +
      χ a * algebraMap ℚ R (bernoulli 1))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_add, mul_add]
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero]

/-- Unit $k$-th power sum $\sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times} r(a)^k \in \mathbb{Z}$
(`\label{def:scu-hrs-bernoulli}`). -/
@[expose] def unitPowerSum (n k : ℕ) [NeZero n] : ℤ :=
  ∑ a : (ZMod n)ˣ, (unitModRep n a : ℤ) ^ k

/-- Integral Stickelberger $(k - 1)$-st power moment
$\sum_{\sigma \in (\mathbb{Z}/n\mathbb{Z})^\times} r(\sigma^{-1})^{k-1} \lfloor c \cdot
r(\sigma^{-1}) / n \rfloor \in \mathbb{Z}$ (`\label{def:scu-hrs-bernoulli}`). -/
@[expose] def stickelbergerPowerMoment (n c k : ℕ) [NeZero n] : ℤ :=
  ∑ σ : (ZMod n)ˣ, (unitModRep n σ⁻¹ : ℤ) ^ (k - 1) * integralStickelbergerQuot n c σ

/-- **Voronoï–Stickelberger Modulo-$n^2$ Power-Sum Congruence** (Washington Theorem 5.11 &
Proposition 6.16): for every $n \ge 2$, $\gcd(c, n) = 1$, and $k \ge 1$,
$n^2 \mid \bigl((c^k - 1) \sum_{a \in G_n} r(a)^k - k n c^{k-1} M_{n, c, k}\bigr)$
(`\label{thm:scu-hrs-bernoulli}`). -/
theorem voronoi_stickelberger_mod_sq_congruence {n c k : ℕ} (_hn : 2 ≤ n) [NeZero n]
    (hc : c.Coprime n) (hk : 1 ≤ k) :
    ((n : ℤ) ^ 2) ∣
      (((c : ℤ) ^ k - 1) * unitPowerSum n k -
        (k : ℤ) * (n : ℤ) * (c : ℤ) ^ (k - 1) * stickelbergerPowerMoment n c k) := by
  have hterm_dvd : ∀ σ : (ZMod n)ˣ,
      ((n : ℤ) ^ 2) ∣
        ((c : ℤ) ^ k * (unitModRep n σ⁻¹ : ℤ) ^ k -
          (unitModRep n (σ⁻¹ * galoisFrobUnit n c hc) : ℤ) ^ k -
          (k : ℤ) * (n : ℤ) * (c : ℤ) ^ (k - 1) *
            ((unitModRep n σ⁻¹ : ℤ) ^ (k - 1) * integralStickelbergerQuot n c σ)) := by
    intro σ
    set A : ℤ := (c : ℤ) * (unitModRep n σ⁻¹ : ℤ)
    set Q : ℤ := integralStickelbergerQuot n c σ
    set S : ℤ := (unitModRep n (σ⁻¹ * galoisFrobUnit n c hc) : ℤ)
    have hS_eq : S = A + (-(n : ℤ) * Q) := by
      dsimp only [S, A, Q, integralStickelbergerQuot]
      rw [unitModRep_mul_frob hc σ⁻¹]
      have hdiv := (Nat.div_add_mod (c * unitModRep n σ⁻¹) n).symm
      have hcast : ((c : ℤ) * (unitModRep n σ⁻¹ : ℤ)) =
          (n : ℤ) * (((c * unitModRep n σ⁻¹) / n : ℕ) : ℤ) +
            (((c * unitModRep n σ⁻¹) % n : ℕ) : ℤ) := by
        exact_mod_cast hdiv
      linarith
    by_cases hk1 : k = 1
    · subst hk1
      rw [pow_one, pow_one, Nat.sub_self, pow_zero, pow_zero, hS_eq]
      refine ⟨0, ?_⟩
      ring
    · obtain ⟨q, hq⟩ : ∃ q, k + 1 = 2 + q := ⟨k - 1, by omega⟩
      have hbinom := (Commute.all (-(n : ℤ) * Q) A).add_pow k
      rw [hq, Finset.sum_range_add _ 2 q] at hbinom
      have hlow : ∑ m ∈ Finset.range 2, (-(n : ℤ) * Q) ^ m * A ^ (k - m) * (k.choose m : ℤ) =
          A ^ k - (k : ℤ) * (n : ℤ) * A ^ (k - 1) * Q := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_one, Nat.choose_one_right]
        ring
      have htail_dvd : ((n : ℤ) ^ 2) ∣
          ∑ x ∈ Finset.range q,
            (-(n : ℤ) * Q) ^ (2 + x) * A ^ (k - (2 + x)) * (k.choose (2 + x) : ℤ) := by
        refine Finset.dvd_sum fun x _ ↦ ?_
        apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_left
        rw [pow_add]
        exact dvd_mul_of_dvd_left ⟨Q ^ 2, by ring⟩ _
      obtain ⟨w, hw⟩ := htail_dvd
      have hS_pow : S ^ k = A ^ k - (k : ℤ) * (n : ℤ) * A ^ (k - 1) * Q + (n : ℤ) ^ 2 * w := by
        rw [hS_eq]
        have hb2 : (A + -(n : ℤ) * Q) ^ k = (-(n : ℤ) * Q + A) ^ k := by ring
        rw [hb2, hbinom, hlow, hw]
      have hApow : A ^ k = (c : ℤ) ^ k * (unitModRep n σ⁻¹ : ℤ) ^ k := by
        dsimp only [A]
        rw [mul_pow]
      have hAk1 : A ^ (k - 1) = (c : ℤ) ^ (k - 1) * (unitModRep n σ⁻¹ : ℤ) ^ (k - 1) := by
        dsimp only [A]
        rw [mul_pow]
      refine ⟨-w, ?_⟩
      rw [hS_pow, hApow, hAk1]
      ring
  have hsum_dvd := Finset.dvd_sum fun σ (_ : σ ∈ Finset.univ) ↦ hterm_dvd σ
  have hsum1 : ∑ σ : (ZMod n)ˣ, (unitModRep n σ⁻¹ : ℤ) ^ k = unitPowerSum n k :=
    Equiv.sum_comp (Equiv.inv (ZMod n)ˣ) fun a ↦ (unitModRep n a : ℤ) ^ k
  have hsum2 : ∑ σ : (ZMod n)ˣ, (unitModRep n (σ⁻¹ * galoisFrobUnit n c hc) : ℤ) ^ k =
      unitPowerSum n k :=
    Equiv.sum_comp ((Equiv.inv (ZMod n)ˣ).trans (Equiv.mulRight (galoisFrobUnit n c hc)))
      fun a ↦ (unitModRep n a : ℤ) ^ k
  have hrewrite : (∑ σ : (ZMod n)ˣ,
      ((c : ℤ) ^ k * (unitModRep n σ⁻¹ : ℤ) ^ k -
        (unitModRep n (σ⁻¹ * galoisFrobUnit n c hc) : ℤ) ^ k -
        (k : ℤ) * (n : ℤ) * (c : ℤ) ^ (k - 1) *
          ((unitModRep n σ⁻¹ : ℤ) ^ (k - 1) * integralStickelbergerQuot n c σ))) =
      ((c : ℤ) ^ k - 1) * unitPowerSum n k -
        (k : ℤ) * (n : ℤ) * (c : ℤ) ^ (k - 1) * stickelbergerPowerMoment n c k := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum1, hsum2]
    dsimp only [stickelbergerPowerMoment]
    ring
  rwa [hrewrite] at hsum_dvd

private theorem not_dvd_sum_den_of_prime {α : Type*} {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (s : Finset α) (f : α → ℚ) (hf : ∀ a ∈ s, ¬ (ℓ ∣ (f a).den)) :
    ¬ (ℓ ∣ (∑ a ∈ s, f a).den) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Rat.zero_den]
    exact hℓ.not_dvd_one
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    intro hdvd
    have hmul := dvd_trans hdvd (Rat.add_den_dvd (f a) (∑ b ∈ t, f b))
    rcases hℓ.dvd_mul.mp hmul with h1 | h2
    · exact ha h1
    · exact ht h2

/-- **Kummer's $\ell$-Integrality of Even Bernoulli Numbers** (via von Staudt–Clausen):
for every prime $\ell$ and $i \ge 1$ with $(\ell - 1) \nmid 2i$, $\ell \nmid \mathrm{den}(B_{2i})$
(`\label{thm:scu-hrs-bernoulli}`). -/
theorem bernoulli_even_den_not_dvd_of_nonKummerPole {ℓ i : ℕ} (hℓ : Nat.Prime ℓ)
    (hndvd : ¬ ((ℓ - 1) ∣ 2 * i)) :
    ¬ (ℓ ∣ (bernoulli (2 * i)).den) := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen i
  let S : ℚ := ∑ p ∈ Finset.range (2 * i + 2) with p.Prime ∧ (p - 1) ∣ 2 * i, (1 : ℚ) / p
  have hS_not : ¬ (ℓ ∣ S.den) := by
    refine not_dvd_sum_den_of_prime hℓ _ _ fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := hp.2.1
    have hp_ne_l : p ≠ ℓ := fun heq ↦ hndvd (heq ▸ hp.2.2)
    have hden_p : ((1 : ℚ) / (p : ℚ)).den = p := by
      rw [one_div]
      exact Rat.inv_natCast_den_of_pos hp_prime.pos
    rw [hden_p]
    exact fun hdvd ↦ hp_ne_l ((hp_prime.eq_one_or_self_of_dvd ℓ hdvd).resolve_left hℓ.ne_one).symm
  have hB_eq : bernoulli (2 * i) = (z : ℚ) + (-S) := by
    change (z : ℚ) = bernoulli (2 * i) + S at hz
    linarith
  intro hdvd_B
  rw [hB_eq] at hdvd_B
  have hmul := dvd_trans hdvd_B (Rat.add_den_dvd (z : ℚ) (-S))
  rw [Rat.den_intCast, one_mul, Rat.den_neg_eq_den] at hmul
  exact hS_not hmul

private theorem not_dvd_bernoulli_den_of_lt {ℓ j : ℕ} (hℓ : Nat.Prime ℓ) (hℓ3 : 3 ≤ ℓ)
    (hj : j < ℓ - 1) : ¬ (ℓ ∣ (bernoulli j).den) := by
  cases j with
  | zero =>
    rw [bernoulli_zero, Rat.one_den]
    exact hℓ.not_dvd_one
  | succ m =>
    cases m with
    | zero =>
      have hden2 : (bernoulli 1).den ∣ 2 := by
        rw [bernoulli_one]
        norm_num
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) (dvd_trans hdvd hden2)
      omega
    | succ r =>
      rcases Nat.even_or_odd (r + 2) with ⟨t, ht⟩ | hodd
      · have ht_eq : r + 2 = 2 * t := by omega
        rw [ht_eq]
        refine bernoulli_even_den_not_dvd_of_nonKummerPole hℓ ?_
        exact Nat.not_dvd_of_pos_of_lt (by omega) (ht_eq ▸ hj)
      · rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.zero_den]
        exact hℓ.not_dvd_one

private theorem unitPowerSum_prime_eq_range {ℓ k : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ] (hk : 1 ≤ k) :
    unitPowerSum ℓ k = ∑ a ∈ Finset.range ℓ, (a : ℤ) ^ k := by
  have hsplit : Finset.range ℓ = insert 0 (Finset.Ico 1 ℓ) := by
    have hpos := hℓ.pos
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega : k ≠ 0), zero_add]
  dsimp only [unitPowerSum]
  refine Finset.sum_bij (fun (u : (ZMod ℓ)ˣ) _ ↦ unitModRep ℓ u) ?_ ?_ ?_ ?_
  · intro u _
    rw [Finset.mem_Ico]
    exact unitModRep_pos_and_lt hℓ.two_le u
  · intro u₁ _ u₂ _ heq
    exact Units.ext (ZMod.val_injective ℓ heq)
  · intro a ha
    rw [Finset.mem_Ico] at ha
    have hcop : a.Coprime ℓ := (Nat.coprime_of_lt_prime (by omega) ha.2 hℓ).symm
    refine ⟨galoisFrobUnit ℓ a hcop, Finset.mem_univ _, ?_⟩
    dsimp only [unitModRep, galoisFrobUnit]
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt ha.2]
  · intro _ _
    rfl

/-- **Faulhaber–Kummer Irregularity Criterion**: for every odd prime $\ell$ and $1 \le i$ with
$2i + 1 < \ell$, $\ell \mid \mathrm{num}(B_{2i}) \iff \ell^2 \mid \sum_{a \in G_\ell} r(a)^{2i}$
(`\label{thm:scu-hrs-bernoulli}`). -/
theorem prime_dvd_bernoulli_num_iff_powerSum_mod_sq {ℓ i : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ]
    (hi : 1 ≤ i) (hlt : 2 * i + 1 < ℓ) :
    (ℓ : ℤ) ∣ (bernoulli (2 * i)).num ↔ ((ℓ : ℤ) ^ 2) ∣ unitPowerSum ℓ (2 * i) := by
  have hℓ3 : 3 ≤ ℓ := by omega
  have hfaul := sum_range_pow ℓ (2 * i)
  have hLHS_eq : (∑ a ∈ Finset.range ℓ, (a : ℚ) ^ (2 * i)) = (unitPowerSum ℓ (2 * i) : ℚ) := by
    rw [unitPowerSum_prime_eq_range hℓ (by omega : 1 ≤ 2 * i)]
    push_cast
    rfl
  rw [hLHS_eq, Finset.sum_range_succ] at hfaul
  let D2i : ℚ := ((2 * i : ℕ) : ℚ) + 1
  have h2i1_ne : D2i ≠ 0 := by positivity
  have htop_simp : bernoulli (2 * i) * ((2 * i + 1).choose (2 * i) : ℚ) *
      (ℓ : ℚ) ^ (2 * i + 1 - 2 * i) / D2i = (ℓ : ℚ) * bernoulli (2 * i) := by
    rw [Nat.choose_succ_self_right, show 2 * i + 1 - 2 * i = 1 by omega, pow_one]
    have hch : ((2 * i + 1 : ℕ) : ℚ) = D2i := by
      dsimp only [D2i]
      push_cast
      ring
    rw [hch]
    apply mul_right_cancel₀ h2i1_ne
    rw [div_mul_cancel₀ _ h2i1_ne]
    ring
  rw [htop_simp] at hfaul
  let Qrem : ℚ := ∑ j ∈ Finset.range (2 * i),
      bernoulli j * (((2 * i + 1).choose j : ℚ) * (ℓ : ℚ) ^ (2 * i - 1 - j))
  have hrem_pull : (∑ j ∈ Finset.range (2 * i),
      bernoulli j * ((2 * i + 1).choose j : ℚ) * (ℓ : ℚ) ^ (2 * i + 1 - j) / D2i) =
      ((ℓ : ℚ) ^ 2) * Qrem / D2i := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : 2 * i + 1 - j = 2 + (2 * i - 1 - j) := by omega
    rw [hexp, pow_add]
    ring
  rw [hrem_pull] at hfaul
  have hQ_not_dvd : ¬ (ℓ ∣ Qrem.den) := by
    refine not_dvd_sum_den_of_prime hℓ _ _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hbj := not_dvd_bernoulli_den_of_lt hℓ hℓ3 (by omega : j < ℓ - 1)
    set Mz : ℤ := ((2 * i + 1).choose j : ℤ) * (ℓ : ℤ) ^ (2 * i - 1 - j)
    have hcast_M : (((2 * i + 1).choose j : ℚ) * (ℓ : ℚ) ^ (2 * i - 1 - j)) = (Mz : ℚ) := by
      dsimp only [Mz]
      push_cast
      rfl
    rw [hcast_M]
    intro hdvd_prod
    have hmul := dvd_trans hdvd_prod (Rat.mul_den_dvd (bernoulli j) (Mz : ℚ))
    rw [Rat.den_intCast, mul_one] at hmul
    exact hbj hmul
  have hB_not_dvd : ¬ (ℓ ∣ (bernoulli (2 * i)).den) :=
    not_dvd_bernoulli_den_of_lt hℓ hℓ3 (by omega : 2 * i < ℓ - 1)
  set Qd : ℤ := (Qrem.den : ℤ)
  set Bd : ℤ := ((bernoulli (2 * i)).den : ℤ)
  have hQd_ne : (Qd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Qrem.den_nz
  have hBd_ne : (Bd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli (2 * i)).den_nz
  have hint_eq : (2 * i + 1 : ℤ) * Qd * Bd * unitPowerSum ℓ (2 * i) =
      (ℓ : ℤ) ^ 2 * Qrem.num * Bd + (2 * i + 1 : ℤ) * (ℓ : ℤ) * Qd * (bernoulli (2 * i)).num := by
    apply Int.cast_injective (α := ℚ)
    have hQB_B : (Bd : ℚ) * bernoulli (2 * i) = ((bernoulli (2 * i)).num : ℚ) := by
      have hdivB : ((bernoulli (2 * i)).num : ℚ) / (Bd : ℚ) = bernoulli (2 * i) := by
        dsimp only [Bd]
        rw [Int.cast_natCast]
        exact Rat.num_div_den (bernoulli (2 * i))
      conv_lhs => rw [← hdivB]
      exact mul_div_cancel₀ _ hBd_ne
    have hQB_Q : (Qd : ℚ) * Qrem = (Qrem.num : ℚ) := by
      have hdivQ : (Qrem.num : ℚ) / (Qd : ℚ) = Qrem := by
        dsimp only [Qd]
        rw [Int.cast_natCast]
        exact Rat.num_div_den Qrem
      conv_lhs => rw [← hdivQ]
      exact mul_div_cancel₀ _ hQd_ne
    push_cast
    calc ((2 : ℚ) * i + 1) * Qd * Bd * (unitPowerSum ℓ (2 * i) : ℚ)
        = Qd * Bd * ((unitPowerSum ℓ (2 * i) : ℚ) * D2i) := by
            dsimp only [D2i]
            push_cast
            ring
      _ = Qd * Bd * ((((ℓ : ℚ) ^ 2 * Qrem / D2i + (ℓ : ℚ) * bernoulli (2 * i))) * D2i) := by
            rw [hfaul]
      _ = (ℓ : ℚ) ^ 2 * (Qd * Qrem) * Bd + ((2 : ℚ) * i + 1) * (ℓ : ℚ) * Qd *
            (Bd * bernoulli (2 * i)) := by
            rw [add_mul, div_mul_cancel₀ _ h2i1_ne]
            dsimp only [D2i]
            push_cast
            ring
      _ = (ℓ : ℚ) ^ 2 * Qrem.num * Bd + ((2 : ℚ) * i + 1) * (ℓ : ℚ) * Qd *
            (bernoulli (2 * i)).num := by
            rw [hQB_Q, hQB_B]
  have hcop_2i1 : IsCoprime (ℓ : ℤ) (2 * i + 1 : ℤ) := by
    have hc : Nat.Coprime ℓ (2 * i + 1) :=
      hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
    exact_mod_cast hc.isCoprime
  have hcop_Qd : IsCoprime (ℓ : ℤ) Qd :=
    Int.isCoprime_iff_nat_coprime.mpr (hℓ.coprime_iff_not_dvd.mpr hQ_not_dvd)
  have hcop_Bd : IsCoprime (ℓ : ℤ) Bd :=
    Int.isCoprime_iff_nat_coprime.mpr (hℓ.coprime_iff_not_dvd.mpr hB_not_dvd)
  have hcop_prod : IsCoprime ((ℓ : ℤ) ^ 2) ((2 * i + 1 : ℤ) * Qd * Bd) :=
    ((hcop_2i1.mul_right hcop_Qd).mul_right hcop_Bd).pow_left
  constructor
  · rintro ⟨t, ht⟩
    rw [ht] at hint_eq
    have hdvd_rhs : ((ℓ : ℤ) ^ 2) ∣ ((2 * i + 1 : ℤ) * Qd * Bd) * unitPowerSum ℓ (2 * i) := by
      refine ⟨Qrem.num * Bd + (2 * i + 1 : ℤ) * Qd * t, ?_⟩
      linarith
    exact hcop_prod.dvd_of_dvd_mul_left hdvd_rhs
  · rintro ⟨s, hs⟩
    rw [hs] at hint_eq
    have hdiv_l : (ℓ : ℤ) * ((2 * i + 1 : ℤ) * Qd * (bernoulli (2 * i)).num) =
        (ℓ : ℤ) * ((ℓ : ℤ) * ((2 * i + 1 : ℤ) * Qd * Bd * s - Qrem.num * Bd)) := by
      linarith
    have hcan := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero : (ℓ : ℤ) ≠ 0) hdiv_l
    have hdvd_num : (ℓ : ℤ) ∣ ((2 * i + 1 : ℤ) * Qd) * (bernoulli (2 * i)).num :=
      ⟨(2 * i + 1 : ℤ) * Qd * Bd * s - Qrem.num * Bd, by linarith⟩
    exact (hcop_2i1.mul_right hcop_Qd).dvd_of_dvd_mul_left hdvd_num

/-- **Combined Kummer–Stickelberger Irregularity Criterion**:
when $2i + 1 < \ell$, $\gcd(c, \ell) = 1$, and $\ell \nmid (c^{2i} - 1)$,
$\ell \mid \mathrm{num}(B_{2i}) \iff \ell \mid M_{\ell, c, 2i}$
(`\label{thm:scu-hrs-bernoulli}`). -/
theorem prime_dvd_bernoulli_num_iff_stickelbergerMoment {ℓ c i : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ]
    (hc : c.Coprime ℓ) (hi : 1 ≤ i) (hlt : 2 * i + 1 < ℓ)
    (hc_pow : ¬ ((ℓ : ℤ) ∣ (c : ℤ) ^ (2 * i) - 1)) :
    (ℓ : ℤ) ∣ (bernoulli (2 * i)).num ↔ (ℓ : ℤ) ∣ stickelbergerPowerMoment ℓ c (2 * i) := by
  rw [prime_dvd_bernoulli_num_iff_powerSum_mod_sq hℓ hi hlt]
  obtain ⟨u, hu⟩ := voronoi_stickelberger_mod_sq_congruence hℓ.two_le hc (by omega : 1 ≤ 2 * i)
  have hcop_c : IsCoprime (ℓ : ℤ) (c : ℤ) := hc.symm.isCoprime
  have hcop_2i : IsCoprime (ℓ : ℤ) ((2 * i : ℕ) : ℤ) := by
    have hc2i : Nat.Coprime ℓ (2 * i) :=
      hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact_mod_cast hc2i.isCoprime
  have hcop_ck1 : IsCoprime ((ℓ : ℤ) ^ 2) ((c : ℤ) ^ (2 * i) - 1) := by
    have hc_pos : 1 ≤ c := by
      by_contra hc0
      have h0 : c = 0 := by omega
      rw [h0, Nat.coprime_zero_left] at hc
      exact hℓ.ne_one hc
    set m : ℕ := c ^ (2 * i) - 1
    have hm_cast : (m : ℤ) = (c : ℤ) ^ (2 * i) - 1 := by
      dsimp only [m]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hc_pos), Nat.cast_pow, Nat.cast_one]
    have hm_ndvd : ¬ (ℓ ∣ m) := fun hd ↦ hc_pow (hm_cast ▸ Int.natCast_dvd_natCast.mpr hd)
    have h1 : IsCoprime (ℓ : ℤ) (m : ℤ) := (hℓ.coprime_iff_not_dvd.mpr hm_ndvd).isCoprime
    rw [hm_cast] at h1
    exact h1.pow_left
  constructor
  · rintro ⟨w, hw⟩
    rw [hw] at hu
    have hmul_eq : (ℓ : ℤ) * (((2 * i : ℕ) : ℤ) * (c : ℤ) ^ (2 * i - 1) *
        stickelbergerPowerMoment ℓ c (2 * i)) =
        (ℓ : ℤ) * ((ℓ : ℤ) * (((c : ℤ) ^ (2 * i) - 1) * w - u)) := by
      linarith
    have hcan := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero : (ℓ : ℤ) ≠ 0) hmul_eq
    have hdvd1 : (ℓ : ℤ) ∣ (((2 * i : ℕ) : ℤ) * (c : ℤ) ^ (2 * i - 1)) *
        stickelbergerPowerMoment ℓ c (2 * i) :=
      ⟨((c : ℤ) ^ (2 * i) - 1) * w - u, by linarith⟩
    exact (hcop_2i.mul_right (hcop_c.pow_right)).dvd_of_dvd_mul_left hdvd1
  · rintro ⟨v, hv⟩
    rw [hv] at hu
    have hdvd_pow : ((ℓ : ℤ) ^ 2) ∣ ((c : ℤ) ^ (2 * i) - 1) * unitPowerSum ℓ (2 * i) :=
      ⟨u + ((2 * i : ℕ) : ℤ) * (c : ℤ) ^ (2 * i - 1) * v, by linarith⟩
    exact hcop_ck1.dvd_of_dvd_mul_left hdvd_pow

/-! ### 3. Teichmüller $\omega^k$ Eigenspace Projectors Modulo $\ell^m$ and Herbrand Vanishing -/

/-- Action of $\Delta = (\mathbb{Z}/\ell\mathbb{Z})^\times$ on a
$\mathbb{Z}/\ell^m\mathbb{Z}$-module $M$ paired with a Teichmüller character lift
$\omega : (\mathbb{Z}/\ell\mathbb{Z})^\times \to (\mathbb{Z}/\ell^m\mathbb{Z})^\times$
(`\label{def:scu-hrs-teichmuller}`). -/
@[ext]
structure TeichmullerModuleAction (ℓ m : ℕ) (M : Type*) [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] where
  /-- $\mathbb{Z}/\ell^m\mathbb{Z}$-linear Galois action of $(\mathbb{Z}/\ell\mathbb{Z})^\times$. -/
  galAct : (ZMod ℓ)ˣ → (M →ₗ[ZMod (ℓ ^ m)] M)
  /-- Multiplicative Teichmüller character lift $\omega : (\mathbb{Z}/\ell\mathbb{Z})^\times \to_*
  (\mathbb{Z}/\ell^m\mathbb{Z})^\times$. -/
  teichChar : (ZMod ℓ)ˣ →* (ZMod (ℓ ^ m))ˣ

/-- Multiplicative group-action laws on `TeichmullerModuleAction`
(`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def IsMultiplicativeDeltaAction {ℓ m : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M) : Prop :=
  A.galAct 1 = LinearMap.id ∧
    ∀ a b : (ZMod ℓ)ˣ, A.galAct (a * b) = (A.galAct a).comp (A.galAct b)

/-- $\omega^k$-eigenspace $M[\omega^k] = \{x \in M \mid \forall \delta \in \Delta,\; \delta \cdot x
= \omega(\delta)^k x\}$ (`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def teichmullerEigenspace {ℓ m : ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M) (k : ℤ) :
    Submodule (ZMod (ℓ ^ m)) M where
  carrier := {x | ∀ δ : (ZMod ℓ)ˣ,
    A.galAct δ x = (((A.teichChar δ ^ k : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m))) • x}
  zero_mem' δ := by simp
  add_mem' {x y} hx hy δ := by
    rw [map_add, hx δ, hy δ, smul_add]
  smul_mem' r {x} hx δ := by
    rw [LinearMap.map_smul, hx δ, smul_comm]

/-- Unnormalized Teichmüller projector sum $S_k = \sum_{\delta \in \Delta} \omega(\delta)^{-k}
\delta$ (`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def teichmullerSumEndo {ℓ m : ℕ} [NeZero ℓ] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M) (k : ℤ) :
    M →ₗ[ZMod (ℓ ^ m)] M :=
  ∑ δ : (ZMod ℓ)ˣ,
    (((A.teichChar δ ^ (-k) : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m))) • A.galAct δ

/-- Equivariance $\tau \cdot S_k(x) = \omega(\tau)^k S_k(x)$ of `teichmullerSumEndo`
(`\label{thm:scu-hrs-teichmuller}`). -/
theorem galAct_teichmullerSumEndo {ℓ m : ℕ} [NeZero ℓ] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] {A : TeichmullerModuleAction ℓ m M}
    (hA : IsMultiplicativeDeltaAction A) (k : ℤ) (τ : (ZMod ℓ)ˣ) (x : M) :
    A.galAct τ (teichmullerSumEndo A k x) =
      (((A.teichChar τ ^ k : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m))) • teichmullerSumEndo A k x := by
  dsimp only [teichmullerSumEndo]
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply]
  have hreindex := Equiv.sum_comp (Equiv.mulLeft τ⁻¹) fun δ : (ZMod ℓ)ˣ ↦
    A.galAct τ ((((A.teichChar δ ^ (-k) : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m))) • A.galAct δ x)
  rw [← hreindex, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hmul_eq : (Equiv.mulLeft τ⁻¹) σ = τ⁻¹ * σ := rfl
  rw [hmul_eq, LinearMap.map_smul, ← LinearMap.comp_apply, ← hA.2 τ (τ⁻¹ * σ),
    mul_inv_cancel_left, smul_smul, ← Units.val_mul]
  refine congrArg (· • A.galAct σ x) (congrArg Units.val ?_)
  rw [map_mul, map_inv, mul_zpow, inv_zpow, zpow_neg (A.teichChar τ) k, inv_inv]

/-- Every image `teichmullerSumEndo A k x` lies in `teichmullerEigenspace A k`
(`\label{thm:scu-hrs-teichmuller}`). -/
theorem teichmullerSumEndo_mem_eigenspace {ℓ m : ℕ} [NeZero ℓ] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] {A : TeichmullerModuleAction ℓ m M}
    (hA : IsMultiplicativeDeltaAction A) (k : ℤ) (x : M) :
    teichmullerSumEndo A k x ∈ teichmullerEigenspace A k :=
  fun τ ↦ galAct_teichmullerSumEndo hA k τ x

/-- On $x \in M[\omega^k]$, $S_k(x) = |(\mathbb{Z}/\ell\mathbb{Z})^\times| \cdot x$
(`\label{thm:scu-hrs-teichmuller}`). -/
theorem teichmullerSumEndo_eq_card_smul_on_eigenspace {ℓ m : ℕ} [NeZero ℓ] {M : Type*}
    [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M)
    (k : ℤ) {x : M} (hx : x ∈ teichmullerEigenspace A k) :
    teichmullerSumEndo A k x = ((Fintype.card (ZMod ℓ)ˣ : ZMod (ℓ ^ m))) • x := by
  dsimp only [teichmullerSumEndo]
  rw [LinearMap.sum_apply]
  trans ∑ _δ : (ZMod ℓ)ˣ, (1 : ZMod (ℓ ^ m)) • x
  · refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [LinearMap.smul_apply, hx δ, smul_smul, ← Units.val_mul, zpow_neg, inv_mul_cancel,
      Units.val_one]
  · simp only [one_smul, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ m)) (Fintype.card (ZMod ℓ)ˣ) x).symm

/-- Invertibility of $\ell - 1 = |(\mathbb{Z}/\ell\mathbb{Z})^\times|$ inside
$(\mathbb{Z}/\ell^m\mathbb{Z})^\times$ for prime $\ell$ (`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def degreeInvertibleUnit (ℓ m : ℕ) (hℓ : Nat.Prime ℓ) : (ZMod (ℓ ^ m))ˣ :=
  ZMod.unitOfCoprime (ℓ - 1) <| by
    refine Nat.Coprime.pow_right m ?_
    exact (Nat.coprime_self_sub_right hℓ.pos).mpr (Nat.coprime_one_right ℓ) |>.symm

/-- Normalized orthogonal Teichmüller idempotent $e_k = (\ell - 1)^{-1} S_k$ modulo $\ell^m$
(`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def teichmullerIdempotent {ℓ m : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ] {M : Type*}
    [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M) (k : ℤ) :
    M →ₗ[ZMod (ℓ ^ m)] M :=
  (((degreeInvertibleUnit ℓ m hℓ)⁻¹ : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m)) •
    teichmullerSumEndo A k

theorem teichmullerIdempotent_mem_eigenspace {ℓ m : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ]
    {M : Type*} [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] {A : TeichmullerModuleAction ℓ m M}
    (hA : IsMultiplicativeDeltaAction A) (k : ℤ) (x : M) :
    teichmullerIdempotent hℓ A k x ∈ teichmullerEigenspace A k :=
  Submodule.smul_mem _ _ (teichmullerSumEndo_mem_eigenspace hA k x)

theorem teichmullerIdempotent_eq_self_of_mem {ℓ m : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ]
    {M : Type*} [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M)
    (k : ℤ) {x : M} (hx : x ∈ teichmullerEigenspace A k) :
    teichmullerIdempotent hℓ A k x = x := by
  have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
    have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
  dsimp only [teichmullerIdempotent]
  rw [LinearMap.smul_apply, teichmullerSumEndo_eq_card_smul_on_eigenspace A k hx, hcard, smul_smul]
  have hcoe : ((ℓ - 1 : ℕ) : ZMod (ℓ ^ m)) = ((degreeInvertibleUnit ℓ m hℓ : (ZMod (ℓ ^ m))ˣ) :
      ZMod (ℓ ^ m)) := by
    dsimp only [degreeInvertibleUnit]
    rw [ZMod.coe_unitOfCoprime]
  rw [hcoe, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Idempotence $e_k \circ e_k = e_k$ of the normalized Teichmüller projector
(`\label{thm:scu-hrs-teichmuller}`). -/
theorem teichmullerIdempotent_idem {ℓ m : ℕ} (hℓ : Nat.Prime ℓ) [NeZero ℓ] {M : Type*}
    [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] {A : TeichmullerModuleAction ℓ m M}
    (hA : IsMultiplicativeDeltaAction A) (k : ℤ) (x : M) :
    teichmullerIdempotent hℓ A k (teichmullerIdempotent hℓ A k x) =
      teichmullerIdempotent hℓ A k x :=
  teichmullerIdempotent_eq_self_of_mem hℓ A k (teichmullerIdempotent_mem_eigenspace hℓ hA k x)

/-- Integral Stickelberger endomorphism $\Theta_c = \sum_{\delta \in \Delta} q_{c, \delta} \delta$
acting on $M$ (`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def stickelbergerEndo {ℓ m : ℕ} [NeZero ℓ] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M) (c : ℕ) :
    M →ₗ[ZMod (ℓ ^ m)] M :=
  ∑ δ : (ZMod ℓ)ˣ, (integralStickelbergerQuot ℓ c δ : ZMod (ℓ ^ m)) • A.galAct δ

/-- Scalar eigenvalue $\vartheta_{c, 1 - 2i} = \sum_{\delta \in \Delta} q_{c, \delta}
\omega(\delta)^{1 - 2i} \in \mathbb{Z}/\ell^m\mathbb{Z}$ on the odd component $M[\omega^{1 - 2i}]$
(`\label{def:scu-hrs-teichmuller}`). -/
@[expose] def stickelbergerOddEigenvalue {ℓ m : ℕ} [NeZero ℓ] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M) (c i : ℕ) : ZMod (ℓ ^ m) :=
  ∑ δ : (ZMod ℓ)ˣ,
    (integralStickelbergerQuot ℓ c δ : ZMod (ℓ ^ m)) *
      ((A.teichChar δ ^ (1 - 2 * (i : ℤ)) : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m))

/-- On $x \in M[\omega^{1 - 2i}]$, $\Theta_c(x) = \vartheta_{c, 1 - 2i} \cdot x$
(`\label{thm:scu-hrs-teichmuller}`). -/
theorem stickelbergerEndo_eq_eigenvalue_on_odd_component {ℓ m : ℕ} [NeZero ℓ] {M : Type*}
    [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M)
    (c i : ℕ) {x : M} (hx : x ∈ teichmullerEigenspace A (1 - 2 * (i : ℤ))) :
    stickelbergerEndo A c x = stickelbergerOddEigenvalue A c i • x := by
  dsimp only [stickelbergerEndo, stickelbergerOddEigenvalue]
  rw [LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [LinearMap.smul_apply, hx δ, smul_smul]

/-- **Herbrand–Stickelberger Odd-Component Vanishing Theorem** (Washington §6.3):
whenever the integral Stickelberger operator $\Theta_c$ annihilates $M$ and its eigenvalue
$\vartheta_{c, 1 - 2i}$ is invertible in $\mathbb{Z}/\ell^m\mathbb{Z}$, $M[\omega^{1 - 2i}] = 0$
(`\label{thm:scu-hrs-teichmuller}`). -/
theorem herbrand_stickelberger_vanishing_of_unit_eigenvalue {ℓ m : ℕ} [NeZero ℓ] {M : Type*}
    [AddCommGroup M] [Module (ZMod (ℓ ^ m)) M] (A : TeichmullerModuleAction ℓ m M)
    (c i : ℕ) (hann : stickelbergerEndo A c = 0)
    (hunit : IsUnit (stickelbergerOddEigenvalue A c i)) :
    teichmullerEigenspace A (1 - 2 * (i : ℤ)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have heval := stickelbergerEndo_eq_eigenvalue_on_odd_component A c i hx
  rw [hann, LinearMap.zero_apply] at heval
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at heval
  have h1 := congrArg (fun w : M ↦ ((u⁻¹ : (ZMod (ℓ ^ m))ˣ) : ZMod (ℓ ^ m)) • w) heval.symm
  rwa [smul_zero, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h1

/-! ### 4. Leopoldt–Spiegelung Kummer Duality Pairing & Reflection Rank Inequality -/

/-- Kummer–Spiegelung reflection bridge relating an odd $\ell$-torsion class-group component
`AOdd` ($A[\omega^{1-i}]$), an unramified Kummer radical space `BEven`, an even class-group
component `AEven` ($A[\omega^i]$), and a unit-radical defect `Defect`
(`\label{def:scu-hrs-spiegelung}`). -/
@[ext]
structure KummerSpiegelungPairing (ℓ : ℕ) (AOdd BEven AEven Defect : Type*)
    [AddCommGroup AOdd] [Module (ZMod ℓ) AOdd]
    [AddCommGroup BEven] [Module (ZMod ℓ) BEven]
    [AddCommGroup AEven] [Module (ZMod ℓ) AEven]
    [AddCommGroup Defect] [Module (ZMod ℓ) Defect] where
  /-- Artin–Kummer duality map $A[\omega^{1-i}] \to
  \mathrm{Hom}_{\mathbb{F}_\ell}(B_{\mathrm{even}}, \mathbb{F}_\ell)$. -/
  kummerPair : AOdd →ₗ[ZMod ℓ] Module.Dual (ZMod ℓ) BEven
  /-- Kummer ideal-root boundary $B_{\mathrm{even}} \to A[\omega^i]$ sending $[b] \mapsto
  [\mathfrak{b}]$ where $(b) = \mathfrak{b}^\ell$. -/
  radicalBoundary : BEven →ₗ[ZMod ℓ] AEven
  /-- Global unit Kummer inclusion $\mathrm{Defect} \to B_{\mathrm{even}}$ onto
  $\ker(\mathrm{radicalBoundary})$. -/
  unitDefectMap : Defect →ₗ[ZMod ℓ] BEven

/-- Nondegeneracy and Kummer radical exactness predicate on `KummerSpiegelungPairing`
(`\label{def:scu-hrs-spiegelung}`). -/
@[expose] def IsExactSpiegelungPairing {ℓ : ℕ} {AOdd BEven AEven Defect : Type*}
    [AddCommGroup AOdd] [Module (ZMod ℓ) AOdd]
    [AddCommGroup BEven] [Module (ZMod ℓ) BEven]
    [AddCommGroup AEven] [Module (ZMod ℓ) AEven]
    [AddCommGroup Defect] [Module (ZMod ℓ) Defect]
    (P : KummerSpiegelungPairing ℓ AOdd BEven AEven Defect) : Prop :=
  Function.Injective P.kummerPair ∧
    LinearMap.range P.unitDefectMap = LinearMap.ker P.radicalBoundary

/-- Dual-space rank bound $\mathrm{rk}_\ell(A[\omega^{1-i}]) \le
\mathrm{rk}_\ell(B_{\mathrm{even}})$ from left-nondegeneracy of the Artin–Kummer pairing
(`\label{thm:scu-hrs-spiegelung}`). -/
theorem spiegelung_dual_rank_bound {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {AOdd BEven AEven Defect : Type*}
    [AddCommGroup AOdd] [Module (ZMod ℓ) AOdd]
    [AddCommGroup BEven] [Module (ZMod ℓ) BEven] [Module.Finite (ZMod ℓ) BEven]
    [AddCommGroup AEven] [Module (ZMod ℓ) AEven]
    [AddCommGroup Defect] [Module (ZMod ℓ) Defect]
    {P : KummerSpiegelungPairing ℓ AOdd BEven AEven Defect}
    (hInj : Function.Injective P.kummerPair) :
    Module.finrank (ZMod ℓ) AOdd ≤ Module.finrank (ZMod ℓ) BEven := by
  have hdual_eq : Module.finrank (ZMod ℓ) (Module.Dual (ZMod ℓ) BEven) =
      Module.finrank (ZMod ℓ) BEven :=
    (Module.Free.chooseBasis (ZMod ℓ) BEven).toDualEquiv.finrank_eq.symm
  rw [← hdual_eq]
  exact LinearMap.finrank_le_finrank_of_injective hInj

/-- Radical exact-sequence rank bound $\mathrm{rk}_\ell(B_{\mathrm{even}}) \le
\mathrm{rk}_\ell(A[\omega^i]) + \mathrm{rk}_\ell(\mathrm{Defect})$
(`\label{thm:scu-hrs-spiegelung}`). -/
theorem spiegelung_radical_rank_bound {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {AOdd BEven AEven Defect : Type*}
    [AddCommGroup AOdd] [Module (ZMod ℓ) AOdd]
    [AddCommGroup BEven] [Module (ZMod ℓ) BEven] [Module.Finite (ZMod ℓ) BEven]
    [AddCommGroup AEven] [Module (ZMod ℓ) AEven] [Module.Finite (ZMod ℓ) AEven]
    [AddCommGroup Defect] [Module (ZMod ℓ) Defect] [Module.Finite (ZMod ℓ) Defect]
    {P : KummerSpiegelungPairing ℓ AOdd BEven AEven Defect}
    (hKer : LinearMap.range P.unitDefectMap = LinearMap.ker P.radicalBoundary) :
    Module.finrank (ZMod ℓ) BEven ≤
      Module.finrank (ZMod ℓ) AEven + Module.finrank (ZMod ℓ) Defect := by
  have hrn := LinearMap.finrank_range_add_finrank_ker P.radicalBoundary
  have hrng_le : Module.finrank (ZMod ℓ) (LinearMap.range P.radicalBoundary) ≤
      Module.finrank (ZMod ℓ) AEven :=
    Submodule.finrank_le (LinearMap.range P.radicalBoundary)
  have hker_le : Module.finrank (ZMod ℓ) (LinearMap.ker P.radicalBoundary) ≤
      Module.finrank (ZMod ℓ) Defect := by
    rw [← hKer]
    exact LinearMap.finrank_range_le P.unitDefectMap
  omega

/-- **Leopoldt's Spiegelungssatz (Kummer Reflection Rank Inequality)** (Washington Theorem 10.9):
under `IsExactSpiegelungPairing P`, $\mathrm{rk}_\ell(A[\omega^{1-i}]) \le
\mathrm{rk}_\ell(A[\omega^i]) + \mathrm{rk}_\ell(\mathrm{Defect})$
(`\label{thm:scu-hrs-spiegelung}`). -/
theorem leopoldt_spiegelung_rank_inequality {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {AOdd BEven AEven Defect : Type*}
    [AddCommGroup AOdd] [Module (ZMod ℓ) AOdd]
    [AddCommGroup BEven] [Module (ZMod ℓ) BEven] [Module.Finite (ZMod ℓ) BEven]
    [AddCommGroup AEven] [Module (ZMod ℓ) AEven] [Module.Finite (ZMod ℓ) AEven]
    [AddCommGroup Defect] [Module (ZMod ℓ) Defect] [Module.Finite (ZMod ℓ) Defect]
    {P : KummerSpiegelungPairing ℓ AOdd BEven AEven Defect}
    (hP : IsExactSpiegelungPairing P) :
    Module.finrank (ZMod ℓ) AOdd ≤
      Module.finrank (ZMod ℓ) AEven + Module.finrank (ZMod ℓ) Defect :=
  le_trans (spiegelung_dual_rank_bound hP.1) (spiegelung_radical_rank_bound hP.2)

/-- Zero-defect reflection inequality $\mathrm{rk}_\ell(A[\omega^{1-i}]) \le
\mathrm{rk}_\ell(A[\omega^i])$ when `Subsingleton Defect` (`\label{thm:scu-hrs-spiegelung}`). -/
theorem spiegelung_rank_le_of_subsingleton_defect {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {AOdd BEven AEven Defect : Type*}
    [AddCommGroup AOdd] [Module (ZMod ℓ) AOdd]
    [AddCommGroup BEven] [Module (ZMod ℓ) BEven] [Module.Finite (ZMod ℓ) BEven]
    [AddCommGroup AEven] [Module (ZMod ℓ) AEven] [Module.Finite (ZMod ℓ) AEven]
    [AddCommGroup Defect] [Module (ZMod ℓ) Defect] [Subsingleton Defect]
    {P : KummerSpiegelungPairing ℓ AOdd BEven AEven Defect}
    (hP : IsExactSpiegelungPairing P) :
    Module.finrank (ZMod ℓ) AOdd ≤ Module.finrank (ZMod ℓ) AEven := by
  have hbase := leopoldt_spiegelung_rank_inequality hP
  rw [Module.finrank_zero_of_subsingleton (R := ZMod ℓ) (M := Defect), add_zero] at hbase
  exact hbase

/-- **Bridge to Sinnott's Circular Units**: when $\ell \nmid (E^+ : C^+)$ (`IsCoprimeCircularIndex
B`), the global unit Kummer quotient $U / U^{\ell^m}$ governing Spiegelung defect has the exact
same cardinality as the circular Kummer quotient $C / C^{\ell^m}$
(`\label{thm:scu-hrs-spiegelung}`). -/
theorem spiegelung_circular_unit_kummer_card {U : Type*} [CommGroup U]
    {B : CircularKummerBridge U} (hB : IsCoprimeCircularIndex B) :
    Nat.card (CircularSelfQuotient B) =
      Nat.card (KummerUnitQuotient U B.primeL B.levelM) :=
  Nat.card_congr (circularKummerMulEquiv hB).toEquiv

/-! ### 5. Regular/Irregular Prime Producers ($\ell = 5, 7, 37$) and Sharpness Counterexamples -/

/-- Level-$1$ Teichmüller module action on $\mathbb{F}_\ell = \mathrm{ZMod}\;(\ell^1)$ where
$\Delta$ acts via $\omega^w$ (`\label{def:scu-hrs-ground}`). -/
@[expose] def scalarTeichmullerAction (ℓ : ℕ) (w : ℤ) :
    TeichmullerModuleAction ℓ 1 (ZMod (ℓ ^ 1)) where
  galAct δ :=
    (((Units.map (ZMod.castHom (dvd_of_eq (pow_one ℓ)) (ZMod (ℓ ^ 1))).toMonoidHom δ ^ w :
      (ZMod (ℓ ^ 1))ˣ) : ZMod (ℓ ^ 1))) • LinearMap.id
  teichChar := Units.map (ZMod.castHom (dvd_of_eq (pow_one ℓ)) (ZMod (ℓ ^ 1))).toMonoidHom

theorem isMultiplicativeDeltaAction_scalar (ℓ : ℕ) (w : ℤ) :
    IsMultiplicativeDeltaAction (scalarTeichmullerAction ℓ w) := by
  refine ⟨LinearMap.ext fun x ↦ ?_, fun a b ↦ LinearMap.ext fun x ↦ ?_⟩
  · dsimp only [scalarTeichmullerAction]
    rw [map_one, one_zpow, Units.val_one, one_smul]
  · dsimp only [scalarTeichmullerAction]
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.id_apply, map_mul, mul_zpow, Units.val_mul, mul_smul]

/-- Trivial Spiegelung pairing witness for regular prime $\ell = 5$
(`\label{def:scu-hrs-ground}`). -/
@[expose] def regularFiveTrivialSpiegelung :
    KummerSpiegelungPairing 5 Unit Unit Unit Unit where
  kummerPair := 0
  radicalBoundary := 0
  unitDefectMap := 0

/-- Rank-$1$ Kummer–Spiegelung pairing at Kummer's first irregular pair $(\ell = 37, 2i = 32)$
modeling $\mathrm{rk}_{37}(A[\omega^5]) = 1$, Vandiver even component $A[\omega^{32}] = 0$, and
$1$-dimensional cyclotomic unit Kummer defect (`\label{def:scu-hrs-ground}`). -/
@[expose] def irregular37SpiegelungPairing :
    KummerSpiegelungPairing 37 (ZMod 37) (ZMod 37) Unit (ZMod 37) where
  kummerPair := LinearMap.mul (ZMod 37) (ZMod 37)
  radicalBoundary := 0
  unitDefectMap := LinearMap.id

/-- **Ground Producer for Regular Primes $\ell = 5$ ($2i = 2$) and $\ell = 7$ ($2i \in \{2, 4\}$)**:
$B_2 = 1/6$ and $B_4 = -1/30$ have numerators coprime to $5$ and $7$, non-zero Stickelberger
moments, Herbrand odd-component vanishing on $\mathbb{F}_5$, and exact trivial Spiegelung
(`\label{thm:scu-hrs-ground}`). -/
theorem ground_regular_primes_five_and_seven :
    (bernoulli 2 = 1 / 6 ∧ bernoulli 4 = -1 / 30 ∧
      ¬ ((5 : ℤ) ∣ (bernoulli 2).num) ∧
      ¬ ((7 : ℤ) ∣ (bernoulli 2).num) ∧
      ¬ ((7 : ℤ) ∣ (bernoulli 4).num)) ∧
    (¬ ((5 : ℤ) ∣ stickelbergerPowerMoment 5 2 2) ∧
      ¬ ((7 : ℤ) ∣ stickelbergerPowerMoment 7 3 2) ∧
      ¬ ((7 : ℤ) ∣ stickelbergerPowerMoment 7 3 4)) ∧
    (IsExactSpiegelungPairing regularFiveTrivialSpiegelung ∧
      (0 : ZMod (5 ^ 1)) ∈
        teichmullerEigenspace (m := 1) (scalarTeichmullerAction 5 (-1)) (-1)) := by
  have hb2 : bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]
  have hnum2 : (bernoulli 2).num = 1 := by norm_num [bernoulli_two]
  have hnum4 : (bernoulli 4).num = -1 := by
    rw [hb4]
    norm_num
  have hn5_2 : ¬ ((5 : ℤ) ∣ (bernoulli 2).num) := by
    rw [hnum2]
    omega
  have hn7_2 : ¬ ((7 : ℤ) ∣ (bernoulli 2).num) := by
    rw [hnum2]
    omega
  have hn7_4 : ¬ ((7 : ℤ) ∣ (bernoulli 4).num) := by
    rw [hnum4]
    omega
  have hm5_2 : ¬ ((5 : ℤ) ∣ stickelbergerPowerMoment 5 2 2) := by
    intro hdvd
    exact hn5_2 ((prime_dvd_bernoulli_num_iff_stickelbergerMoment (ℓ := 5) (c := 2) (i := 1)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)).mpr hdvd)
  have hm7_2 : ¬ ((7 : ℤ) ∣ stickelbergerPowerMoment 7 3 2) := by
    intro hdvd
    exact hn7_2 ((prime_dvd_bernoulli_num_iff_stickelbergerMoment (ℓ := 7) (c := 3) (i := 1)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)).mpr hdvd)
  have hm7_4 : ¬ ((7 : ℤ) ∣ stickelbergerPowerMoment 7 3 4) := by
    intro hdvd
    exact hn7_4 ((prime_dvd_bernoulli_num_iff_stickelbergerMoment (ℓ := 7) (c := 3) (i := 2)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)).mpr hdvd)
  have hex5 : IsExactSpiegelungPairing regularFiveTrivialSpiegelung :=
    ⟨fun a b _ ↦ Subsingleton.elim a b,
      le_antisymm (fun _ _ ↦ LinearMap.mem_ker.mpr rfl)
        (fun x _ ↦ ⟨(), Subsingleton.elim _ x⟩)⟩
  exact ⟨⟨hb2, hb4, hn5_2, hn7_2, hn7_4⟩,
    ⟨hm5_2, hm7_2, hm7_4⟩,
    ⟨hex5, (teichmullerEigenspace (m := 1) (scalarTeichmullerAction 5 (-1)) (-1)).zero_mem⟩⟩

private theorem stickelbergerPowerMoment_37_two_32_eq :
    stickelbergerPowerMoment 37 2 32 = ∑ a ∈ Finset.Ico (19 : ℕ) 37, (a : ℤ) ^ 31 := by
  dsimp only [stickelbergerPowerMoment]
  have hbij : (∑ σ : (ZMod 37)ˣ,
      (unitModRep 37 σ⁻¹ : ℤ) ^ 31 * integralStickelbergerQuot 37 2 σ) =
      ∑ a ∈ Finset.Ico (1 : ℕ) 37, (a : ℤ) ^ 31 * (((2 * a) / 37 : ℕ) : ℤ) := by
    refine Finset.sum_bij (fun (σ : (ZMod 37)ˣ) _ ↦ unitModRep 37 σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      rw [Finset.mem_Ico]
      exact unitModRep_pos_and_lt (by omega) σ⁻¹
    · intro σ₁ _ σ₂ _ heq
      exact inv_injective (Units.ext (ZMod.val_injective 37 heq))
    · intro a ha
      rw [Finset.mem_Ico] at ha
      have hcop : a.Coprime 37 :=
        (Nat.coprime_of_lt_prime (by omega) ha.2 (by norm_num : Nat.Prime 37)).symm
      refine ⟨(galoisFrobUnit 37 a hcop)⁻¹, Finset.mem_univ _, ?_⟩
      rw [inv_inv]
      dsimp only [unitModRep, galoisFrobUnit]
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt ha.2]
    · intro σ _
      rfl
  rw [hbij]
  have hsplit : Finset.Ico (1 : ℕ) 37 = Finset.Ico (1 : ℕ) 19 ∪ Finset.Ico (19 : ℕ) 37 :=
    (Finset.Ico_union_Ico_eq_Ico (by omega : (1 : ℕ) ≤ 19) (by omega : (19 : ℕ) ≤ 37)).symm
  have hdisj : Disjoint (Finset.Ico (1 : ℕ) 19) (Finset.Ico (19 : ℕ) 37) :=
    Finset.Ico_disjoint_Ico_consecutive (1 : ℕ) 19 37
  rw [hsplit, Finset.sum_union hdisj]
  have hlow0 : ∑ a ∈ Finset.Ico (1 : ℕ) 19, (a : ℤ) ^ 31 * (((2 * a) / 37 : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have hdiv0 : (2 * a) / 37 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv0]
  have hhigh1 : ∑ a ∈ Finset.Ico (19 : ℕ) 37, (a : ℤ) ^ 31 * (((2 * a) / 37 : ℕ) : ℤ) =
      ∑ a ∈ Finset.Ico (19 : ℕ) 37, (a : ℤ) ^ 31 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have hdiv1 : (2 * a) / 37 = 1 := by omega
    simp [hdiv1]
  rw [hlow0, zero_add, hhigh1]

/-- **Kummer's First Irregular Prime Theorem ($\ell = 37, 2i = 32$)**:
$B_{32}$ is $37$-integral (`¬ (37 ∣ (bernoulli 32).den)`), $37$ divides the numerator of Mathlib's
`bernoulli 32 : ℚ`, and $37$ divides `stickelbergerPowerMoment 37 2 32`
(`\label{thm:scu-hrs-ground}`). -/
theorem ground_irregular_prime_thirty_seven_bernoulli_32 :
    ¬ (37 ∣ (bernoulli 32).den) ∧
      (37 : ℤ) ∣ stickelbergerPowerMoment 37 2 32 ∧
      (37 : ℤ) ∣ (bernoulli 32).num := by
  have hp37 : Nat.Prime 37 := by norm_num
  have hden : ¬ (37 ∣ (bernoulli 32).den) := by
    have heq : (32 : ℕ) = 2 * 16 := rfl
    rw [heq]
    exact bernoulli_even_den_not_dvd_of_nonKummerPole hp37 (by omega)
  have hmom : (37 : ℤ) ∣ stickelbergerPowerMoment 37 2 32 := by
    rw [stickelbergerPowerMoment_37_two_32_eq]
    rw [show (19 : ℕ) = 0 + 19 from rfl, show (37 : ℕ) = 18 + 19 from rfl,
      ← Finset.sum_Ico_add (fun x : ℕ ↦ (x : ℤ) ^ 31) 0 18 19, Nat.Ico_zero_eq_range]
    have h18 : (18 : ℕ) =
        0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    rw [h18]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hnum : (37 : ℤ) ∣ (bernoulli 32).num := by
    have heq : (32 : ℕ) = 2 * 16 := rfl
    rw [heq]
    refine (prime_dvd_bernoulli_num_iff_stickelbergerMoment (ℓ := 37) (c := 2) (i := 16)
      hp37 (by norm_num) (by omega) (by omega) ?_).mpr hmom
    norm_num
  exact ⟨hden, hmom, hnum⟩

/-- **Ground Spiegelung & Teichmüller Witness at $(\ell = 37, 2i = 32)$**:
`irregular37SpiegelungPairing` is exact with $\mathrm{rk}_{37}(A_{\mathrm{odd}}) = 1$,
$\mathrm{rk}_{37}(A_{\mathrm{even}}) = 0$, and $\mathrm{rk}_{37}(\mathrm{Defect}) = 1$, achieving
tight equality in `leopoldt_spiegelung_rank_inequality` (`\label{thm:scu-hrs-ground}`). -/
theorem ground_irregular_thirty_seven_spiegelung :
    IsExactSpiegelungPairing irregular37SpiegelungPairing ∧
      Module.finrank (ZMod 37) (ZMod 37) = 1 ∧
      Module.finrank (ZMod 37) Unit = 0 ∧
      teichmullerIdempotent (m := 1) (by norm_num : Nat.Prime 37)
        (scalarTeichmullerAction 37 5) 5 (1 : ZMod (37 ^ 1)) = 1 := by
  have hex37 : IsExactSpiegelungPairing irregular37SpiegelungPairing := by
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · have h1 := LinearMap.congr_fun hab 1
      dsimp only [irregular37SpiegelungPairing, LinearMap.mul_apply'] at h1
      simpa using h1
    · ext x
      simp [irregular37SpiegelungPairing]
  have hrk1 : Module.finrank (ZMod 37) (ZMod 37) = 1 := by
    have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    exact Module.finrank_self (ZMod 37)
  have hrk0 : Module.finrank (ZMod 37) Unit = 0 := by
    have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    exact Module.finrank_zero_of_subsingleton (R := ZMod 37) (M := Unit)
  refine ⟨hex37, hrk1, hrk0, teichmullerIdempotent_eq_self_of_mem _ _ _ ?_⟩
  intro δ
  dsimp only [scalarTeichmullerAction]
  rw [LinearMap.smul_apply, LinearMap.id_apply]

/-- **Sharpness Counterexamples (Kummer Pole $2i = \ell - 1$ and Trivial Multiplier $c \equiv 1$
mod $\ell$)**:
1. Dropping $(\ell - 1) \nmid 2i$ at $\ell = 5, 2i = 4 = \ell - 1$ breaks $\ell$-integrality:
   $5 \mid \mathrm{den}(B_4) = 30$;
2. Dropping $\ell \nmid (c^{2i} - 1)$ at regular $(\ell = 5, 2i = 2)$ by choosing $c = 6 \equiv 1
   \pmod 5$ forces $5 \mid M_{5, 6, 2}$ even though $5 \nmid \mathrm{num}(B_2)$
   (`\label{thm:scu-hrs-sharpness}`). -/
theorem kummer_pole_and_trivial_multiplier_sharpness :
    (5 ∣ (bernoulli 4).den ∧ (bernoulli 4).den = 30) ∧
      ((6 : ℕ).Coprime 5 ∧
        (5 : ℤ) ∣ stickelbergerPowerMoment 5 6 2 ∧
        ¬ ((5 : ℤ) ∣ (bernoulli 2).num)) := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]
  have hden30 : (bernoulli 4).den = 30 := by
    rw [hb4]
    norm_num
  have hdvd5 : 5 ∣ (bernoulli 4).den := by
    rw [hden30]
    omega
  have hcop65 : (6 : ℕ).Coprime 5 := by norm_num
  have hvor := voronoi_stickelberger_mod_sq_congruence (n := 5) (c := 6) (k := 2)
    (by omega) hcop65 (by omega)
  obtain ⟨u, hu⟩ := hvor
  have hups5 : unitPowerSum 5 2 = 30 := by
    rw [unitPowerSum_prime_eq_range (by norm_num : Nat.Prime 5) (by omega),
      show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hm5_6 : (5 : ℤ) ∣ stickelbergerPowerMoment 5 6 2 := by
    rw [hups5] at hu
    norm_num at hu
    have hdiv5 : (5 : ℤ) * (12 * stickelbergerPowerMoment 5 6 2) =
        (5 : ℤ) * (210 - 5 * u) := by linarith
    have hcan := mul_left_cancel₀ (by omega : (5 : ℤ) ≠ 0) hdiv5
    have hdvd12 : (5 : ℤ) ∣ 12 * stickelbergerPowerMoment 5 6 2 :=
      ⟨42 - u, by linarith [hcan]⟩
    have hcop5_12 : IsCoprime (5 : ℤ) 12 := ⟨-7, 3, by norm_num⟩
    exact hcop5_12.dvd_of_dvd_mul_left hdvd12
  exact ⟨⟨hdvd5, hden30⟩, ⟨hcop65, hm5_6, ground_regular_primes_five_and_seven.1.2.2.1⟩⟩

/-- **Sharpness Counterexample (Dropping Unit-Radical Defect Breaks Spiegelung Inequality)**:
on `irregular37SpiegelungPairing`, `IsExactSpiegelungPairing` holds, yet the un-defected bound
$\mathrm{rk}_{37}(A_{\mathrm{odd}}) \le \mathrm{rk}_{37}(A_{\mathrm{even}})$ (`1 ≤ 0`) fails
(`\label{thm:scu-hrs-sharpness}`). -/
theorem spiegelung_drop_defect_sharpness :
    IsExactSpiegelungPairing irregular37SpiegelungPairing ∧
      ¬ (Module.finrank (ZMod 37) (ZMod 37) ≤ Module.finrank (ZMod 37) Unit) := by
  obtain ⟨hex37, hrk1, hrk0, _⟩ := ground_irregular_thirty_seven_spiegelung
  refine ⟨hex37, ?_⟩
  rw [hrk1, hrk0]
  omega

end PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger
