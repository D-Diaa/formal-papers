/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticMeasure
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenTwistTrace

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import TauCeti.Data.ZMod.Count

/-!
# Quadratic-Twist Nonvanishing Modulo $\varpi$ for Klingen Algebraic $L$-Values

Establishes unconditional modulo-$\varpi$ nonvanishing of algebraic special $L$-values
$L^{\mathrm{alg}}(1 - (2 m + 1), \psi \otimes \chi_{-D_0}) = -B_{2m+1, \psi \chi_{-D_0}} / (2m+1)$
across fundamental imaginary quadratic discriminants $-D_0 < 0$ coprime to $\ell L$, combining the
Sinnott $\mu = 0$ and Kummer-congruence infrastructure of `KlingenQuadraticMeasure` with the
Hurwitz class-number and Eichler--Selberg trace theorems of `KlingenTwistTrace`:

1. **Higher-weight infinitude at $\ell \in \{5, 7\}$**
   (`infinite_fundDisc_coprime_unit_higher_weight_five_seven`): using exact mod-$5$ and mod-$7$
   Dickson polynomial decompositions of level-$1$ Eichler--Selberg traces and Kummer unit transfer,
   proves unconditional infinitude of fundamental $-D_0 < 0$ coprime to $\ell L$ with
   $L^{\mathrm{alg}}(-2m, \chi_{-D_0}) \in \mathcal{O}^\times$ for all odd $L \ge 1$ and all
   $m \ge 1$ with $(\ell - 1) \mid 2 m$.
2. **Dyadic mod-$4$ Kummer congruence and all-weight infinitude at $\ell = 2$**
   (`kummer_congruence_modFour_dyadic`, `infinite_fundDisc_coprime_unit_dyadic_all_weights`):
   proves infinitely many primes $p \equiv 3 \pmod 8$ coprime to $2 L$ (for arbitrary $L \ge 1$)
   with $L^{\mathrm{alg}}(0, \chi_{-p}) \in \mathbb{Z}_2^\times$ and
   $L^{\mathrm{alg}}(-2m, \chi_{-p}) = 2 u_m$ ($u_m \in \mathbb{Z}_2^\times$) for every $m \ge 1$.
3. **Unified Sinnott $\mu = 0$ synthesis** (`sinnott_mu_zero_klingen_quadraticTwist_synthesis`):
   packages $\mathcal{O}$-integrality, single and rank-$2$ Sinnott $\mu = 0$, Kummer transfer, and
   Washington cofinite nonvanishing for general even $\psi$.
4. **Closed $0$-hypothesis ground realizations and $\ell \mid D_0$ sharpness**:
   explicit exact evaluations for $\chi_{-3}$, $\chi_{-7}$, and nontrivial even $\psi = \chi_5$
   twisted by $\chi_{-3}$ at $r = 1, 3, 5$ with Sinnott $\mu = 0$ over $\mathbb{Z}_7$, alongside
   sharpness counterexamples for $\ell \mid D_0$ poles ($(\ell, D_0) = (3, 3), (11, 11)$),
   $\ell \mid D_0$ mod-$\ell$ vanishing ($(\ell, D_0) = (5, 20)$), split Euler-factor vanishing
   ($(\ell, D_0) = (5, 11)$), and opposite-parity vanishing ($\chi_{-3} \otimes \chi_{-4}$).

## Main declarations

* `infinite_fundDisc_coprime_unit_higher_weight_five_seven`, `kummer_congruence_modFour_dyadic`,
  `infinite_fundDisc_coprime_unit_dyadic_all_weights`,
  `sinnott_mu_zero_klingen_quadraticTwist_synthesis`.
* `quadCharModFive`, `klingenQuadraticTwist_ground_realization`,
  `klingenQuadraticTwist_sharpness_ell_dvd_D0`.

## References

* M.-L. Hsieh, *Doc. Math.* **17** (2012), 147--189.
* A. Popa and D. Zagier, *J. Reine Angew. Math.* **762** (2020), 105--122.
* W. Sinnott, *Invent. Math.* **75** (1984), 273--282; **89** (1987), 139--157.
* L. C. Washington, *Invent. Math.* **49** (1978), 87--97; *Introduction to Cyclotomic Fields*,
  2nd ed., GTM **83**, Springer, New York, 1997.
-/

public section

noncomputable section

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticMeasure
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenTwistTrace
open Iwasawa Iwasawa.RationalReduction
open scoped BigOperators NumberField Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticTwist

/-! ### 1. Higher-Weight $\ell \in \{5, 7\}$, Dyadic $\ell = 2$, and Unified Sinnott Synthesis -/

section HigherWeightAndDyadicInfinitude

private lemma modFive_dickson_identity (q t : ℚ) :
    (t ^ 2 - 4 * q) ^ 2 * (Polynomial.dickson 2 q 2).eval t =
      (Polynomial.dickson 2 q 6).eval t + q * (Polynomial.dickson 2 q 4).eval t +
        q ^ 2 * (Polynomial.dickson 2 q 2).eval t -
        5 * q * (t ^ 2 - q) * (t ^ 2 - 3 * q) := by
  have ⟨h2, h4, h6, _⟩ := dickson_two_eval_low q t
  rw [h2, h4, h6]
  ring

private lemma modSeven_dickson_identity (q t : ℚ) :
    (t ^ 2 - 4 * q) ^ 3 * (Polynomial.dickson 2 q 2).eval t =
      (Polynomial.dickson 2 q 8).eval t + q * (Polynomial.dickson 2 q 6).eval t +
        q ^ 2 * (Polynomial.dickson 2 q 4).eval t -
        7 * q * (t ^ 6 - 7 * q * t ^ 4 + 15 * q ^ 2 * t ^ 2 - 9 * q ^ 3) := by
  have ⟨h2, h4, h6, h8⟩ := dickson_two_eval_low q t
  rw [h2, h4, h6, h8]
  ring

private lemma not_isSquare_two_zmodFive : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨u, hu⟩
  fin_cases u <;> exact absurd hu (by decide)

private lemma not_isSquare_three_zmodSeven : ¬ IsSquare (3 : ZMod 7) := by
  rintro ⟨u, hu⟩
  fin_cases u <;> exact absurd hu (by decide)

private lemma zmod_jacobiSym_eq_pow_int {p : ℕ} [Fact p.Prime] (a : ℤ)
    {k : Type*} [Field k] [CharP k p] :
    (jacobiSym a p : k) = (a : k) ^ (p / 2) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have h := congrArg (ZMod.castHom dvd_rfl k) (legendreSym.eq_pow p a)
  simpa only [map_intCast, map_pow] using h

/-- **Unconditional Higher-Weight Infinitude for $\ell \in \{5, 7\}$, ALL Odd $L \ge 1$, and ALL
$m \ge 1$ with $(\ell - 1) \mid 2 m$**: combining the exact mod-$5$ and mod-$7$ Dickson polynomial
decompositions of level-$1$ Eichler--Selberg traces with Kummer unit transfer, there are infinitely
many fundamental `-D₀ < 0` coprime to `ℓ * L` such that
`L^{alg}(1 - (2 * m + 1), χ_{-D₀}) = -B_{2m+1, χ_{-D₀}} / (2m+1)` is an `Oˣ`-unit. -/
theorem infinite_fundDisc_coprime_unit_higher_weight_five_seven {O : Type*} [CommRing O]
    [IsDomain O] [CharZero O] [IsLocalRing O] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
    [CharP (IsLocalRing.ResidueField O) ℓ] (hℓ57 : ℓ = 5 ∨ ℓ = 7) {L : ℕ} (hL : Odd L)
    {m : ℕ} (hm : 1 ≤ m) (hdvd : (ℓ - 1) ∣ 2 * m) :
    {D₀ : ℕ | ∃ (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))),
      Nat.Coprime D₀ (ℓ * L) ∧
      ∃ (hf : IsUnit (algebraMap ℤ O (1 * (-(D₀ : ℤ)).natAbs))),
        IsUnit (algQuadTwistLValue hf (1 : DirichletCharacter O 1)
          (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero (2 * m + 1))}.Infinite := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  have : NeZero (2 : O) := ⟨by norm_num⟩
  have hL0 : L ≠ 0 := fun h0 ↦ by rcases hL with ⟨k, hk⟩; omega
  rw [Set.infinite_iff_exists_gt]
  intro N
  let S : Finset ℕ :=
    ((L.primeFactors ∪ (Finset.Icc 1 N).biUnion (fun d ↦ d.primeFactors)).filter (· ≠ 2)).erase ℓ
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hmem, hp2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
    refine ⟨?_, hp2⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Nat.prime_of_mem_primeFactors h1
    · obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp h2
      exact Nat.prime_of_mem_primeFactors hpd
  let a₀ : ℕ := if ℓ = 5 then 2 else 3
  have ha₀_cop : Nat.Coprime a₀ ℓ := by rcases hℓ57 with rfl | rfl <;> decide
  obtain ⟨q, hq, hq8, hq_a₀, hqleg⟩ :=
    exists_prime_mod_eight_and_prescribed_and_nonresidue hℓ hℓ2 ha₀_cop S
      (Finset.notMem_erase ℓ _) hS
  have hqleg_ℓ : jacobiSym (q : ℤ) ℓ = -1 := by
    have hmodZ : (q : ℤ) % (ℓ : ℤ) = (a₀ : ℤ) % (ℓ : ℤ) := by exact_mod_cast hq_a₀
    rw [jacobiSym.mod_left, hmodZ, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.eq_neg_one_iff']
    rcases hℓ57 with rfl | rfl
    · exact not_isSquare_two_zmodFive
    · exact not_isSquare_three_zmodSeven
  let I : Finset ℤ := (Finset.Icc (-4 * (q : ℤ)) (4 * q)).filter (fun t ↦ t ^ 2 < 4 * (q : ℤ))
  have hes2 := eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve hq (by decide : Even 2)
    (by decide) (by decide)
  have hes4 := eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve hq (by decide : Even 4)
    (by decide) (by decide)
  have hes6 := eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve hq (by decide : Even 6)
    (by decide) (by decide)
  have hes8 := eichlerSelberg_hurwitz_sum_prime_weight_lt_twelve hq (by decide : Even 8)
    (by decide) (by decide)
  by_contra hnone
  push Not at hnone
  let K := FractionRing O
  have hι : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  let k := IsLocalRing.ResidueField O
  let target : ℤ → ℚ := fun t ↦
    TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
      ((Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) -
        (if ℓ = 5 then
          (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
            (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ) +
            (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ)
        else
          (Polynomial.dickson 2 (q : ℚ) 8).eval (t : ℚ) +
            (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
            (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ)))
  have hstep : ∀ t ∈ I, ∃ w : O,
      algebraMap O K w = (target t : K) ∧ IsLocalRing.residue O w = 0 := by
    intro t ht
    have htlt : t ^ 2 < 4 * (q : ℤ) := (Finset.mem_filter.mp ht).2
    obtain ⟨hfund, hn_eq, hF_ne, h4, h8, hndvd, hkron⟩ := four_mul_prime_sub_sq_props hq8 htlt
    set n := (4 * (q : ℤ) - t ^ 2).toNat
    set D₀ := (-(n : ℤ)).fundamentalDiscrPart.natAbs
    have hndvd_ℓ : ¬ ℓ ∣ n ∧ ¬ ℓ ∣ D₀ := hndvd ℓ hℓ hℓ2 hqleg_ℓ
    have hcop_ℓL : Nat.Coprime D₀ (ℓ * L) := by
      refine Nat.coprime_of_dvd fun p hp hpD hpℓL ↦ ?_
      rcases hp.dvd_mul.mp hpℓL with hpℓ | hpL
      · exact hndvd_ℓ.2 ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hpℓ ▸ hpD)
      · rcases eq_or_ne p ℓ with rfl | hpne
        · exact hndvd_ℓ.2 hpD
        · have hp2 : p ≠ 2 := fun h2 ↦ by subst h2; rcases hL with ⟨j, hj⟩; omega
          have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hpne, Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hpL, hL0⟩), hp2⟩⟩
          exact (hndvd p hp hp2 (hqleg p hpS)).2 hpD
    have hgt : N < D₀ := by
      by_contra hle
      have hD₀_pos : 0 < D₀ := Nat.pos_of_ne_zero (nat_ne_zero_of_neg_fund hfund)
      obtain ⟨p, hp, hp2, hpD⟩ := fundamental_neg_has_odd_prime_factor hfund h4 h8
      rcases eq_or_ne p ℓ with rfl | hpne
      · exact hndvd_ℓ.2 hpD
      · have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hpne, Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨D₀, Finset.mem_Icc.mpr ⟨hD₀_pos, by omega⟩,
              Nat.mem_primeFactors.mpr ⟨hp, hpD, hD₀_pos.ne'⟩⟩), hp2⟩⟩
        exact (hndvd p hp hp2 (hqleg p hpS)).2 hpD
    have hfZ : IsUnit ((1 * (-(D₀ : ℤ)).natAbs : ℕ) : ℤ_[ℓ]) := by
      rw [one_mul, Int.natAbs_neg, Int.natAbs_natCast]
      exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (hℓ.coprime_iff_not_dvd.mpr hndvd_ℓ.2))
    have hfO : IsUnit (algebraMap ℤ O (1 * (-(D₀ : ℤ)).natAbs)) := by
      convert hfZ.map (algebraMap ℤ_[ℓ] O) using 1
      rw [map_mul, map_one, one_mul, map_natCast, map_natCast, one_mul]
    have hnu : ¬ IsUnit (algQuadTwistLValue hfO (1 : DirichletCharacter O 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero (2 * m + 1)) := fun hu ↦
      not_le_of_gt hgt (hnone _ ⟨hfund, hcop_ℓL, hfO, hu⟩)
    have hχ : quadTwistChar (1 : DirichletCharacter O 1) (isFundamentalDiscr_neg_mod_four hfund)
        hfund.ne_zero ≠ 1 :=
      quadTwistChar_ne_one_of_even_neg (by simp) (isFundamentalDiscr_neg_mod_four hfund)
        (by have := nat_ne_zero_of_neg_fund hfund; omega)
    let v : O := algQuadTwistLValue hfO (1 : DirichletCharacter O 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1
    have hres_prod :
        IsLocalRing.residue O ((1 - quadTwistChar (1 : DirichletCharacter O 1)
            (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero ℓ) * v) = 0 := by
      rw [← kummer_congruence_algQuadTwistLValue_to_zero (ℓ := ℓ) (IsLocalRing.residue O)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero hfO hχ hm hdvd]
      by_contra hne
      exact hnu ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne)
    obtain ⟨c, hc⟩ := hurwitzClassNumber_sq_mul_eq_int_mul_of_fund hfund _ hF_ne
    have hchar_ℓ : quadTwistChar (1 : DirichletCharacter O 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero ℓ =
        (jacobiSym (t ^ 2 - 4 * (q : ℤ)) ℓ : O) := by
      rw [quadTwistChar_natCast, Subsingleton.elim (ℓ : ZMod 1) 1, map_one, one_mul,
        hkron ℓ hℓ hℓ2 hndvd_ℓ.1]
    have hv_K : algebraMap O K v = (TauCeti.hurwitzClassNumber D₀ : K) :=
      map_algQuadTwistLValue_one_trivial_eq_hurwitzClassNumber (algebraMap O K) hι hfund hfO
    let w₁ : O := (c : O) * ((t : O) ^ 2 - (q : O)) *
      ((1 - quadTwistChar (1 : DirichletCharacter O 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero ℓ) * v)
    have hw₁_res : IsLocalRing.residue O w₁ = 0 := by
      dsimp only [w₁]; rw [map_mul, hres_prod, mul_zero]
    let eO : O := ((t ^ 2 - 4 * (q : ℤ)) ^ (ℓ / 2) - jacobiSym (t ^ 2 - 4 * (q : ℤ)) ℓ : ℤ)
    have heO_res : IsLocalRing.residue O eO = 0 := by
      dsimp only [eO]
      rw [map_intCast, Int.cast_sub, Int.cast_pow, zmod_jacobiSym_eq_pow_int, sub_self]
    let w₂ : O := (c : O) * eO * ((t : O) ^ 2 - (q : O)) * v
    have hw₂_res : IsLocalRing.residue O w₂ = 0 := by
      dsimp only [w₂]; rw [map_mul, map_mul, map_mul, heO_res, mul_zero, zero_mul, zero_mul]
    rcases hℓ57 with rfl | rfl
    · let poly : O := -(q : O) * ((t : O) ^ 2 - (q : O)) * ((t : O) ^ 2 - 3 * (q : O))
      let w₃ : O := (5 : O) * ((c : O) * poly * v)
      have hw₃_res : IsLocalRing.residue O w₃ = 0 := by
        dsimp only [w₃]
        rw [map_mul, show IsLocalRing.residue O (5 : O) = ((5 : ℕ) : k) by
          rw [map_ofNat, Nat.cast_ofNat], CharP.cast_eq_zero k 5, zero_mul]
      refine ⟨w₁ - w₂ + w₃, ?_, by rw [map_add, map_sub, hw₁_res, hw₂_res, hw₃_res, sub_zero,
        add_zero]⟩
      simp only [target, ↓reduceIte, w₁, w₂, w₃, eO, poly, hchar_ℓ, map_add, map_mul, map_sub,
        map_neg, map_one, map_pow, map_ofNat, map_intCast, map_natCast, hv_K]
      have hid := modFive_dickson_identity (q : ℚ) (t : ℚ)
      have h2 := (dickson_two_eval_low (q : ℚ) (t : ℚ)).1
      dsimp only [n] at hn_eq
      rw [hn_eq, hc, show (5 : ℕ) / 2 = 2 by decide]
      have hrat :
          ((c : ℚ) * ((t : ℚ) ^ 2 - (q : ℚ)) *
              ((1 - (jacobiSym (t ^ 2 - 4 * (q : ℤ)) 5 : ℚ)) * TauCeti.hurwitzClassNumber D₀) -
            (c : ℚ) * (((t : ℚ) ^ 2 - 4 * (q : ℚ)) ^ 2 -
              (jacobiSym (t ^ 2 - 4 * (q : ℤ)) 5 : ℚ)) * ((t : ℚ) ^ 2 - (q : ℚ)) *
              TauCeti.hurwitzClassNumber D₀ +
            5 * ((c : ℚ) * (-(q : ℚ) * ((t : ℚ) ^ 2 - (q : ℚ)) * ((t : ℚ) ^ 2 - 3 * (q : ℚ))) *
              TauCeti.hurwitzClassNumber D₀)) =
          (c : ℚ) * TauCeti.hurwitzClassNumber D₀ *
            ((Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) -
              ((Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
                (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ) +
                (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ))) := by
        have hpoly :
            (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
              (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ) +
              (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) =
            ((t : ℚ) ^ 2 - 4 * (q : ℚ)) ^ 2 * ((t : ℚ) ^ 2 - (q : ℚ)) +
              5 * (q : ℚ) * ((t : ℚ) ^ 2 - (q : ℚ)) * ((t : ℚ) ^ 2 - 3 * (q : ℚ)) := by
          rw [h2] at hid ⊢; linarith
        rw [hpoly, h2]; ring
      have hK := congrArg (Rat.cast : ℚ → K) hrat
      push_cast at hK ⊢
      exact hK
    · let poly : O := -(q : O) * ((t : O) ^ 6 - 7 * (q : O) * (t : O) ^ 4 +
        15 * (q : O) ^ 2 * (t : O) ^ 2 - 9 * (q : O) ^ 3)
      let w₃ : O := (7 : O) * ((c : O) * poly * v)
      have hw₃_res : IsLocalRing.residue O w₃ = 0 := by
        dsimp only [w₃]
        rw [map_mul, show IsLocalRing.residue O (7 : O) = ((7 : ℕ) : k) by
          rw [map_ofNat, Nat.cast_ofNat], CharP.cast_eq_zero k 7, zero_mul]
      refine ⟨w₁ - w₂ + w₃, ?_, by rw [map_add, map_sub, hw₁_res, hw₂_res, hw₃_res, sub_zero,
        add_zero]⟩
      simp only [target, show ¬ (7 : ℕ) = 5 by decide, ↓reduceIte, w₁, w₂, w₃, eO, poly, hchar_ℓ,
        map_add, map_mul, map_sub, map_neg, map_one, map_pow, map_ofNat, map_intCast, map_natCast,
        hv_K]
      have hid := modSeven_dickson_identity (q : ℚ) (t : ℚ)
      have h2 := (dickson_two_eval_low (q : ℚ) (t : ℚ)).1
      dsimp only [n] at hn_eq
      rw [hn_eq, hc, show (7 : ℕ) / 2 = 3 by decide]
      have hrat :
          ((c : ℚ) * ((t : ℚ) ^ 2 - (q : ℚ)) *
              ((1 - (jacobiSym (t ^ 2 - 4 * (q : ℤ)) 7 : ℚ)) * TauCeti.hurwitzClassNumber D₀) -
            (c : ℚ) * (((t : ℚ) ^ 2 - 4 * (q : ℚ)) ^ 3 -
              (jacobiSym (t ^ 2 - 4 * (q : ℤ)) 7 : ℚ)) * ((t : ℚ) ^ 2 - (q : ℚ)) *
              TauCeti.hurwitzClassNumber D₀ +
            7 * ((c : ℚ) * (-(q : ℚ) * ((t : ℚ) ^ 6 - 7 * (q : ℚ) * (t : ℚ) ^ 4 +
              15 * (q : ℚ) ^ 2 * (t : ℚ) ^ 2 - 9 * (q : ℚ) ^ 3)) *
              TauCeti.hurwitzClassNumber D₀)) =
          (c : ℚ) * TauCeti.hurwitzClassNumber D₀ *
            ((Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) -
              ((Polynomial.dickson 2 (q : ℚ) 8).eval (t : ℚ) +
                (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
                (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ))) := by
        have hpoly :
            (Polynomial.dickson 2 (q : ℚ) 8).eval (t : ℚ) +
              (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
              (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ) =
            ((t : ℚ) ^ 2 - 4 * (q : ℚ)) ^ 3 * ((t : ℚ) ^ 2 - (q : ℚ)) +
              7 * (q : ℚ) * ((t : ℚ) ^ 6 - 7 * (q : ℚ) * (t : ℚ) ^ 4 +
                15 * (q : ℚ) ^ 2 * (t : ℚ) ^ 2 - 9 * (q : ℚ) ^ 3) := by
          rw [h2] at hid; linarith
        rw [hpoly, h2]; ring
      have hK := congrArg (Rat.cast : ℚ → K) hrat
      push_cast at hK ⊢
      exact hK
  obtain ⟨x, hx_eq, hx_res⟩ := exists_lift_sum_residue_zero (algebraMap O K) I _ hstep
  have hsum_target : ∑ t ∈ I, target t = 2 * (q : ℚ) * ((q : ℚ) + 1) := by
    rcases hℓ57 with rfl | rfl
    · simp only [target, ↓reduceIte]
      have hlin :
          (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
            ((Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) -
              ((Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
                (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ) +
                (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ)))) =
          (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
              (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ)) -
            ((∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
                (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ)) +
              (q : ℚ) * (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
                (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ)) +
              (q : ℚ) ^ 2 * (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
                (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hlin, hes2, hes4, hes6]; ring
    · simp only [target, show ¬ (7 : ℕ) = 5 by decide, ↓reduceIte]
      have hlin :
          (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
            ((Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ) -
              ((Polynomial.dickson 2 (q : ℚ) 8).eval (t : ℚ) +
                (q : ℚ) * (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ) +
                (q : ℚ) ^ 2 * (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ)))) =
          (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
              (Polynomial.dickson 2 (q : ℚ) 2).eval (t : ℚ)) -
            ((∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
                (Polynomial.dickson 2 (q : ℚ) 8).eval (t : ℚ)) +
              (q : ℚ) * (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
                (Polynomial.dickson 2 (q : ℚ) 6).eval (t : ℚ)) +
              (q : ℚ) ^ 2 * (∑ t ∈ I, TauCeti.hurwitzClassNumber (4 * (q : ℤ) - t ^ 2).toNat *
                (Polynomial.dickson 2 (q : ℚ) 4).eval (t : ℚ))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hlin, hes2, hes4, hes6, hes8]; ring
  have hx_val : x = 2 * (q : O) * ((q : O) + 1) := hι (by
    rw [hx_eq, ← Rat.cast_sum, hsum_target, map_mul, map_mul, map_add, map_ofNat, map_natCast,
      map_one]
    push_cast
    ring)
  rw [hx_val, map_mul, map_mul, map_add, map_ofNat, map_natCast, map_one] at hx_res
  have hq_k : (q : k) = (a₀ : k) := by
    have h := congrArg (ZMod.castHom dvd_rfl k) ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hq_a₀)
    simpa only [map_natCast] using h
  rw [hq_k] at hx_res
  rcases hℓ57 with rfl | rfl
  · have h12 : (12 : k) = 0 := by dsimp [a₀] at hx_res; linear_combination hx_res
    have hdvd5 : 5 ∣ 12 := (CharP.cast_eq_zero_iff k 5 12).mp h12
    omega
  · have h24 : (24 : k) = 0 := by dsimp [a₀] at hx_res; linear_combination hx_res
    have hdvd7 : 7 ∣ 24 := (CharP.cast_eq_zero_iff k 7 24).mp h24
    omega

private lemma zmodFour_eq_two_mul_of_cast_zero :
    ∀ c : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c = 0 →
      c = 2 * ((c.val / 2 : ℕ) : ZMod 4) := by decide

private lemma zmodFour_cast_zero_of_two_mul_zero :
    ∀ c : ZMod 4, (2 : ZMod 4) * c = 0 →
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c = 0 := by decide

private lemma zmodFour_two_mul_zero_of_cast_zero :
    ∀ c : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) c = 0 →
      (2 : ZMod 4) * c = 0 := by decide

private lemma zmodFour_powerSeries_mul_left_cancel {F G : (ZMod 4)⟦X⟧}
    (hF : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) F ≠ 0)
    (hFG : F * G = 0) : G = 0 := by
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hG2 : PowerSeries.map π G = 0 :=
    (mul_eq_zero.mp (by rw [← map_mul, hFG, map_zero])).resolve_left hF
  have hex : ∃ H : (ZMod 4)⟦X⟧, G = (2 : ZMod 4) • H := by
    refine ⟨PowerSeries.mk fun n ↦ (((PowerSeries.coeff n G).val / 2 : ℕ) : ZMod 4), ?_⟩
    ext n
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
    have h0 := congrArg (PowerSeries.coeff n) hG2
    rw [PowerSeries.coeff_map, map_zero] at h0
    exact zmodFour_eq_two_mul_of_cast_zero _ h0
  obtain ⟨H, rfl⟩ := hex
  have h2FH : (2 : ZMod 4) • (F * H) = 0 := by rwa [← mul_smul_comm]
  have hFH2 : PowerSeries.map π (F * H) = 0 := by
    ext n
    have h0 := congrArg (PowerSeries.coeff n) h2FH
    rw [PowerSeries.coeff_smul, map_zero, smul_eq_mul] at h0
    rw [PowerSeries.coeff_map, map_zero]
    exact zmodFour_cast_zero_of_two_mul_zero _ h0
  have hH2 : PowerSeries.map π H = 0 := (mul_eq_zero.mp (by rwa [map_mul] at hFH2)).resolve_left hF
  ext n
  have h0 := congrArg (PowerSeries.coeff n) hH2
  rw [PowerSeries.coeff_map, map_zero] at h0
  rw [PowerSeries.coeff_smul, map_zero, smul_eq_mul]
  exact zmodFour_two_mul_zero_of_cast_zero _ h0

private lemma iterate_mahlerDerivation_linear_local {R : Type*} [CommRing R] (j : ℕ) :
    (∀ A B : R⟦X⟧, (PowerSeries.mahlerDerivation R)^[j] (A + B) =
      (PowerSeries.mahlerDerivation R)^[j] A + (PowerSeries.mahlerDerivation R)^[j] B) ∧
    (∀ (c : R) (A : R⟦X⟧), (PowerSeries.mahlerDerivation R)^[j] (c • A) =
      c • (PowerSeries.mahlerDerivation R)^[j] A) := by
  induction j with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ j ih =>
    refine ⟨fun A B ↦ ?_, fun c A ↦ ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih.1, map_add]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2, Derivation.map_smul]

private lemma iterate_mahlerDerivation_sum_local {R ι : Type*} [CommRing R] (j : ℕ) (s : Finset ι)
    (f : ι → R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[j] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (PowerSeries.mahlerDerivation R)^[j] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (PowerSeries.mahlerDerivation R)^[j] (0 : R⟦X⟧) = 0 := by
      have h := (iterate_mahlerDerivation_linear_local (R := R) j).2 0 0
      rwa [zero_smul, zero_smul] at h
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, (iterate_mahlerDerivation_linear_local j).1, ih, Finset.sum_insert ha]

private lemma mahlerDerivation_one_add_X_pow_local {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.mahlerDerivation R ((1 + PowerSeries.X : R⟦X⟧) ^ n) =
      (n : R) • (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.mahlerDerivation_apply, PowerSeries.derivative_pow]
    simp only [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, mul_one]
    rw [Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul, map_natCast]; ring

private lemma iterate_mahlerDerivation_one_add_X_pow_local {R : Type*} [CommRing R] (j n : ℕ) :
    (PowerSeries.mahlerDerivation R)^[j] ((1 + PowerSeries.X : R⟦X⟧) ^ n) =
      ((n : R) ^ j) • (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul,
      mahlerDerivation_one_add_X_pow_local, smul_smul, pow_succ]

/-- **Dyadic mod-$4$ Kummer congruence**: for any odd modulus `f` invertible in `O`, any nontrivial
character `χ ≠ 1` modulo `f`, any homomorphism `φ : O →+* ZMod 4`, and EVERY `m ≥ 1`,
`φ (L^{alg}(-2m, χ)) = φ ((1 - χ 2) * L^{alg}(0, χ))` in `ZMod 4`. -/
theorem kummer_congruence_modFour_dyadic {O : Type*} [CommRing O] [IsDomain O]
    (φ : O →+* ZMod 4) {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    φ (algDirichletLValue hf χ (2 * m + 1)) =
      φ ((1 - χ 2) * algDirichletLValue hf χ 1) := by
  let Z : (ZMod 4)⟦X⟧ := 1 + PowerSeries.X
  let Hbar : (ZMod 4)⟦X⟧ := PowerSeries.map φ (Iwasawa.dirichletBernoulliPair hf χ).toSeries
  let χbar : DirichletCharacter (ZMod 4) f := χ.ringHomComp φ
  have hclear_4f := mul_clear_dirichlet_pow_sum φ hf hχ 4
  have hsubst_4f : (1 - Z ^ (4 * f)) * Hbar.subst (Z ^ 2 - 1) =
      ∑ k ∈ Finset.range (2 * f), PowerSeries.C (χbar k) * Z ^ (2 * k) := by
    have hs := mul_clear_dirichlet_subst_pow φ hf hχ 2 2
    rwa [show 2 * (2 * f) = 4 * f by ring] at hs
  have hd4 : PowerSeries.mahlerDerivation (ZMod 4) (1 - Z ^ (4 * f)) = 0 := by
    rw [map_sub, show (1 : (ZMod 4)⟦X⟧) = PowerSeries.C 1 from rfl, PowerSeries.mahlerDerivation_C,
      zero_sub, mahlerDerivation_one_add_X_pow_local, Nat.cast_mul,
      show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul, zero_smul, neg_zero]
  have hderiv :
      (1 - Z ^ (4 * f)) *
        ((PowerSeries.mahlerDerivation (ZMod 4))^[2 * m] Hbar -
          (Hbar - χbar 2 • Hbar.subst (Z ^ 2 - 1))) = 0 := by
    rw [mul_sub, ← iterate_mahlerDerivation_const_mul hd4, hclear_4f,
      iterate_mahlerDerivation_sum_local, mul_sub, hclear_4f, mul_smul_comm, hsubst_4f,
      sub_eq_zero, show 4 * f = 2 * (2 * f) by ring,
      show χbar 2 = χbar ((2 : ℕ) : ZMod f) from rfl,
      ← split_char_sum_by_dvd χbar (by decide : 0 < 2) (2 * f) Z]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← PowerSeries.smul_eq_C_mul, (iterate_mahlerDerivation_linear_local (2 * m)).2,
      iterate_mahlerDerivation_one_add_X_pow_local]
    by_cases hd : 2 ∣ n
    · rw [ite_eq_left hd]
      obtain ⟨k, rfl⟩ := hd
      have hsq : ((2 * k : ℕ) : ZMod 4) ^ 2 = 0 := by
        rw [Nat.cast_mul, mul_pow, show ((2 : ℕ) : ZMod 4) ^ 2 = 0 by decide, zero_mul]
      rw [pow_mul, hsq, zero_pow (by omega : m ≠ 0), zero_smul, smul_zero]
    · rw [ite_eq_right hd]
      have hsq : (n : ZMod 4) ^ 2 = 1 := by
        have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rw [← ZMod.natCast_mod n 4]
        rcases hmod4 with h | h <;> rw [h] <;> decide
      rw [pow_mul, hsq, one_pow, one_smul, PowerSeries.smul_eq_C_mul]
  have hnz2 :
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (1 - Z ^ (4 * f)) ≠ 0 := by
    have : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom PowerSeries.C_injective 2
    intro h0
    have hmap : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (1 - Z ^ (4 * f)) =
        1 - (1 + PowerSeries.X : (ZMod 2)⟦X⟧) ^ (4 * f) := by simp [Z]
    rw [hmap] at h0
    have hpow2 : (1 + PowerSeries.X : (ZMod 2)⟦X⟧) ^ (4 * f) =
        (((Polynomial.X ^ 4 + 1 : (ZMod 2)[X]) ^ f : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) := by
      have h4 : (1 + PowerSeries.X : (ZMod 2)⟦X⟧) ^ 4 = PowerSeries.X ^ 4 + 1 := by
        calc
          (1 + PowerSeries.X : (ZMod 2)⟦X⟧) ^ 4
            = ((1 + PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) ^ 2 := by ring
          _ = (1 + PowerSeries.X ^ 2) ^ 2 := by rw [add_pow_char, one_pow]
          _ = 1 + (PowerSeries.X ^ 2) ^ 2 := by rw [add_pow_char, one_pow]
          _ = PowerSeries.X ^ 4 + 1 := by ring
      rw [pow_mul, h4]; simp
    rw [hpow2] at h0
    have hc4 := congrArg (PowerSeries.coeff 4) h0
    rw [map_sub, PowerSeries.coeff_one, Polynomial.coeff_coe, map_zero] at hc4
    simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_sub, neg_eq_zero] at hc4
    have hcoeff4 : ((Polynomial.X ^ 4 + 1 : (ZMod 2)[X]) ^ f).coeff 4 = (f : ZMod 2) := by
      rw [add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
        ← pow_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi1; simp [show (4 : ℕ) ≠ 4 * i by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by have := NeZero.pos f; omega)) hnot
    rw [hcoeff4] at hc4
    have hu2 : IsUnit (f : ZMod 2) := by
      simpa [map_intCast] using hf.map ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).comp φ)
    exact hu2.ne_zero hc4
  have heq := sub_eq_zero.mp (zmodFour_powerSeries_mul_left_cancel hnz2 hderiv)
  have hcc := congrArg PowerSeries.constantCoeff heq
  rw [algDirichletLValue_eq_constantCoeff, Nat.add_sub_cancel,
    ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_map,
    PowerSeries.map_iterate_mahlerDerivation, PowerSeries.coeff_zero_eq_constantCoeff, hcc,
    map_sub, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C]
  have ha0 : (Z ^ 2 - 1).constantCoeff = 0 := by simp [Z]
  have hcsubst : PowerSeries.constantCoeff (Hbar.subst (Z ^ 2 - 1)) =
      PowerSeries.constantCoeff Hbar := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ ha0 0, Finset.sum_range_one, pow_zero]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hcsubst, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, algDirichletLValue_one]
  change _ = (1 - χbar 2) * _
  ring

private lemma padicInt_toZMod_eq_zero_iff_not_isUnit {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ¬ IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- **Unconditional Dyadic Infinitude for $\ell = 2$, ALL $L \ge 1$ (Even or Odd), and ALL
$m \ge 0$**: infinitely many primes `p ≡ 3 [MOD 8]` coprime to `2 * L` yield fundamental
discriminants `-p < 0` with `L^{alg}(0, χ_{-p}) ∈ ℤ_[2]ˣ` and, for every `m ≥ 1`,
`L^{alg}(1 - (2 * m + 1), χ_{-p}) = 2 * u` for an explicit `2`-adic unit `u : ℤ_[2]ˣ`. -/
theorem infinite_fundDisc_coprime_unit_dyadic_all_weights {L : ℕ} (hL : L ≠ 0) :
    {p : ℕ | ∃ (hfund : Int.IsFundamentalDiscr (-(p : ℤ))),
      Nat.Coprime p (2 * L) ∧
      ∃ (hf : IsUnit (algebraMap ℤ ℤ_[2] (1 * (-(p : ℤ)).natAbs))),
        IsUnit (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
          (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) ∧
        ∀ m : ℕ, 1 ≤ m → ∃ u : ℤ_[2]ˣ,
          algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
            (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero (2 * m + 1) =
            (2 : ℤ_[2]) * (u : ℤ_[2])}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := max N (2 * L)
  obtain ⟨p, hp_gt, hp_prime, hp_mod8⟩ :=
    Nat.forall_exists_prime_gt_and_modEq M (by decide : (8 : ℕ) ≠ 0) (by decide : Nat.Coprime 3 8)
  have hp8 : p % 8 = 3 := hp_mod8
  have hfund : Int.IsFundamentalDiscr (-(p : ℤ)) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    left
    refine ⟨by omega, ?_⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa [Int.natAbs_neg] using hp_prime)).squarefree
  have hcop : Nat.Coprime p (2 * L) :=
    hp_prime.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hle : p ≤ 2 * L := Nat.le_of_dvd (by omega) hd
      have : 2 * L ≤ M := le_max_right N (2 * L)
      omega
  have hp_odd : ¬ 2 ∣ p := by omega
  have h1p : 1 * (-(p : ℤ)).natAbs = p := by simp
  have hf : IsUnit (algebraMap ℤ ℤ_[2] (1 * (-(p : ℤ)).natAbs)) := by
    rw [one_mul, Int.natAbs_neg, Int.natAbs_natCast, map_natCast]
    exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr hp_odd))
  have hL0_unit : IsUnit (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) := by
    have hmul := Iwasawa.dirichletBernoulliPair_mul_constantCoeff hf
      (quadTwistChar (1 : DirichletCharacter ℤ_[2] 1) (isFundamentalDiscr_neg_mod_four hfund)
        hfund.ne_zero)
    have h2 : PadicInt.toZMod (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) = 1 := by
      have hmap := congrArg PadicInt.toZMod hmul
      rw [map_mul, map_natCast, map_neg, map_sum] at hmap
      have hp_z2 : ((1 * (-(p : ℤ)).natAbs : ℕ) : ZMod 2) = 1 := by
        rw [h1p, ← ZMod.natCast_mod p 2, show p % 2 = 1 by omega]; decide
      rw [hp_z2, one_mul] at hmap
      have hsum :
          ∑ a ∈ Finset.range (1 * (-(p : ℤ)).natAbs),
            PadicInt.toZMod (quadTwistChar (1 : DirichletCharacter ℤ_[2] 1)
              (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero
                (a : ZMod (1 * (-(p : ℤ)).natAbs)) * (a : ℤ_[2])) =
          ∑ a ∈ Finset.range p, (a : ZMod 2) := by
        refine Finset.sum_congr (by rw [h1p]) fun a ha ↦ ?_
        have ha_lt : a < p := Finset.mem_range.mp ha
        rw [map_mul, quadTwistChar_natCast, Subsingleton.elim (a : ZMod 1) 1,
          map_one, one_mul, map_intCast, map_natCast]
        rcases eq_or_ne a 0 with rfl | ha0
        · simp
        · have hcop_ap : Int.gcd (-(p : ℤ)) (a : ℤ) = 1 := by
            rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_comm, Int.gcd_natCast_natCast]
            exact hp_prime.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) ha_lt)
          have htri := TauCeti.kroneckerSym_trichotomy (-(p : ℤ)) (a : ℤ)
          have hne0 : TauCeti.kroneckerSym (-(p : ℤ)) (a : ℤ) ≠ 0 := by
            rw [ne_eq, TauCeti.kroneckerSym_eq_zero_iff]; simp [hcop_ap]
          rcases htri with h0 | h1 | hm1
          · exact absurd h0 hne0
          · rw [h1]; simp
          · rw [hm1]; simp [show (-1 : ZMod 2) = 1 by decide]
      rw [hsum] at hmap
      have hsum_val : (∑ a ∈ Finset.range p, (a : ZMod 2)) = 1 := by
        have hnat : (∑ a ∈ Finset.range p, a) = p * (p - 1) / 2 := by
          have := Finset.sum_range_id_mul_two p
          omega
        have hcast : (∑ a ∈ Finset.range p, (a : ZMod 2)) =
            ((∑ a ∈ Finset.range p, a : ℕ) : ZMod 2) := by push_cast; rfl
        rw [hcast, hnat, ← ZMod.natCast_mod _ 2]
        have hodd_tri : (p * (p - 1) / 2) % 2 = 1 := by
          set k := p / 8
          have hp_eq : p = 8 * k + 3 := by omega
          have htri : p * (p - 1) / 2 = (8 * k + 3) * (4 * k + 1) := by
            rw [hp_eq]
            have hmul : (8 * k + 3) * (8 * k + 3 - 1) = 2 * ((8 * k + 3) * (4 * k + 1)) := by
              rw [show 8 * k + 3 - 1 = 2 * (4 * k + 1) by omega]; ring
            rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          rw [htri, show (8 * k + 3) * (4 * k + 1) = 2 * (16 * k ^ 2 + 10 * k + 1) + 1 by ring]
          omega
        rw [hodd_tri]; decide
      rw [hsum_val, show -(1 : ZMod 2) = 1 by decide] at hmap
      rwa [algQuadTwistLValue_eq_algDirichletLValue, algDirichletLValue_one]
    by_contra hnu
    have h0 := (padicInt_toZMod_eq_zero_iff_not_isUnit _).mpr hnu
    rw [h2] at h0
    exact one_ne_zero h0
  refine ⟨p, ⟨hfund, hcop, hf, hL0_unit, fun m hm ↦ ?_⟩, lt_of_le_of_lt (le_max_left N _) hp_gt⟩
  have : NeZero (1 * (-(p : ℤ)).natAbs) := ⟨by simp [hp_prime.ne_zero]⟩
  have hχ : quadTwistChar (1 : DirichletCharacter ℤ_[2] 1) (isFundamentalDiscr_neg_mod_four hfund)
      hfund.ne_zero ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp) (isFundamentalDiscr_neg_mod_four hfund)
      (by have := hp_prime.pos; omega)
  let φ4 : ℤ_[2] →+* ZMod 4 :=
    (ZMod.ringEquivCongr (by decide : 2 ^ 2 = 4)).toRingHom.comp (PadicInt.toZModPow 2)
  have hmod4 := kummer_congruence_modFour_dyadic φ4 hf hχ hm
  have hchi2 : quadTwistChar (1 : DirichletCharacter ℤ_[2] 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 2 = -1 := by
    rw [show (2 : ZMod (1 * (-(p : ℤ)).natAbs)) = ((2 : ℕ) : ZMod _) from rfl,
      quadTwistChar_natCast, Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one, one_mul,
      show ((2 : ℕ) : ℤ) = 2 from rfl, TauCeti.kroneckerSym_two_right]
    have h8 : ((-(p : ℤ) : ℤ) : ZMod 8) = 5 := by
      rw [Int.cast_neg, Int.cast_natCast, ← ZMod.natCast_mod p 8, hp8]; decide
    rw [h8, show ZMod.χ₈ 5 = -1 by decide]
    norm_num
  rw [hchi2, sub_neg_eq_add, one_add_one_eq_two, map_mul, map_ofNat] at hmod4
  have hL0_odd : φ4 (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) = 1 ∨
      φ4 (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1) = 3 := by
    have hu4 : IsUnit (φ4 (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
        (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero 1)) := hL0_unit.map φ4
    generalize φ4 _ = c at hu4 ⊢
    have hcop4 : Nat.Coprime c.val 4 :=
      (ZMod.isUnit_iff_coprime c.val 4).mp (by rwa [ZMod.natCast_zmod_val])
    have hlt4 : c.val < 4 := c.val_lt
    interval_cases hcv : c.val
    · exact absurd hcop4 (by decide)
    · left; rw [← ZMod.natCast_zmod_val c, hcv]; rfl
    · exact absurd hcop4 (by decide)
    · right; rw [← ZMod.natCast_zmod_val c, hcv]; rfl
  have hval4 : φ4 (algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero (2 * m + 1)) = 2 := by
    rw [algQuadTwistLValue_eq_algDirichletLValue, hmod4,
      ← algQuadTwistLValue_eq_algDirichletLValue]
    rcases hL0_odd with h | h <;> rw [h] <;> decide
  set y : ℤ_[2] := algQuadTwistLValue hf (1 : DirichletCharacter ℤ_[2] 1)
    (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero (2 * m + 1)
  have h2dvd : (2 : ℤ_[2]) ∣ y := by
    have h20 : PadicInt.toZMod y = 0 := by
      have hcomp := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hval4
      have hfac : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).comp φ4 = PadicInt.toZMod :=
        Iwasawa.RationalReduction.ringHom_padicInt_charP_unique _ _
      rw [← RingHom.comp_apply, hfac] at hcomp
      exact hcomp.trans (by decide)
    exact (PadicInt.norm_lt_one_iff_dvd y).mp
      (PadicInt.not_isUnit_iff.mp ((padicInt_toZMod_eq_zero_iff_not_isUnit y).mp h20))
  obtain ⟨u, hu⟩ := h2dvd
  have hu_unit : IsUnit u := by
    by_contra hnu
    have h2u : (2 : ℤ_[2]) ∣ u :=
      (PadicInt.norm_lt_one_iff_dvd u).mp (PadicInt.not_isUnit_iff.mp hnu)
    obtain ⟨v, rfl⟩ := h2u
    have h4y : (2 : ℤ_[2]) ^ 2 ∣ y := ⟨v, by rw [hu]; ring⟩
    have h04 : φ4 y = 0 := by
      rcases h4y with ⟨w, hw⟩
      rw [hw, map_mul, map_pow, map_ofNat, show (2 : ZMod 4) ^ 2 = 0 by decide, zero_mul]
    rw [hval4] at h04
    exact absurd h04 (by decide)
  exact ⟨hu_unit.unit, by simpa using hu⟩

/-- **Unified Sinnott $\mu = 0$ Synthesis for Klingen Quadratic-Twist $L$-Values**:
for any characteristic-zero `ℤ_[ℓ]`-DVR `O` with residue characteristic `ℓ` (`ℓ ≠ 2`), any even
character `ψ` modulo `M` whose residues lie in `𝔽_ℓ`, and any negative fundamental discriminant
`-D₀ < 0` with `M * D₀` invertible in `O`:
1. `L^{alg}(1 - (2m+1), ψ ⊗ χ_{-D₀}) = -B_{2m+1, ψ ⊗ χ_{-D₀}} / (2m+1)` is unconditionally
   `O`-integral for every `m ≥ 0`;
2. Both the single and rank-$2$ Hensel-dilated `ℓ`-depleted quadratic-twist measures have
   `seriesMu O = 0`;
3. Whenever `m ≥ 1` and `(ℓ - 1) ∣ 2 * m`, `L^{alg}(-2m, ψ ⊗ χ_{-D₀}) ∈ Oˣ` iff
   `(1 - (ψ ⊗ χ_{-D₀})(ℓ)) ∈ Oˣ` and `L^{alg}(0, ψ ⊗ χ_{-D₀}) ∈ Oˣ`;
4. Over any field extension `F / ResidueField O`, the residue numerator vanishes at only finitely
   many twist points, so cofinitely many points of any infinite set yield unit evaluations. -/
theorem sinnott_mu_zero_klingen_quadraticTwist_synthesis {O F : Type*} [CommRing O] [IsDomain O]
    [CharZero O] [IsDiscreteValuationRing O] [Field F] {ℓ M D₀ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
    [CharP (IsLocalRing.ResidueField O) ℓ] [Algebra (IsLocalRing.ResidueField O) F]
    [NeZero M] (hfund : Int.IsFundamentalDiscr (-(D₀ : ℤ))) [NeZero (M * (-(D₀ : ℤ)).natAbs)]
    (hf : IsUnit (algebraMap ℤ O (M * (-(D₀ : ℤ)).natAbs))) {ψ : DirichletCharacter O M}
    (hψeven : ψ (-1) = 1)
    (hψfix : ∀ a : ZMod M, (IsLocalRing.residue O (ψ a)) ^ ℓ = IsLocalRing.residue O (ψ a)) :
    let hD := isFundamentalDiscr_neg_mod_four hfund
    (∀ m : ℕ, algebraMap O (FractionRing O)
        (algQuadTwistLValue hf ψ hD hfund.ne_zero (2 * m + 1)) =
      -(quadTwistChar (ψ.ringHomComp (algebraMap O (FractionRing O))) hD
          hfund.ne_zero).generalizedBernoulli (2 * m + 1) /
        ((2 * m + 1 : ℕ) : FractionRing O)) ∧
    ((quadTwistDepletedRatPair hf ψ hD hfund.ne_zero ℓ).toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu O
        (quadTwistDepletedRatPair hf ψ hD hfund.ne_zero ℓ).toSeries = 0) ∧
    (∀ w₀ w₁ : O, IsUnit w₀ ∨ IsUnit w₁ →
      TauCeti.Iwasawa.seriesMu O
        (w₀ • (quadTwistDepletedRatPair hf ψ hD hfund.ne_zero ℓ).toSeries +
          w₁ • Iwasawa.rationalDilationSeries
            (quadTwistDepletedRatPair hf ψ hD hfund.ne_zero ℓ)
            (QuadraticPadic.henselQuadUnit ℓ)) = 0) ∧
    (∀ m : ℕ, 1 ≤ m → (ℓ - 1) ∣ 2 * m →
      (IsUnit (algQuadTwistLValue hf ψ hD hfund.ne_zero (2 * m + 1)) ↔
        IsUnit (1 - quadTwistChar ψ hD hfund.ne_zero ℓ) ∧
          IsUnit (algQuadTwistLValue hf ψ hD hfund.ne_zero 1))) ∧
    (∀ S : Set F, S.Infinite →
      {ζ ∈ S | Polynomial.aeval ζ ((quadTwistDepletedRatPair hf ψ hD hfund.ne_zero ℓ).num.map
        (IsLocalRing.residue O)) ≠ 0}.Infinite) := by
  have : NeZero (2 : O) := ⟨by norm_num⟩
  have hD₀_ne : D₀ ≠ 0 := nat_ne_zero_of_neg_fund hfund
  have hχ : quadTwistChar ψ (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg hψeven (isFundamentalDiscr_neg_mod_four hfund) (by omega)
  refine ⟨fun m ↦ map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div
      (algebraMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero hf hχ (by omega),
    sinnott_quadTwist_depleted_single_seriesMu_eq_zero (isFundamentalDiscr_neg_mod_four hfund)
      hfund.ne_zero hf hχ hψfix,
    fun w₀ w₁ hw ↦ (sinnott_quadTwist_depleted_rankTwo_mu_eq_zero
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero hf hχ hψfix hw).2,
    fun m hm hdvd ↦ isUnit_algQuadTwistLValue_iff_of_dvd_two_mul
      (isFundamentalDiscr_neg_mod_four hfund) hfund.ne_zero hf hχ hm hdvd,
    (washington_cofinite_rootOfUnity_nonvanishing (F := F) (isFundamentalDiscr_neg_mod_four hfund)
      hfund.ne_zero hf hχ hψfix).2.2⟩

end HigherWeightAndDyadicInfinitude

/-! ### 2. Closed $0$-Hypothesis Ground Realizations and $\ell \mid D_0$ Sharpness -/

section GroundAndSharpness

/-- The unique nontrivial even quadratic Dirichlet character modulo `5` with values in `ℤ`,
sending `1, 4 ↦ 1`, `2, 3 ↦ -1`, and `0 ↦ 0`. -/
def quadCharModFive : DirichletCharacter ℤ 5 where
  toFun x := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' a ha := by
    fin_cases a
    · rfl
    · exact absurd isUnit_one ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩) ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩) ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨4, by decide⟩) ha

/-- Value of `quadCharModFive` at `0`. -/
@[simp] theorem quadCharModFive_zero : quadCharModFive 0 = 0 := by rw [quadCharModFive]; rfl

/-- Value of `quadCharModFive` at `1`. -/
@[simp] theorem quadCharModFive_one : quadCharModFive 1 = 1 := by rw [quadCharModFive]; rfl

/-- Value of `quadCharModFive` at `2`. -/
@[simp] theorem quadCharModFive_two : quadCharModFive 2 = -1 := by rw [quadCharModFive]; rfl

/-- Value of `quadCharModFive` at `3`. -/
@[simp] theorem quadCharModFive_three : quadCharModFive 3 = -1 := by rw [quadCharModFive]; rfl

/-- Value of `quadCharModFive` at `4`. -/
@[simp] theorem quadCharModFive_four : quadCharModFive 4 = 1 := by rw [quadCharModFive]; rfl

/-- `quadCharModFive` is even (`quadCharModFive (-1) = 1`). -/
@[simp] theorem quadCharModFive_neg_one : quadCharModFive (-1) = 1 := quadCharModFive_four

private lemma bernoulli_three_eval (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - (3 / 2 : ℚ) * x ^ 2 + (1 / 2 : ℚ) * x := by
  have hb0 : _root_.bernoulli 0 = 1 := bernoulli_zero
  have hb1 : _root_.bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : _root_.bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.eval_add, hb0, hb1, hb2, hb3]
  norm_num; ring

private lemma bernoulli_five_eval (x : ℚ) :
    (Polynomial.bernoulli 5).eval x =
      x ^ 5 - (5 / 2 : ℚ) * x ^ 4 + (5 / 3 : ℚ) * x ^ 3 - (1 / 6 : ℚ) * x := by
  have hb0 : _root_.bernoulli 0 = 1 := bernoulli_zero
  have hb1 : _root_.bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : _root_.bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by
    have h4 := bernoulli_eq_bernoulli'_of_ne_one (by decide : (4 : ℕ) ≠ 1)
    rw [h4, bernoulli'_four]
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hc53 : Nat.choose 5 3 = 10 := by decide
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.eval_add, hb0, hb1, hb2, hb3, hb4, hb5, hc53]
  norm_num; ring

private lemma legendreSym_eq_of_mod_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a v : ℤ)
    (hv : v = 0 ∨ v = 1 ∨ v = -1) (h : a ^ (p / 2) % (p : ℤ) = v % (p : ℤ)) :
    legendreSym p a = v := by
  have hz : ((a : ZMod p) ^ (p / 2)) = (v : ZMod p) := by
    rw [← Int.cast_pow, ← ZMod.intCast_mod _ p, h, ZMod.intCast_mod]
  have heq : (legendreSym p a : ZMod p) = (v : ZMod p) := by rw [legendreSym.eq_pow, hz]
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 <|
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have htri : legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
    by_cases ha : (a : ZMod p) = 0
    · exact Or.inl ((legendreSym.eq_zero_iff p a).mpr ha)
    · exact Or.inr (legendreSym.eq_one_or_neg_one p ha)
  rcases htri with h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 <;> rw [h1, h2] at heq ⊢
  all_goals
    exfalso; push_cast at heq
    first
    | exact one_ne_zero heq.symm
    | exact one_ne_zero heq
    | exact one_ne_zero (neg_eq_zero.mp heq.symm)
    | exact one_ne_zero (neg_eq_zero.mp heq)
    | exact h2ne (by linear_combination heq)
    | exact h2ne (by linear_combination -heq)

private lemma kroneckerSym_neg_three (a : ℕ) :
    TauCeti.kroneckerSym (-3) (a : ℤ) =
      if a % 3 = 0 then 0 else if a % 3 = 1 then 1 else -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-3 : ℤ) ≡ 1 [ZMOD 4]),
    show (-3 : ℤ).natAbs = 3 by decide, jacobiSym.mod_left,
    show (a : ℤ) % ((3 : ℕ) : ℤ) = ((a % 3 : ℕ) : ℤ) by omega,
    ← jacobiSym.legendreSym.to_jacobiSym]
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h | h | h
  · simp [h]
  · simp [h]
  · simp only [h, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
    exact legendreSym_eq_of_mod_pow (by decide) 2 (-1) (Or.inr (Or.inr rfl)) (by decide)

private lemma kroneckerSym_neg_seven (a : ℕ) :
    TauCeti.kroneckerSym (-7) (a : ℤ) =
      if a % 7 = 0 then 0 else if a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 then 1 else -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-7 : ℤ) ≡ 1 [ZMOD 4]),
    show (-7 : ℤ).natAbs = 7 by decide, jacobiSym.mod_left,
    show (a : ℤ) % ((7 : ℕ) : ℤ) = ((a % 7 : ℕ) : ℤ) by omega,
    ← jacobiSym.legendreSym.to_jacobiSym]
  have hcases : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨
      a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 2 1 (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 3 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 4 1 (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 5 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 6 (-1) (by decide) (by decide)

private lemma kroneckerSym_neg_eleven (a : ℕ) :
    TauCeti.kroneckerSym (-11) (a : ℤ) =
      if a % 11 = 0 then 0
      else if a % 11 = 1 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨ a % 11 = 9 then 1 else -1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-11 : ℤ) ≡ 1 [ZMOD 4]),
    show (-11 : ℤ).natAbs = 11 by decide, jacobiSym.mod_left,
    show (a : ℤ) % ((11 : ℕ) : ℤ) = ((a % 11 : ℕ) : ℤ) by omega,
    ← jacobiSym.legendreSym.to_jacobiSym]
  have hcases : a % 11 = 0 ∨ a % 11 = 1 ∨ a % 11 = 2 ∨ a % 11 = 3 ∨ a % 11 = 4 ∨ a % 11 = 5 ∨
      a % 11 = 6 ∨ a % 11 = 7 ∨ a % 11 = 8 ∨ a % 11 = 9 ∨ a % 11 = 10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 2 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 3 1 (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 4 1 (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 5 1 (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 6 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 7 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 8 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 9 1 (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 10 (-1) (by decide) (by decide)

private lemma kroneckerSym_neg_four (a : ℕ) :
    TauCeti.kroneckerSym (-4) (a : ℤ) =
      if a % 2 = 0 then 0 else if a % 4 = 1 then 1 else -1 := by
  have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have h4eq : TauCeti.kroneckerSym (-4) (a : ℤ) = TauCeti.kroneckerSym (-4) ((a % 4 : ℕ) : ℤ) := by
    rw [TauCeti.kroneckerSym_mod_right (D := -4) (n := (a : ℤ))
      (by decide : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4]),
      Int.emod_neg, show (a : ℤ) % 4 = ((a % 4 : ℕ) : ℤ) by omega]
  rw [h4eq]
  rcases hmod with h | h | h | h
  · rw [h, show a % 2 = 0 by omega]; simp [TauCeti.kroneckerSym_zero_right]
  · rw [h, show a % 2 = 1 by omega]; simp [TauCeti.kroneckerSym_one_right]
  · rw [h, show a % 2 = 0 by omega]
    simp [TauCeti.kroneckerSym_two_right, show ZMod.χ₈ (-4 : ZMod 8) = 0 by decide]
  · rw [h, show a % 2 = 1 by omega]
    norm_num
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      TauCeti.kroneckerSym_eq_legendreSym (-4) 3 (by decide)]
    exact legendreSym_eq_of_mod_pow (by decide) (-4) (-1) (Or.inr (Or.inr rfl)) (by decide)

private lemma kroneckerSym_neg_twenty (a : ℕ) :
    TauCeti.kroneckerSym (-20) (a : ℤ) =
      (if a % 2 = 0 then 0 else if a % 4 = 1 then 1 else -1) *
        (if a % 5 = 0 then 0 else if a % 5 = 1 ∨ a % 5 = 4 then 1 else -1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (-20 : ℤ) = (-4) * 5 by norm_num,
    TauCeti.kroneckerSym_mul_left (by decide) (by decide), kroneckerSym_neg_four,
    TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (5 : ℤ) ≡ 1 [ZMOD 4]),
    show (5 : ℤ).natAbs = 5 by decide, jacobiSym.mod_left,
    show (a : ℤ) % ((5 : ℕ) : ℤ) = ((a % 5 : ℕ) : ℤ) by omega,
    ← jacobiSym.legendreSym.to_jacobiSym]
  congr 1
  have h5 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h
  · simp [h]
  · simp [h]
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 2 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 3 (-1) (by decide) (by decide)
  · rw [h]; norm_num; exact legendreSym_eq_of_mod_pow (by decide) 4 1 (by decide) (by decide)

private lemma generalizedBernoulli_eval_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℚ N)
    (hχ : χ ≠ 1) (k : ℕ) (hk : 1 ≤ k) :
    χ.generalizedBernoulli k =
      (N : ℚ) ^ (k - 1) *
        ∑ a ∈ Finset.range N, χ a * (Polynomial.bernoulli k).eval ((a : ℚ) / N) := by
  have hN1 : N ≠ 1 := fun h1 ↦ hχ (χ.level_one' h1)
  rw [DirichletCharacter.generalizedBernoulli_def,
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  rw [← ZMod.sum_val_eq_sum_range (fun a ↦ χ a * (Polynomial.bernoulli k).eval ((a : ℚ) / N))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ZMod.natCast_zmod_val]
  by_cases ha : a = 0
  · subst ha; simp [χ.map_zero' hN1]
  · simp [ha]

private lemma rat_padicVal_eq_zero_of_num_den {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hpa : ¬ (p : ℤ) ∣ a) (hpb : ¬ p ∣ b) :
    padicValRat p ((a : ℚ) / (b : ℚ)) = 0 := by
  rw [padicValRat.div (Int.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb),
    padicValRat.of_int, padicValRat.of_nat,
    padicValInt.eq_zero_of_not_dvd hpa,
    multiplicity_eq_zero_of_not_dvd hpb, sub_self]

/-- **Closed $0$-Hypothesis Ground Realization**:
explicit exact algebraic $L$-values $L^{\mathrm{alg}}(1 - r, \psi \otimes \chi_{-D_0}) =
-B_{r, \psi \chi_{-D_0}} / r$ for:
1. Trivial $\psi = 1$ twisted by $\chi_{-3}$: $L^{\mathrm{alg}}(0) = 1/3$,
   $L^{\mathrm{alg}}(-2) = -2/9$, $L^{\mathrm{alg}}(-4) = 2/3$ (all $\mathbb{Z}_5^\times$- and
   $\mathbb{Z}_7^\times$-units).
2. Trivial $\psi = 1$ twisted by $\chi_{-7}$: $L^{\mathrm{alg}}(0) = 1$,
   $L^{\mathrm{alg}}(-4) = 32$ ($\mathbb{Z}_5^\times$- and $\mathbb{Z}_{11}^\times$-units).
3. Nontrivial **even** $\psi = \chi_5$ (`quadCharModFive`) twisted by $\chi_{-3}$ ($M D_0 = 15$):
   $L^{\mathrm{alg}}(0, \chi_5 \otimes \chi_{-3}) = 2$,
   $L^{\mathrm{alg}}(-2, \chi_5 \otimes \chi_{-3}) = -16$,
   $L^{\mathrm{alg}}(-4, \chi_5 \otimes \chi_{-3}) = 992$ (all $\mathbb{Z}_7^\times$-units!),
   together with Sinnott $\mu = 0$ (single and rank-$2$ Hensel dilation) over $\mathbb{Z}_7$. -/
theorem klingenQuadraticTwist_ground_realization :
    let h3 : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
    let h7 : (-7 : ℤ) ≡ 0 [ZMOD 4] ∨ (-7 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hf3 : IsUnit (algebraMap ℤ ℚ (1 * (-3 : ℤ).natAbs)) := by norm_num
    have hf7 : IsUnit (algebraMap ℤ ℚ (1 * (-7 : ℤ).natAbs)) := by norm_num
    have hf15Q : IsUnit (algebraMap ℤ ℚ (5 * (-3 : ℤ).natAbs)) := by norm_num
    have hf15Z7 : IsUnit (algebraMap ℤ ℤ_[7] (5 * (-3 : ℤ).natAbs)) := by
      have : Nat.Coprime 7 (5 * (-3 : ℤ).natAbs) := by decide
      convert PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr this) using 1
      rw [map_mul, map_ofNat, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
    let ψ5Q : DirichletCharacter ℚ 5 := quadCharModFive.ringHomComp (Int.castRingHom ℚ)
    let ψ5Z7 : DirichletCharacter ℤ_[7] 5 := quadCharModFive.ringHomComp (Int.castRingHom ℤ_[7])
    (algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 1 = 1 / 3 ∧
      algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 3 = -2 / 9 ∧
      algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 5 = 2 / 3 ∧
      padicValRat 5 (1 / 3 : ℚ) = 0 ∧ padicValRat 5 (-2 / 9 : ℚ) = 0 ∧
      padicValRat 7 (2 / 3 : ℚ) = 0) ∧
    (algQuadTwistLValue hf7 (1 : DirichletCharacter ℚ 1) h7 (by decide) 1 = 1 ∧
      algQuadTwistLValue hf7 (1 : DirichletCharacter ℚ 1) h7 (by decide) 5 = 32 ∧
      padicValRat 5 (32 : ℚ) = 0 ∧ padicValRat 11 (32 : ℚ) = 0) ∧
    (algQuadTwistLValue hf15Q ψ5Q h3 (by decide) 1 = 2 ∧
      algQuadTwistLValue hf15Q ψ5Q h3 (by decide) 3 = -16 ∧
      algQuadTwistLValue hf15Q ψ5Q h3 (by decide) 5 = 992 ∧
      IsUnit (algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) 1) ∧
      IsUnit (algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) 3) ∧
      IsUnit (algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) 5) ∧
      TauCeti.Iwasawa.seriesMu ℤ_[7]
        (quadTwistDepletedRatPair hf15Z7 ψ5Z7 h3 (by decide) 7).toSeries = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[7]
        ((quadTwistDepletedRatPair hf15Z7 ψ5Z7 h3 (by decide) 7).toSeries +
          Iwasawa.rationalDilationSeries
            (quadTwistDepletedRatPair hf15Z7 ψ5Z7 h3 (by decide) 7)
            (QuadraticPadic.henselQuadUnit 7)) = 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h3 : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  have h7 : (-7 : ℤ) ≡ 0 [ZMOD 4] ∨ (-7 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  have hf3 : IsUnit (algebraMap ℤ ℚ (1 * (-3 : ℤ).natAbs)) := by norm_num
  have hf7 : IsUnit (algebraMap ℤ ℚ (1 * (-7 : ℤ).natAbs)) := by norm_num
  have hf15Q : IsUnit (algebraMap ℤ ℚ (5 * (-3 : ℤ).natAbs)) := by norm_num
  have hf15Z7 : IsUnit (algebraMap ℤ ℤ_[7] (5 * (-3 : ℤ).natAbs)) := by
    have : Nat.Coprime 7 (5 * (-3 : ℤ).natAbs) := by decide
    convert PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr this) using 1
    rw [map_mul, map_ofNat, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
  let ψ5Q : DirichletCharacter ℚ 5 := quadCharModFive.ringHomComp (Int.castRingHom ℚ)
  let ψ5Z7 : DirichletCharacter ℤ_[7] 5 := quadCharModFive.ringHomComp (Int.castRingHom ℤ_[7])
  have hχ3_ne : quadTwistChar (1 : DirichletCharacter ℚ 1) h3 (by decide) ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp) h3 (by decide)
  have hχ7_ne : quadTwistChar (1 : DirichletCharacter ℚ 1) h7 (by decide) ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp) h7 (by decide)
  have hχ15Q_ne : quadTwistChar ψ5Q h3 (by decide) ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp [ψ5Q]) h3 (by decide)
  have hχ15Z7_ne : quadTwistChar ψ5Z7 h3 (by decide) ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp [ψ5Z7]) h3 (by decide)
  have : NeZero (1 * (-3 : ℤ).natAbs) := ⟨by decide⟩
  have : NeZero (1 * (-7 : ℤ).natAbs) := ⟨by decide⟩
  have : NeZero (5 * (-3 : ℤ).natAbs) := ⟨by decide⟩
  have hidQ : ∀ {N : ℕ} (χ : DirichletCharacter ℚ N), χ.ringHomComp (RingHom.id ℚ) = χ :=
    fun _ ↦ by ext x; rfl
  have h3_vals :
      algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 1 = 1 / 3 ∧
      algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 3 = -2 / 9 ∧
      algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 5 = 2 / 3 := by
    have hL (r : ℕ) (hr : 1 ≤ r) :=
      map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℚ) Function.injective_id
        h3 (by decide) hf3 hχ3_ne hr
    simp only [RingHom.id_apply, hidQ] at hL
    have hr3 : Finset.range (1 * (-3 : ℤ).natAbs) = Finset.range 3 := by decide
    have hq3 : ((1 * (-3 : ℤ).natAbs : ℕ) : ℚ) = 3 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hL 1 le_rfl, generalizedBernoulli_eval_range _ hχ3_ne 1 le_rfl, hr3, hq3,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [quadTwistChar_natCast, kroneckerSym_neg_three, Subsingleton.elim (_ : ZMod 1) 1,
        map_one, one_mul, Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      norm_num
    · rw [hL 3 (by decide), generalizedBernoulli_eval_range _ hχ3_ne 3 (by decide), hr3, hq3,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [quadTwistChar_natCast, kroneckerSym_neg_three, Subsingleton.elim (_ : ZMod 1) 1,
        map_one, one_mul, bernoulli_three_eval]
      norm_num
    · rw [hL 5 (by decide), generalizedBernoulli_eval_range _ hχ3_ne 5 (by decide), hr3, hq3,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [quadTwistChar_natCast, kroneckerSym_neg_three, Subsingleton.elim (_ : ZMod 1) 1,
        map_one, one_mul, bernoulli_five_eval]
      norm_num
  have h7_vals :
      algQuadTwistLValue hf7 (1 : DirichletCharacter ℚ 1) h7 (by decide) 1 = 1 ∧
      algQuadTwistLValue hf7 (1 : DirichletCharacter ℚ 1) h7 (by decide) 5 = 32 := by
    have hL (r : ℕ) (hr : 1 ≤ r) :=
      map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℚ) Function.injective_id
        h7 (by decide) hf7 hχ7_ne hr
    simp only [RingHom.id_apply, hidQ] at hL
    have hr7 : Finset.range (1 * (-7 : ℤ).natAbs) = Finset.range 7 := by decide
    have hq7 : ((1 * (-7 : ℤ).natAbs : ℕ) : ℚ) = 7 := by norm_num
    refine ⟨?_, ?_⟩
    · rw [hL 1 le_rfl, generalizedBernoulli_eval_range _ hχ7_ne 1 le_rfl, hr7, hq7]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
        kroneckerSym_neg_seven, Subsingleton.elim (_ : ZMod 1) 1, map_one, one_mul,
        Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      norm_num
    · rw [hL 5 (by decide), generalizedBernoulli_eval_range _ hχ7_ne 5 (by decide), hr7, hq7]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
        kroneckerSym_neg_seven, Subsingleton.elim (_ : ZMod 1) 1, map_one, one_mul,
        bernoulli_five_eval]
      norm_num
  have hψ5_nat : ∀ a : ℕ, ψ5Q (a : ZMod 5) =
      if a % 5 = 0 then 0 else if a % 5 = 1 ∨ a % 5 = 4 then 1 else -1 := by
    intro a
    rw [show (a : ZMod 5) = ((a % 5 : ℕ) : ZMod 5) by rw [ZMod.natCast_mod]]
    have h5 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h <;> rw [h] <;> simp [ψ5Q]
  have h15_vals :
      algQuadTwistLValue hf15Q ψ5Q h3 (by decide) 1 = 2 ∧
      algQuadTwistLValue hf15Q ψ5Q h3 (by decide) 3 = -16 ∧
      algQuadTwistLValue hf15Q ψ5Q h3 (by decide) 5 = 992 := by
    have hL (r : ℕ) (hr : 1 ≤ r) :=
      map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℚ) Function.injective_id
        h3 (by decide) hf15Q hχ15Q_ne hr
    simp only [RingHom.id_apply, hidQ] at hL
    have hr15 : Finset.range (5 * (-3 : ℤ).natAbs) = Finset.range 15 := by decide
    have hq15 : ((5 * (-3 : ℤ).natAbs : ℕ) : ℚ) = 15 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hL 1 le_rfl, generalizedBernoulli_eval_range _ hχ15Q_ne 1 le_rfl, hr15, hq15]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
        kroneckerSym_neg_three, hψ5_nat, Polynomial.bernoulli_one, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      norm_num
    · rw [hL 3 (by decide), generalizedBernoulli_eval_range _ hχ15Q_ne 3 (by decide), hr15, hq15]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
        kroneckerSym_neg_three, hψ5_nat, bernoulli_three_eval]
      norm_num
    · rw [hL 5 (by decide), generalizedBernoulli_eval_range _ hχ15Q_ne 5 (by decide), hr15, hq15]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
        kroneckerSym_neg_three, hψ5_nat, bernoulli_five_eval]
      norm_num
  have hlift15 : ∀ r : ℕ, 1 ≤ r →
      ((algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) r : ℤ_[7]) : ℚ_[7]) =
        ((algQuadTwistLValue hf15Q ψ5Q h3 (by decide) r : ℚ) : ℚ_[7]) := by
    intro r hr
    have h1 := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div
      (PadicInt.Coe.ringHom (p := 7)) (fun _ _ h ↦ PadicInt.coe_inj.mp h) h3 (by decide) hf15Z7
      hχ15Z7_ne hr
    have h2 := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div
      (Rat.castHom ℚ_[7]) Rat.cast_injective h3 (by decide) hf15Q hχ15Q_ne hr
    have hcomp : ψ5Z7.ringHomComp (PadicInt.Coe.ringHom (p := 7)) =
        ψ5Q.ringHomComp (Rat.castHom ℚ_[7]) := by
      ext x; simp [ψ5Z7, ψ5Q]
    rw [hcomp] at h1
    simpa only [PadicInt.Coe.ringHom_apply, Rat.coe_castHom] using h1.trans h2.symm
  have hZ7_eq : ∀ (r : ℕ), 1 ≤ r → ∀ (n : ℤ),
      algQuadTwistLValue hf15Q ψ5Q h3 (by decide) r = n →
      algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) r = (n : ℤ_[7]) := by
    intro r hr n hn
    apply PadicInt.coe_inj.mp
    rw [hlift15 r hr, hn, Rat.cast_intCast, PadicInt.coe_intCast]
  have h15u1 : IsUnit (algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) 1) := by
    rw [hZ7_eq 1 le_rfl 2 (by norm_num [h15_vals.1])]
    exact PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 2))
  have h15u3 : IsUnit (algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) 3) := by
    rw [hZ7_eq 3 (by decide) (-16) (by norm_num [h15_vals.2.1])]
    exact (PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 16))).neg
  have h15u5 : IsUnit (algQuadTwistLValue hf15Z7 ψ5Z7 h3 (by decide) 5) := by
    rw [hZ7_eq 5 (by decide) 992 (by norm_num [h15_vals.2.2])]
    exact PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 992))
  have : CharP (IsLocalRing.ResidueField ℤ_[7]) 7 :=
    RationalReduction.charP_residueField_padicInt 7
  have hψfix7 : ∀ a : ZMod 5,
      (IsLocalRing.residue ℤ_[7] (ψ5Z7 a)) ^ 7 = IsLocalRing.residue ℤ_[7] (ψ5Z7 a) := fun a ↦ by
    dsimp [ψ5Z7]
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom, map_intCast]
    have hcast := congrArg (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField ℤ_[7]))
      (ZMod.pow_card ((quadCharModFive a : ℤ) : ZMod 7))
    simpa only [map_pow, map_intCast] using hcast
  have hmu1 := (sinnott_quadTwist_depleted_single_seriesMu_eq_zero h3 (by decide) hf15Z7 hχ15Z7_ne
    hψfix7).2
  have hmu2 := (sinnott_quadTwist_depleted_rankTwo_mu_eq_zero h3 (by decide) hf15Z7 hχ15Z7_ne
    hψfix7 (w₀ := 1) (w₁ := 1) (Or.inl isUnit_one)).2
  simp only [one_smul] at hmu2
  have hv5_32 : padicValRat 5 (32 : ℚ) = 0 := by
    have h := rat_padicVal_eq_zero_of_num_den (p := 5) (a := 32) (b := 1)
      (by decide) (by decide) (by decide) (by decide)
    simpa using h
  have hv11_32 : padicValRat 11 (32 : ℚ) = 0 := by
    have h := rat_padicVal_eq_zero_of_num_den (p := 11) (a := 32) (b := 1)
      (by decide) (by decide) (by decide) (by decide)
    simpa using h
  refine ⟨⟨h3_vals.1, h3_vals.2.1, h3_vals.2.2,
      rat_padicVal_eq_zero_of_num_den (by decide) (by decide) (by decide) (by decide),
      rat_padicVal_eq_zero_of_num_den (by decide) (by decide) (by decide) (by decide),
      rat_padicVal_eq_zero_of_num_den (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨h7_vals.1, h7_vals.2, hv5_32, hv11_32⟩,
    ⟨h15_vals.1, h15_vals.2.1, h15_vals.2.2, h15u1, h15u3, h15u5, hmu1, hmu2⟩⟩

/-- **Sharpness Counterexamples when $\ell \mid D_0$, Split Euler Factor, or Opposite Parity**:
1. **Pole sharpness when $\ell \mid D_0$**: at $(\ell, D_0) = (3, 3)$,
   $L^{\mathrm{alg}}(0, \chi_{-3}) = 1/3$ has $v_3 = -1$; at $(\ell, D_0) = (11, 11)$,
   $L^{\mathrm{alg}}(-4, \chi_{-11}) = 2550/11$ has $v_{11} = -1$ (non-integral!).
2. **Mod-$\ell$ vanishing sharpness when $\ell \mid D_0$**: at $(\ell, D_0) = (5, 20)$
   (`Int.IsFundamentalDiscr (-20)`, $5 \mid 20$), $L^{\mathrm{alg}}(-2, \chi_{-20}) = -30$ has
   $v_5 = 1$ (vanishes modulo $5$, not a $\mathbb{Z}_5^\times$-unit!).
3. **Split Euler-factor vanishing sharpness**: at $(\ell, D_0) = (5, 11)$ ($\gcd(11, 5) = 1$),
   $L^{\mathrm{alg}}(0, \chi_{-11}) = 1 \in \mathbb{Z}_5^\times$, yet $\chi_{-11}(5) = 1$ forces
   $1 - \chi_{-11}(5) = 0$ and $L^{\mathrm{alg}}(-4, \chi_{-11}) = 2550/11$ has $v_5 = 2$.
4. **Opposite-parity vanishing sharpness**: twisting odd `quadCharModThree` by $\chi_{-4}$ gives
   an even character, so $L^{\mathrm{alg}}(-2m, \chi_{-3} \otimes \chi_{-4}) = 0$ for all $m$. -/
theorem klingenQuadraticTwist_sharpness_ell_dvd_D0 :
    let h3 : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
    let h4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
    let h11 : (-11 : ℤ) ≡ 0 [ZMOD 4] ∨ (-11 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
    let h20 : (-20 : ℤ) ≡ 0 [ZMOD 4] ∨ (-20 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hf3 : IsUnit (algebraMap ℤ ℚ (1 * (-3 : ℤ).natAbs)) := by norm_num
    have hf11 : IsUnit (algebraMap ℤ ℚ (1 * (-11 : ℤ).natAbs)) := by norm_num
    have hf20 : IsUnit (algebraMap ℤ ℚ (1 * (-20 : ℤ).natAbs)) := by norm_num
    have hf12 : IsUnit (algebraMap ℤ ℚ (3 * (-4 : ℤ).natAbs)) := by norm_num
    let ψ3Q : DirichletCharacter ℚ 3 :=
      Iwasawa.BernoulliRational.quadCharModThree.ringHomComp (Int.castRingHom ℚ)
    (Int.IsFundamentalDiscr (-3) ∧ (3 ∣ 3) ∧
      algQuadTwistLValue hf3 (1 : DirichletCharacter ℚ 1) h3 (by decide) 1 = 1 / 3 ∧
      padicValRat 3 (1 / 3 : ℚ) = -1) ∧
    (Int.IsFundamentalDiscr (-11) ∧ (11 ∣ 11) ∧
      algQuadTwistLValue hf11 (1 : DirichletCharacter ℚ 1) h11 (by decide) 5 = 2550 / 11 ∧
      padicValRat 11 (2550 / 11 : ℚ) = -1) ∧
    (Int.IsFundamentalDiscr (-20) ∧ (5 ∣ 20) ∧
      algQuadTwistLValue hf20 (1 : DirichletCharacter ℚ 1) h20 (by decide) 3 = -30 ∧
      padicValRat 5 (-30 : ℚ) = 1) ∧
    (Nat.Coprime 11 5 ∧
      algQuadTwistLValue hf11 (1 : DirichletCharacter ℚ 1) h11 (by decide) 1 = 1 ∧
      TauCeti.kroneckerSym (-11) 5 = 1 ∧
      padicValRat 5 (2550 / 11 : ℚ) = 2) ∧
    (∀ m : ℕ, algQuadTwistLValue hf12 ψ3Q h4 (by decide) (2 * m + 1) = 0) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  have h11 : (-11 : ℤ) ≡ 0 [ZMOD 4] ∨ (-11 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  have h20 : (-20 : ℤ) ≡ 0 [ZMOD 4] ∨ (-20 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  have hf11 : IsUnit (algebraMap ℤ ℚ (1 * (-11 : ℤ).natAbs)) := by norm_num
  have hf20 : IsUnit (algebraMap ℤ ℚ (1 * (-20 : ℤ).natAbs)) := by norm_num
  have hf12 : IsUnit (algebraMap ℤ ℚ (3 * (-4 : ℤ).natAbs)) := by norm_num
  let ψ3Q : DirichletCharacter ℚ 3 :=
    Iwasawa.BernoulliRational.quadCharModThree.ringHomComp (Int.castRingHom ℚ)
  have : NeZero (1 * (-3 : ℤ).natAbs) := ⟨by decide⟩
  have : NeZero (1 * (-11 : ℤ).natAbs) := ⟨by decide⟩
  have : NeZero (1 * (-20 : ℤ).natAbs) := ⟨by decide⟩
  have : NeZero (3 * (-4 : ℤ).natAbs) := ⟨by decide⟩
  have hidQ : ∀ {N : ℕ} (χ : DirichletCharacter ℚ N), χ.ringHomComp (RingHom.id ℚ) = χ :=
    fun _ ↦ by ext x; rfl
  have hχ11_ne : quadTwistChar (1 : DirichletCharacter ℚ 1) h11 (by decide) ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp) h11 (by decide)
  have hχ20_ne : quadTwistChar (1 : DirichletCharacter ℚ 1) h20 (by decide) ≠ 1 :=
    quadTwistChar_ne_one_of_even_neg (by simp) h20 (by decide)
  have hχ12_ne : quadTwistChar ψ3Q h4 (by decide) ≠ 1 := by
    intro h1
    have hv := congrArg (fun χ : DirichletCharacter ℚ (3 * (-4 : ℤ).natAbs) ↦ χ 5) h1
    have hu : IsUnit (5 : ZMod (3 * (-4 : ℤ).natAbs)) :=
      (ZMod.isUnit_iff_coprime 5 (3 * (-4 : ℤ).natAbs)).mpr (by decide)
    rw [MulChar.one_apply hu, show (5 : ZMod (3 * (-4 : ℤ).natAbs)) = ((5 : ℕ) : ZMod _) from rfl,
      quadTwistChar_natCast, kroneckerSym_neg_four] at hv
    have hψ5 : ψ3Q ((5 : ℕ) : ZMod 3) = -1 := by
      rw [show ((5 : ℕ) : ZMod 3) = 2 by rfl]; simp [ψ3Q]
    rw [hψ5] at hv
    norm_num at hv
  have hr11 : Finset.range (1 * (-11 : ℤ).natAbs) = Finset.range 11 := by decide
  have hq11 : ((1 * (-11 : ℤ).natAbs : ℕ) : ℚ) = 11 := by norm_num
  have hr20 : Finset.range (1 * (-20 : ℤ).natAbs) = Finset.range 20 := by decide
  have hq20 : ((1 * (-20 : ℤ).natAbs : ℕ) : ℚ) = 20 := by norm_num
  have h11_1 : algQuadTwistLValue hf11 (1 : DirichletCharacter ℚ 1) h11 (by decide) 1 = 1 := by
    have hL := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℚ)
      Function.injective_id h11 (by decide) hf11 hχ11_ne le_rfl
    simp only [RingHom.id_apply, hidQ] at hL
    rw [hL, generalizedBernoulli_eval_range _ hχ11_ne 1 le_rfl, hr11, hq11]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
      kroneckerSym_neg_eleven, Subsingleton.elim (_ : ZMod 1) 1, map_one, one_mul,
      Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  have h11_5 :
      algQuadTwistLValue hf11 (1 : DirichletCharacter ℚ 1) h11 (by decide) 5 = 2550 / 11 := by
    have hL := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℚ)
      Function.injective_id h11 (by decide) hf11 hχ11_ne (by decide : 1 ≤ 5)
    simp only [RingHom.id_apply, hidQ] at hL
    rw [hL, generalizedBernoulli_eval_range _ hχ11_ne 5 (by decide : 1 ≤ 5), hr11, hq11]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
      kroneckerSym_neg_eleven, Subsingleton.elim (_ : ZMod 1) 1, map_one, one_mul,
      bernoulli_five_eval]
    norm_num
  have h20_3 : algQuadTwistLValue hf20 (1 : DirichletCharacter ℚ 1) h20 (by decide) 3 = -30 := by
    have hL := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℚ)
      Function.injective_id h20 (by decide) hf20 hχ20_ne (by decide : 1 ≤ 3)
    simp only [RingHom.id_apply, hidQ] at hL
    rw [hL, generalizedBernoulli_eval_range _ hχ20_ne 3 (by decide : 1 ≤ 3), hr20, hq20]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, quadTwistChar_natCast,
      kroneckerSym_neg_twenty, Subsingleton.elim (_ : ZMod 1) 1, map_one, one_mul,
      bernoulli_three_eval]
    norm_num
  have hfund3 : Int.IsFundamentalDiscr (-3) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    left
    exact ⟨by decide,
      (Int.prime_iff_natAbs_prime.mpr (by decide : (-3 : ℤ).natAbs.Prime)).squarefree⟩
  have hfund11 : Int.IsFundamentalDiscr (-11) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    left
    exact ⟨by decide,
      (Int.prime_iff_natAbs_prime.mpr (by decide : (-11 : ℤ).natAbs.Prime)).squarefree⟩
  have hfund20 : Int.IsFundamentalDiscr (-20) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    right
    refine ⟨by decide, ?_, by decide⟩
    rw [show (-20 : ℤ) / 4 = -5 by decide]
    exact (Int.prime_iff_natAbs_prime.mpr (by decide : (-5 : ℤ).natAbs.Prime)).squarefree
  have hv3 : padicValRat 3 (1 / 3 : ℚ) = -1 := by
    rw [padicValRat.div one_ne_zero (by decide), padicValRat.one,
      show (3 : ℚ) = ((3 : ℕ) : ℚ) by rfl, padicValRat.self (by decide : 1 < 3)]; norm_num
  have hv11 : padicValRat 11 (2550 / 11 : ℚ) = -1 := by
    rw [padicValRat.div (by decide) (by decide), show (2550 : ℚ) = ((2550 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 2550),
      show (11 : ℚ) = ((11 : ℕ) : ℚ) by rfl, padicValRat.self (by decide : 1 < 11)]; norm_num
  have hv5_30 : padicValRat 5 (-30 : ℚ) = 1 := by
    rw [padicValRat.neg, show (30 : ℚ) = ((5 : ℕ) : ℚ) * ((6 : ℕ) : ℚ) by norm_num,
      padicValRat.mul (by decide) (by decide), padicValRat.self (by decide : 1 < 5),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 6)]; norm_num
  have hv5_2550 : padicValRat 5 (2550 / 11 : ℚ) = 2 := by
    rw [padicValRat.div (by norm_num) (by norm_num),
      show (2550 : ℚ) = ((5 : ℕ) : ℚ) * (((5 : ℕ) : ℚ) * ((102 : ℕ) : ℚ)) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.self (by decide : 1 < 5), padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 102),
      show (11 : ℚ) = ((11 : ℕ) : ℚ) by rfl, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 11)]; norm_num
  refine ⟨⟨hfund3, dvd_rfl, klingenQuadraticTwist_ground_realization.1.1, hv3⟩,
    ⟨hfund11, dvd_rfl, h11_5, hv11⟩,
    ⟨hfund20, by decide, h20_3, hv5_30⟩,
    ⟨by decide, h11_1, by simpa using kroneckerSym_neg_eleven 5, hv5_2550⟩,
    fun m ↦ algQuadTwistLValue_eq_zero_of_opposite_parity (RingHom.id ℚ) Function.injective_id
      h4 (by decide) hf12 hχ12_ne (by omega) ?_⟩
  have hψ3_neg : ψ3Q (-1) = -1 := by
    rw [show (-1 : ZMod 3) = 2 by rfl]; simp [ψ3Q]
  rw [hψ3_neg, show (-4 : ℤ).sign = -1 by decide]
  simp [pow_add, pow_mul]

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticTwist
