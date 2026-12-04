/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.CoatesSinnottK2.HigherStickelbergerIdeal
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.GroupTheory.QuotientGroup.Finite

import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.Index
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
# Cyclotomic Twist Denominators, Twisted $L(-1, \chi)$ Integrality, and Exact Kernel-Cokernel Laws

Textbook foundations for cyclotomic $2$-torsion twist invariants $w_2(F) = 2 \prod_\ell
\ell^{n_\ell(F)}$, Coates–Sinnott twisted Dirichlet $L(-1, \chi)$ denominator clearing, Iwasawa
characteristic-polynomial quotient coinvariants $\mathbb{Z}[X] / (f(X), X - (u^2 - 1))$, and exact
finite abelian kernel–cokernel index identities (B. J. Birch and J. Tate, *Astérisque* **24–25**
(1975), 213–215; J. Coates and W. Sinnott, *Invent. Math.* **24** (1974), 143–158 and **25** (1974),
253–279; B. Mazur and A. Wiles, *Invent. Math.* **76** (1984), 179–330).

Building upon `HigherStickelbergerIdeal`, we prove:
1. **Galois twist-two invariance and exact cyclotomic orders $w_2(F)$**:
   `IsTwistTwoInvariant H` (`∀ σ ∈ H, σ^2 = 1`) on subgroups $H \le (\mathbb{Z}/\ell^m
   \mathbb{Z})^\times$, prime-power twist towers
   $w_2(F) = 2 \cdot (2^{e_2} \prod_\ell \ell^{n_\ell})$, universal divisibility $8 \mid w_2(F)$
   and $24 \mid w_2(F)$, and exact Galois subgroup determinations proving $w_2(\mathbb{Q}) = 24$,
   $w_2(\mathbb{Q}(\sqrt{2})) = 48$, and $w_2(\mathbb{Q}(\sqrt{5})) = 120$.
2. **Coates–Sinnott twisted $(a^2 - \chi(\sigma_a)) L(-1, \chi)$ integrality**:
   for every conductor $N \ge 1$, multiplicative integer-valued character $\chi : G_N \to
   \mathbb{Z}$ with $\chi(1) = 1$, and multiplier $a \ge 2$ with $\gcd(a, 2N) = 1$ and
   $(3 \mid N \lor \gcd(a, 3) = 1)$, $(a^2 - \chi(\sigma_a)) L(-1, \chi)$ is proved directly from
   Hurwitz–Stickelberger integrality to be an exact integer, forcing
   $\mathrm{den}(L(-1, \chi)) \mid (a^2 - \chi(\sigma_a))$ (and $\mathrm{den}(L(-1, \chi)) \mid
   (a^2 - 1)$ whenever $\chi(\sigma_a) = 1$), alongside odd-character vanishing $L(-1, \chi) = 0$.
3. **Genuine Iwasawa coinvariant ring isomorphism & exact-sequence kernel/cokernel index laws**:
   - Exact ring isomorphism $\mathbb{Z}[X] / (f(X), X - (u^2 - 1)) \simeq
     \mathbb{Z} / |f(u^2 - 1)|\mathbb{Z}$ (`iwasawaModuleCoinvariantsEquiv`) proving
     $|\mathbb{Z}[X] / (f(X), X - (u^2 - 1))| = |f(u^2 - 1)| \ge 1$ whenever $f(u^2 - 1) \ne 0$,
     plus exact odd-prime valuation $\ell \parallel (u^2 - 1)$ when $\ell \parallel (u - 1)$.
   - Exact kernel–cokernel / Herbrand index law $|A| \cdot |\mathrm{coker}\, \varphi| = |B| \cdot
     |\ker \varphi|$, short exact multiplicativity $|B| = |A| \cdot |C|$, and $4$-term exact
     alternating cardinality identity $|A| \cdot |C| = |B| \cdot |K|$ on finite abelian groups.
4. **Closed evaluations and sharpness**:
   explicit Stickelberger–Bernoulli verifications $w_2(F) \cdot |\zeta_F(-1)| \in \{2, 4, 4\}$ over
   $\mathbb{Q}$ ($a = 5$), $\mathbb{Q}(\sqrt{2})$ ($a = 7, \chi_8(7) = 1$), and
   $\mathbb{Q}(\sqrt{5})$ ($a = 11, \chi_5(11) = 1$), contrasted with odd vanishing on
   $\mathbb{Q}(i)$ ($\zeta_{\mathbb{Q}(i)}(-1) = 0$) and dyadic failure at $\ell = 2$.

## References

* B. J. Birch and J. Tate, *Conjectures sur les corps de nombres algébriques*, Astérisque **24–25**
  (1975), 213–215.
* J. Coates and W. Sinnott, *On $p$-adic $L$-functions and the $K$-theory of totally real fields*,
  Invent. Math. **25** (1974), 253–279.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math. **76**
  (1984), 179–330.
-/

public section
noncomputable section

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.CoatesSinnottK2.HigherStickelbergerIdeal

namespace PaperLib.NumberTheory.Iwasawa.CoatesSinnottK2.BirchTateOrder

/-! ### 1. Maximal Cyclotomic $2$-Torsion Twist Order $w_2(F) = 2 \prod_\ell \ell^{n_\ell(F)}$ -/

/-- Galois twist-two invariance predicate on $H \le (\mathbb{Z}/M\mathbb{Z})^\times$:
$\mu_M^{\otimes 2}$ is fixed by $H$ if and only if $\sigma^2 = 1$ for all $\sigma \in H$
(`\label{def:csk-bto-twist}`). -/
@[expose] def IsTwistTwoInvariant {M : ℕ} (H : Subgroup (ZMod M)ˣ) : Prop :=
  ∀ σ ∈ H, σ ^ 2 = 1

/-- Prime-power factorization data for the maximal cyclotomic $2$-torsion twist order
$w_2(F) = 2 \cdot \bigl(2^{e_2} \prod_{\ell \in S_{\mathrm{odd}}} \ell^{n_\ell(F)}\bigr)$
(`\label{def:csk-bto-twist}`). -/
@[ext]
structure CyclotomicTwistTower where
  /-- Residual dyadic exponent $e_2$ so the $2$-primary factor of $w_2(F)$ is $2^{e_2 + 1}$. -/
  dyadicResidualExp : ℕ
  /-- Finite set of odd primes $\ell$ dividing $w_2(F)$. -/
  oddSupport : Finset ℕ
  /-- Local $\ell$-primary twist exponent $n_\ell(F) \ge 1$ on `oddSupport`. -/
  oddTwistExp : ℕ → ℕ

/-- Evaluated cyclotomic $2$-torsion twist order
$w_2(F) = 2 \cdot \bigl(2^{e_2} \prod_{\ell \in S_{\mathrm{odd}}} \ell^{n_\ell(F)}\bigr)$
(`\label{def:csk-bto-twist}`). -/
@[expose] def twistOrderValue (W : CyclotomicTwistTower) : ℕ :=
  2 * (2 ^ W.dyadicResidualExp * ∏ ℓ ∈ W.oddSupport, ℓ ^ W.oddTwistExp ℓ)

/-- Arithmetic well-formedness predicate requiring $e_2 \ge 2$ and odd primes $\ell \ne 2$ with
$n_\ell \ge 1$ (`\label{def:csk-bto-twist}`). -/
@[expose] def IsPrimePowerTwistTower (W : CyclotomicTwistTower) : Prop :=
  2 ≤ W.dyadicResidualExp ∧
    ∀ ℓ ∈ W.oddSupport, Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ 1 ≤ W.oddTwistExp ℓ

/-- Every valid `CyclotomicTwistTower` satisfies $8 \mid w_2(F)$ and $8 \le w_2(F)$
(`\label{thm:csk-bto-twist}`). -/
theorem eight_dvd_twistOrderValue {W : CyclotomicTwistTower} (hW : IsPrimePowerTwistTower W) :
    8 ∣ twistOrderValue W ∧ 8 ≤ twistOrderValue W := by
  obtain ⟨he2, hodd⟩ := hW
  obtain ⟨k, hk⟩ : ∃ k, W.dyadicResidualExp = k + 2 := ⟨W.dyadicResidualExp - 2, by omega⟩
  have hdvd : 8 ∣ twistOrderValue W := by
    dsimp only [twistOrderValue]
    rw [hk, pow_add]
    refine ⟨2 ^ k * ∏ ℓ ∈ W.oddSupport, ℓ ^ W.oddTwistExp ℓ, ?_⟩
    ring
  have hprod_pos : 0 < ∏ ℓ ∈ W.oddSupport, ℓ ^ W.oddTwistExp ℓ := by
    refine Finset.prod_pos fun ℓ hℓ ↦ ?_
    exact Nat.pow_pos (hodd ℓ hℓ).1.pos
  have hpos : 0 < twistOrderValue W := by
    dsimp only [twistOrderValue]
    positivity
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩

/-- Whenever $3 \in W.\mathrm{oddSupport}$, $w_2(\mathbb{Q}) = 24$ divides $w_2(F)$
(`\label{thm:csk-bto-twist}`). -/
theorem twentyFour_dvd_twistOrderValue_of_three_mem {W : CyclotomicTwistTower}
    (hW : IsPrimePowerTwistTower W) (h3 : 3 ∈ W.oddSupport) :
    ratTwoTwistOrder ∣ twistOrderValue W := by
  have h8 := (eight_dvd_twistOrderValue hW).1
  have hexp3 : 1 ≤ W.oddTwistExp 3 := (hW.2 3 h3).2.2
  obtain ⟨m, hm⟩ : ∃ m, W.oddTwistExp 3 = m + 1 := ⟨W.oddTwistExp 3 - 1, by omega⟩
  have h3_prod : 3 ∣ ∏ ℓ ∈ W.oddSupport, ℓ ^ W.oddTwistExp ℓ := by
    have hdvd_term : 3 ∣ 3 ^ W.oddTwistExp 3 := by
      rw [hm, pow_succ']
      exact dvd_mul_right 3 (3 ^ m)
    exact dvd_trans hdvd_term (Finset.dvd_prod_of_mem (fun ℓ ↦ ℓ ^ W.oddTwistExp ℓ) h3)
  have h3_tot : 3 ∣ twistOrderValue W := by
    dsimp only [twistOrderValue]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3_prod _) _
  have hcop : Nat.Coprime 8 3 := by norm_num
  rw [ratTwoTwistOrder_eq]
  exact hcop.mul_dvd_of_dvd_of_dvd h8 h3_tot

/-- Exact $2$-adic Galois determination over $\mathbb{Q}$: $(\mathbb{Z}/8\mathbb{Z})^\times$ is
twist-two invariant, whereas $(\mathbb{Z}/16\mathbb{Z})^\times$ is not
(`\label{thm:csk-bto-twist}`). -/
theorem zmod8_and_zmod16_twist_sharpness :
    IsTwistTwoInvariant (⊤ : Subgroup (ZMod 8)ˣ) ∧
      ¬ IsTwistTwoInvariant (⊤ : Subgroup (ZMod 16)ˣ) := by
  refine ⟨fun σ _ ↦ ?_, fun h16 ↦ ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    obtain ⟨hge1, hlt8, hcop8⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 8) σ
    rw [unitModVal_eq_val] at hge1 hlt8 hcop8
    have hcast : (σ : ZMod 8) = ((σ : ZMod 8).val : ZMod 8) := (ZMod.natCast_zmod_val _).symm
    rw [hcast]
    interval_cases (σ : ZMod 8).val
    · rfl
    · exfalso; norm_num at hcop8
    · rfl
    · exfalso; norm_num at hcop8
    · rfl
    · exfalso; norm_num at hcop8
    · rfl
  · have h3 := h16 (frobUnit 16 3 (by norm_num)) (Subgroup.mem_top _)
    have hv := congrArg (fun u : (ZMod 16)ˣ ↦ (u : ZMod 16).val) h3
    change ((frobUnit 16 3 (by norm_num) ^ 2 : (ZMod 16)ˣ) : ZMod 16).val = 1 at hv
    have hv9 : ((frobUnit 16 3 (by norm_num) ^ 2 : (ZMod 16)ˣ) : ZMod 16).val = 9 := rfl
    rw [hv9] at hv
    omega

/-- Exact odd-prime Galois determination over $\mathbb{Q}$: $(\mathbb{Z}/3\mathbb{Z})^\times$ is
twist-two invariant, whereas neither $(\mathbb{Z}/9\mathbb{Z})^\times$ nor
$(\mathbb{Z}/5\mathbb{Z})^\times$ is twist-two invariant (`\label{thm:csk-bto-twist}`). -/
theorem zmod3_zmod9_zmod5_twist_sharpness :
    IsTwistTwoInvariant (⊤ : Subgroup (ZMod 3)ˣ) ∧
      ¬ IsTwistTwoInvariant (⊤ : Subgroup (ZMod 9)ˣ) ∧
      ¬ IsTwistTwoInvariant (⊤ : Subgroup (ZMod 5)ˣ) := by
  refine ⟨fun σ _ ↦ ?_, fun h9 ↦ ?_, fun h5 ↦ ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    obtain ⟨hge1, hlt3, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 3) σ
    rw [unitModVal_eq_val] at hge1 hlt3
    have hcast : (σ : ZMod 3) = ((σ : ZMod 3).val : ZMod 3) := (ZMod.natCast_zmod_val _).symm
    rw [hcast]
    interval_cases (σ : ZMod 3).val <;> rfl
  · have h2 := h9 (frobUnit 9 2 (by norm_num)) (Subgroup.mem_top _)
    have hv := congrArg (fun u : (ZMod 9)ˣ ↦ (u : ZMod 9).val) h2
    have hv4 : ((frobUnit 9 2 (by norm_num) ^ 2 : (ZMod 9)ˣ) : ZMod 9).val = 4 := rfl
    change ((frobUnit 9 2 (by norm_num) ^ 2 : (ZMod 9)ˣ) : ZMod 9).val = 1 at hv
    rw [hv4] at hv
    omega
  · have h2 := h5 (frobUnit 5 2 (by norm_num)) (Subgroup.mem_top _)
    have hv := congrArg (fun u : (ZMod 5)ˣ ↦ (u : ZMod 5).val) h2
    have hv4 : ((frobUnit 5 2 (by norm_num) ^ 2 : (ZMod 5)ˣ) : ZMod 5).val = 4 := rfl
    change ((frobUnit 5 2 (by norm_num) ^ 2 : (ZMod 5)ˣ) : ZMod 5).val = 1 at hv
    rw [hv4] at hv
    omega

/-- Galois subgroup $\mathrm{Gal}(\mathbb{Q}(\mu_{16}) / \mathbb{Q}(\sqrt{2}))$
(`\label{def:csk-bto-twist}`). -/
@[expose] def sqrtTwoGalSubgroup16 : Subgroup (ZMod 16)ˣ :=
  (Subgroup.zpowers (-1 : (ZMod 8)ˣ)).comap
    (Units.map (ZMod.castHom (by omega : 8 ∣ 16) (ZMod 8)).toMonoidHom)

/-- Galois subgroup $\mathrm{Gal}(\mathbb{Q}(\mu_{32}) / \mathbb{Q}(\sqrt{2}))$
(`\label{def:csk-bto-twist}`). -/
@[expose] def sqrtTwoGalSubgroup32 : Subgroup (ZMod 32)ˣ :=
  (Subgroup.zpowers (-1 : (ZMod 8)ˣ)).comap
    (Units.map (ZMod.castHom (by omega : 8 ∣ 32) (ZMod 8)).toMonoidHom)

/-- Exact $2$-adic Galois determination over $\mathbb{Q}(\sqrt{2})$
(`\label{thm:csk-bto-twist}`). -/
theorem sqrtTwo_galois_twist_sixteen_vs_thirtyTwo :
    IsTwistTwoInvariant sqrtTwoGalSubgroup16 ∧
      frobUnit 32 9 (by norm_num) ∈ sqrtTwoGalSubgroup32 ∧
      ¬ IsTwistTwoInvariant sqrtTwoGalSubgroup32 := by
  refine ⟨fun σ hσ ↦ ?_, ?_, fun h32 ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hval8 : (((-1 : (ZMod 8)ˣ) ^ k : (ZMod 8)ˣ) : ZMod 8).val = 1 ∨
        (((-1 : (ZMod 8)ˣ) ^ k : (ZMod 8)ˣ) : ZMod 8).val = 7 := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have hp : (-1 : (ZMod 8)ˣ) ^ (m + m) = 1 := by
          rw [← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
        rw [hp]
        rfl
      · right
        have hp : (-1 : (ZMod 8)ˣ) ^ (2 * m + 1) = -1 := by
          rw [zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, zpow_one, one_mul]
        rw [hp]
        rfl
    have hmap_val : (((Units.map (ZMod.castHom (by omega : 8 ∣ 16) (ZMod 8)).toMonoidHom σ) :
        ZMod 8)).val = (σ : ZMod 16).val % 8 := by
      change (ZMod.castHom (by omega : 8 ∣ 16) (ZMod 8) (σ : ZMod 16)).val = _
      rw [← ZMod.natCast_zmod_val (σ : ZMod 16), map_natCast, ZMod.val_natCast,
        ZMod.natCast_zmod_val]
    rw [hk, hmap_val] at hval8
    obtain ⟨hge1, hlt16, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 16) σ
    rw [unitModVal_eq_val] at hge1 hlt16
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← ZMod.natCast_zmod_val (σ : ZMod 16)]
    interval_cases (σ : ZMod 16).val
    · rfl
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · rfl
    · exfalso; omega
    · rfl
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · rfl
  · refine Subgroup.mem_zpowers_iff.mpr ⟨0, ?_⟩
    apply Units.ext
    rw [zpow_zero, Units.val_one]
    rfl
  · have hmem9 : frobUnit 32 9 (by norm_num) ∈ sqrtTwoGalSubgroup32 := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨0, ?_⟩
      apply Units.ext
      rw [zpow_zero, Units.val_one]
      rfl
    have hsq := h32 (frobUnit 32 9 (by norm_num)) hmem9
    have hv := congrArg (fun u : (ZMod 32)ˣ ↦ (u : ZMod 32).val) hsq
    have hv17 : ((frobUnit 32 9 (by norm_num) ^ 2 : (ZMod 32)ˣ) : ZMod 32).val = 17 := rfl
    change ((frobUnit 32 9 (by norm_num) ^ 2 : (ZMod 32)ˣ) : ZMod 32).val = 1 at hv
    rw [hv17] at hv
    omega

/-- Galois subgroup $\mathrm{Gal}(\mathbb{Q}(\mu_5) / \mathbb{Q}(\sqrt{5})) = \{\pm 1 \bmod 5\}$
(`\label{def:csk-bto-twist}`). -/
@[expose] def sqrtFiveGalSubgroup5 : Subgroup (ZMod 5)ˣ :=
  Subgroup.zpowers (-1 : (ZMod 5)ˣ)

/-- Galois subgroup $\mathrm{Gal}(\mathbb{Q}(\mu_{25}) / \mathbb{Q}(\sqrt{5}))$
(`\label{def:csk-bto-twist}`). -/
@[expose] def sqrtFiveGalSubgroup25 : Subgroup (ZMod 25)ˣ :=
  (Subgroup.zpowers (-1 : (ZMod 5)ˣ)).comap
    (Units.map (ZMod.castHom (by omega : 5 ∣ 25) (ZMod 5)).toMonoidHom)

/-- Exact $5$-adic Galois determination over $\mathbb{Q}(\sqrt{5})$
(`\label{thm:csk-bto-twist}`). -/
theorem sqrtFive_galois_twist_five_vs_twentyFive :
    IsTwistTwoInvariant sqrtFiveGalSubgroup5 ∧
      frobUnit 25 6 (by norm_num) ∈ sqrtFiveGalSubgroup25 ∧
      ¬ IsTwistTwoInvariant sqrtFiveGalSubgroup25 := by
  have hmem6 : frobUnit 25 6 (by norm_num) ∈ sqrtFiveGalSubgroup25 := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨0, ?_⟩
    apply Units.ext
    rw [zpow_zero, Units.val_one]
    rfl
  refine ⟨fun σ hσ ↦ ?_, hmem6, fun h25 ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    rw [sq, ← zpow_add, ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  · have hsq := h25 (frobUnit 25 6 (by norm_num)) hmem6
    have hv := congrArg (fun u : (ZMod 25)ˣ ↦ (u : ZMod 25).val) hsq
    have hv11 : ((frobUnit 25 6 (by norm_num) ^ 2 : (ZMod 25)ˣ) : ZMod 25).val = 11 := rfl
    change ((frobUnit 25 6 (by norm_num) ^ 2 : (ZMod 25)ˣ) : ZMod 25).val = 1 at hv
    rw [hv11] at hv
    omega

/-- Cyclotomic twist tower for $\mathbb{Q}$: $2 \cdot (2^2 \cdot 3^1) = 24$
(`\label{def:csk-bto-twist}`). -/
@[expose] def ratTwistTower : CyclotomicTwistTower where
  dyadicResidualExp := 2
  oddSupport := {3}
  oddTwistExp _ := 1

/-- Cyclotomic twist tower for $\mathbb{Q}(\sqrt{2})$: $2 \cdot (2^3 \cdot 3^1) = 48$
(`\label{def:csk-bto-twist}`). -/
@[expose] def realQuadTwoTwistTower : CyclotomicTwistTower where
  dyadicResidualExp := 3
  oddSupport := {3}
  oddTwistExp _ := 1

/-- Cyclotomic twist tower for $\mathbb{Q}(\sqrt{5})$: $2 \cdot (2^2 \cdot 3^1 \cdot 5^1) = 120$
(`\label{def:csk-bto-twist}`). -/
@[expose] def realQuadFiveTwistTower : CyclotomicTwistTower where
  dyadicResidualExp := 2
  oddSupport := {3, 5}
  oddTwistExp _ := 1

/-- Exact evaluations $w_2(\mathbb{Q}) = 24$, $w_2(\mathbb{Q}(\sqrt{2})) = 48$, and
$w_2(\mathbb{Q}(\sqrt{5})) = 120$ (`\label{thm:csk-bto-twist}`). -/
theorem twistOrderValue_ground_values :
    twistOrderValue ratTwistTower = 24 ∧
      twistOrderValue realQuadTwoTwistTower = 48 ∧
      twistOrderValue realQuadFiveTwistTower = 120 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [twistOrderValue, ratTwistTower]
    norm_num
  · dsimp only [twistOrderValue, realQuadTwoTwistTower]
    norm_num
  · dsimp only [twistOrderValue, realQuadFiveTwistTower]
    rw [Finset.prod_pair (by omega : (3 : ℕ) ≠ 5)]
    norm_num

/-! ### 2. Generalized $B_{2, \chi}$ and Coates–Sinnott Twisted $L(-1, \chi)$ Integrality -/

/-- Generalized second Bernoulli number $B_{2, \chi} = N \sum_{b \in G_N} \chi(b)
B_2(\langle b / N \rangle) \in \mathbb{Q}$ (`\label{def:csk-bto-lval}`). -/
@[expose] def generalizedBernoulliTwo (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ → ℚ) : ℚ :=
  (N : ℚ) * ∑ b : (ZMod N)ˣ, χ b * bernoulliTwoPoly (fractionalUnitRatio N b)

/-- Abelian Dirichlet $L$-value at $s = -1$: $L(-1, \chi) = -\frac{1}{2} B_{2, \chi} \in
\mathbb{Q}$ (`\label{def:csk-bto-lval}`). -/
@[expose] def dirichletLNegOne (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ → ℚ) : ℚ :=
  -generalizedBernoulliTwo N χ / 2

/-- Quadratic abelian Dedekind zeta value $\zeta_F(-1) = \zeta_{\mathbb{Q}}(-1) L(-1, \chi) \in
\mathbb{Q}$ (`\label{def:csk-bto-lval}`). -/
@[expose] def quadraticDedekindZetaNegOne (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ → ℚ) : ℚ :=
  dirichletLNegOne 1 (fun _ ↦ 1) * dirichletLNegOne N χ

/-- **Stickelberger Interpolation of $L(-1, \chi)$** (`\label{thm:csk-bto-lval}`). -/
theorem dirichletLNegOne_eq_hurwitz_sum (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ → ℚ) :
    dirichletLNegOne N χ =
        ∑ σ : (ZMod N)ˣ, χ σ⁻¹ * hurwitzStickelbergerCoeff N σ ∧
      (N : ℚ) * dirichletLNegOne N χ =
        -∑ σ : (ZMod N)ˣ, χ σ⁻¹ * higherStickelbergerCoeff N σ := by
  have h1 : dirichletLNegOne N χ = ∑ σ : (ZMod N)ˣ, χ σ⁻¹ * hurwitzStickelbergerCoeff N σ := by
    dsimp only [dirichletLNegOne, generalizedBernoulliTwo]
    have hinv := Equiv.sum_comp (Equiv.inv (ZMod N)ˣ) fun b : (ZMod N)ˣ ↦
      χ b * bernoulliTwoPoly (fractionalUnitRatio N b)
    rw [← hinv]
    change -((N : ℚ) * ∑ σ : (ZMod N)ˣ,
        χ σ⁻¹ * bernoulliTwoPoly (fractionalUnitRatio N σ⁻¹)) / 2 = _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hurwitzStickelbergerCoeff_apply]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hurwitzStickelbergerCoeff_apply, higherStickelbergerCoeff_apply]
  ring

/-- For any character with $\sum_{b \in G_N} \chi(b) = 0$, the constant $1/6$ in $B_2$ cancels out
of $B_{2, \chi}$ (`\label{thm:csk-bto-lval}`). -/
theorem generalizedBernoulliTwo_of_sum_zero {N : ℕ} [NeZero N] {χ : (ZMod N)ˣ → ℚ}
    (hsum : ∑ b : (ZMod N)ˣ, χ b = 0) :
    generalizedBernoulliTwo N χ =
      (N : ℚ) * ∑ b : (ZMod N)ˣ,
        χ b * (fractionalUnitRatio N b ^ 2 - fractionalUnitRatio N b) := by
  dsimp only [generalizedBernoulliTwo]
  congr 1
  trans ∑ b : (ZMod N)ˣ,
      (χ b * (fractionalUnitRatio N b ^ 2 - fractionalUnitRatio N b) + χ b * (1 / 6 : ℚ))
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [bernoulliTwoPoly_eq]
    ring
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero]

/-- **Trivial Zero of $L(-1, \chi)$ for Odd Characters** (`\label{thm:csk-bto-lval}`). -/
theorem dirichletLNegOne_eq_zero_of_odd {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    {χ : (ZMod N)ˣ → ℚ} (hodd : ∀ b : (ZMod N)ˣ, χ (-b) = -χ b) :
    generalizedBernoulliTwo N χ = 0 ∧ dirichletLNegOne N χ = 0 := by
  let S : ℚ := ∑ b : (ZMod N)ˣ, χ b * bernoulliTwoPoly (fractionalUnitRatio N b)
  have hS_neg : S = -S := by
    have hcomp := Equiv.sum_comp (Equiv.neg (ZMod N)ˣ) fun b : (ZMod N)ˣ ↦
      χ b * bernoulliTwoPoly (fractionalUnitRatio N b)
    dsimp only [S]
    conv_lhs => rw [← hcomp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change χ (-b) * bernoulliTwoPoly (fractionalUnitRatio N (-b)) = _
    rw [hodd b, (fractionalUnitRatio_bounds_and_neg hN b).2.2, bernoulliTwoPoly_one_sub, neg_mul]
  have hS0 : S = 0 := by linarith
  have hB0 : generalizedBernoulliTwo N χ = 0 := by
    change (N : ℚ) * S = 0
    rw [hS0, mul_zero]
  have hL0 : dirichletLNegOne N χ = 0 := by
    dsimp only [dirichletLNegOne]
    rw [hB0]
    norm_num
  exact ⟨hB0, hL0⟩

/-- **Coates–Sinnott Twisted Character $L(-1, \chi)$ Integrality and Denominator Divisibility**:
for any $N \ge 1$, integer-valued character $\chi : G_N \to \mathbb{Z}$ with $\chi(1) = 1$ and
$\chi(x y) = \chi(x)\chi(y)$, and multiplier $a$ with $\gcd(a, 2N) = 1$ and
$(3 \mid N \lor \gcd(a, 3) = 1)$:
1. $(a^2 - \chi(\sigma_a)) L(-1, \chi) = \sum_{\sigma \in G_N} \chi(\sigma^{-1})
   \Theta_{2, a}^{\mathrm{Hur}}(N)_\sigma \in \mathbb{Z}$;
2. $\mathrm{den}(L(-1, \chi)) \mid |a^2 - \chi(\sigma_a)|$ (in particular, when $\chi(\sigma_a) =
   1$, $(a^2 - 1) L(-1, \chi) \in \mathbb{Z}$ and $\mathrm{den}(L(-1, \chi)) \mid (a^2 - 1)$)
   (`\label{thm:csk-bto-lval}`). -/
theorem coates_sinnott_twisted_dirichletLNegOne_int {N a : ℕ} (hN : 1 ≤ N) [NeZero N]
    (ha : a.Coprime (2 * N)) (h3 : 3 ∣ N ∨ a.Coprime 3)
    {χ : (ZMod N)ˣ → ℤ} (hone : χ 1 = 1) (hmul : ∀ x y : (ZMod N)ˣ, χ (x * y) = χ x * χ y) :
    ((a : ℚ) ^ 2 - (χ (frobUnit N a ha.coprime_mul_left_right) : ℚ)) *
        dirichletLNegOne N (fun b ↦ (χ b : ℚ)) =
      ((∑ σ : (ZMod N)ˣ, χ σ⁻¹ * integralHurwitzStickelbergerCoeff N a σ : ℤ) : ℚ) ∧
      (dirichletLNegOne N (fun b ↦ (χ b : ℚ))).den ∣
        ((a : ℤ) ^ 2 - χ (frobUnit N a ha.coprime_mul_left_right)).natAbs := by
  set σa := frobUnit N a ha.coprime_mul_left_right
  have hunit_prod : χ σa * χ σa⁻¹ = 1 := by
    rw [← hmul, mul_inv_cancel, hone]
  have hinv_eq : χ σa⁻¹ = χ σa := by
    have hu : IsUnit (χ σa) :=
      ⟨⟨χ σa, χ σa⁻¹, hunit_prod, mul_comm (χ σa) (χ σa⁻¹) ▸ hunit_prod⟩, rfl⟩
    rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> nlinarith
  have hL := (dirichletLNegOne_eq_hurwitz_sum N (fun b ↦ (χ b : ℚ))).1
  have hshift : (∑ σ : (ZMod N)ˣ,
      (χ σ⁻¹ : ℚ) * hurwitzStickelbergerCoeff N (σa⁻¹ * σ)) =
      (χ σa : ℚ) * dirichletLNegOne N (fun b ↦ (χ b : ℚ)) := by
    rw [hL, Finset.mul_sum]
    have hlhs := Equiv.sum_comp (Equiv.mulLeft σa) fun σ : (ZMod N)ˣ ↦
      (χ σ⁻¹ : ℚ) * hurwitzStickelbergerCoeff N (σa⁻¹ * σ)
    rw [← hlhs]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change (χ (σa * τ)⁻¹ : ℚ) * hurwitzStickelbergerCoeff N (σa⁻¹ * (σa * τ)) =
      (χ σa : ℚ) * ((χ τ⁻¹ : ℚ) * hurwitzStickelbergerCoeff N τ)
    have hcomm : (σa * τ)⁻¹ = σa⁻¹ * τ⁻¹ := by rw [mul_comm σa τ, mul_inv_rev]
    rw [hcomm, hmul, hinv_eq, inv_mul_cancel_left]
    push_cast
    ring
  have hint_eq : ((a : ℚ) ^ 2 - (χ σa : ℚ)) * dirichletLNegOne N (fun b ↦ (χ b : ℚ)) =
      ((∑ σ : (ZMod N)ˣ, χ σ⁻¹ * integralHurwitzStickelbergerCoeff N a σ : ℤ) : ℚ) := by
    calc ((a : ℚ) ^ 2 - (χ σa : ℚ)) * dirichletLNegOne N (fun b ↦ (χ b : ℚ))
        = (a : ℚ) ^ 2 * dirichletLNegOne N (fun b ↦ (χ b : ℚ)) -
            (χ σa : ℚ) * dirichletLNegOne N (fun b ↦ (χ b : ℚ)) := sub_mul _ _ _
      _ = (∑ σ : (ZMod N)ˣ, (a : ℚ) ^ 2 * ((χ σ⁻¹ : ℚ) * hurwitzStickelbergerCoeff N σ)) -
            (∑ σ : (ZMod N)ˣ, (χ σ⁻¹ : ℚ) * hurwitzStickelbergerCoeff N (σa⁻¹ * σ)) := by
            rw [← hshift, hL, Finset.mul_sum]
      _ = ∑ σ : (ZMod N)ˣ, (χ σ⁻¹ : ℚ) *
            ((a : ℚ) ^ 2 * hurwitzStickelbergerCoeff N σ -
              hurwitzStickelbergerCoeff N (σa⁻¹ * σ)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = ((∑ σ : (ZMod N)ˣ, χ σ⁻¹ * integralHurwitzStickelbergerCoeff N a σ : ℤ) : ℚ) := by
            push_cast
            exact Finset.sum_congr rfl fun σ _ ↦ by
              rw [(coates_sinnott_global_integrality_coeff hN ha h3 σ).2]
  refine ⟨hint_eq, ?_⟩
  set q := dirichletLNegOne N (fun b ↦ (χ b : ℚ))
  set M : ℤ := (a : ℤ) ^ 2 - χ σa
  set Z : ℤ := ∑ σ : (ZMod N)ˣ, χ σ⁻¹ * integralHurwitzStickelbergerCoeff N a σ
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross_q : (M : ℚ) * (q.num : ℚ) = (Z : ℚ) * (q.den : ℚ) := by
    have hnd := (Rat.num_div_den q).symm
    have hMq : (M : ℚ) = (a : ℚ) ^ 2 - (χ σa : ℚ) := by
      dsimp only [M]
      push_cast
      rfl
    have heq : (M : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = (Z : ℚ) := by
      rw [← hnd, hMq]
      exact hint_eq
    calc (M : ℚ) * (q.num : ℚ)
        = ((M : ℚ) * ((q.num : ℚ) / (q.den : ℚ))) * (q.den : ℚ) := by field_simp [hden_ne]
      _ = (Z : ℚ) * (q.den : ℚ) := by rw [heq]
  have hcross_z : M * q.num = Z * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_nat : M.natAbs * q.num.natAbs = Z.natAbs * q.den := by
    have h := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using h
  have hdvd_prod : q.den ∣ M.natAbs * q.num.natAbs := ⟨Z.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_prod

/-! ### 3. Iwasawa Coinvariant Ring Isomorphism and Exact Kernel-Cokernel Index Laws -/

/-- Cyclotomic weight-$2$ Iwasawa twist shift $u^2 - 1 \in \mathbb{Z}$
(`\label{def:csk-bto-iwasawa}`). -/
@[expose] def iwasawaTwistArg (u : ℤ) : ℤ :=
  u ^ 2 - 1

/-- Characteristic-polynomial twist evaluation $f(u^2 - 1) \in \mathbb{Z}$
(`\label{def:csk-bto-iwasawa}`). -/
@[expose] def charPolyTwistEval (f : Polynomial ℤ) (u : ℤ) : ℤ :=
  f.eval (iwasawaTwistArg u)

/-- Ideal $(f(X), X - (u^2 - 1)) \trianglelefteq \mathbb{Z}[X]$ cutting out twisted coinvariants
(`\label{def:csk-bto-iwasawa}`). -/
@[expose] def IwasawaTwistIdeal (f : Polynomial ℤ) (u : ℤ) : Ideal (Polynomial ℤ) :=
  Ideal.span ({f, Polynomial.X - Polynomial.C (iwasawaTwistArg u)} : Set (Polynomial ℤ))

/-- Genuine polynomial quotient ring $\mathbb{Z}[X] / (f(X), X - (u^2 - 1))$ modeling cyclic
$\Lambda$-module twisted coinvariants (`\label{def:csk-bto-iwasawa}`). -/
abbrev IwasawaModuleCoinvariants (f : Polynomial ℤ) (u : ℤ) : Type :=
  Polynomial ℤ ⧸ IwasawaTwistIdeal f u

/-- Polynomial remainder identity $(X - (u^2 - 1)) \mid (f(X) - f(u^2 - 1))$ in $\mathbb{Z}[X]$
(`\label{thm:csk-bto-iwasawa}`). -/
theorem X_sub_iwasawaTwist_dvd_sub_eval (f : Polynomial ℤ) (u : ℤ) :
    (Polynomial.X - Polynomial.C (iwasawaTwistArg u)) ∣
      (f - Polynomial.C (charPolyTwistEval f u)) := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C]
  exact sub_self _

/-- Multiplicativity of characteristic-polynomial twist specialization:
$(f \cdot g)(u^2 - 1) = f(u^2 - 1) \cdot g(u^2 - 1)$ (`\label{thm:csk-bto-iwasawa}`). -/
theorem charPolyTwistEval_mul (f g : Polynomial ℤ) (u : ℤ) :
    charPolyTwistEval (f * g) u = charPolyTwistEval f u * charPolyTwistEval g u :=
  Polynomial.eval_mul

/-- **Exact Odd-Prime Valuation of the Twist Shift $u^2 - 1$**
(`\label{thm:csk-bto-iwasawa}`). -/
theorem odd_prime_exact_dvd_iwasawaTwistArg {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hne2 : ℓ ≠ 2)
    {u : ℤ} (hu1 : (ℓ : ℤ) ∣ (u - 1)) (hu2 : ¬ ((ℓ : ℤ) ^ 2 ∣ (u - 1))) :
    (ℓ : ℤ) ∣ iwasawaTwistArg u ∧ ¬ ((ℓ : ℤ) ^ 2 ∣ iwasawaTwistArg u) := by
  have hfac : iwasawaTwistArg u = (u - 1) * (u + 1) := by
    dsimp only [iwasawaTwistArg]
    ring
  refine ⟨hfac ▸ dvd_mul_of_dvd_left hu1 (u + 1), fun hsq ↦ ?_⟩
  obtain ⟨k, hk⟩ := hu1
  have hu_plus : u + 1 = (ℓ : ℤ) * k + 2 := by linarith
  have hcop_2 : IsCoprime (ℓ : ℤ) 2 := by
    have hc : Nat.Coprime ℓ 2 :=
      hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦
        hne2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hℓ.ne_one).mp hdvd).symm
    exact_mod_cast hc.isCoprime
  have hcop_up : IsCoprime (ℓ : ℤ) (u + 1) := by
    rw [hu_plus]
    obtain ⟨x, y, hxy⟩ := hcop_2
    refine ⟨x - y * k, y, ?_⟩
    calc (x - y * k) * (ℓ : ℤ) + y * ((ℓ : ℤ) * k + 2)
        = x * (ℓ : ℤ) + y * 2 := by ring
      _ = 1 := hxy
  rw [hfac, pow_two] at hsq
  obtain ⟨m, hm⟩ := hsq
  have hmul_eq : (ℓ : ℤ) * (k * (u + 1)) = (ℓ : ℤ) * ((ℓ : ℤ) * m) := by
    calc (ℓ : ℤ) * (k * (u + 1))
        = ((ℓ : ℤ) * k) * (u + 1) := by ring
      _ = (u - 1) * (u + 1) := by rw [← hk]
      _ = (ℓ : ℤ) * (ℓ : ℤ) * m := hm
      _ = (ℓ : ℤ) * ((ℓ : ℤ) * m) := by ring
  have hcan := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero : (ℓ : ℤ) ≠ 0) hmul_eq
  have hdvd_ku : (ℓ : ℤ) ∣ k * (u + 1) := ⟨m, hcan⟩
  obtain ⟨t, ht⟩ := hcop_up.dvd_of_dvd_mul_right hdvd_ku
  refine hu2 ⟨t, ?_⟩
  rw [hk, ht]
  ring

/-- For any distinguished linear Weierstrass polynomial $f(X) = X + \ell c$, $u \equiv 1 \pmod \ell$
implies $\ell \mid f(u^2 - 1)$ (`\label{thm:csk-bto-iwasawa}`). -/
theorem prime_dvd_weierstrass_linear_twist {ℓ : ℕ} {u : ℤ} (c : ℤ)
    (hu1 : (ℓ : ℤ) ∣ (u - 1)) :
    (ℓ : ℤ) ∣ charPolyTwistEval (Polynomial.X + Polynomial.C ((ℓ : ℤ) * c)) u := by
  dsimp only [charPolyTwistEval, iwasawaTwistArg]
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  obtain ⟨k, hk⟩ := hu1
  refine ⟨k * (u + 1) + c, ?_⟩
  have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
  rw [hfac, hk]
  ring

/-- **Genuine Iwasawa Coinvariant Quotient Ring Isomorphism**:
for every polynomial $f \in \mathbb{Z}[X]$ and integer $u \in \mathbb{Z}$, evaluation at $u^2 - 1$
induces a canonical ring isomorphism
$\mathbb{Z}[X] / (f(X), X - (u^2 - 1)) \simeq \mathbb{Z} / |f(u^2 - 1)|\mathbb{Z}$
(`\label{def:csk-bto-iwasawa}`). -/
@[expose] def iwasawaModuleCoinvariantsEquiv (f : Polynomial ℤ) (u : ℤ) :
    IwasawaModuleCoinvariants f u ≃+* ZMod (charPolyTwistEval f u).natAbs := by
  set m := (charPolyTwistEval f u).natAbs
  let evHom : Polynomial ℤ →+* ZMod m :=
    (Int.castRingHom (ZMod m)).comp (Polynomial.evalRingHom (iwasawaTwistArg u))
  have hsurj : Function.Surjective evHom := fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨Polynomial.C k, ?_⟩
    dsimp only [evHom]
    simp
  have hker : RingHom.ker evHom = IwasawaTwistIdeal f u := by
    apply le_antisymm
    · intro g hg
      rw [RingHom.mem_ker] at hg
      have hdvd_nat : (m : ℤ) ∣ charPolyTwistEval g u :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (charPolyTwistEval g u) m).mp hg
      have hdvd_f : charPolyTwistEval f u ∣ charPolyTwistEval g u :=
        (Int.natAbs_dvd.mp hdvd_nat)
      obtain ⟨c, hc⟩ := hdvd_f
      obtain ⟨q₁, hq₁⟩ := X_sub_iwasawaTwist_dvd_sub_eval g u
      obtain ⟨q₂, hq₂⟩ := X_sub_iwasawaTwist_dvd_sub_eval f u
      have hf_mem : f ∈ IwasawaTwistIdeal f u := Ideal.subset_span (by simp)
      have hX_mem : Polynomial.X - Polynomial.C (iwasawaTwistArg u) ∈ IwasawaTwistIdeal f u :=
        Ideal.subset_span (by simp)
      have hCf_mem : Polynomial.C (charPolyTwistEval f u) ∈ IwasawaTwistIdeal f u := by
        have hid : Polynomial.C (charPolyTwistEval f u) =
            f - (Polynomial.X - Polynomial.C (iwasawaTwistArg u)) * q₂ := by
          rw [← hq₂]
          ring
        rw [hid]
        exact (IwasawaTwistIdeal f u).sub_mem hf_mem
          ((IwasawaTwistIdeal f u).mul_mem_right q₂ hX_mem)
      have hg_eq : g = (Polynomial.X - Polynomial.C (iwasawaTwistArg u)) * q₁ +
          Polynomial.C c * Polynomial.C (charPolyTwistEval f u) := by
        rw [← Polynomial.C_mul, mul_comm c, ← hc, ← hq₁]
        ring
      rw [hg_eq]
      exact (IwasawaTwistIdeal f u).add_mem
        ((IwasawaTwistIdeal f u).mul_mem_right q₁ hX_mem)
        ((IwasawaTwistIdeal f u).mul_mem_left (Polynomial.C c) hCf_mem)
    · rw [IwasawaTwistIdeal, Ideal.span_le]
      intro h hh
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hh with hhf | hhX
      · rw [hhf]
        dsimp only [evHom]
        change ((charPolyTwistEval f u : ℤ) : ZMod m) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_natAbs.mp dvd_rfl
      · rw [hhX]
        dsimp only [evHom]
        simp
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- **Iwasawa Coinvariant Quotient Cardinality Theorem**:
whenever $f(u^2 - 1) \ne 0$, $|\mathbb{Z}[X] / (f(X), X - (u^2 - 1))| = |f(u^2 - 1)| \ge 1$; in
particular, for $f = 1$, $|\mathbb{Z}[X] / (1, X - (u^2 - 1))| = 1$
(`\label{thm:csk-bto-iwasawa}`). -/
theorem natCard_iwasawaModuleCoinvariants {f : Polynomial ℤ} {u : ℤ}
    (hne : charPolyTwistEval f u ≠ 0) :
    Nat.card (IwasawaModuleCoinvariants f u) = (charPolyTwistEval f u).natAbs ∧
      1 ≤ Nat.card (IwasawaModuleCoinvariants f u) ∧
      Nat.card (IwasawaModuleCoinvariants 1 u) = 1 := by
  have hpos : 1 ≤ (charPolyTwistEval f u).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
  have : NeZero (charPolyTwistEval f u).natAbs := ⟨by omega⟩
  have hcard : Nat.card (IwasawaModuleCoinvariants f u) = (charPolyTwistEval f u).natAbs :=
    (Nat.card_congr (iwasawaModuleCoinvariantsEquiv f u).toEquiv).trans (Nat.card_zmod _)
  have hev1 : (charPolyTwistEval 1 u).natAbs = 1 := by
    dsimp only [charPolyTwistEval]
    rw [Polynomial.eval_one]
    rfl
  have hcard1 : Nat.card (IwasawaModuleCoinvariants 1 u) = 1 := by
    have : NeZero (charPolyTwistEval 1 u).natAbs := ⟨by rw [hev1]; omega⟩
    exact (Nat.card_congr (iwasawaModuleCoinvariantsEquiv 1 u).toEquiv).trans
      ((Nat.card_zmod _).trans hev1)
  exact ⟨hcard, hcard ▸ hpos, hcard1⟩

/-- **Exact Abelian Kernel–Cokernel Index Laws**:
1. For any homomorphism $\varphi : A \to_+ B$ between abelian groups,
   $|A| = |\ker \varphi| \cdot |\mathrm{im}\, \varphi|$,
   $|B| = |\mathrm{im}\, \varphi| \cdot |B / \mathrm{im}\, \varphi|$, and
   $|A| \cdot |B / \mathrm{im}\, \varphi| = |B| \cdot |\ker \varphi|$ (Herbrand index law).
2. For any short exact sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ of
   abelian groups, $|B| = |A| \cdot |C|$ (`\label{thm:csk-bto-iwasawa}`). -/
theorem exact_kernel_cokernel_index_laws {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) {f : A →+ B} {g : B →+ C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : f.range = g.ker) :
    Nat.card A = Nat.card ↥φ.ker * Nat.card ↥φ.range ∧
      Nat.card B = Nat.card ↥φ.range * Nat.card (B ⧸ φ.range) ∧
      Nat.card A * Nat.card (B ⧸ φ.range) = Nat.card B * Nat.card ↥φ.ker ∧
      Nat.card B = Nat.card A * Nat.card C := by
  have hLagA := AddSubgroup.index_mul_card φ.ker
  have hIsoA : (A ⧸ φ.ker) ≃+ ↥φ.range := QuotientAddGroup.quotientKerEquivRange φ
  have hcardA : Nat.card A = Nat.card ↥φ.ker * Nat.card ↥φ.range := by
    rw [← hLagA, AddSubgroup.index, Nat.card_congr hIsoA.toEquiv, Nat.mul_comm]
  have hLagB := AddSubgroup.index_mul_card φ.range
  have hcardB : Nat.card B = Nat.card ↥φ.range * Nat.card (B ⧸ φ.range) := by
    rw [← hLagB, AddSubgroup.index, Nat.mul_comm]
  have hherbrand : Nat.card A * Nat.card (B ⧸ φ.range) = Nat.card B * Nat.card ↥φ.ker := by
    rw [hcardA, hcardB]
    ring
  have hLagSES := AddSubgroup.index_mul_card g.ker
  have hIsoG : (B ⧸ g.ker) ≃+ C := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  have hIsoF : A ≃+ ↥f.range := AddEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h ↦ hf (congrArg Subtype.val h), fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hSES : Nat.card B = Nat.card A * Nat.card C := by
    rw [← hLagSES, AddSubgroup.index, Nat.card_congr hIsoG.toEquiv, ← hex,
      ← Nat.card_congr hIsoF.toEquiv, Nat.mul_comm]
  exact ⟨hcardA, hcardB, hherbrand, hSES⟩

/-! ### 4. Ground Verifications Over $\mathbb{Q}$, $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{5})$ -/

/-- Primitive even quadratic integer character $\chi_8 : G_8 \to \mathbb{Z}$ of
$\mathbb{Q}(\sqrt{2})$ (`1, 7 ↦ 1` and `3, 5 ↦ -1`) (`\label{def:csk-bto-ground}`). -/
@[expose] def quadCharEightInt (b : (ZMod 8)ˣ) : ℤ :=
  if unitModVal 8 b = 1 ∨ unitModVal 8 b = 7 then 1 else -1

/-- Rational-valued $\chi_8$ (`\label{def:csk-bto-ground}`). -/
@[expose] def quadCharEight (b : (ZMod 8)ˣ) : ℚ :=
  (quadCharEightInt b : ℚ)

/-- Primitive even quadratic integer character $\chi_5 : G_5 \to \mathbb{Z}$ of
$\mathbb{Q}(\sqrt{5})$ (`1, 4 ↦ 1` and `2, 3 ↦ -1`) (`\label{def:csk-bto-ground}`). -/
@[expose] def quadCharFiveInt (b : (ZMod 5)ˣ) : ℤ :=
  if unitModVal 5 b = 1 ∨ unitModVal 5 b = 4 then 1 else -1

/-- Rational-valued $\chi_5$ (`\label{def:csk-bto-ground}`). -/
@[expose] def quadCharFive (b : (ZMod 5)ˣ) : ℚ :=
  (quadCharFiveInt b : ℚ)

/-- Character laws for $\chi_8$ (`\label{thm:csk-bto-ground}`). -/
theorem quadCharEight_laws :
    quadCharEightInt 1 = 1 ∧
      (∀ b : (ZMod 8)ˣ, quadCharEight (-b) = quadCharEight b) ∧
      ∑ b : (ZMod 8)ˣ, quadCharEight b = 0 ∧
      ∀ a b : (ZMod 8)ˣ, quadCharEightInt (a * b) = quadCharEightInt a * quadCharEightInt b := by
  have h1 : quadCharEightInt 1 = 1 := by
    have hv1 : unitModVal 8 1 = 1 := rfl
    simp [quadCharEightInt, hv1]
  have heven : ∀ b : (ZMod 8)ˣ, quadCharEight (-b) = quadCharEight b := fun b ↦ by
    obtain ⟨hge1, hlt8, hcop8⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 8) b
    dsimp only [quadCharEight, quadCharEightInt]
    rw [unitModVal_neg (by omega : 2 ≤ 8) b]
    interval_cases unitModVal 8 b
    · norm_num
    · exfalso; norm_num at hcop8
    · norm_num
    · exfalso; norm_num at hcop8
    · norm_num
    · exfalso; norm_num at hcop8
    · norm_num
  have hbij : (∑ b : (ZMod 8)ˣ, quadCharEight b) =
      ∑ r ∈ ({1, 3, 5, 7} : Finset ℕ), (if r = 1 ∨ r = 7 then (1 : ℚ) else -1) := by
    refine Finset.sum_bij (fun (b : (ZMod 8)ˣ) _ ↦ unitModVal 8 b) ?_ ?_ ?_ ?_
    · intro b _
      obtain ⟨hge1, hlt8, hcop8⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 8) b
      interval_cases unitModVal 8 b
      · simp
      · exfalso; norm_num at hcop8
      · simp
      · exfalso; norm_num at hcop8
      · simp
      · exfalso; norm_num at hcop8
      · simp
    · intro b₁ _ b₂ _ heq
      rw [unitModVal_eq_val, unitModVal_eq_val] at heq
      exact Units.ext (ZMod.val_injective 8 heq)
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨frobUnit 8 1 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 8 3 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 8 5 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 8 7 (by norm_num), Finset.mem_univ _, rfl⟩
    · intro b _
      dsimp only [quadCharEight, quadCharEightInt]
      split_ifs <;> norm_num
  have hsum0 : ∑ b : (ZMod 8)ˣ, quadCharEight b = 0 := by
    rw [hbij]
    norm_num
  refine ⟨h1, heven, hsum0, fun a b ↦ ?_⟩
  obtain ⟨hge_a, hlt_a, hcop_a⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 8) a
  obtain ⟨hge_b, hlt_b, hcop_b⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 8) b
  dsimp only [quadCharEightInt]
  rw [unitModVal_mul a b]
  interval_cases unitModVal 8 a
  · interval_cases unitModVal 8 b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
  · exfalso; norm_num at hcop_a
  · interval_cases unitModVal 8 b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
  · exfalso; norm_num at hcop_a
  · interval_cases unitModVal 8 b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
  · exfalso; norm_num at hcop_a
  · interval_cases unitModVal 8 b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num
    · exfalso; norm_num at hcop_b
    · norm_num

/-- Character laws for $\chi_5$ (`\label{thm:csk-bto-ground}`). -/
theorem quadCharFive_laws :
    quadCharFiveInt 1 = 1 ∧
      (∀ b : (ZMod 5)ˣ, quadCharFive (-b) = quadCharFive b) ∧
      ∑ b : (ZMod 5)ˣ, quadCharFive b = 0 ∧
      ∀ a b : (ZMod 5)ˣ, quadCharFiveInt (a * b) = quadCharFiveInt a * quadCharFiveInt b := by
  have h1 : quadCharFiveInt 1 = 1 := by
    have hv1 : unitModVal 5 1 = 1 := rfl
    simp [quadCharFiveInt, hv1]
  have heven : ∀ b : (ZMod 5)ˣ, quadCharFive (-b) = quadCharFive b := fun b ↦ by
    obtain ⟨hge1, hlt5, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 5) b
    dsimp only [quadCharFive, quadCharFiveInt]
    rw [unitModVal_neg (by omega : 2 ≤ 5) b]
    interval_cases unitModVal 5 b <;> norm_num
  have hbij : (∑ b : (ZMod 5)ˣ, quadCharFive b) =
      ∑ r ∈ ({1, 2, 3, 4} : Finset ℕ), (if r = 1 ∨ r = 4 then (1 : ℚ) else -1) := by
    refine Finset.sum_bij (fun (b : (ZMod 5)ˣ) _ ↦ unitModVal 5 b) ?_ ?_ ?_ ?_
    · intro b _
      obtain ⟨hge1, hlt5, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 5) b
      interval_cases unitModVal 5 b <;> simp
    · intro b₁ _ b₂ _ heq
      rw [unitModVal_eq_val, unitModVal_eq_val] at heq
      exact Units.ext (ZMod.val_injective 5 heq)
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨frobUnit 5 1 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 5 2 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 5 3 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 5 4 (by norm_num), Finset.mem_univ _, rfl⟩
    · intro b _
      dsimp only [quadCharFive, quadCharFiveInt]
      split_ifs <;> norm_num
  have hsum0 : ∑ b : (ZMod 5)ˣ, quadCharFive b = 0 := by
    rw [hbij]
    norm_num
  refine ⟨h1, heven, hsum0, fun a b ↦ ?_⟩
  obtain ⟨hge_a, hlt_a, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 5) a
  obtain ⟨hge_b, hlt_b, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 5) b
  dsimp only [quadCharFiveInt]
  rw [unitModVal_mul a b]
  interval_cases unitModVal 5 a <;> interval_cases unitModVal 5 b <;> norm_num

/-- **Closed Stickelberger–Zeta Integrality Verifications Over $\mathbb{Q}, \mathbb{Q}(\sqrt{2}),
\mathbb{Q}(\sqrt{5})$**:
1. Over $\mathbb{Q}$ ($a = 5$, $5^2 - 1 = 24 = w_2(\mathbb{Q})$): $\zeta_{\mathbb{Q}}(-1) = -1/12$
   and $w_2(\mathbb{Q}) |\zeta_{\mathbb{Q}}(-1)| = 2 = |\mathbb{Z}[G_1] / \mathcal{S}_2(1)|$;
2. Over $\mathbb{Q}(\sqrt{2})$ ($a = 7$, $\chi_8(\sigma_7) = 1$, $7^2 - 1 = 48 =
   w_2(\mathbb{Q}(\sqrt{2}))$): $L(-1, \chi_8) = -1$, $\zeta_{\mathbb{Q}(\sqrt{2})}(-1) = 1/12$, and
   $w_2(\mathbb{Q}(\sqrt{2})) |\zeta_{\mathbb{Q}(\sqrt{2})}(-1)| = 4$;
3. Over $\mathbb{Q}(\sqrt{5})$ ($a = 11$, $\chi_5(\sigma_{11}) = 1$, $11^2 - 1 = 120 =
   w_2(\mathbb{Q}(\sqrt{5}))$): $L(-1, \chi_5) = -2/5$ ($\mathrm{den} = 5 \mid 120$ cleared by
   $11^2 - 1$), $\zeta_{\mathbb{Q}(\sqrt{5})}(-1) = 1/30$, and
   $w_2(\mathbb{Q}(\sqrt{5})) |\zeta_{\mathbb{Q}(\sqrt{5})}(-1)| = 4$;
4. On $f(X) = X - 30$ at $u = 6$ ($\ell = 5$), $|\mathbb{Z}[X] / (X - 30, X - 35)| = 5$
   (`\label{thm:csk-bto-ground}`). -/
theorem ground_stickelberger_zeta_and_coinvariants :
    (dirichletLNegOne 1 (fun _ ↦ 1) = -1 / 12 ∧
      (twistOrderValue ratTwistTower : ℚ) * |dirichletLNegOne 1 (fun _ ↦ 1)| = 2 ∧
      Nat.card (CoatesSinnottQuotient 1) = 2) ∧
    (dirichletLNegOne 8 quadCharEight = -1 ∧
      quadraticDedekindZetaNegOne 8 quadCharEight = 1 / 12 ∧
      (twistOrderValue realQuadTwoTwistTower : ℚ) *
        |quadraticDedekindZetaNegOne 8 quadCharEight| = 4) ∧
    (dirichletLNegOne 5 quadCharFive = -2 / 5 ∧
      (dirichletLNegOne 5 quadCharFive).den ∣ (11 ^ 2 - 1) ∧
      quadraticDedekindZetaNegOne 5 quadCharFive = 1 / 30 ∧
      (twistOrderValue realQuadFiveTwistTower : ℚ) *
        |quadraticDedekindZetaNegOne 5 quadCharFive| = 4) ∧
    Nat.card (IwasawaModuleCoinvariants (Polynomial.X - Polynomial.C 30) 6) = 5 := by
  have hz1 : dirichletLNegOne 1 (fun _ ↦ 1) = -1 / 12 := by
    rw [(dirichletLNegOne_eq_hurwitz_sum 1 (fun _ ↦ 1)).1, Finset.sum_eq_single (1 : (ZMod 1)ˣ)]
    · rw [one_mul]
      exact ground_eval_conductors_one_three_four.1.2.1
    · intro b _ hb1
      exact absurd (Subsingleton.elim b 1) hb1
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  have hbij8 : (∑ b : (ZMod 8)ˣ,
      quadCharEight b * (fractionalUnitRatio 8 b ^ 2 - fractionalUnitRatio 8 b)) =
      ∑ r ∈ ({1, 3, 5, 7} : Finset ℕ),
        (if r = 1 ∨ r = 7 then (1 : ℚ) else -1) * (((r : ℚ) / 8) ^ 2 - (r : ℚ) / 8) := by
    refine Finset.sum_bij (fun (b : (ZMod 8)ˣ) _ ↦ unitModVal 8 b) ?_ ?_ ?_ ?_
    · intro b _
      obtain ⟨hge1, hlt8, hcop8⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 8) b
      interval_cases unitModVal 8 b
      · simp
      · exfalso; norm_num at hcop8
      · simp
      · exfalso; norm_num at hcop8
      · simp
      · exfalso; norm_num at hcop8
      · simp
    · intro b₁ _ b₂ _ heq
      rw [unitModVal_eq_val, unitModVal_eq_val] at heq
      exact Units.ext (ZMod.val_injective 8 heq)
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨frobUnit 8 1 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 8 3 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 8 5 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 8 7 (by norm_num), Finset.mem_univ _, rfl⟩
    · intro b _
      dsimp only [quadCharEight, quadCharEightInt]
      rw [fractionalUnitRatio_of_ne_zero (by omega : (8 : ℕ) ≠ 0) b]
      split_ifs <;> norm_num
  have hL8 : dirichletLNegOne 8 quadCharEight = -1 := by
    dsimp only [dirichletLNegOne]
    rw [generalizedBernoulliTwo_of_sum_zero quadCharEight_laws.2.2.1, hbij8]
    norm_num
  have hZ8 : quadraticDedekindZetaNegOne 8 quadCharEight = 1 / 12 := by
    dsimp only [quadraticDedekindZetaNegOne]
    rw [hz1, hL8]
    norm_num
  have hbij5 : (∑ b : (ZMod 5)ˣ,
      quadCharFive b * (fractionalUnitRatio 5 b ^ 2 - fractionalUnitRatio 5 b)) =
      ∑ r ∈ ({1, 2, 3, 4} : Finset ℕ),
        (if r = 1 ∨ r = 4 then (1 : ℚ) else -1) * (((r : ℚ) / 5) ^ 2 - (r : ℚ) / 5) := by
    refine Finset.sum_bij (fun (b : (ZMod 5)ˣ) _ ↦ unitModVal 5 b) ?_ ?_ ?_ ?_
    · intro b _
      obtain ⟨hge1, hlt5, _⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 5) b
      interval_cases unitModVal 5 b <;> simp
    · intro b₁ _ b₂ _ heq
      rw [unitModVal_eq_val, unitModVal_eq_val] at heq
      exact Units.ext (ZMod.val_injective 5 heq)
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨frobUnit 5 1 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 5 2 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 5 3 (by norm_num), Finset.mem_univ _, rfl⟩
      · exact ⟨frobUnit 5 4 (by norm_num), Finset.mem_univ _, rfl⟩
    · intro b _
      dsimp only [quadCharFive, quadCharFiveInt]
      rw [fractionalUnitRatio_of_ne_zero (by omega : (5 : ℕ) ≠ 0) b]
      split_ifs <;> norm_num
  have hL5 : dirichletLNegOne 5 quadCharFive = -2 / 5 := by
    dsimp only [dirichletLNegOne]
    rw [generalizedBernoulliTwo_of_sum_zero quadCharFive_laws.2.2.1, hbij5]
    norm_num
  have hden11 : (dirichletLNegOne 5 quadCharFive).den ∣ (11 ^ 2 - 1) := by
    have hd := (coates_sinnott_twisted_dirichletLNegOne_int (N := 5) (a := 11) (by omega)
      (by norm_num) (Or.inr (by norm_num)) quadCharFive_laws.1 quadCharFive_laws.2.2.2).2
    have hv11 : quadCharFiveInt (frobUnit 5 11 (by norm_num)) = 1 := by
      have hv : unitModVal 5 (frobUnit 5 11 (by norm_num)) = 1 := rfl
      simp [quadCharFiveInt, hv]
    rw [hv11] at hd
    exact hd
  have hZ5 : quadraticDedekindZetaNegOne 5 quadCharFive = 1 / 30 := by
    dsimp only [quadraticDedekindZetaNegOne]
    rw [hz1, hL5]
    norm_num
  obtain ⟨hw24, hw48, hw120⟩ := twistOrderValue_ground_values
  have hev5 : charPolyTwistEval (Polynomial.X - Polynomial.C 30) 6 = 5 := by
    dsimp only [charPolyTwistEval, iwasawaTwistArg]
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  have hcoinv5 : Nat.card (IwasawaModuleCoinvariants (Polynomial.X - Polynomial.C 30) 6) = 5 := by
    rw [(natCard_iwasawaModuleCoinvariants (by rw [hev5]; omega)).1, hev5]
    rfl
  refine ⟨⟨hz1, by rw [hw24, hz1]; norm_num, coatesSinnottQuotient_one_card_eq_two.2⟩,
    ⟨hL8, hZ8, by rw [hw48, hZ8]; norm_num⟩,
    ⟨hL5, hden11, hZ5, by rw [hw120, hZ5]; norm_num⟩, hcoinv5⟩

/-! ### 5. Imaginary-Quadratic & Iwasawa Sharpness Counterexamples -/

/-- Odd quadratic character $\chi_{-4}$ of $\mathbb{Q}(i)$ on $(\mathbb{Z}/4\mathbb{Z})^\times$
(`1 ↦ 1, 3 ↦ -1`) (`\label{def:csk-bto-sharpness}`). -/
@[expose] def imagQuadCharFour (b : (ZMod 4)ˣ) : ℚ :=
  if unitModVal 4 b = 1 then 1 else -1

/-- **Sharpness Counterexample 1 (Imaginary Quadratic Odd Character Vanishing
$\zeta_{\mathbb{Q}(i)}(-1) = 0$)**:
for $F = \mathbb{Q}(i)$, $\chi_{-4}$ is odd, forcing $L(-1, \chi_{-4}) = 0$ and
$\zeta_{\mathbb{Q}(i)}(-1) = 0$ (`\label{thm:csk-bto-sharpness}`). -/
theorem imaginary_quadratic_gaussian_zeta_zero_sharpness :
    (∀ b : (ZMod 4)ˣ, imagQuadCharFour (-b) = -imagQuadCharFour b) ∧
      dirichletLNegOne 4 imagQuadCharFour = 0 ∧
      quadraticDedekindZetaNegOne 4 imagQuadCharFour = 0 := by
  have hodd : ∀ b : (ZMod 4)ˣ, imagQuadCharFour (-b) = -imagQuadCharFour b := fun b ↦ by
    obtain ⟨hge1, hlt4, hcop4⟩ := unitModVal_bounds_and_coprime (by omega : 2 ≤ 4) b
    dsimp only [imagQuadCharFour]
    rw [unitModVal_neg (by omega : 2 ≤ 4) b]
    interval_cases unitModVal 4 b
    · norm_num
    · exfalso; norm_num at hcop4
    · norm_num
  have hL0 : dirichletLNegOne 4 imagQuadCharFour = 0 :=
    (dirichletLNegOne_eq_zero_of_odd (by omega) hodd).2
  have hZ0 : quadraticDedekindZetaNegOne 4 imagQuadCharFour = 0 := by
    dsimp only [quadraticDedekindZetaNegOne]
    rw [hL0, mul_zero]
  exact ⟨hodd, hL0, hZ0⟩

/-- **Sharpness Counterexample 2 (Dyadic $\ell = 2$ Failure of $\ell \parallel (u^2 - 1)$ and
Untwisted $T = 0$ Degeneracy)** (`\label{thm:csk-bto-sharpness}`). -/
theorem dyadic_two_twist_and_untwisted_eval_sharpness :
    ((2 : ℤ) ∣ ((3 : ℤ) - 1) ∧
      ¬ ((2 : ℤ) ^ 2 ∣ ((3 : ℤ) - 1)) ∧
      (2 : ℤ) ^ 2 ∣ iwasawaTwistArg 3) ∧
    ((Polynomial.X : Polynomial ℤ).eval 0 = 0 ∧
      charPolyTwistEval Polynomial.X 6 = 35) := by
  have hd2 : (2 : ℤ) ∣ ((3 : ℤ) - 1) := ⟨1, by norm_num⟩
  have hnd4 : ¬ ((2 : ℤ) ^ 2 ∣ ((3 : ℤ) - 1)) := by norm_num
  have hd4 : (2 : ℤ) ^ 2 ∣ iwasawaTwistArg 3 := ⟨2, by norm_num [iwasawaTwistArg]⟩
  have hev35 : charPolyTwistEval Polynomial.X 6 = 35 := by
    dsimp only [charPolyTwistEval, iwasawaTwistArg]
    rw [Polynomial.eval_X]
    norm_num
  exact ⟨⟨hd2, hnd4, hd4⟩, ⟨Polynomial.eval_X, hev35⟩⟩

end PaperLib.NumberTheory.Iwasawa.CoatesSinnottK2.BirchTateOrder
