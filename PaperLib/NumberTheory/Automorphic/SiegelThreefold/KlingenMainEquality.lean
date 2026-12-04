/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerSinnott
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFittingChar
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGreenbergBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenIwasawaDescent
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPseudoNull
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenSubextTransfer
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.HalfSystemJump

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Rubin–Mazur–Wiles Odd-Character Iwasawa Main Conjecture Equality

Formalizes the Rubin–Mazur–Wiles odd-character Iwasawa Main Conjecture equality theorem over the
Iwasawa algebra $\Lambda_{\mathcal{O}} = \mathcal{O}\llbracket X \rrbracket$ of an unramified
finite discrete valuation ring extension $\mathcal{O}$ of $\mathbb{Z}_\ell$, proved strictly from
standard Lean axioms:

1. **Rubin–Mazur–Wiles Odd-Character Equality Theorem**:
   combines Euler-system upper divisibility $(L_p(X, \psi)) \le
   \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_{\infty,\psi})$ across all odd characters $\psi \in
   S_{\mathrm{odd}}$ with the Ferrero–Washington vanishing $\mu(L_p(X, \psi)) = 0$ and the
   Sinnott / analytic class-number sum-$\lambda$ equality
   $\sum_{\psi \in S_{\mathrm{odd}}} \lambda(X_{\infty,\psi}) =
   \sum_{\psi \in S_{\mathrm{odd}}} \lambda(L_p(X, \psi))$ to deduce simultaneously for EVERY
   $\psi \in S_{\mathrm{odd}}$:
   $$\mu(X_{\infty,\psi}) = 0, \qquad \lambda(X_{\infty,\psi}) = \lambda(L_p(X, \psi)), \qquad
     \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_{\infty,\psi}) = (L_p(X, \psi)),$$
   with unit-multiple Weierstrass distinguished polynomial identification
   $L_p(X, \psi) = u_\psi \cdot \mathrm{charPoly}_{\mathcal{O}}(X_{\infty,\psi})$, exact Fitting
   equality $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(X_{\infty,\psi}) = (L_p(X, \psi))$ whenever
   $\mathrm{pd}_{\Lambda_{\mathcal{O}}}(X_{\infty,\psi}) \le 1$, and equivalent asymptotic
   coinvariant growth and total product-ideal formulations.
2. **Ferrero–Washington (`DigitMuVanishing`) and Subextension Transfer Synthesis**:
   connects directly to `Iwasawa.DigitMuVanishing.primeConductorStickelbergerSeries` and
   `compositeUnregStickelbergerSeries` (supplying $\mu = 0$ unconditionally without assuming it)
   and to `KlingenSubextTransfer` (descending exact odd-character Main Conjecture equality and
   $\mathrm{Fitt}_0 = (L_p)$ along prime-to-$\ell$ quotients $G_{\mathrm{big}} \twoheadrightarrow
   G$).
3. **Concrete Zero-Hypothesis Ground Evaluations at $\ell = 11$ and $\ell = 19$**:
   verifies unconditional Ferrero–Washington $\mu = 0$ and Main Conjecture equality on the genuine
   Stickelberger series over $\mathbb{Z}_{11}\llbracket X \rrbracket$ and
   $\mathbb{Z}_{19}\llbracket X \rrbracket$, together with explicit two-character odd families
   over the unramified quadratic DVRs $\mathbb{Z}_{11}[i]\llbracket X \rrbracket$ and
   $\mathbb{Z}_{19}[i]\llbracket X \rrbracket$ (sum-$\lambda = 3$, exact $\mathrm{Fitt}_0 =
   \mathrm{char} = (L_\psi)$ for both characters, and regular even-twist checks at $m = 2, 4$).
4. **Sharpness Counterexamples ($\mu > 0$ Failure and Omitted-Character Failure)**:
   proves that Main Conjecture equality fails strictly when $\mu(L_{\psi_0}) > 0$ (even under
   full upper divisibility, $\mu(X_\psi) = 0$, pseudo-null-freeness, and exact sum-$\lambda$
   equality) and when a single character is omitted from the sum-$\lambda$ or upper-divisibility
   hypotheses (even when $\mu = 0$ holds universally).

## References

* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math.
  **76** (1984), no. 2, 179–330.
* K. Rubin, *The "main conjectures" of Iwasawa theory for imaginary quadratic fields*, Invent.
  Math. **103** (1991), 25–68; *Euler Systems*, Ann. of Math. Stud. **147**, Princeton, 2000.
* W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*,
  Ann. of Math. (2) **108** (1978), 107–134.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  493–540.
-/

public section

noncomputable section

open CategoryTheory IsDiscreteValuationRing IsLocalRing PowerSeries Submodule
open Iwasawa.DigitMuVanishing TauCeti.Iwasawa
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Rubin–Mazur–Wiles Odd-Character Main Conjecture Equality Theorem -/

section RubinMazurWilesEquality

private lemma mainEq_forall_eq_of_forall_le_of_sum_eq_nat {ι : Type*} {S : Finset ι}
    {v w : ι → ℕ} (hle : ∀ i ∈ S, v i ≤ w i) (hsum : ∑ i ∈ S, v i = ∑ i ∈ S, w i) :
    ∀ i ∈ S, v i = w i :=
  (Finset.sum_eq_sum_iff_of_le hle).mp hsum

private lemma mainEq_quadratic_lt_two_pow : ∀ n : ℕ, n * n < 2 ^ (n + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by
    have ih := mainEq_quadratic_lt_two_pow (n + 3)
    have hstep : (n + 4) * (n + 4) < 2 * ((n + 3) * (n + 3)) := by nlinarith
    have hpow : 2 ^ (n + 4 + 2) = 2 * 2 ^ (n + 3 + 2) := by
      rw [show n + 4 + 2 = (n + 3 + 2) + 1 by omega, pow_succ']
    omega

private lemma mainEq_eq_of_inf_pow_mul_add {p : ℕ} (hp : 2 ≤ p)
    {μ₁ μ₂ l₁ l₂ ν₁ ν₂ : ℤ}
    (h : ∀ N : ℕ, ∃ n ≥ N,
      μ₁ * (p : ℤ) ^ n + l₁ * (n : ℤ) + ν₁ = μ₂ * (p : ℤ) ^ n + l₂ * (n : ℤ) + ν₂) :
    μ₁ = μ₂ ∧ l₁ = l₂ ∧ ν₁ = ν₂ := by
  have hμ : μ₁ = μ₂ := by
    by_contra hne
    have habs_μ : (1 : ℤ) ≤ |μ₁ - μ₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
    let B : ℕ := (l₁ - l₂).natAbs + (ν₁ - ν₂).natAbs + 4
    obtain ⟨n, hnB, heq_n⟩ := h (4 * B)
    have hlin : (μ₁ - μ₂) * (p : ℤ) ^ n = -((l₁ - l₂) * (n : ℤ) + (ν₁ - ν₂)) := by
      linear_combination heq_n
    have hp_ge2 : (2 : ℤ) ^ n ≤ (p : ℤ) ^ n :=
      pow_le_pow_left₀ (by decide) (Nat.ofNat_le_cast.mpr hp) n
    have hquad_nat : (n - 2) * (n - 2) < 2 ^ n := by
      have hq := mainEq_quadratic_lt_two_pow (n - 2)
      have hn2 : n - 2 + 2 = n := by omega
      rwa [hn2] at hq
    have hBn_nat : B * n + B < 2 ^ n := by
      set m : ℕ := n - 2
      have hm : n = m + 2 := by omega
      have hB_ge : 4 ≤ B := by omega
      have hm3 : 3 * B + 2 ≤ m := by omega
      have h1 : B * (m + 2) + B ≤ m * m := by nlinarith [hm3, hB_ge]
      rw [← hm] at h1
      exact lt_of_le_of_lt h1 hquad_nat
    have hBn_int : (B : ℤ) * (n : ℤ) + (B : ℤ) < (p : ℤ) ^ n := by
      have hcast : ((B * n + B : ℕ) : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hBn_nat
      push_cast at hcast
      exact lt_of_lt_of_le hcast hp_ge2
    have hl_abs : |l₁ - l₂| ≤ (B : ℤ) := by
      have hle : (l₁ - l₂).natAbs ≤ B := by omega
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle
    have hν_abs : |ν₁ - ν₂| ≤ (B : ℤ) := by
      have hle : (ν₁ - ν₂).natAbs ≤ B := by omega
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle
    have hn_abs : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Nat.cast_nonneg n)
    have hrhs_bound : |((l₁ - l₂) * (n : ℤ) + (ν₁ - ν₂))| ≤ (B : ℤ) * (n : ℤ) + (B : ℤ) := by
      calc |((l₁ - l₂) * (n : ℤ) + (ν₁ - ν₂))|
        _ ≤ |(l₁ - l₂) * (n : ℤ)| + |ν₁ - ν₂| := abs_add_le _ _
        _ = |l₁ - l₂| * |(n : ℤ)| + |ν₁ - ν₂| := by rw [abs_mul]
        _ = |l₁ - l₂| * (n : ℤ) + |ν₁ - ν₂| := by rw [hn_abs]
        _ ≤ (B : ℤ) * (n : ℤ) + (B : ℤ) :=
          add_le_add (mul_le_mul_of_nonneg_right hl_abs (Nat.cast_nonneg n)) hν_abs
    have hlhs_bound : (p : ℤ) ^ n ≤ |(μ₁ - μ₂) * (p : ℤ) ^ n| := by
      have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ n := pow_nonneg (by omega) n
      rw [abs_mul, abs_of_nonneg hp_nonneg]
      exact le_mul_of_one_le_left hp_nonneg habs_μ
    have heq_abs : |(μ₁ - μ₂) * (p : ℤ) ^ n| = |(l₁ - l₂) * (n : ℤ) + (ν₁ - ν₂)| := by
      rw [hlin, abs_neg]
    linarith [hBn_int, hrhs_bound, hlhs_bound, heq_abs]
  subst hμ
  obtain ⟨n₁, _, h₁⟩ := h 0
  obtain ⟨n₂, hn₂, h₂⟩ := h (n₁ + 1)
  have hdiff : (l₁ - l₂) * ((n₂ : ℤ) - (n₁ : ℤ)) = 0 := by linear_combination h₂ - h₁
  have hsub_ne : (n₂ : ℤ) - (n₁ : ℤ) ≠ 0 := by omega
  have hl : l₁ = l₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsub_ne)
  subst hl
  exact ⟨rfl, rfl, by linear_combination h₁⟩

private lemma mainEq_forall_span_eq_of_prod_eq {ι R : Type*} [CommRing R] [IsDomain R]
    {S : Finset ι} {f G : ι → R}
    (hle : ∀ i ∈ S, Ideal.span {G i} ≤ Ideal.span {f i}) (hG : ∀ i ∈ S, G i ≠ 0)
    (hprod : (∏ i ∈ S, Ideal.span {f i}) = ∏ i ∈ S, Ideal.span {G i}) :
    ∀ i ∈ S, Ideal.span {f i} = Ideal.span {G i} := by
  classical
  have hspan_prod : ∀ h : ι → R, (∏ i ∈ S, Ideal.span {h i}) = Ideal.span {∏ i ∈ S, h i} := by
    intro h
    refine Finset.induction_on S ?_ ?_
    · rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.span_singleton_one]
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Ideal.span_singleton_mul_span_singleton]
  rw [hspan_prod f, hspan_prod G] at hprod
  have hassoc_prod : Associated (∏ i ∈ S, f i) (∏ i ∈ S, G i) :=
    Ideal.span_singleton_eq_span_singleton.mp hprod
  have hex : ∀ i : ι, ∃ q : R, i ∈ S → G i = f i * q := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨q, hq⟩ := Ideal.span_singleton_le_span_singleton.mp (hle i hi)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨1, fun h ↦ False.elim (hi h)⟩
  choose q hq using hex
  have hf_ne : ∀ j ∈ S, f j ≠ 0 := fun j hj ↦ by
    have hGj : G j ≠ 0 := hG j hj
    rw [hq j hj] at hGj
    exact left_ne_zero_of_mul hGj
  have hprod_f_ne : (∏ j ∈ S, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf_ne
  have hprod_eq : (∏ j ∈ S, G j) = (∏ j ∈ S, f j) * (∏ j ∈ S, q j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ hq j hj
  rw [hprod_eq] at hassoc_prod
  have hunit_prod : IsUnit (∏ j ∈ S, q j) :=
    isUnit_of_associated_mul hassoc_prod.symm hprod_f_ne
  intro i hi
  have hsplit : (∏ j ∈ S, q j) = q i * ∏ j ∈ S.erase i, q j :=
    (Finset.mul_prod_erase S q hi).symm
  rw [hsplit] at hunit_prod
  have hqi : IsUnit (q i) := isUnit_of_mul_isUnit_left hunit_prod
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (by rw [hq i hi]; exact associated_mul_unit_right (f i) (q i) hqi)

/-- **Rubin–Mazur–Wiles Odd-Character Iwasawa Main Conjecture Equality Theorem**:
let $\mathcal{O}$ be an unramified finite discrete valuation ring extension of $\mathbb{Z}_\ell$,
$\Lambda_{\mathcal{O}} = \mathcal{O}\llbracket X \rrbracket$, and $S_{\mathrm{odd}}$ a finite set
of odd characters. Suppose that for every $\psi \in S_{\mathrm{odd}}$, $X_\psi$ is a finitely
generated torsion $\Lambda_{\mathcal{O}}$-module and $L_\psi \in \Lambda_{\mathcal{O}}$
($L_\psi \neq 0$) satisfies:
1. **Euler-system upper divisibility**:
   $(L_\psi) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi)$;
2. **Ferrero–Washington $\mu = 0$**: $\mathrm{seriesMu}_{\mathcal{O}}(L_\psi) = 0$;
3. **Sinnott / analytic class-number sum-$\lambda$ equality**:
   $\sum_{\psi \in S_{\mathrm{odd}}} \lambda_{\mathcal{O}}(X_\psi) =
   \sum_{\psi \in S_{\mathrm{odd}}} \mathrm{seriesLambda}_{\mathcal{O}}(L_\psi)$.

Then simultaneously for EVERY $\psi \in S_{\mathrm{odd}}$:
* $\mu_{\mathcal{O}}(X_\psi) = 0$;
* $\lambda_{\mathcal{O}}(X_\psi) = \mathrm{seriesLambda}_{\mathcal{O}}(L_\psi)$;
* $\mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi) = (L_\psi)$;
* there exists a unit $u_\psi \in \Lambda_{\mathcal{O}}^\times$ such that
  $L_\psi = u_\psi \cdot \mathrm{charPoly}_{\mathcal{O}}(X_\psi)$. -/
theorem mainEq_oddChar_charIdeal_equality {ι : Type*} {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {S_odd : Finset ι} {X : ι → Type u}
    [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module 𝒪⟦X⟧ (X ψ)] [∀ ψ, Module.Finite 𝒪⟦X⟧ (X ψ)]
    (hX_tors : ∀ ψ ∈ S_odd, Module.IsTorsion 𝒪⟦X⟧ (X ψ))
    {L : ι → 𝒪⟦X⟧} (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hdiv : ∀ ψ ∈ S_odd, Ideal.span {L ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ))
    (hmu0 : ∀ ψ ∈ S_odd, TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) = 0)
    (hsum_lam : (∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ)) =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ)) :
    ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) = 0 ∧
        TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) = TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} ∧
        ∃ u : 𝒪⟦X⟧ˣ, L ψ = (u : 𝒪⟦X⟧) * (TauCeti.Iwasawa.charPoly 𝒪 (X ψ) : 𝒪⟦X⟧) := by
  have hlam_le : ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) ≤ TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) :=
    fun ψ hψ ↦ (fittChar_divisibility_weierstrass_rigidity hunr (hX_tors ψ hψ) (hL_ne ψ hψ)
      (hdiv ψ hψ)).2.1
  have hlam_eq : ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) = TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) :=
    mainEq_forall_eq_of_forall_le_of_sum_eq_nat hlam_le hsum_lam
  intro ψ hψ
  obtain ⟨-, -, -, hmu_and_iff⟩ := fittChar_divisibility_weierstrass_rigidity hunr
    (hX_tors ψ hψ) (hL_ne ψ hψ) (hdiv ψ hψ)
  obtain ⟨hX_mu0, hchar_iff⟩ := hmu_and_iff (hmu0 ψ hψ)
  have hchar_eq : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} :=
    hchar_iff.mpr (hlam_eq ψ hψ)
  have hchar_poly : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) =
      Ideal.span {(TauCeti.Iwasawa.charPoly 𝒪 (X ψ) : 𝒪⟦X⟧)} :=
    (fittChar_charIdeal_weierstrass_canonical hunr (hX_tors ψ hψ)).2.2.2.2.2 hX_mu0
  have hassoc : Associated (TauCeti.Iwasawa.charPoly 𝒪 (X ψ) : 𝒪⟦X⟧) (L ψ) :=
    Ideal.span_singleton_eq_span_singleton.mp (hchar_poly.symm.trans hchar_eq)
  obtain ⟨u, hu⟩ := hassoc
  exact ⟨hX_mu0, hlam_eq ψ hψ, hchar_eq, u, by rw [← hu, mul_comm]⟩

/-- **Fitting–Characteristic Main Conjecture Equality Upgrade ($\mathrm{pd} \le 1$)**:
under the hypotheses of `mainEq_oddChar_charIdeal_equality`, if each odd-character eigenspace
$X_\psi$ has projective dimension $\le 1$ (equivalently is pseudo-null-free / contains no
nontrivial finite $\Lambda_{\mathcal{O}}$-submodule), then simultaneously for EVERY
$\psi \in S_{\mathrm{odd}}$:
$$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(X_\psi) =
  \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi) = (L_\psi) =
  (\mathrm{charPoly}_{\mathcal{O}}(X_\psi)).$$ -/
theorem mainEq_oddChar_fitting_and_char_equality {ι : Type*} {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {S_odd : Finset ι} {X : ι → Type u}
    [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module 𝒪⟦X⟧ (X ψ)] [∀ ψ, Module.Finite 𝒪⟦X⟧ (X ψ)]
    (hX_tors : ∀ ψ ∈ S_odd, Module.IsTorsion 𝒪⟦X⟧ (X ψ))
    (hX_pd : ∀ ψ ∈ S_odd, HasProjectiveDimensionLE (ModuleCat.of 𝒪⟦X⟧ (X ψ)) 1)
    {L : ι → 𝒪⟦X⟧} (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hdiv : ∀ ψ ∈ S_odd, Ideal.span {L ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ))
    (hmu0 : ∀ ψ ∈ S_odd, TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) = 0)
    (hsum_lam : (∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ)) =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ)) :
    ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) = 0 ∧
        TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) = TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) ∧
        TauCeti.fittingIdeal 𝒪⟦X⟧ (X ψ) 0 = Ideal.span {L ψ} ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} ∧
        TauCeti.fittingIdeal 𝒪⟦X⟧ (X ψ) 0 =
          Ideal.span {(TauCeti.Iwasawa.charPoly 𝒪 (X ψ) : 𝒪⟦X⟧)} := by
  have hmain := mainEq_oddChar_charIdeal_equality hunr hX_tors hL_ne hdiv hmu0 hsum_lam
  intro ψ hψ
  obtain ⟨hX_mu0, hlam, hchar, -⟩ := hmain ψ hψ
  have hfit_eq : TauCeti.fittingIdeal 𝒪⟦X⟧ (X ψ) 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) :=
    (fittChar_fitting_eq_char_of_pd_le_one (hX_tors ψ hψ) (hX_pd ψ hψ)).1
  have hchar_poly : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) =
      Ideal.span {(TauCeti.Iwasawa.charPoly 𝒪 (X ψ) : 𝒪⟦X⟧)} :=
    (fittChar_charIdeal_weierstrass_canonical hunr (hX_tors ψ hψ)).2.2.2.2.2 hX_mu0
  exact ⟨hX_mu0, hlam, hfit_eq.trans hchar, hchar, hfit_eq.trans hchar_poly⟩

/-- **Asymptotic Class-Number Growth Form over Unramified Finite DVR Extensions**:
for any unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$ with positive scaling
factors $f_{\mathrm{deg}}, e_{\mathrm{ram}} > 0$ (e.g. residue degree and ramification index), if
finite-level $\ell$-adic class-number / coinvariant valuations $v_X(\psi, n)$ and $v_L(\psi, n)$
obey Iwasawa's asymptotic formula
$v_X(\psi, n) = f_{\mathrm{deg}} \mu(X_\psi) \ell^n + f_{\mathrm{deg}} e_{\mathrm{ram}}
\lambda(X_\psi) n + \nu_1(\psi)$ and
$v_L(\psi, n) = f_{\mathrm{deg}} \mathrm{seriesMu}(L_\psi) \ell^n + f_{\mathrm{deg}}
e_{\mathrm{ram}} \mathrm{seriesLambda}(L_\psi) n + \nu_2(\psi)$
for all $n \ge N_0$, the minus-part sums agree up to a constant shift $\Delta\nu \in \mathbb{Z}$ at
infinitely many levels $n$, and $(L_\psi) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi)$
holds for every $\psi \in S_{\mathrm{odd}}$, then simultaneously for EVERY $\psi \in
S_{\mathrm{odd}}$:
$\mu(X_\psi) = \mathrm{seriesMu}(L_\psi)$,
$\lambda(X_\psi) = \mathrm{seriesLambda}(L_\psi)$, and
$\mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi) = (L_\psi)$. -/
theorem mainEq_oddChar_equality_of_asymptotic_classNumber {ι : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {S_odd : Finset ι} {X : ι → Type u}
    [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module 𝒪⟦X⟧ (X ψ)]
    (hX_tors : ∀ ψ ∈ S_odd, Module.IsTorsion 𝒪⟦X⟧ (X ψ))
    {L : ι → 𝒪⟦X⟧} (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hdiv : ∀ ψ ∈ S_odd, Ideal.span {L ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ))
    {fDeg eRam : ℕ} (hf_pos : 0 < fDeg) (he_pos : 0 < eRam)
    {vX vL : ι → ℕ → ℤ} {N₀ : ℕ} {ν₁ ν₂ : ι → ℤ} {Δν : ℤ}
    (hgrowX : ∀ ψ ∈ S_odd, ∀ n ≥ N₀,
      vX ψ n = (fDeg : ℤ) * (TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) : ℤ) * (ℓ : ℤ) ^ n +
        (fDeg : ℤ) * (eRam : ℤ) * (TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) : ℤ) * (n : ℤ) + ν₁ ψ)
    (hgrowL : ∀ ψ ∈ S_odd, ∀ n ≥ N₀,
      vL ψ n = (fDeg : ℤ) * (TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) : ℤ) * (ℓ : ℤ) ^ n +
        (fDeg : ℤ) * (eRam : ℤ) * (TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) : ℤ) * (n : ℤ) + ν₂ ψ)
    (hasymp : ∀ N : ℕ, ∃ n ≥ N, (∑ ψ ∈ S_odd, vX ψ n) = (∑ ψ ∈ S_odd, vL ψ n) + Δν) :
    ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) = TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) ∧
        TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) = TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} := by
  have hlin : ∀ N : ℕ, ∃ n ≥ N,
      ((fDeg : ℤ) * ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) : ℤ)) * (ℓ : ℤ) ^ n +
        ((fDeg : ℤ) * (eRam : ℤ) * ∑ ψ ∈ S_odd,
            (TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) : ℤ)) * (n : ℤ) + (∑ ψ ∈ S_odd, ν₁ ψ) =
      ((fDeg : ℤ) * ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) : ℤ)) * (ℓ : ℤ) ^ n +
        ((fDeg : ℤ) * (eRam : ℤ) * ∑ ψ ∈ S_odd,
            (TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) : ℤ)) * (n : ℤ) +
          ((∑ ψ ∈ S_odd, ν₂ ψ) + Δν) := fun N ↦ by
    obtain ⟨n, hn_max, heq_n⟩ := hasymp (max N N₀)
    have hnN : N ≤ n := (le_max_left N N₀).trans hn_max
    have hn0 : N₀ ≤ n := (le_max_right N N₀).trans hn_max
    refine ⟨n, hnN, ?_⟩
    have hlhs : (∑ ψ ∈ S_odd, vX ψ n) =
        ((fDeg : ℤ) * ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) : ℤ)) * (ℓ : ℤ) ^ n +
          ((fDeg : ℤ) * (eRam : ℤ) * ∑ ψ ∈ S_odd,
              (TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) : ℤ)) * (n : ℤ) +
            (∑ ψ ∈ S_odd, ν₁ ψ) := by
      have hcongr : (∑ ψ ∈ S_odd, vX ψ n) =
          ∑ ψ ∈ S_odd, ((fDeg : ℤ) * (TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) : ℤ) * (ℓ : ℤ) ^ n +
            (fDeg : ℤ) * (eRam : ℤ) *
              (TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) : ℤ) * (n : ℤ) + ν₁ ψ) :=
        Finset.sum_congr rfl fun ψ hψ ↦ hgrowX ψ hψ n hn0
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrhs : (∑ ψ ∈ S_odd, vL ψ n) =
        ((fDeg : ℤ) * ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) : ℤ)) * (ℓ : ℤ) ^ n +
          ((fDeg : ℤ) * (eRam : ℤ) * ∑ ψ ∈ S_odd,
              (TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) : ℤ)) * (n : ℤ) +
            (∑ ψ ∈ S_odd, ν₂ ψ) := by
      have hcongr : (∑ ψ ∈ S_odd, vL ψ n) =
          ∑ ψ ∈ S_odd, ((fDeg : ℤ) * (TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) : ℤ) * (ℓ : ℤ) ^ n +
            (fDeg : ℤ) * (eRam : ℤ) *
              (TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) : ℤ) * (n : ℤ) + ν₂ ψ) :=
        Finset.sum_congr rfl fun ψ hψ ↦ hgrowL ψ hψ n hn0
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, hrhs] at heq_n
    linear_combination heq_n
  obtain ⟨hμ_scaled, hlam_scaled, _⟩ :=
    mainEq_eq_of_inf_pow_mul_add (Fact.out : ℓ.Prime).two_le hlin
  have hf_ne_z : (fDeg : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hfe_ne_z : (fDeg : ℤ) * (eRam : ℤ) ≠ 0 :=
    mul_ne_zero hf_ne_z (Nat.cast_ne_zero.mpr he_pos.ne')
  have hμ_sum_z : ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) : ℤ) =
      ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) : ℤ) :=
    mul_left_cancel₀ hf_ne_z hμ_scaled
  have hlam_sum_z : ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) : ℤ) =
      ∑ ψ ∈ S_odd, (TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) : ℤ) :=
    mul_left_cancel₀ hfe_ne_z hlam_scaled
  have hμ_sum : ∑ ψ ∈ S_odd, TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) := by exact_mod_cast hμ_sum_z
  have hlam_sum : ∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) := by exact_mod_cast hlam_sum_z
  have hbounds : ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) ≤ TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) ∧
      TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ) ≤ TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) :=
    fun ψ hψ ↦ by
      have hr := fittChar_divisibility_weierstrass_rigidity hunr (hX_tors ψ hψ) (hL_ne ψ hψ)
        (hdiv ψ hψ)
      exact ⟨hr.1, hr.2.1⟩
  have hμ_eq_all :=
    mainEq_forall_eq_of_forall_le_of_sum_eq_nat (fun ψ hψ ↦ (hbounds ψ hψ).1) hμ_sum
  have hlam_eq_all :=
    mainEq_forall_eq_of_forall_le_of_sum_eq_nat (fun ψ hψ ↦ (hbounds ψ hψ).2) hlam_sum
  intro ψ hψ
  have hr := fittChar_divisibility_weierstrass_rigidity hunr (hX_tors ψ hψ) (hL_ne ψ hψ)
    (hdiv ψ hψ)
  exact ⟨hμ_eq_all ψ hψ, hlam_eq_all ψ hψ,
    hr.2.2.1.mpr ⟨hμ_eq_all ψ hψ, hlam_eq_all ψ hψ⟩⟩

/-- **Product-Ideal Form of Odd-Character Main Conjecture Equality**:
if $(L_\psi) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi)$ for all $\psi \in S_{\mathrm{odd}}$
($L_\psi \neq 0$) and the total minus-part characteristic ideal product equals
$\prod_{\psi \in S_{\mathrm{odd}}} (L_\psi)$, then simultaneously for every $\psi \in
S_{\mathrm{odd}}$, $\mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi) = (L_\psi)$ (and
$\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(X_\psi) = (L_\psi)$ whenever $\mathrm{pd} \le 1$). -/
theorem mainEq_oddChar_equality_of_product_ideal {ι : Type*} {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {S_odd : Finset ι} {X : ι → Type u}
    [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module 𝒪⟦X⟧ (X ψ)] [∀ ψ, Module.Finite 𝒪⟦X⟧ (X ψ)]
    {L : ι → 𝒪⟦X⟧} (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hdiv : ∀ ψ ∈ S_odd, Ideal.span {L ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ))
    (hprod : (∏ ψ ∈ S_odd, TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ)) =
      ∏ ψ ∈ S_odd, Ideal.span {L ψ}) :
    ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} ∧
        (Module.IsTorsion 𝒪⟦X⟧ (X ψ) →
          HasProjectiveDimensionLE (ModuleCat.of 𝒪⟦X⟧ (X ψ)) 1 →
          TauCeti.fittingIdeal 𝒪⟦X⟧ (X ψ) 0 = Ideal.span {L ψ}) := by
  let _ : UniqueFactorizationMonoid 𝒪⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hex : ∀ ψ : ι, ∃ f : 𝒪⟦X⟧, TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {f} :=
    fun ψ ↦ by
      obtain ⟨f, hf⟩ :=
        (TauCeti.Iwasawa.charIdeal_isPrincipal (A := 𝒪⟦X⟧) (M := X ψ)).principal
      rw [Ideal.submodule_span_eq] at hf
      exact ⟨f, hf⟩
  choose f hf using hex
  have hle_f : ∀ ψ ∈ S_odd, Ideal.span {L ψ} ≤ Ideal.span {f ψ} := fun ψ hψ ↦ by
    rw [← hf ψ]; exact hdiv ψ hψ
  have hprod_f : (∏ ψ ∈ S_odd, Ideal.span {f ψ}) = ∏ ψ ∈ S_odd, Ideal.span {L ψ} := by
    rw [← hprod]
    exact Finset.prod_congr rfl fun ψ _ ↦ (hf ψ).symm
  have hall_f := mainEq_forall_span_eq_of_prod_eq hle_f hL_ne hprod_f
  have hall : ∀ ψ ∈ S_odd, TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} :=
    fun ψ hψ ↦ (hf ψ).trans (hall_f ψ hψ)
  intro ψ hψ
  refine ⟨hall ψ hψ, fun htors hpd ↦ ?_⟩
  rw [(fittChar_fitting_eq_char_of_pd_le_one htors hpd).1, hall ψ hψ]

end RubinMazurWilesEquality

/-! ### 2. Integration with Ferrero–Washington (`DigitMuVanishing`) & Subextension Transfer -/

section FerreroWashingtonAndSubextIntegration

/-- **Ferrero–Washington Stickelberger Single-Flip Main Conjecture Equality**:
for any odd prime $\ell$, any unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$, and
any finite family of odd prime-conductor Dirichlet characters $\chi_i$ with regularized
Stickelberger power series $L_{\mathrm{FW},i} = F_2(\chi_i, X) \in \Lambda_{\mathcal{O}}$
(`stickelbergerSeries`), whenever a single-flip half-system jump $(u, n_0, n_1, a_0)$ occurs,
the Ferrero–Washington $\mu = 0$ invariant holds unconditionally (`seriesMu = 0` and
$L_{\mathrm{FW},i} \neq 0$), so Euler-system upper divisibility plus Sinnott sum-$\lambda$ equality
immediately yields exact ideal equality $\mathrm{char}_{\Lambda_{\mathcal{O}}}(X_i) =
(L_{\mathrm{FW},i})$ and $\mu(X_i) = 0$ for every character $i \in S_{\mathrm{odd}}$. -/
theorem mainEq_ferreroWashington_stickelberger_equality {ι : Type*} (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {S_odd : Finset ι} (χ : ι → MulChar (ZMod (1 * ℓ)) 𝒪) (hχ_odd : ∀ i, χ i (-1) = -1)
    {n₀ n₁ : ℕ} {u : ℤ_[ℓ]ˣ} {a₀ : (ZMod ℓ)ˣ} (ha₀ : a₀ ∈ halfSystem ℓ)
    (h0 : (2 * ((u * teichmullerPadic ℓ a₀ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr (n₀ + 1)) / ℓ ^ (n₀ + 1) = 0)
    (h1 : (2 * ((u * teichmullerPadic ℓ a₀ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr (n₁ + 1)) / ℓ ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem ℓ, a ≠ a₀ →
      (2 * ((u * teichmullerPadic ℓ a : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr (n₀ + 1)) / ℓ ^ (n₀ + 1) =
        (2 * ((u * teichmullerPadic ℓ a : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).appr (n₁ + 1)) / ℓ ^ (n₁ + 1))
    {X : ι → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module 𝒪⟦X⟧ (X i)]
    [∀ i, Module.Finite 𝒪⟦X⟧ (X i)]
    (hX_tors : ∀ i ∈ S_odd, Module.IsTorsion 𝒪⟦X⟧ (X i)) :
    let _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
      fittChar_unramifiedFiniteDvr_isAdicComplete hunr
    have hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
      rw [show (ℓ : 𝒪) = algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) by rw [map_natCast]]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hunr.not_isUnit
    let L_fw : ι → 𝒪⟦X⟧ := fun i ↦
      stickelbergerSeries hℓ2 hℓ_mem (χ i) (coprime_two_of_ne_two hℓ2)
    (∀ i ∈ S_odd, L_fw i ≠ 0 ∧ TauCeti.Iwasawa.seriesMu 𝒪 (L_fw i) = 0) ∧
      ((∀ i ∈ S_odd, Ideal.span {L_fw i} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X i)) →
        (∑ i ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X i)) =
          (∑ i ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L_fw i)) →
        ∀ i ∈ S_odd,
          TauCeti.Iwasawa.muInvariant 𝒪 (X i) = 0 ∧
            TauCeti.Iwasawa.lambdaInvariant 𝒪 (X i) = TauCeti.Iwasawa.seriesLambda 𝒪 (L_fw i) ∧
            TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X i) = Ideal.span {L_fw i}) := by
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  have hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
    rw [show (ℓ : 𝒪) = algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) by rw [map_natCast]]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hunr.not_isUnit
  dsimp only
  let L_fw : ι → 𝒪⟦X⟧ := fun i ↦
    stickelbergerSeries hℓ2 hℓ_mem (χ i) (coprime_two_of_ne_two hℓ2)
  have hfw : ∀ i ∈ S_odd, L_fw i ≠ 0 ∧ TauCeti.Iwasawa.seriesMu 𝒪 (L_fw i) = 0 := fun i _ ↦ by
    have hmu_ps : (L_fw i).muInvariant = 0 :=
      muInvariant_stickelbergerSeries_eq_zero_of_single_flip hℓ2 hℓ_mem (hχ_odd i) ha₀ h0 h1 hrest
    have hne : L_fw i ≠ 0 := fun hzero ↦ by
      rw [hzero, PowerSeries.muInvariant_zero] at hmu_ps
      exact ENat.top_ne_zero hmu_ps
    have hmu_ser : TauCeti.Iwasawa.seriesMu 𝒪 (L_fw i) = 0 := by
      have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hne
      rw [hmu_ps] at hcoe
      exact Nat.cast_injective hcoe
    exact ⟨hne, hmu_ser⟩
  refine ⟨hfw, fun hdiv hsum_lam ↦ ?_⟩
  have hres := mainEq_oddChar_charIdeal_equality hunr hX_tors (fun i hi ↦ (hfw i hi).1) hdiv
    (fun i hi ↦ (hfw i hi).2) hsum_lam
  exact fun i hi ↦ ⟨(hres i hi).1, (hres i hi).2.1, (hres i hi).2.2.1⟩

/-- **Equivariant Subextension Odd-Character Main Conjecture Equality Theorem**:
combines prime-to-$\ell$ trace-projector splitting and inflation/restriction eigenspace
isomorphisms (`KlingenSubextTransfer`) with the Rubin–Mazur–Wiles equality theorem:
for a surjective homomorphism $\pi : G_{\mathrm{big}} \twoheadrightarrow G$ of finite abelian CM
groups ($|G_{\mathrm{big}}|, 2 \in \mathcal{O}^\times$, $c^2 = 1$, splitting
$\mathrm{card}(G \to^\times \mathcal{O}^\times) = |G|$), a finitely generated torsion
$\Lambda_{\mathcal{O}}[G_{\mathrm{big}}]$-module $X_{\mathrm{big}}$, and $p$-adic $L$-series
$L_\psi \in \Lambda_{\mathcal{O}}$ ($\mathrm{seriesMu}_{\mathcal{O}}(L_\psi) = 0$) satisfying:
1. upper divisibility $(L_\psi) \le \mathrm{char}_{\Lambda_{\mathcal{O}}}((X_{\mathrm{big}})_{\psi
   \circ \pi})$ on the inflated eigenspaces of $X_{\mathrm{big}}$ for every $\psi \in
   S_{\mathrm{odd}}(G)$;
2. total minus-part sum-$\lambda$ equality on $K$-invariants:
   $\lambda_{\mathcal{O}}((X_{\mathrm{big}}^K)^-) = \sum_{\psi \in S_{\mathrm{odd}}}
   \mathrm{seriesLambda}_{\mathcal{O}}(L_\psi)$,

we conclude simultaneously for EVERY odd character $\psi \in S_{\mathrm{odd}}(G)$:
* $\mu_{\mathcal{O}}((X_{\mathrm{big}}^K)_\psi) = \mu_{\mathcal{O}}((X_{\mathrm{big},K})_\psi) =
  \mu_{\mathcal{O}}((X_{\mathrm{big}})_{\psi \circ \pi}) = 0$;
* $\mathrm{char}_{\Lambda_{\mathcal{O}}}((X_{\mathrm{big}}^K)_\psi) =
  \mathrm{char}_{\Lambda_{\mathcal{O}}}((X_{\mathrm{big},K})_\psi) =
  \mathrm{char}_{\Lambda_{\mathcal{O}}}((X_{\mathrm{big}})_{\psi \circ \pi}) = (L_\psi)$;
* and if $X_{\mathrm{big}}$ is pseudo-null-free, exact Fitting equality
  $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}((X_{\mathrm{big}}^K)_\psi) =
  \mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}((X_{\mathrm{big},K})_\psi) = (L_\psi)$. -/
theorem mainEq_subext_equivariant_mainConjecture_equality
    {G_big G : Type*} [CommGroup G_big] [CommGroup G] [Fintype G_big] [Fintype G]
    {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    (π : G_big →* G) (hπ : Function.Surjective π)
    (hGbig : IsUnit (Fintype.card G_big : 𝒪)) (h2 : IsUnit (2 : 𝒪))
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G) {c : G} (hc : c * c = 1)
    (S_odd : Finset (G →* 𝒪ˣ)) (hS_odd : ∀ ψ : G →* 𝒪ˣ, ψ ∈ S_odd ↔ ψ c = -1)
    {X_big : Type u} [AddCommGroup X_big] [Module (MonoidAlgebra 𝒪⟦X⟧ G_big) X_big]
    [Module 𝒪⟦X⟧ X_big] [IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G_big) X_big]
    [Module.Finite 𝒪⟦X⟧ X_big] (hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_big)
    {L : (G →* 𝒪ˣ) → 𝒪⟦X⟧}
    (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hL_mu0 : ∀ ψ ∈ S_odd, TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) = 0)
    (hdiv_big : ∀ ψ ∈ S_odd,
      Ideal.span {L ψ} ≤
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧
          (subextTrEigenspace (O := 𝒪) (galDescentInflateChar π ψ) X_big)) :
    let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      galDescentInvModule π hπ
    let _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      (galDescent_inv_smul_and_tower π hπ).1
    let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      galDescentCoinvModule π hπ
    let _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G)
        (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      (galDescent_coinv_smul_and_tower π hπ).1
    TauCeti.Iwasawa.lambdaInvariant 𝒪
        (subextTrMinusSubmodule (O := 𝒪) c (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) =
      (∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ)) →
    ∀ ψ ∈ S_odd,
      let E_inv := subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)
      let E_coinv := subextTrEigenspace (O := 𝒪) ψ (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big)
      let E_big := subextTrEigenspace (O := 𝒪) (galDescentInflateChar π ψ) X_big
      TauCeti.Iwasawa.muInvariant 𝒪 E_inv = 0 ∧
        TauCeti.Iwasawa.muInvariant 𝒪 E_coinv = 0 ∧
        TauCeti.Iwasawa.muInvariant 𝒪 E_big = 0 ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ E_inv = Ideal.span {L ψ} ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ E_coinv = Ideal.span {L ψ} ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ E_big = Ideal.span {L ψ} ∧
        (TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_big →
          TauCeti.fittingIdeal 𝒪⟦X⟧ E_inv 0 = Ideal.span {L ψ} ∧
            TauCeti.fittingIdeal 𝒪⟦X⟧ E_coinv 0 = Ideal.span {L ψ}) := by
  let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    galDescentInvModule (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ
  have _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    (galDescent_inv_smul_and_tower (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ).1
  let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    galDescentCoinvModule (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ
  have _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G)
      (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    (galDescent_coinv_smul_and_tower (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ).1
  dsimp only
  intro hlam_minus
  let _ : Fintype π.ker := Fintype.ofFinite π.ker
  have hK_and_G : IsUnit (Fintype.card π.ker : 𝒪) ∧ IsUnit (Fintype.card G : 𝒪) := by
    have hcard : Fintype.card G_big = Fintype.card π.ker * Fintype.card G := by
      have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
      have heq : Nat.card (G_big ⧸ π.ker) = Nat.card G :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
      rw [Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        mul_comm] at hq
      exact hq
    have hmul : IsUnit ((Fintype.card π.ker : 𝒪) * (Fintype.card G : 𝒪)) := by
      rw [← Nat.cast_mul, ← hcard]
      exact hGbig
    exact IsUnit.mul_iff.mp hmul
  have hsplit := subextTr_iwasawaInvariants_splitting (O := 𝒪) π hπ hK_and_G.1 hX_tors
  have _ : Module.Finite 𝒪⟦X⟧ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) := hsplit.1
  have htors_inv : Module.IsTorsion 𝒪⟦X⟧ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) := hsplit.2.1
  have hminus := subextTr_minusSubmodule_iwasawaInvariants (O := 𝒪)
    hK_and_G.2 h2 hchars hc S_odd hS_odd htors_inv
  have hsum_lam_inv :
      (∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant 𝒪
        (subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big))) =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ) := by
    rw [← hlam_minus, hminus.2.2.2.1, Finset.univ_eq_attach,
      Finset.sum_attach S_odd (fun ψ ↦
        TauCeti.Iwasawa.lambdaInvariant 𝒪
          (subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)))]
  have _ : ∀ ψ : G →* 𝒪ˣ,
      Module.Finite 𝒪⟦X⟧ (subextTrEigenspace (O := 𝒪) ψ
        (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) :=
    fun _ ↦ Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have htors_eig : ∀ ψ ∈ S_odd,
      Module.IsTorsion 𝒪⟦X⟧ (subextTrEigenspace (O := 𝒪) ψ
        (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) :=
    fun ψ hψ ↦ (hminus.1 ⟨ψ, hψ⟩).2
  have hdiv_inv : ∀ ψ ∈ S_odd,
      Ideal.span {L ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧
        (subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) := by
    intro ψ hψ
    have hinf := subextTr_inflation_restriction_oddEigenspace (O := 𝒪) π hπ hGbig ψ (M := X_big)
    rw [hinf.2.2.1]
    exact hdiv_big ψ hψ
  have hmain := mainEq_oddChar_charIdeal_equality hunr htors_eig hL_ne hdiv_inv hL_mu0 hsum_lam_inv
  have htr := subextTr_mu_zero_and_pseudoNullFree_transfer (O := 𝒪) π hπ hK_and_G.1 hX_tors
  intro ψ hψ
  have hinf := subextTr_inflation_restriction_oddEigenspace (O := 𝒪) π hπ hGbig ψ (M := X_big)
  obtain ⟨hmu_inv, -, hchar_inv, -⟩ := hmain ψ hψ
  have hmu_big : TauCeti.Iwasawa.muInvariant 𝒪
      (subextTrEigenspace (O := 𝒪) (galDescentInflateChar π ψ) X_big) = 0 :=
    hinf.2.2.2.2.2.2.1.symm.trans hmu_inv
  have hmu_coinv : TauCeti.Iwasawa.muInvariant 𝒪
      (subextTrEigenspace (O := 𝒪) ψ (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big)) = 0 :=
    hinf.2.2.2.2.2.2.2.1.trans hmu_big
  have hchar_big : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧
      (subextTrEigenspace (O := 𝒪) (galDescentInflateChar π ψ) X_big) = Ideal.span {L ψ} :=
    hinf.2.2.1.symm.trans hchar_inv
  have hchar_coinv : TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧
      (subextTrEigenspace (O := 𝒪) ψ (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big)) =
        Ideal.span {L ψ} :=
    hinf.2.2.2.1.trans hchar_big
  refine ⟨hmu_inv, hmu_coinv, hmu_big, hchar_inv, hchar_coinv, hchar_big, fun hpnf_big ↦ ?_⟩
  have hpnf_inv : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧
      (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) := (htr.2.2.1 hpnf_big).1
  have hfit_inv_eq : TauCeti.fittingIdeal 𝒪⟦X⟧
      (subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) 0 =
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧
          (subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) :=
    ((hminus.2.2.2.2.2.2 hpnf_inv).2 ⟨ψ, hψ⟩).2
  have hfit_inv : TauCeti.fittingIdeal 𝒪⟦X⟧
      (subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) 0 =
        Ideal.span {L ψ} := hfit_inv_eq.trans hchar_inv
  have hfit_coinv : TauCeti.fittingIdeal 𝒪⟦X⟧
      (subextTrEigenspace (O := 𝒪) ψ (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big)) 0 =
        Ideal.span {L ψ} := by
    rw [hinf.2.2.2.2.2.1, ← hinf.2.2.2.2.1, hfit_inv]
  exact ⟨hfit_inv, hfit_coinv⟩

end FerreroWashingtonAndSubextIntegration

/-! ### 3. Concrete Zero-Hypothesis Ground Evaluations at $\ell = 11$ and $\ell = 19$ -/

section GroundEvaluations

private lemma mainEq_gaussian_twoChar_ground {ℓ : ℕ} [Fact ℓ.Prime] (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) :=
      brumerSinnott_gaussian_isDvr hmod4
    let 𝒪 := BrumerSinnottGaussian ℓ
    let Λ := 𝒪⟦X⟧
    let P₀ : 𝒪[X] := Polynomial.X + Polynomial.C (ℓ : 𝒪)
    let P₁ : 𝒪[X] := Polynomial.X ^ 2 +
      Polynomial.C (⟨0, (ℓ : ℤ_[ℓ])⟩ : 𝒪) * Polynomial.X + Polynomial.C (ℓ : 𝒪)
    let L : Fin 2 → Λ := fun i ↦
      if i = 0 then (1 + PowerSeries.X) * (P₀ : Λ)
      else (1 + PowerSeries.C (ℓ : 𝒪) * PowerSeries.X) * (P₁ : Λ)
    let M : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {if i = 0 then (P₀ : Λ) else (P₁ : Λ)}
    (∀ i : Fin 2,
        TauCeti.Iwasawa.charIdeal Λ (M i) = Ideal.span {L i} ∧
          TauCeti.fittingIdeal Λ (M i) 0 = Ideal.span {L i} ∧
          TauCeti.Iwasawa.muInvariant 𝒪 (M i) = 0 ∧
          TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i) = TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i)) = 3 ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) = 3 := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
  obtain ⟨hfin, _, _, hunr, hcomp, _, _, _⟩ := fittChar_gaussian_complete_unramified_dvr hmod4
  have _ : Module.Finite ℤ_[ℓ] (BrumerSinnottGaussian ℓ) := hfin
  have _ : IsAdicComplete (maximalIdeal (BrumerSinnottGaussian ℓ))
      (BrumerSinnottGaussian ℓ) := hcomp
  let 𝒪 := BrumerSinnottGaussian ℓ
  let Λ := 𝒪⟦X⟧
  let b1 : 𝒪 := ⟨0, (ℓ : ℤ_[ℓ])⟩
  let P₀ : 𝒪[X] := Polynomial.X + Polynomial.C (ℓ : 𝒪)
  let P₁ : 𝒪[X] := Polynomial.X ^ 2 + Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)
  let L : Fin 2 → Λ := fun i ↦
    if i = 0 then (1 + PowerSeries.X) * (P₀ : Λ)
    else (1 + PowerSeries.C (ℓ : 𝒪) * PowerSeries.X) * (P₁ : Λ)
  let M : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {if i = 0 then (P₀ : Λ) else (P₁ : Λ)}
  have hmax : maximalIdeal 𝒪 = Ideal.span {(ℓ : 𝒪)} :=
    (brumerSinnott_gaussian_unramified_and_finite hmod4).1.symm
  have hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
    rw [hmax]; exact Ideal.mem_span_singleton_self _
  have hb1_eq : b1 = (ℓ : 𝒪) * ⟨0, 1⟩ := by
    rw [show (ℓ : 𝒪) = algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) from (map_natCast _ _).symm,
      ← Algebra.smul_def]
    refine QuadraticAlgebra.ext ?_ ?_
    · change (0 : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * 0; ring
    · change (ℓ : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * 1; ring
  have hb1_mem : b1 ∈ maximalIdeal 𝒪 := by
    rw [hb1_eq]; exact Ideal.mul_mem_right _ _ hℓ_mem
  have hP₀_deg : P₀.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have hP₀_dist : P₀.IsDistinguishedAt (maximalIdeal 𝒪) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X_add_C _ }
    rw [hP₀_deg] at hk
    obtain rfl : k = 0 := by omega
    simpa [P₀] using hℓ_mem
  have hP₁_deg : P₁.natDegree = 2 := by
    have hlt : (Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)).natDegree < 2 := by
      have h1 : (Polynomial.C b1 * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      have h2 : (Polynomial.C (ℓ : 𝒪)).natDegree ≤ 1 := by simp
      have hle : (Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
      omega
    have hrewrite : P₁ = Polynomial.X ^ 2 +
        (Polynomial.C b1 * Polynomial.X + Polynomial.C (ℓ : 𝒪)) := add_assoc _ _ _
    rw [hrewrite, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hlt
  have hP₁_monic : P₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP₁_deg]
    dsimp only [P₁]
    simp [Polynomial.coeff_X_pow]
  have hP₁_dist : P₁.IsDistinguishedAt (maximalIdeal 𝒪) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := hP₁_monic }
    rw [hP₁_deg] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · dsimp only [P₁]; simpa [Polynomial.coeff_X_pow] using hℓ_mem
    · dsimp only [P₁]; simpa [Polynomial.coeff_X_pow] using hb1_mem
  have hH₀ : (P₀ : Λ).IsWeierstrassFactorization P₀ 1 := hP₀_dist.isWeierstrassFactorizationAt
  have hH₁ : (P₁ : Λ).IsWeierstrassFactorization P₁ 1 := hP₁_dist.isWeierstrassFactorizationAt
  have hP₀_ne : (P₀ : Λ) ≠ 0 := by
    intro h0
    have hmu := hH₀.muInvariant_eq_zero
    rw [h0, PowerSeries.muInvariant_zero] at hmu
    exact ENat.top_ne_zero hmu
  have hP₁_ne : (P₁ : Λ) ≠ 0 := by
    intro h0
    have hmu := hH₁.muInvariant_eq_zero
    rw [h0, PowerSeries.muInvariant_zero] at hmu
    exact ENat.top_ne_zero hmu
  have hu₀ : IsUnit (1 + PowerSeries.X : Λ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu₁ : IsUnit (1 + PowerSeries.C (ℓ : 𝒪) * PowerSeries.X : Λ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hL_ne : ∀ i ∈ (Finset.univ : Finset (Fin 2)), L i ≠ 0 := fun i _ ↦ by
    fin_cases i
    · exact mul_ne_zero hu₀.ne_zero hP₀_ne
    · exact mul_ne_zero hu₁.ne_zero hP₁_ne
  have hL_mu0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), TauCeti.Iwasawa.seriesMu 𝒪 (L i) = 0 := by
    intro i hi
    have hne := hL_ne i hi
    have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hne
    have hps : (L i).muInvariant = 0 := by
      fin_cases i
      · change ((1 + PowerSeries.X) * (P₀ : Λ)).muInvariant = 0
        rw [PowerSeries.muInvariant_mul, PowerSeries.muInvariant_eq_zero_of_isUnit hu₀,
          hH₀.muInvariant_eq_zero, add_zero]
      · change ((1 + PowerSeries.C (ℓ : 𝒪) * PowerSeries.X) * (P₁ : Λ)).muInvariant = 0
        rw [PowerSeries.muInvariant_mul, PowerSeries.muInvariant_eq_zero_of_isUnit hu₁,
          hH₁.muInvariant_eq_zero, add_zero]
    rw [hps] at hcoe
    exact Nat.cast_injective hcoe
  have hL_lam0 : TauCeti.Iwasawa.seriesLambda 𝒪 (L 0) = 1 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (L 0)]
    change ((1 + PowerSeries.X) * (P₀ : Λ)).lambdaInvariant = 1
    rw [PowerSeries.lambdaInvariant_mul hu₀.ne_zero hP₀_ne,
      PowerSeries.lambdaInvariant_eq_zero_of_isUnit hu₀, zero_add,
      ← hH₀.natDegree_eq_lambdaInvariant, hP₀_deg]
  have hL_lam1 : TauCeti.Iwasawa.seriesLambda 𝒪 (L 1) = 2 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (L 1)]
    change ((1 + PowerSeries.C (ℓ : 𝒪) * PowerSeries.X) * (P₁ : Λ)).lambdaInvariant = 2
    rw [PowerSeries.lambdaInvariant_mul hu₁.ne_zero hP₁_ne,
      PowerSeries.lambdaInvariant_eq_zero_of_isUnit hu₁, zero_add,
      ← hH₁.natDegree_eq_lambdaInvariant, hP₁_deg]
  have hM_lam0 : TauCeti.Iwasawa.lambdaInvariant 𝒪 (M 0) = 1 := by
    change TauCeti.Iwasawa.lambdaInvariant 𝒪 (Λ ⧸ Ideal.span {(P₀ : Λ)}) = 1
    rw [← TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (P₀ : Λ),
      ← hH₀.natDegree_eq_lambdaInvariant, hP₀_deg]
  have hM_lam1 : TauCeti.Iwasawa.lambdaInvariant 𝒪 (M 1) = 2 := by
    change TauCeti.Iwasawa.lambdaInvariant 𝒪 (Λ ⧸ Ideal.span {(P₁ : Λ)}) = 2
    rw [← TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (P₁ : Λ),
      ← hH₁.natDegree_eq_lambdaInvariant, hP₁_deg]
  have hsumM : (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i)) = 3 := by
    rw [Fin.sum_univ_two, hM_lam0, hM_lam1]
  have hsumL : (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) = 3 := by
    rw [Fin.sum_univ_two, hL_lam0, hL_lam1]
  have hM_tors : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Module.IsTorsion Λ (M i) := fun i _ ↦ by
    fin_cases i
    · exact (fittChar_quotient_span_singleton_properties (O := 𝒪) hP₀_ne).1
    · exact (fittChar_quotient_span_singleton_properties (O := 𝒪) hP₁_ne).1
  have hM_pd : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      HasProjectiveDimensionLE (ModuleCat.of Λ (M i)) 1 := fun i _ ↦ by
    fin_cases i
    · exact (fittChar_quotient_span_singleton_properties (O := 𝒪) hP₀_ne).2.2.1
    · exact (fittChar_quotient_span_singleton_properties (O := 𝒪) hP₁_ne).2.2.1
  have hdiv : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (M i) := fun i _ ↦ by
    fin_cases i
    · change Ideal.span {(1 + PowerSeries.X) * (P₀ : Λ)} ≤
        TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(P₀ : Λ)})
      rw [(fittChar_quotient_span_singleton_properties (O := 𝒪) hP₀_ne).2.2.2.2,
        Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_left _ _
    · change Ideal.span {(1 + PowerSeries.C (ℓ : 𝒪) * PowerSeries.X) * (P₁ : Λ)} ≤
        TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(P₁ : Λ)})
      rw [(fittChar_quotient_span_singleton_properties (O := 𝒪) hP₁_ne).2.2.2.2,
        Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_left _ _
  have hmain := mainEq_oddChar_fitting_and_char_equality hunr hM_tors hM_pd hL_ne hdiv hL_mu0
    (hsumM.trans hsumL.symm)
  exact ⟨fun i ↦ let h := hmain i (Finset.mem_univ i); ⟨h.2.2.2.1, h.2.2.1, h.1, h.2.1⟩,
    hsumM, hsumL⟩

/-- **Zero-Hypothesis Ground Evaluation at $\ell = 11$**:
verifies regular even twist $m = 2$, unconditional single-flip Ferrero–Washington $\mu = 0$ on
Stickelberger series (`conductor_five_single_flip_witness`), and exact Rubin–Mazur–Wiles
odd-character equality $\mathrm{Fitt}_0 = \mathrm{char} = (L_\psi)$ across a nontrivial
two-character odd family (sum-$\lambda = 1 + 2 = 3$) over the unramified quadratic DVR
$\mathbb{Z}_{11}[i]\llbracket X \rrbracket$. -/
theorem mainEq_ground_ell11 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
    let 𝒪 := BrumerSinnottGaussian 11
    let Λ := 𝒪⟦X⟧
    let P₀ : 𝒪[X] := Polynomial.X + Polynomial.C (11 : 𝒪)
    let P₁ : 𝒪[X] := Polynomial.X ^ 2 +
      Polynomial.C (⟨0, (11 : ℤ_[11])⟩ : 𝒪) * Polynomial.X + Polynomial.C (11 : 𝒪)
    let L : Fin 2 → Λ := fun i ↦
      if i = 0 then (1 + PowerSeries.X) * (P₀ : Λ)
      else (1 + PowerSeries.C (11 : 𝒪) * PowerSeries.X) * (P₁ : Λ)
    let M : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {if i = 0 then (P₀ : Λ) else (P₁ : Λ)}
    iwasawaDescIsRegularEvenTwist 11 2 ∧
      (∃ (hp5 : Fact (Nat.Prime 5)),
        (@stickelbergerSeries 5 1 hp5 inferInstance (by decide) (@PadicInt 5 hp5) _ _ _ _
          (@prime_mem_maximalIdeal_padicInt 5 hp5) (@teichmullerMulChar 5 hp5) 2
          (@coprime_two_of_ne_two 5 hp5 (by decide))).muInvariant = 0) ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i)) = 3 ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) = 3 ∧
      ∀ i : Fin 2,
        TauCeti.Iwasawa.muInvariant 𝒪 (M i) = 0 ∧
          TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i) = TauCeti.Iwasawa.seriesLambda 𝒪 (L i) ∧
          TauCeti.fittingIdeal Λ (M i) 0 = Ideal.span {L i} ∧
          TauCeti.Iwasawa.charIdeal Λ (M i) = Ideal.span {L i} := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hreg : iwasawaDescIsRegularEvenTwist 11 2 :=
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hp5, _, _, _, _, _, _, hmu5⟩ := conductor_five_single_flip_witness
  obtain ⟨hall, hsumM, hsumL⟩ := mainEq_gaussian_twoChar_ground (ℓ := 11) (by norm_num)
  exact ⟨hreg, ⟨hp5, hmu5⟩, hsumM, hsumL,
    fun i ↦ let h := hall i; ⟨h.2.2.1, h.2.2.2, h.2.1, h.1⟩⟩

/-- **Zero-Hypothesis Ground Evaluation at $\ell = 19$**:
verifies regular even twist $m = 4$, unramified quadratic DVR $\mathbb{Z}_{19}[i]$ of rank $2$,
and exact Rubin–Mazur–Wiles odd-character equality $\mathrm{Fitt}_0 = \mathrm{char} = (L_\psi)$
across a nontrivial two-character odd family (sum-$\lambda = 1 + 2 = 3$) over
$\mathbb{Z}_{19}[i]\llbracket X \rrbracket$. -/
theorem mainEq_ground_ell19 :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 19) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 19 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 19) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 19 % 4 = 3)
    let 𝒪 := BrumerSinnottGaussian 19
    let Λ := 𝒪⟦X⟧
    let P₀ : 𝒪[X] := Polynomial.X + Polynomial.C (19 : 𝒪)
    let P₁ : 𝒪[X] := Polynomial.X ^ 2 +
      Polynomial.C (⟨0, (19 : ℤ_[19])⟩ : 𝒪) * Polynomial.X + Polynomial.C (19 : 𝒪)
    let L : Fin 2 → Λ := fun i ↦
      if i = 0 then (1 + PowerSeries.X) * (P₀ : Λ)
      else (1 + PowerSeries.C (19 : 𝒪) * PowerSeries.X) * (P₁ : Λ)
    let M : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {if i = 0 then (P₀ : Λ) else (P₁ : Λ)}
    iwasawaDescIsRegularEvenTwist 19 4 ∧
      Module.finrank ℤ_[19] 𝒪 = 2 ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i)) = 3 ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) = 3 ∧
      ∀ i : Fin 2,
        TauCeti.Iwasawa.muInvariant 𝒪 (M i) = 0 ∧
          TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i) = TauCeti.Iwasawa.seriesLambda 𝒪 (L i) ∧
          TauCeti.fittingIdeal Λ (M i) 0 = Ideal.span {L i} ∧
          TauCeti.Iwasawa.charIdeal Λ (M i) = Ideal.span {L i} := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hreg : iwasawaDescIsRegularEvenTwist 19 4 :=
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨_, _, hrank, _, _, _, _, _⟩ :=
    fittChar_gaussian_complete_unramified_dvr (ℓ := 19) (by norm_num)
  obtain ⟨hall, hsumM, hsumL⟩ := mainEq_gaussian_twoChar_ground (ℓ := 19) (by norm_num)
  exact ⟨hreg, hrank, hsumM, hsumL,
    fun i ↦ let h := hall i; ⟨h.2.2.1, h.2.2.2, h.2.1, h.1⟩⟩

end GroundEvaluations

/-! ### 4. Sharpness Counterexamples ($\mu > 0$ and Omitted Character) -/

section SharpnessCounterexamples

private lemma mainEq_sharpness_mu_pos_over_dvr {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    let Λ := 𝒪⟦X⟧
    let π : 𝒪 := algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])
    let f : Fin 2 → Λ := fun i ↦
      if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C π
    let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {f i}
    let L : Fin 2 → Λ := fun i ↦
      if i = 0 then PowerSeries.C π * PowerSeries.X
      else PowerSeries.X + PowerSeries.C π
    (∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i)) ∧
      (∀ i : Fin 2, TauCeti.Iwasawa.muInvariant 𝒪 (X i) = 0) ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X i)) =
        (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) ∧
      0 < TauCeti.Iwasawa.seriesMu 𝒪 (L 0) ∧
      Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0) := by
  have _ : IsAdicComplete (maximalIdeal 𝒪) 𝒪 :=
    fittChar_unramifiedFiniteDvr_isAdicComplete hunr
  let Λ := 𝒪⟦X⟧
  let π : 𝒪 := algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])
  have hπ : Irreducible π := hunr
  let f : Fin 2 → Λ := fun i ↦
    if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C π
  let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {f i}
  let L : Fin 2 → Λ := fun i ↦
    if i = 0 then PowerSeries.C π * PowerSeries.X
    else PowerSeries.X + PowerSeries.C π
  have hX_ne : (PowerSeries.X : Λ) ≠ 0 := PowerSeries.X_ne_zero
  have hmax : maximalIdeal 𝒪 = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ
  have hπ_mem : π ∈ maximalIdeal 𝒪 := by rw [hmax]; exact Ideal.mem_span_singleton_self _
  have hPX_dist : (Polynomial.X : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X }
    rw [Polynomial.natDegree_X] at hk
    obtain rfl : k = 0 := by omega
    simp
  have hP1_dist : (Polynomial.X + Polynomial.C π).IsDistinguishedAt (maximalIdeal 𝒪) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X_add_C _ }
    rw [Polynomial.natDegree_X_add_C] at hk
    obtain rfl : k = 0 := by omega
    simpa using hπ_mem
  have hHX : (PowerSeries.X : Λ).IsWeierstrassFactorization Polynomial.X 1 := by
    rw [show (PowerSeries.X : Λ) = ((Polynomial.X : 𝒪[X]) : Λ) by simp]
    exact hPX_dist.isWeierstrassFactorizationAt
  have hH1 : (PowerSeries.X + PowerSeries.C π : Λ).IsWeierstrassFactorization
      (Polynomial.X + Polynomial.C π) 1 := by
    rw [show (PowerSeries.X + PowerSeries.C π : Λ) =
      ((Polynomial.X + Polynomial.C π : 𝒪[X]) : Λ) by simp]
    exact hP1_dist.isWeierstrassFactorizationAt
  have hX1_ne : (PowerSeries.X + PowerSeries.C π : Λ) ≠ 0 := by
    intro h0
    have hmu := hH1.muInvariant_eq_zero
    rw [h0, PowerSeries.muInvariant_zero] at hmu
    exact ENat.top_ne_zero hmu
  have hchar0 : TauCeti.Iwasawa.charIdeal Λ (X 0) = Ideal.span {(PowerSeries.X : Λ)} :=
    (fittChar_quotient_span_singleton_properties (O := 𝒪) hX_ne).2.2.2.2
  have hchar1 : TauCeti.Iwasawa.charIdeal Λ (X 1) =
      Ideal.span {PowerSeries.X + PowerSeries.C π} :=
    (fittChar_quotient_span_singleton_properties (O := 𝒪) hX1_ne).2.2.2.2
  have hdiv : ∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i) := fun i ↦ by
    fin_cases i
    · change Ideal.span {L 0} ≤ TauCeti.Iwasawa.charIdeal Λ (X 0)
      rw [hchar0, Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_left _ _
    · change Ideal.span {L 1} ≤ TauCeti.Iwasawa.charIdeal Λ (X 1)
      rw [hchar1]
      exact le_rfl
  have hmuX : ∀ i : Fin 2, TauCeti.Iwasawa.muInvariant 𝒪 (X i) = 0 := fun i ↦ by
    fin_cases i
    · change TauCeti.Iwasawa.muInvariant 𝒪 (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) = 0
      rw [← TauCeti.Iwasawa.seriesMu_def]
      have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hX_ne
      rw [hHX.muInvariant_eq_zero] at hcoe
      exact Nat.cast_injective hcoe
    · change TauCeti.Iwasawa.muInvariant 𝒪 (Λ ⧸ Ideal.span {PowerSeries.X + PowerSeries.C π}) = 0
      rw [← TauCeti.Iwasawa.seriesMu_def]
      have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hX1_ne
      rw [hH1.muInvariant_eq_zero] at hcoe
      exact Nat.cast_injective hcoe
  have hlamX0 : TauCeti.Iwasawa.lambdaInvariant 𝒪 (X 0) = 1 := by
    change TauCeti.Iwasawa.lambdaInvariant 𝒪 (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) = 1
    rw [← TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (PowerSeries.X : Λ),
      ← hHX.natDegree_eq_lambdaInvariant, Polynomial.natDegree_X]
  have hlamX1 : TauCeti.Iwasawa.lambdaInvariant 𝒪 (X 1) = 1 := by
    change TauCeti.Iwasawa.lambdaInvariant 𝒪
      (Λ ⧸ Ideal.span {PowerSeries.X + PowerSeries.C π}) = 1
    rw [← TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (PowerSeries.X + PowerSeries.C π),
      ← hH1.natDegree_eq_lambdaInvariant, Polynomial.natDegree_X_add_C]
  have hlamL0 : TauCeti.Iwasawa.seriesLambda 𝒪 (L 0) = 1 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (L 0)]
    change (PowerSeries.C π * (PowerSeries.X : Λ)).lambdaInvariant = 1
    rw [PowerSeries.lambdaInvariant_C_mul hπ.ne_zero, ← hHX.natDegree_eq_lambdaInvariant,
      Polynomial.natDegree_X]
  have hlamL1 : TauCeti.Iwasawa.seriesLambda 𝒪 (L 1) = 1 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (L 1)]
    change (PowerSeries.X + PowerSeries.C π : Λ).lambdaInvariant = 1
    rw [← hH1.natDegree_eq_lambdaInvariant, Polynomial.natDegree_X_add_C]
  have hsum : (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X i)) =
      ∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hlamX0, hlamX1, hlamL0, hlamL1]
  have hL0_ne : L 0 ≠ 0 := by
    change PowerSeries.C π * (PowerSeries.X : Λ) ≠ 0
    exact mul_ne_zero ((map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hπ.ne_zero) hX_ne
  have hmuL0 : TauCeti.Iwasawa.seriesMu 𝒪 (L 0) = 1 := by
    have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hL0_ne
    have hps : (L 0).muInvariant = (1 : ℕ) := by
      change (PowerSeries.C π * (PowerSeries.X : Λ)).muInvariant = (1 : ℕ)
      rw [PowerSeries.muInvariant_C_mul, IsDiscreteValuationRing.addVal_uniformizer hπ,
        hHX.muInvariant_eq_zero, add_zero]
      rfl
    exact Nat.cast_injective (hcoe.trans hps)
  have hstrict : Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0) := by
    refine lt_of_le_of_ne (hdiv 0) fun heq ↦ ?_
    have hmu_eq : TauCeti.Iwasawa.seriesMu 𝒪 (L 0) = TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.X) :=
      TauCeti.Iwasawa.seriesMu_eq_of_span_eq (heq.trans hchar0)
    have hmuX0 : TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.X : Λ) = 0 := by
      rw [TauCeti.Iwasawa.seriesMu_def]
      exact hmuX 0
    rw [hmuL0, hmuX0] at hmu_eq
    exact one_ne_zero hmu_eq
  exact ⟨hdiv, hmuX, hsum, by rw [hmuL0]; exact Nat.zero_lt_one, hstrict⟩

/-- **Sharpness Counterexample 1 ($\mu > 0$ Breaks Equality Even Under Full Upper Divisibility &
Exact Sum-$\lambda$ Equality)**:
at $\ell = 11$ over BOTH $\mathbb{Z}_{11}\llbracket X \rrbracket$ and
$\mathbb{Z}_{11}[i]\llbracket X \rrbracket$, taking $X_0 = \Lambda / (X)$, $L_0 = 11 X$ and
$X_1 = \Lambda / (X + 11)$, $L_1 = X + 11$ satisfies:
1. Euler-system upper divisibility $(L_i) \le \mathrm{char}(X_i)$ for ALL $i \in \{0, 1\}$;
2. $\mu(X_i) = 0$ for ALL $i \in \{0, 1\}$;
3. exact sum-$\lambda$ equality $\sum_i \lambda(X_i) = 2 = \sum_i \mathrm{seriesLambda}(L_i)$;
yet $\mathrm{seriesMu}(L_0) = 1 > 0$ and $(L_0) < \mathrm{char}(X_0)$ strictly! -/
theorem mainEq_sharpness_mu_pos_failure :
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
     let Λ := ℤ_[11]⟦X⟧
     let f : Fin 2 → Λ := fun i ↦
       if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C (11 : ℤ_[11])
     let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {f i}
     let L : Fin 2 → Λ := fun i ↦
       if i = 0 then PowerSeries.C (11 : ℤ_[11]) * PowerSeries.X
       else PowerSeries.X + PowerSeries.C (11 : ℤ_[11])
     (∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i)) ∧
       (∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[11] (X i) = 0) ∧
       (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant ℤ_[11] (X i)) =
         (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda ℤ_[11] (L i)) ∧
       0 < TauCeti.Iwasawa.seriesMu ℤ_[11] (L 0) ∧
       Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0)) ∧
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
     let _ : IsDomain (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
     let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
       brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
     let 𝒪 := BrumerSinnottGaussian 11
     let Λ := 𝒪⟦X⟧
     let π : 𝒪 := algebraMap ℤ_[11] 𝒪 (11 : ℤ_[11])
     let f : Fin 2 → Λ := fun i ↦
       if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C π
     let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {f i}
     let L : Fin 2 → Λ := fun i ↦
       if i = 0 then PowerSeries.C π * PowerSeries.X
       else PowerSeries.X + PowerSeries.C π
     (∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i)) ∧
       (∀ i : Fin 2, TauCeti.Iwasawa.muInvariant 𝒪 (X i) = 0) ∧
       (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X i)) =
         (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda 𝒪 (L i)) ∧
       0 < TauCeti.Iwasawa.seriesMu 𝒪 (L 0) ∧
       Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0)) := by
  constructor
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact mainEq_sharpness_mu_pos_over_dvr (ℓ := 11) (𝒪 := ℤ_[11]) PadicInt.irreducible_p
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
    obtain ⟨hfin, _, _, hunr, _, _, _, _⟩ :=
      fittChar_gaussian_complete_unramified_dvr (ℓ := 11) (by norm_num)
    have _ : Module.Finite ℤ_[11] (BrumerSinnottGaussian 11) := hfin
    exact mainEq_sharpness_mu_pos_over_dvr (ℓ := 11) (𝒪 := BrumerSinnottGaussian 11) hunr

private lemma mainEq_sharpness_omitted_over_padic (ℓ : ℕ) [Fact ℓ.Prime] :
    let Λ := ℤ_[ℓ]⟦X⟧
    let fX : Fin 2 → Λ := fun i ↦
      if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])
    let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {fX i}
    let L : Fin 2 → Λ := fun i ↦
      if i = 0 then (PowerSeries.X : Λ) ^ 2
      else PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])
    let S' : Finset (Fin 2) := {1}
    let fY : Fin 2 → Λ := fun i ↦
      if i = 0 then (PowerSeries.X : Λ) ^ 2 else PowerSeries.X
    let Y : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {fY i}
    let G : Fin 2 → Λ := fun i ↦
      if i = 0 then (PowerSeries.X : Λ)
      else (PowerSeries.X : Λ) ^ 2
    ((∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i)) ∧
      (∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (X i) = 0 ∧
        TauCeti.Iwasawa.seriesMu ℤ_[ℓ] (L i) = 0) ∧
      (∑ i ∈ S', TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (X i)) =
        (∑ i ∈ S', TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (L i)) ∧
      Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0)) ∧
    ((∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (Y i) = 0 ∧
        TauCeti.Iwasawa.seriesMu ℤ_[ℓ] (G i) = 0) ∧
      (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (Y i)) =
        (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (G i)) ∧
      Ideal.span {G 1} ≤ TauCeti.Iwasawa.charIdeal Λ (Y 1) ∧
      TauCeti.Iwasawa.charIdeal Λ (Y 0) ≠ Ideal.span {G 0} ∧
      TauCeti.Iwasawa.charIdeal Λ (Y 1) ≠ Ideal.span {G 1}) := by
  let Λ := ℤ_[ℓ]⟦X⟧
  have hX_ne : (PowerSeries.X : Λ) ≠ 0 := PowerSeries.X_ne_zero
  have hX2_ne : (PowerSeries.X : Λ) ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
  have hℓ_mem : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hPX_dist : (Polynomial.X : ℤ_[ℓ][X]).IsDistinguishedAt (maximalIdeal ℤ_[ℓ]) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X }
    rw [Polynomial.natDegree_X] at hk
    obtain rfl : k = 0 := by omega
    simp
  have hPX2_dist : ((Polynomial.X : ℤ_[ℓ][X]) ^ 2).IsDistinguishedAt (maximalIdeal ℤ_[ℓ]) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X_pow 2 }
    rw [Polynomial.natDegree_X_pow] at hk
    have hne : k ≠ 2 := by omega
    simp [Polynomial.coeff_X_pow, hne]
  have hP1_dist : (Polynomial.X + Polynomial.C (ℓ : ℤ_[ℓ])).IsDistinguishedAt
      (maximalIdeal ℤ_[ℓ]) := by
    refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X_add_C _ }
    rw [Polynomial.natDegree_X_add_C] at hk
    obtain rfl : k = 0 := by omega
    simpa using hℓ_mem
  have hHX : (PowerSeries.X : Λ).IsWeierstrassFactorization Polynomial.X 1 := by
    rw [show (PowerSeries.X : Λ) = ((Polynomial.X : ℤ_[ℓ][X]) : Λ) by simp]
    exact hPX_dist.isWeierstrassFactorizationAt
  have hHX2 : ((PowerSeries.X : Λ) ^ 2).IsWeierstrassFactorization (Polynomial.X ^ 2) 1 := by
    have heq : ((PowerSeries.X : Λ) ^ 2) = ((Polynomial.X ^ 2 : ℤ_[ℓ][X]) : Λ) := by
      rw [Polynomial.coe_pow, Polynomial.coe_X]
    rw [heq]
    exact hPX2_dist.isWeierstrassFactorizationAt
  have hH1 : (PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ]) : Λ).IsWeierstrassFactorization
      (Polynomial.X + Polynomial.C (ℓ : ℤ_[ℓ])) 1 := by
    have heq : (PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ]) : Λ) =
        ((Polynomial.X + Polynomial.C (ℓ : ℤ_[ℓ]) : ℤ_[ℓ][X]) : Λ) := by
      rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    rw [heq]
    exact hP1_dist.isWeierstrassFactorizationAt
  have hX1_ne : (PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ]) : Λ) ≠ 0 := by
    intro h0
    have hmu := hH1.muInvariant_eq_zero
    rw [h0, PowerSeries.muInvariant_zero] at hmu
    exact ENat.top_ne_zero hmu
  have hmu_X : TauCeti.Iwasawa.seriesMu ℤ_[ℓ] (PowerSeries.X : Λ) = 0 := by
    have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hX_ne
    rw [hHX.muInvariant_eq_zero] at hcoe
    exact Nat.cast_injective hcoe
  have hmu_X2 : TauCeti.Iwasawa.seriesMu ℤ_[ℓ] ((PowerSeries.X : Λ) ^ 2) = 0 := by
    have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hX2_ne
    rw [hHX2.muInvariant_eq_zero] at hcoe
    exact Nat.cast_injective hcoe
  have hmu_1 :
      TauCeti.Iwasawa.seriesMu ℤ_[ℓ] (PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ]) : Λ) = 0 := by
    have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hX1_ne
    rw [hH1.muInvariant_eq_zero] at hcoe
    exact Nat.cast_injective hcoe
  have hlam_X : TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (PowerSeries.X : Λ) = 1 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant (PowerSeries.X : Λ),
      ← hHX.natDegree_eq_lambdaInvariant, Polynomial.natDegree_X]
  have hlam_X2 : TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] ((PowerSeries.X : Λ) ^ 2) = 2 := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant ((PowerSeries.X : Λ) ^ 2),
      ← hHX2.natDegree_eq_lambdaInvariant, Polynomial.natDegree_X_pow]
  have hcharX : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) =
      Ideal.span {(PowerSeries.X : Λ)} :=
    (fittChar_quotient_span_singleton_properties (O := ℤ_[ℓ]) hX_ne).2.2.2.2
  have hcharX2 : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}) =
      Ideal.span {(PowerSeries.X : Λ) ^ 2} :=
    (fittChar_quotient_span_singleton_properties (O := ℤ_[ℓ]) hX2_ne).2.2.2.2
  have hchar1 : TauCeti.Iwasawa.charIdeal Λ
      (Λ ⧸ Ideal.span {PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])}) =
        Ideal.span {PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])} :=
    (fittChar_quotient_span_singleton_properties (O := ℤ_[ℓ]) hX1_ne).2.2.2.2
  have hspan_ne : Ideal.span {(PowerSeries.X : Λ) ^ 2} ≠ Ideal.span {(PowerSeries.X : Λ)} := by
    intro heq
    have hlam_eq := TauCeti.Iwasawa.seriesLambda_eq_of_span_eq heq
    rw [hlam_X2, hlam_X] at hlam_eq
    exact absurd hlam_eq (by decide)
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change Ideal.span {(PowerSeries.X : Λ) ^ 2} ≤
          TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})
        rw [hcharX, Ideal.span_singleton_le_span_singleton, sq]
        exact dvd_mul_right _ _
      · change Ideal.span {PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])} ≤
          TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])})
        rw [hchar1]
    · intro i
      fin_cases i
      · exact ⟨by rw [← TauCeti.Iwasawa.seriesMu_def]; exact hmu_X, hmu_X2⟩
      · exact ⟨by rw [← TauCeti.Iwasawa.seriesMu_def]; exact hmu_1, hmu_1⟩
    · simp only [Finset.sum_singleton]
      change TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ]
          (Λ ⧸ Ideal.span {PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ])}) =
        TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (PowerSeries.X + PowerSeries.C (ℓ : ℤ_[ℓ]))
      rw [← TauCeti.Iwasawa.seriesLambda_def]
    · refine lt_of_le_of_ne ?_ ?_
      · change Ideal.span {(PowerSeries.X : Λ) ^ 2} ≤
          TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})
        rw [hcharX, Ideal.span_singleton_le_span_singleton, sq]
        exact dvd_mul_right _ _
      · change Ideal.span {(PowerSeries.X : Λ) ^ 2} ≠
          TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})
        rw [hcharX]
        exact hspan_ne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨by rw [← TauCeti.Iwasawa.seriesMu_def]; exact hmu_X2, hmu_X⟩
      · exact ⟨by rw [← TauCeti.Iwasawa.seriesMu_def]; exact hmu_X, hmu_X2⟩
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}) +
          TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) =
        TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (PowerSeries.X : Λ) +
          TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] ((PowerSeries.X : Λ) ^ 2)
      rw [← TauCeti.Iwasawa.seriesLambda_def, ← TauCeti.Iwasawa.seriesLambda_def,
        hlam_X, hlam_X2]
    · change Ideal.span {(PowerSeries.X : Λ) ^ 2} ≤
        TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})
      rw [hcharX, Ideal.span_singleton_le_span_singleton, sq]
      exact dvd_mul_right _ _
    · change TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}) ≠
        Ideal.span {(PowerSeries.X : Λ)}
      rw [hcharX2]
      exact hspan_ne
    · change TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ≠
        Ideal.span {(PowerSeries.X : Λ) ^ 2}
      rw [hcharX]
      exact hspan_ne.symm

/-- **Sharpness Counterexample 2 (Omitting One Character Breaks Equality Even Under $\mu = 0$
Everywhere)**:
at BOTH $\ell = 11$ and $\ell = 19$ over $\mathbb{Z}_\ell\llbracket X \rrbracket$:
1. When character $0$ is omitted from the sum-$\lambda$ equality ($S' = \{1\} \subsetneq \{0, 1\}$),
   even with full upper divisibility $(L_i) \le \mathrm{char}(X_i)$ and $\mu = 0$ everywhere,
   $(L_0) = (X^2) < (X) = \mathrm{char}(X_0)$ fails equality strictly;
2. When character $0$ is omitted from upper divisibility while total sum-$\lambda$ still holds
   ($\lambda(Y_0) + \lambda(Y_1) = 2 + 1 = 1 + 2 = \lambda(G_0) + \lambda(G_1)$) and $\mu = 0$
   everywhere, equality fails for BOTH characters simultaneously! -/
theorem mainEq_sharpness_omitted_character_failure :
    (let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
     let Λ := ℤ_[11]⟦X⟧
     let fX : Fin 2 → Λ := fun i ↦
       if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C (11 : ℤ_[11])
     let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {fX i}
     let L : Fin 2 → Λ := fun i ↦
       if i = 0 then (PowerSeries.X : Λ) ^ 2
       else PowerSeries.X + PowerSeries.C (11 : ℤ_[11])
     let S' : Finset (Fin 2) := {1}
     let fY : Fin 2 → Λ := fun i ↦
       if i = 0 then (PowerSeries.X : Λ) ^ 2 else PowerSeries.X
     let Y : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {fY i}
     let G : Fin 2 → Λ := fun i ↦
       if i = 0 then (PowerSeries.X : Λ)
       else (PowerSeries.X : Λ) ^ 2
     ((∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i)) ∧
       (∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[11] (X i) = 0 ∧
         TauCeti.Iwasawa.seriesMu ℤ_[11] (L i) = 0) ∧
       (∑ i ∈ S', TauCeti.Iwasawa.lambdaInvariant ℤ_[11] (X i)) =
         (∑ i ∈ S', TauCeti.Iwasawa.seriesLambda ℤ_[11] (L i)) ∧
       Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0)) ∧
     ((∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[11] (Y i) = 0 ∧
         TauCeti.Iwasawa.seriesMu ℤ_[11] (G i) = 0) ∧
       (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant ℤ_[11] (Y i)) =
         (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda ℤ_[11] (G i)) ∧
       Ideal.span {G 1} ≤ TauCeti.Iwasawa.charIdeal Λ (Y 1) ∧
       TauCeti.Iwasawa.charIdeal Λ (Y 0) ≠ Ideal.span {G 0} ∧
       TauCeti.Iwasawa.charIdeal Λ (Y 1) ≠ Ideal.span {G 1})) ∧
    (let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
     let Λ := ℤ_[19]⟦X⟧
     let fX : Fin 2 → Λ := fun i ↦
       if i = 0 then PowerSeries.X else PowerSeries.X + PowerSeries.C (19 : ℤ_[19])
     let X : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {fX i}
     let L : Fin 2 → Λ := fun i ↦
       if i = 0 then (PowerSeries.X : Λ) ^ 2
       else PowerSeries.X + PowerSeries.C (19 : ℤ_[19])
     let S' : Finset (Fin 2) := {1}
     let fY : Fin 2 → Λ := fun i ↦
       if i = 0 then (PowerSeries.X : Λ) ^ 2 else PowerSeries.X
     let Y : Fin 2 → Type := fun i ↦ Λ ⧸ Ideal.span {fY i}
     let G : Fin 2 → Λ := fun i ↦
       if i = 0 then (PowerSeries.X : Λ)
       else (PowerSeries.X : Λ) ^ 2
     ((∀ i : Fin 2, Ideal.span {L i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i)) ∧
       (∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[19] (X i) = 0 ∧
         TauCeti.Iwasawa.seriesMu ℤ_[19] (L i) = 0) ∧
       (∑ i ∈ S', TauCeti.Iwasawa.lambdaInvariant ℤ_[19] (X i)) =
         (∑ i ∈ S', TauCeti.Iwasawa.seriesLambda ℤ_[19] (L i)) ∧
       Ideal.span {L 0} < TauCeti.Iwasawa.charIdeal Λ (X 0)) ∧
     ((∀ i : Fin 2, TauCeti.Iwasawa.muInvariant ℤ_[19] (Y i) = 0 ∧
         TauCeti.Iwasawa.seriesMu ℤ_[19] (G i) = 0) ∧
       (∑ i : Fin 2, TauCeti.Iwasawa.lambdaInvariant ℤ_[19] (Y i)) =
         (∑ i : Fin 2, TauCeti.Iwasawa.seriesLambda ℤ_[19] (G i)) ∧
       Ideal.span {G 1} ≤ TauCeti.Iwasawa.charIdeal Λ (Y 1) ∧
       TauCeti.Iwasawa.charIdeal Λ (Y 0) ≠ Ideal.span {G 0} ∧
       TauCeti.Iwasawa.charIdeal Λ (Y 1) ≠ Ideal.span {G 1})) := by
  constructor
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact mainEq_sharpness_omitted_over_padic 11
  · let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact mainEq_sharpness_omitted_over_padic 19

end SharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
