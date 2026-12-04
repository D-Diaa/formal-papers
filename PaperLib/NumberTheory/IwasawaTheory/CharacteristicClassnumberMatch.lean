module

public import PaperLib.NumberTheory.Iwasawa.Involution.Basic
public import PaperLib.NumberTheory.IwasawaTheory.ClassnumberMatch.FittingDivisibility

import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Iwasawa's Analytic Class-Number Upgrade to Exact Characteristic Equality

Building on `PaperLib.NumberTheory.IwasawaTheory.ClassnumberMatch.FittingDivisibility`, this
module formalizes the global multi-character product and analytic class-number upgrade step of
Mazur and Wiles (1984) and Wiles (1990, Section 1.7) across any finite family $\Psi^-$ of odd
characters:

1. **Finite-product divisibility upgrade across $\Psi^-$**:
   Multiplicative cancellation in cancellative monoids with zero and integral domains
   (`isUnit_of_prod_isUnit`, `forall_associated_of_prod_associated_of_dvd`,
   `forall_span_eq_of_prod_span_eq_of_le`), simultaneous characteristic-ideal and Fitting-ideal
   equality over factorial Noetherian domains and two-dimensional regular local rings
   (`forall_charIdeal_eq_span_of_prod_charIdeal_eq`,
   `forall_fittingIdeal_and_charIdeal_eq_span_of_prod_eq`), and exact equality of Weierstrass
   exponents and distinguished polynomials (`forall_weierstrass_eq_of_prod_associated`).
2. **Asymptotic $(\mu, \lambda)$ class-number upgrade and finite-level isomorphism upgrade**:
   Infinite-level $(\mu, \lambda, \nu)$ extraction for $p \ge 2$
   (`eq_of_forall_exists_ge_pow_mul_add_mul_add_eq`), finite-level additive valuation and
   multiplicative cardinality upgrades (`forall_eq_of_forall_le_of_sum_eq_int`,
   `forall_eq_of_forall_le_of_sum_eq_nat`, `forall_eq_of_forall_pos_of_forall_le_of_prod_eq`),
   surjective finite-module isomorphism upgrade (`linearEquivOfSurjectiveProdCardEq`),
   lexicographic $(\mu, \lambda)$ sum upgrade (`forall_mu_and_lambda_eq_of_asymptotic_sum_eq`), and
   Iwasawa's coinvariant tower upgrade over $\mathcal{O}\llbracket X \rrbracket$ and
   $\mathbb{Z}_p\llbracket X \rrbracket$
   (`forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum`,
   `forall_charIdeal_eq_span_of_fittingIdeal_and_coinvariant_sum`,
   `forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum_padicInt`).
3. **Multi-character classical realizations and trivial-zero sharpness**:
   Regular-prime Bernoulli unit upgrades (`padicRegularBernoulliUnit_upgrade`), nontrivial
   two-character vertical-plus-horizontal Weierstrass upgrades over
   $\mathbb{Z}_p\llbracket X \rrbracket$ (`padicVerticalHorizontal_simultaneous_upgrade`),
   polynomial upgrades over $\mathbb{Z}[X]$ (`intPoly_twoChar_simultaneous_upgrade`), and
   sharpness counterexamples showing that a single trivial zero ($G_\chi = 0$) destroys product
   cancellation (`trivial_zero_breaks_product_upgrade_poly_sharpness`,
   `trivial_zero_breaks_product_upgrade_padic_sharpness`).

## Main declarations

- `Iwasawa.CharacteristicClassnumberMatch.isUnit_of_prod_isUnit`,
  `Iwasawa.CharacteristicClassnumberMatch.forall_associated_of_prod_associated_of_dvd`,
  `Iwasawa.CharacteristicClassnumberMatch.forall_span_eq_of_prod_span_eq_of_le`,
  `Iwasawa.CharacteristicClassnumberMatch.forall_charIdeal_eq_span_of_prod_charIdeal_eq`,
  `Iwasawa.CharacteristicClassnumberMatch.forall_fittingIdeal_and_charIdeal_eq_span_of_prod_eq`,
  `Iwasawa.CharacteristicClassnumberMatch.forall_weierstrass_eq_of_prod_associated`.
- `eq_of_forall_exists_ge_pow_mul_add_mul_add_eq`,
  `forall_eq_of_forall_le_of_sum_eq_int`,
  `forall_eq_of_forall_le_of_sum_eq_nat`,
  `forall_eq_of_forall_pos_of_forall_le_of_prod_eq`,
  `forall_card_eq_and_bijective_of_surjective_of_prod_card_eq`,
  `linearEquivOfSurjectiveProdCardEq`,
  `forall_mu_and_lambda_eq_of_asymptotic_sum_eq`,
  `forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum`,
  `forall_charIdeal_eq_span_of_fittingIdeal_and_coinvariant_sum`,
  `forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum_padicInt`.
- `Iwasawa.CharacteristicClassnumberMatch.padicRegularBernoulliUnit_upgrade`,
  `Iwasawa.CharacteristicClassnumberMatch.padicVerticalHorizontal_simultaneous_upgrade`,
  `Iwasawa.CharacteristicClassnumberMatch.intPoly_twoChar_simultaneous_upgrade`,
  `Iwasawa.CharacteristicClassnumberMatch.trivial_zero_breaks_product_upgrade_poly_sharpness`,
  `Iwasawa.CharacteristicClassnumberMatch.trivial_zero_breaks_product_upgrade_padic_sharpness`.
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace Iwasawa.CharacteristicClassnumberMatch

/-! ### 1. Finite-Product Divisibility Upgrade Across $\Psi^-$ -/

section FiniteProductUpgrade

/-- In any commutative monoid, if a finite product $\prod_{i \in S} q_i$ is a unit, then every
individual factor $q_i$ ($i \in S$) is a unit. -/
theorem isUnit_of_prod_isUnit {ι M : Type*} [CommMonoid M] {S : Finset ι} {q : ι → M}
    (hprod : IsUnit (∏ i ∈ S, q i)) :
    ∀ i ∈ S, IsUnit (q i) := by
  classical
  intro i hi
  have hsplit : (∏ j ∈ S, q j) = q i * ∏ j ∈ S.erase i, q j :=
    (Finset.mul_prod_erase S q hi).symm
  rw [hsplit] at hprod
  exact isUnit_of_mul_isUnit_left hprod

/-- **Wiles's finite-product divisibility upgrade (cancellative monoid / domain form).** In any
commutative cancellative monoid with zero $M$, if $f_i \mid G_i$ and $G_i \neq 0$ for every
$i \in S$, and $\prod_{i \in S} f_i$ is associated to $\prod_{i \in S} G_i$, then $f_i$ is
associated to $G_i$ simultaneously for every $i \in S$. -/
theorem forall_associated_of_prod_associated_of_dvd
    {ι M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M] {S : Finset ι} {f G : ι → M}
    (hdvd : ∀ i ∈ S, f i ∣ G i) (hG : ∀ i ∈ S, G i ≠ 0)
    (hprod : Associated (∏ i ∈ S, f i) (∏ i ∈ S, G i)) :
    ∀ i ∈ S, Associated (f i) (G i) := by
  classical
  have hex : ∀ i : ι, ∃ q : M, i ∈ S → G i = f i * q := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨q, hq⟩ := hdvd i hi
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨1, fun h ↦ False.elim (hi h)⟩
  choose q hq using hex
  have hf_ne : ∀ j ∈ S, f j ≠ 0 := fun j hj ↦ by
    have hGj : G j ≠ 0 := hG j hj
    rw [hq j hj] at hGj
    exact left_ne_zero_of_mul hGj
  intro i hi
  have _hnt : Nontrivial M := nontrivial_of_ne (G i) 0 (hG i hi)
  have hprod_f_ne : (∏ j ∈ S, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf_ne
  have hprod_eq : (∏ j ∈ S, G j) = (∏ j ∈ S, f j) * (∏ j ∈ S, q j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ hq j hj
  rw [hprod_eq] at hprod
  have hunit_prod : IsUnit (∏ j ∈ S, q j) := isUnit_of_associated_mul hprod.symm hprod_f_ne
  rw [hq i hi]
  exact associated_mul_unit_right (f i) (q i) (isUnit_of_prod_isUnit hunit_prod i hi)

/-- Principal-ideal form of `forall_associated_of_prod_associated_of_dvd` over any integral
domain $R$. -/
theorem forall_span_eq_of_prod_span_eq_of_le
    {ι R : Type*} [CommRing R] [IsDomain R] {S : Finset ι} {f G : ι → R}
    (hle : ∀ i ∈ S, Ideal.span {G i} ≤ Ideal.span {f i}) (hG : ∀ i ∈ S, G i ≠ 0)
    (hprod : (∏ i ∈ S, Ideal.span {f i}) = ∏ i ∈ S, Ideal.span {G i}) :
    ∀ i ∈ S, Ideal.span {f i} = Ideal.span {G i} := by
  have hspan_prod : ∀ h : ι → R, (∏ i ∈ S, Ideal.span {h i}) = Ideal.span {∏ i ∈ S, h i} := by
    classical
    intro h
    refine Finset.induction_on S ?_ ?_
    · rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.span_singleton_one]
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Ideal.span_singleton_mul_span_singleton]
  rw [hspan_prod f, hspan_prod G] at hprod
  have hassoc_prod : Associated (∏ i ∈ S, f i) (∏ i ∈ S, G i) :=
    Ideal.span_singleton_eq_span_singleton.mp hprod
  have hdvd : ∀ i ∈ S, f i ∣ G i :=
    fun i hi ↦ Ideal.span_singleton_le_span_singleton.mp (hle i hi)
  have hassoc := forall_associated_of_prod_associated_of_dvd hdvd hG hassoc_prod
  exact fun i hi ↦ Ideal.span_singleton_eq_span_singleton.mpr (hassoc i hi)

/-- **Simultaneous characteristic-ideal upgrade across $\Psi^-$ over unique factorization domains.**
Over a unique factorization domain $\Lambda$, if $(G_\chi) \le \mathrm{char}_\Lambda(X_\chi)$ and
$G_\chi \neq 0$ for every $\chi \in S$, and
$\prod_{\chi \in S} \mathrm{char}_\Lambda(X_\chi) = \prod_{\chi \in S} (G_\chi)$, then
$\mathrm{char}_\Lambda(X_\chi) = (G_\chi)$ simultaneously for every $\chi \in S$. -/
theorem forall_charIdeal_eq_span_of_prod_charIdeal_eq
    {ι Λ : Type*} [CommRing Λ] [IsDomain Λ] [UniqueFactorizationMonoid Λ]
    {S : Finset ι} {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module Λ (X i)]
    {G : ι → Λ} (hle : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i))
    (hG : ∀ i ∈ S, G i ≠ 0)
    (hprod : (∏ i ∈ S, TauCeti.Iwasawa.charIdeal Λ (X i)) = ∏ i ∈ S, Ideal.span {G i}) :
    ∀ i ∈ S, TauCeti.Iwasawa.charIdeal Λ (X i) = Ideal.span {G i} := by
  have hex : ∀ i : ι, ∃ f : Λ, TauCeti.Iwasawa.charIdeal Λ (X i) = Ideal.span {f} := fun i ↦ by
    obtain ⟨f, hf⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := Λ) (M := X i)).principal
    rw [Ideal.submodule_span_eq] at hf
    exact ⟨f, hf⟩
  choose f hf using hex
  have hle_f : ∀ i ∈ S, Ideal.span {G i} ≤ Ideal.span {f i} := fun i hi ↦ hf i ▸ hle i hi
  have hprod_f : (∏ i ∈ S, Ideal.span {f i}) = ∏ i ∈ S, Ideal.span {G i} := by
    rw [← hprod]
    exact Finset.prod_congr rfl fun i _ ↦ (hf i).symm
  have heq := forall_span_eq_of_prod_span_eq_of_le hle_f hG hprod_f
  intro i hi
  rw [hf i, heq i hi]

/-- **Simultaneous Fitting-and-characteristic equality over regular local rings of dimension
$\le 2$.** When each $X_\chi$ ($\chi \in S$) is finitely generated, torsion, and pseudo-null-free,
$(G_\chi) \le \mathrm{Fitt}_0^\Lambda(X_\chi)$ with $G_\chi \neq 0$, and
$\prod_{\chi \in S} \mathrm{char}_\Lambda(X_\chi) = \prod_{\chi \in S} (G_\chi)$, one obtains
$\mathrm{Fitt}_0^\Lambda(X_\chi) = \mathrm{char}_\Lambda(X_\chi) = (G_\chi)$ for every
$\chi \in S$. -/
theorem forall_fittingIdeal_and_charIdeal_eq_span_of_prod_eq
    {ι Λ : Type*} [CommRing Λ] [IsRegularLocalRing Λ] (hdim : ringKrullDim Λ ≤ 2)
    {S : Finset ι} {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module Λ (X i)]
    [∀ i, Module.Finite Λ (X i)] (hX : ∀ i ∈ S, Module.IsTorsion Λ (X i))
    (hfree : ∀ i ∈ S, TauCeti.Iwasawa.IsPseudoNullFree Λ (X i))
    {G : ι → Λ} (hfit : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.fittingIdeal Λ (X i) 0)
    (hG : ∀ i ∈ S, G i ≠ 0)
    (hprod : (∏ i ∈ S, TauCeti.Iwasawa.charIdeal Λ (X i)) = ∏ i ∈ S, Ideal.span {G i}) :
    ∀ i ∈ S,
      TauCeti.fittingIdeal Λ (X i) 0 = Ideal.span {G i} ∧
      TauCeti.Iwasawa.charIdeal Λ (X i) = Ideal.span {G i} := by
  have hufd : UniqueFactorizationMonoid Λ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  have hle : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.Iwasawa.charIdeal Λ (X i) := fun i hi ↦
    (hfit i hi).trans (TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal (hX i hi))
  have hchar_eq := forall_charIdeal_eq_span_of_prod_charIdeal_eq hle hG hprod
  intro i hi
  have hfc : TauCeti.fittingIdeal Λ (X i) 0 = TauCeti.Iwasawa.charIdeal Λ (X i) :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim (hX i hi)).mpr
      (hfree i hi)
  exact ⟨hfc.trans (hchar_eq i hi), hchar_eq i hi⟩

/-- **Simultaneous exact equality of Weierstrass exponents and distinguished polynomials.** Over a
discrete valuation ring $O$ with uniformizer $\varpi$, if
$f_i = C(\varpi^{m_i}) u_i P_i$ divides $G_i = C(\varpi^{m'_i}) v_i Q_i$ for each $i \in S$ with
distinguished polynomials $P_i, Q_i \in O[X]$ and units
$u_i, v_i \in O\llbracket X \rrbracket^\times$, and $\prod_{i \in S} f_i$ is associated to
$\prod_{i \in S} G_i$, then $m_i = m'_i$, $P_i = Q_i$, and $(f_i) = (G_i)$ for every $i \in S$. -/
theorem forall_weierstrass_eq_of_prod_associated
    {ι O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {S : Finset ι}
    {m m' : ι → ℕ} {u v : ι → O⟦X⟧ˣ} {P Q : ι → O[X]}
    (hP : ∀ i ∈ S, (P i).IsDistinguishedAt (maximalIdeal O))
    (hQ : ∀ i ∈ S, (Q i).IsDistinguishedAt (maximalIdeal O))
    (hdvd : ∀ i ∈ S,
      PowerSeries.C (ϖ ^ m i) * ((u i : O⟦X⟧ˣ) : O⟦X⟧) * (P i : O⟦X⟧) ∣
        PowerSeries.C (ϖ ^ m' i) * ((v i : O⟦X⟧ˣ) : O⟦X⟧) * (Q i : O⟦X⟧))
    (hprod : Associated
      (∏ i ∈ S, (PowerSeries.C (ϖ ^ m i) * ((u i : O⟦X⟧ˣ) : O⟦X⟧) * (P i : O⟦X⟧)))
      (∏ i ∈ S, (PowerSeries.C (ϖ ^ m' i) * ((v i : O⟦X⟧ˣ) : O⟦X⟧) * (Q i : O⟦X⟧)))) :
    ∀ i ∈ S,
      m i = m' i ∧
      P i = Q i ∧
      Ideal.span {PowerSeries.C (ϖ ^ m i) * ((u i : O⟦X⟧ˣ) : O⟦X⟧) * (P i : O⟦X⟧)} =
        Ideal.span {PowerSeries.C (ϖ ^ m' i) * ((v i : O⟦X⟧ˣ) : O⟦X⟧) * (Q i : O⟦X⟧)} := by
  have hG_ne : ∀ i ∈ S,
      PowerSeries.C (ϖ ^ m' i) * ((v i : O⟦X⟧ˣ) : O⟦X⟧) * (Q i : O⟦X⟧) ≠ 0 := fun i hi ↦
    mul_ne_zero
      (mul_ne_zero ((map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr
        (pow_ne_zero (m' i) hϖ.ne_zero)) (v i).ne_zero)
      (Polynomial.coe_eq_zero_iff.not.mpr (hQ i hi).monic.ne_zero)
  have hassoc := forall_associated_of_prod_associated_of_dvd hdvd hG_ne hprod
  intro i hi
  obtain ⟨w, hw⟩ := hassoc i hi
  have heq :
      PowerSeries.C (ϖ ^ m i) * ((u i * w : O⟦X⟧ˣ) : O⟦X⟧) * (P i : O⟦X⟧) =
        PowerSeries.C (ϖ ^ m' i) * ((v i : O⟦X⟧ˣ) : O⟦X⟧) * (Q i : O⟦X⟧) := by
    rw [Units.val_mul]
    calc PowerSeries.C (ϖ ^ m i) * (((u i : O⟦X⟧ˣ) : O⟦X⟧) * (w : O⟦X⟧)) * (P i : O⟦X⟧)
      _ = PowerSeries.C (ϖ ^ m i) * ((u i : O⟦X⟧ˣ) : O⟦X⟧) * (P i : O⟦X⟧) * (w : O⟦X⟧) := by ring
      _ = PowerSeries.C (ϖ ^ m' i) * ((v i : O⟦X⟧ˣ) : O⟦X⟧) * (Q i : O⟦X⟧) := hw
  obtain ⟨hm_eq, _, hPQ_eq⟩ :=
    (PowerSeries.C_pow_mul_unit_mul_inj hϖ (hP i hi) (hQ i hi)).mp heq
  exact ⟨hm_eq, hPQ_eq, Ideal.span_singleton_eq_span_singleton.mpr (hassoc i hi)⟩

end FiniteProductUpgrade

/-! ### 2. Asymptotic $(\mu, \lambda)$ Class-Number Upgrade and Finite-Level Isomorphism Upgrade -/

section AsymptoticAndFiniteLevelUpgrade

private lemma quadratic_lt_two_pow : ∀ n : ℕ, n * n < 2 ^ (n + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by
    have ih := quadratic_lt_two_pow (n + 3)
    have hstep : (n + 4) * (n + 4) < 2 * ((n + 3) * (n + 3)) := by nlinarith
    have hpow : 2 ^ (n + 4 + 2) = 2 * 2 ^ (n + 3 + 2) := by
      rw [show n + 4 + 2 = (n + 3 + 2) + 1 by omega, pow_succ']
    omega

/-- **Asymptotic uniqueness of $(\mu, \lambda, \nu)$ from infinitely many levels.** For $p \ge 2$
and integers $\mu_1, \mu_2, \lambda_1, \lambda_2, \nu_1, \nu_2 \in \mathbb{Z}$, if for every
$N \in \mathbb{N}$ there exists $n \ge N$ such that
$\mu_1 p^n + \lambda_1 n + \nu_1 = \mu_2 p^n + \lambda_2 n + \nu_2$, then $\mu_1 = \mu_2$,
$\lambda_1 = \lambda_2$, and $\nu_1 = \nu_2$. -/
theorem eq_of_forall_exists_ge_pow_mul_add_mul_add_eq {p : ℕ} (hp : 2 ≤ p)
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
      have hq := quadratic_lt_two_pow (n - 2)
      have hn2 : n - 2 + 2 = n := by omega
      rwa [hn2] at hq
    have hBn_nat : B * n + B < 2 ^ n := by
      set m : ℕ := n - 2
      have hm : n = m + 2 := by omega
      have hB_ge : 4 ≤ B := by omega
      have hm3 : 3 * B + 2 ≤ m := by omega
      have h1 : B * (m + 2) + B ≤ m * m := by nlinarith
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
      calc |(l₁ - l₂) * (n : ℤ) + (ν₁ - ν₂)|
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
    linarith
  subst hμ
  obtain ⟨n₁, _, h₁⟩ := h 0
  obtain ⟨n₂, hn₂, h₂⟩ := h (n₁ + 1)
  have hdiff : (l₁ - l₂) * ((n₂ : ℤ) - (n₁ : ℤ)) = 0 := by linear_combination h₂ - h₁
  have hsub_ne : (n₂ : ℤ) - (n₁ : ℤ) ≠ 0 := by omega
  have hl : l₁ = l₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsub_ne)
  subst hl
  have hν : ν₁ = ν₂ := by linear_combination h₁
  exact ⟨rfl, rfl, hν⟩

/-- **Finite-level integer valuation upgrade.** If $v_i \le w_i$ in $\mathbb{Z}$ for every
$i \in S$ and $\sum_{i \in S} v_i = \sum_{i \in S} w_i$, then $v_i = w_i$ for every $i \in S$. -/
theorem forall_eq_of_forall_le_of_sum_eq_int {ι : Type*} {S : Finset ι} {v w : ι → ℤ}
    (hle : ∀ i ∈ S, v i ≤ w i) (hsum : ∑ i ∈ S, v i = ∑ i ∈ S, w i) :
    ∀ i ∈ S, v i = w i := by
  have hdiff_zero : ∑ i ∈ S, (w i - v i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hnonneg : ∀ i ∈ S, 0 ≤ w i - v i := fun i hi ↦ sub_nonneg.mpr (hle i hi)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
  exact fun i hi ↦ (sub_eq_zero.mp (hall_zero i hi)).symm

/-- **Finite-level natural-number valuation upgrade.** If $v_i \le w_i$ in $\mathbb{N}$ for every
$i \in S$ and $\sum_{i \in S} v_i = \sum_{i \in S} w_i$, then $v_i = w_i$ for every $i \in S$. -/
theorem forall_eq_of_forall_le_of_sum_eq_nat {ι : Type*} {S : Finset ι} {v w : ι → ℕ}
    (hle : ∀ i ∈ S, v i ≤ w i) (hsum : ∑ i ∈ S, v i = ∑ i ∈ S, w i) :
    ∀ i ∈ S, v i = w i := by
  have hcast : ∑ i ∈ S, (v i : ℤ) = ∑ i ∈ S, (w i : ℤ) := by
    exact_mod_cast hsum
  have hle_z : ∀ i ∈ S, (v i : ℤ) ≤ (w i : ℤ) := fun i hi ↦ Nat.cast_le.mpr (hle i hi)
  have heq_z := forall_eq_of_forall_le_of_sum_eq_int hle_z hcast
  exact fun i hi ↦ Nat.cast_inj.mp (heq_z i hi)

/-- **Finite-level multiplicative cardinality upgrade.** If $0 < a_i \le b_i$ in $\mathbb{N}$ for
every $i \in S$ and $\prod_{i \in S} a_i = \prod_{i \in S} b_i$, then $a_i = b_i$ for every
$i \in S$. -/
theorem forall_eq_of_forall_pos_of_forall_le_of_prod_eq {ι : Type*} {S : Finset ι} {a b : ι → ℕ}
    (hpos : ∀ i ∈ S, 0 < a i) (hle : ∀ i ∈ S, a i ≤ b i)
    (hprod : ∏ i ∈ S, a i = ∏ i ∈ S, b i) :
    ∀ i ∈ S, a i = b i := by
  classical
  intro i hi
  by_contra hne
  have hlt : a i < b i := lt_of_le_of_ne (hle i hi) hne
  have hrest_pos : 0 < ∏ j ∈ S.erase i, a j :=
    Finset.prod_pos fun j hj ↦ hpos j (Finset.mem_of_mem_erase hj)
  have hrest_le : ∏ j ∈ S.erase i, a j ≤ ∏ j ∈ S.erase i, b j :=
    Finset.prod_le_prod fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  have hstrict :
      a i * (∏ j ∈ S.erase i, a j) < b i * (∏ j ∈ S.erase i, b j) := by
    calc a i * (∏ j ∈ S.erase i, a j)
      _ < b i * (∏ j ∈ S.erase i, a j) := Nat.mul_lt_mul_of_pos_right hlt hrest_pos
      _ ≤ b i * (∏ j ∈ S.erase i, b j) := Nat.mul_le_mul_left (b i) hrest_le
  rw [Finset.mul_prod_erase S a hi, Finset.mul_prod_erase S b hi] at hstrict
  exact hstrict.ne hprod

/-- **Surjective finite-module product upgrade to $R$-linear isomorphism.** If
$\pi_i : N_i \to_R M_i$ is a surjective $R$-linear map between finite $R$-modules for each
$i \in S$ and $\prod_{i \in S} \lvert M_i \rvert = \prod_{i \in S} \lvert N_i \rvert$, then every
$\pi_i$ ($i \in S$) is bijective with $\lvert M_i \rvert = \lvert N_i \rvert$. -/
theorem forall_card_eq_and_bijective_of_surjective_of_prod_card_eq
    {ι R : Type*} [CommRing R] {S : Finset ι}
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hfinN : ∀ i ∈ S, Finite (N i))
    {π : ∀ i, N i →ₗ[R] M i} (hsurj : ∀ i ∈ S, Function.Surjective (π i))
    (hprod : (∏ i ∈ S, Nat.card (M i)) = ∏ i ∈ S, Nat.card (N i)) :
    ∀ i ∈ S, Nat.card (M i) = Nat.card (N i) ∧ Function.Bijective (π i) := by
  have hfinM : ∀ i ∈ S, Finite (M i) := fun i hi ↦ by
    have hfn := hfinN i hi
    exact Finite.of_surjective (π i) (hsurj i hi)
  have hposM : ∀ i ∈ S, 0 < Nat.card (M i) := fun i hi ↦ by
    have hfm := hfinM i hi
    exact Nat.card_pos
  have hle_card : ∀ i ∈ S, Nat.card (M i) ≤ Nat.card (N i) := fun i hi ↦ by
    have hfn := hfinN i hi
    exact Nat.card_le_card_of_surjective (π i) (hsurj i hi)
  have heq_card := forall_eq_of_forall_pos_of_forall_le_of_prod_eq hposM hle_card hprod
  intro i hi
  have hfn := hfinN i hi
  have hfm := hfinM i hi
  let _instFinN : Fintype (N i) := Fintype.ofFinite (N i)
  let _instFinM : Fintype (M i) := Fintype.ofFinite (M i)
  have hcard_fin : Fintype.card (N i) = Fintype.card (M i) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (heq_card i hi).symm
  have hbij : Function.Bijective (π i) :=
    (Fintype.bijective_iff_surjective_and_card (π i)).mpr ⟨hsurj i hi, hcard_fin⟩
  exact ⟨heq_card i hi, hbij⟩

/-- Canonical $R$-linear isomorphism $N_i \simeq_R M_i$ extracted at any $i \in S$ under the
hypotheses of `forall_card_eq_and_bijective_of_surjective_of_prod_card_eq`. -/
noncomputable def linearEquivOfSurjectiveProdCardEq
    {ι R : Type*} [CommRing R] {S : Finset ι}
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hfinN : ∀ i ∈ S, Finite (N i))
    {π : ∀ i, N i →ₗ[R] M i} (hsurj : ∀ i ∈ S, Function.Surjective (π i))
    (hprod : (∏ i ∈ S, Nat.card (M i)) = ∏ i ∈ S, Nat.card (N i))
    {i : ι} (hi : i ∈ S) : N i ≃ₗ[R] M i :=
  LinearEquiv.ofBijective (π i)
    ((forall_card_eq_and_bijective_of_surjective_of_prod_card_eq hfinN hsurj hprod i hi).2)

/-- Forward evaluation of `linearEquivOfSurjectiveProdCardEq`. -/
@[scoped simp]
theorem linearEquivOfSurjectiveProdCardEq_apply
    {ι R : Type*} [CommRing R] {S : Finset ι}
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hfinN : ∀ i ∈ S, Finite (N i))
    {π : ∀ i, N i →ₗ[R] M i} (hsurj : ∀ i ∈ S, Function.Surjective (π i))
    (hprod : (∏ i ∈ S, Nat.card (M i)) = ∏ i ∈ S, Nat.card (N i))
    {i : ι} (hi : i ∈ S) (x : N i) :
    linearEquivOfSurjectiveProdCardEq hfinN hsurj hprod hi x = π i x :=
  rfl

/-- **Lexicographic $(\mu, \lambda)$ asymptotic sum upgrade across $\Psi^-$.** For $p \ge 2$, if
$\mu_i \le \mu'_i$ and $(\mu_i = \mu'_i \implies \lambda_i \le \lambda'_i)$ for every $i \in S$,
and for infinitely many $n \in \mathbb{N}$ one has
$\sum_{i \in S} (\mu_i p^n + \lambda_i n + \nu_i) =
\sum_{i \in S} (\mu'_i p^n + \lambda'_i n + \nu'_i)$, then $\sum_{i \in S} \nu_i =
\sum_{i \in S} \nu'_i$, and simultaneously for every $i \in S$, $\mu_i = \mu'_i$ and
$\lambda_i = \lambda'_i$. -/
theorem forall_mu_and_lambda_eq_of_asymptotic_sum_eq
    {ι : Type*} {p : ℕ} (hp : 2 ≤ p) {S : Finset ι}
    {μ μ' lam lam' : ι → ℕ} {ν ν' : ι → ℤ}
    (hμ_le : ∀ i ∈ S, μ i ≤ μ' i)
    (hlam_le : ∀ i ∈ S, μ i = μ' i → lam i ≤ lam' i)
    (hasymp : ∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ S, ((μ i : ℤ) * (p : ℤ) ^ n + (lam i : ℤ) * (n : ℤ) + ν i)) =
        ∑ i ∈ S, ((μ' i : ℤ) * (p : ℤ) ^ n + (lam' i : ℤ) * (n : ℤ) + ν' i)) :
    (∑ i ∈ S, ν i = ∑ i ∈ S, ν' i) ∧
      ∀ i ∈ S, μ i = μ' i ∧ lam i = lam' i := by
  have hsum_lin : ∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ S, (μ i : ℤ)) * (p : ℤ) ^ n + (∑ i ∈ S, (lam i : ℤ)) * (n : ℤ) + (∑ i ∈ S, ν i) =
        (∑ i ∈ S, (μ' i : ℤ)) * (p : ℤ) ^ n +
          (∑ i ∈ S, (lam' i : ℤ)) * (n : ℤ) + (∑ i ∈ S, ν' i) := fun N ↦ by
    obtain ⟨n, hn, heq⟩ := hasymp N
    refine ⟨n, hn, ?_⟩
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at heq
    exact heq
  obtain ⟨hμ_sum_z, hlam_sum_z, hν_sum⟩ :=
    eq_of_forall_exists_ge_pow_mul_add_mul_add_eq hp hsum_lin
  have hμ_sum : ∑ i ∈ S, μ i = ∑ i ∈ S, μ' i := by exact_mod_cast hμ_sum_z
  have hlam_sum : ∑ i ∈ S, lam i = ∑ i ∈ S, lam' i := by exact_mod_cast hlam_sum_z
  have hμ_all : ∀ i ∈ S, μ i = μ' i := forall_eq_of_forall_le_of_sum_eq_nat hμ_le hμ_sum
  have hlam_le_all : ∀ i ∈ S, lam i ≤ lam' i := fun i hi ↦ hlam_le i hi (hμ_all i hi)
  have hlam_all : ∀ i ∈ S, lam i = lam' i :=
    forall_eq_of_forall_le_of_sum_eq_nat hlam_le_all hlam_sum
  exact ⟨hν_sum, fun i hi ↦ ⟨hμ_all i hi, hlam_all i hi⟩⟩

/-- **Iwasawa coinvariant tower upgrade to
$\mathrm{char}_{\mathcal{O}\llbracket X \rrbracket}(X_\chi) = (G_\chi)$ across $\Psi^-$.** Over a
complete mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$ with finite residue
field, if each $X_\chi$ and $\mathcal{O}\llbracket X \rrbracket / (G_\chi)$ ($G_\chi \neq 0$) has
finite $\omega_{p, n}$-coinvariants for all $n \in \mathbb{N}$,
$(G_\chi) \le \mathrm{char}_{\mathcal{O}\llbracket X \rrbracket}(X_\chi)$ for all $\chi \in S$,
and the minus-part $p$-adic valuation sums match up to a constant shift $\Delta\nu \in \mathbb{Z}$
at infinitely many levels $n$, then simultaneously for every $\chi \in S$: $X_\chi$ is torsion,
$\mu_{\mathcal{O}}(X_\chi) = \mu_{\mathcal{O}}(G_\chi)$,
$\lambda_{\mathcal{O}}(X_\chi) = \lambda_{\mathcal{O}}(G_\chi)$, and
$\mathrm{char}_{\mathcal{O}\llbracket X \rrbracket}(X_\chi) = (G_\chi)$. -/
theorem forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum
    {ι : Type*} {p : ℕ} [hp : Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) p] {S : Finset ι}
    {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module O⟦X⟧ (X i)]
    [∀ i, Module.Finite O⟦X⟧ (X i)] {G : ι → O⟦X⟧} {Δν : ℤ}
    (hfinX : ∀ i ∈ S, ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i)))
    (hfinG : ∀ i ∈ S, ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i})))
    (hG : ∀ i ∈ S, G i ≠ 0)
    (hle : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ (X i))
    (hasymp : ∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i))) : ℤ)) =
      (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ)) +
        Δν) :
    ∀ i ∈ S,
      Module.IsTorsion O⟦X⟧ (X i) ∧
      TauCeti.Iwasawa.muInvariant O (X i) = TauCeti.Iwasawa.seriesMu O (G i) ∧
      TauCeti.Iwasawa.lambdaInvariant O (X i) = TauCeti.Iwasawa.seriesLambda O (G i) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (X i) = Ideal.span {G i} := by
  have htorsX : ∀ i ∈ S, Module.IsTorsion O⟦X⟧ (X i) := fun i hi ↦
    Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries (hfinX i hi)
  have hexX : ∀ i : ι, ∃ (N₁ : ℕ) (ν₁ : ℤ), i ∈ S → ∀ n ≥ N₁,
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i))) : ℤ) =
        (Iwasawa.residueDegree p O : ℤ) *
            (TauCeti.Iwasawa.muInvariant O (X i) : ℤ) * (p : ℤ) ^ n +
          (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O (X i) : ℤ) * (n : ℤ) + ν₁ := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨N₁, ν₁, hN₁⟩ :=
        Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries (hfinX i hi)
      exact ⟨N₁, ν₁, fun _ n hn ↦ (hN₁ n hn).2⟩
    · exact ⟨0, 0, fun h ↦ False.elim (hi h)⟩
  have hexG : ∀ i : ι, ∃ (N₂ : ℕ) (ν₂ : ℤ), i ∈ S → ∀ n ≥ N₂,
      (padicValNat p
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ) =
        (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.seriesMu O (G i) : ℤ) * (p : ℤ) ^ n +
          (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.seriesLambda O (G i) : ℤ) * (n : ℤ) + ν₂ := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨N₂, ν₂, hN₂⟩ :=
        Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries (hfinG i hi)
      refine ⟨N₂, ν₂, fun _ n hn ↦ ?_⟩
      rw [TauCeti.Iwasawa.seriesMu_def, TauCeti.Iwasawa.seriesLambda_def]
      exact (hN₂ n hn).2
    · exact ⟨0, 0, fun h ↦ False.elim (hi h)⟩
  choose N₁ ν₁ hN₁ using hexX
  choose N₂ ν₂ hN₂ using hexG
  let Nstar : ℕ := S.sup fun i ↦ max (N₁ i) (N₂ i)
  set fDeg := Iwasawa.residueDegree p O
  set eRam := Iwasawa.ramificationIndex p O
  have hf_pos : 0 < fDeg := Iwasawa.residueDegree_pos p O
  have he_pos : 0 < eRam := Iwasawa.ramificationIndex_pos p O
  have hlin : ∀ N : ℕ, ∃ n ≥ N,
      ((fDeg : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.muInvariant O (X i) : ℤ)) * (p : ℤ) ^ n +
        ((fDeg : ℤ) * (eRam : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.lambdaInvariant O (X i) : ℤ)) *
          (n : ℤ) + (∑ i ∈ S, ν₁ i) =
      ((fDeg : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.seriesMu O (G i) : ℤ)) * (p : ℤ) ^ n +
        ((fDeg : ℤ) * (eRam : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.seriesLambda O (G i) : ℤ)) *
          (n : ℤ) + ((∑ i ∈ S, ν₂ i) + Δν) := fun N ↦ by
    obtain ⟨n, hn_max, heq_n⟩ := hasymp (max N Nstar)
    have hnN : N ≤ n := (le_max_left N Nstar).trans hn_max
    have hnS : Nstar ≤ n := (le_max_right N Nstar).trans hn_max
    refine ⟨n, hnN, ?_⟩
    have hlhs : (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i))) : ℤ)) =
        ((fDeg : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.muInvariant O (X i) : ℤ)) * (p : ℤ) ^ n +
          ((fDeg : ℤ) * (eRam : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.lambdaInvariant O (X i) : ℤ)) *
            (n : ℤ) + (∑ i ∈ S, ν₁ i) := by
      have hcongr : (∑ i ∈ S, (padicValNat p
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i))) : ℤ)) =
          ∑ i ∈ S, ((fDeg : ℤ) * (TauCeti.Iwasawa.muInvariant O (X i) : ℤ) * (p : ℤ) ^ n +
            (fDeg : ℤ) * (eRam : ℤ) * (TauCeti.Iwasawa.lambdaInvariant O (X i) : ℤ) * (n : ℤ) +
            ν₁ i) :=
        Finset.sum_congr rfl fun i hi ↦
          hN₁ i hi n ((le_max_left _ _).trans ((Finset.le_sup hi).trans hnS))
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrhs : (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ)) =
        ((fDeg : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.seriesMu O (G i) : ℤ)) * (p : ℤ) ^ n +
          ((fDeg : ℤ) * (eRam : ℤ) * ∑ i ∈ S, (TauCeti.Iwasawa.seriesLambda O (G i) : ℤ)) *
            (n : ℤ) + (∑ i ∈ S, ν₂ i) := by
      have hcongr : (∑ i ∈ S, (padicValNat p
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ)) =
          ∑ i ∈ S, ((fDeg : ℤ) * (TauCeti.Iwasawa.seriesMu O (G i) : ℤ) * (p : ℤ) ^ n +
            (fDeg : ℤ) * (eRam : ℤ) * (TauCeti.Iwasawa.seriesLambda O (G i) : ℤ) * (n : ℤ) +
            ν₂ i) :=
        Finset.sum_congr rfl fun i hi ↦
          hN₂ i hi n ((le_max_right _ _).trans ((Finset.le_sup hi).trans hnS))
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, hrhs] at heq_n
    linear_combination heq_n
  obtain ⟨hμ_scaled, hlam_scaled, _⟩ :=
    eq_of_forall_exists_ge_pow_mul_add_mul_add_eq hp.out.two_le hlin
  have hf_ne_z : (fDeg : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hfe_ne_z : (fDeg : ℤ) * (eRam : ℤ) ≠ 0 :=
    mul_ne_zero hf_ne_z (Nat.cast_ne_zero.mpr he_pos.ne')
  have hμ_sum_z : ∑ i ∈ S, (TauCeti.Iwasawa.muInvariant O (X i) : ℤ) =
      ∑ i ∈ S, (TauCeti.Iwasawa.seriesMu O (G i) : ℤ) :=
    mul_left_cancel₀ hf_ne_z hμ_scaled
  have hlam_sum_z : ∑ i ∈ S, (TauCeti.Iwasawa.lambdaInvariant O (X i) : ℤ) =
      ∑ i ∈ S, (TauCeti.Iwasawa.seriesLambda O (G i) : ℤ) :=
    mul_left_cancel₀ hfe_ne_z hlam_scaled
  have hμ_sum : ∑ i ∈ S, TauCeti.Iwasawa.muInvariant O (X i) =
      ∑ i ∈ S, TauCeti.Iwasawa.seriesMu O (G i) := by exact_mod_cast hμ_sum_z
  have hlam_sum : ∑ i ∈ S, TauCeti.Iwasawa.lambdaInvariant O (X i) =
      ∑ i ∈ S, TauCeti.Iwasawa.seriesLambda O (G i) := by exact_mod_cast hlam_sum_z
  have hbounds : ∀ i ∈ S,
      TauCeti.Iwasawa.muInvariant O (X i) ≤ TauCeti.Iwasawa.seriesMu O (G i) ∧
      TauCeti.Iwasawa.lambdaInvariant O (X i) ≤ TauCeti.Iwasawa.seriesLambda O (G i) :=
    fun i hi ↦ seriesMu_and_seriesLambda_le_of_span_le_charIdeal (htorsX i hi) (hG i hi) (hle i hi)
  have hμ_eq_all :=
    forall_eq_of_forall_le_of_sum_eq_nat (fun i hi ↦ (hbounds i hi).1) hμ_sum
  have hlam_eq_all :=
    forall_eq_of_forall_le_of_sum_eq_nat (fun i hi ↦ (hbounds i hi).2) hlam_sum
  have hufd : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  intro i hi
  obtain ⟨f, hf_char⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := O⟦X⟧) (M := X i)).principal
  rw [Ideal.submodule_span_eq] at hf_char
  obtain ⟨_, hf_mu⟩ := muInvariant_eq_seriesMu_of_charIdeal_eq_span (htorsX i hi) hf_char
  obtain ⟨_, hf_lam⟩ := lambdaInvariant_eq_seriesLambda_of_charIdeal_eq_span (htorsX i hi) hf_char
  have hle_span : Ideal.span {G i} ≤ Ideal.span {f} := hf_char ▸ hle i hi
  have hspan_eq : Ideal.span {f} = Ideal.span {G i} :=
    TauCeti.Iwasawa.span_eq_of_le_of_seriesMu_eq_of_seriesLambda_eq hle_span (hG i hi)
      (hf_mu.symm.trans (hμ_eq_all i hi)) (hf_lam.symm.trans (hlam_eq_all i hi))
  exact ⟨htorsX i hi, hμ_eq_all i hi, hlam_eq_all i hi, hf_char.trans hspan_eq⟩

/-- Direct Fitting-ideal formulation of `forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum`:
starting from modular Fitting-ideal bounds $(G_\chi) \le \mathrm{Fitt}_0(X_\chi)$ across $\Psi^-$,
asymptotic matching of the minus-part coinvariant valuations upgrades every component simultaneously
to $\mathrm{char}_{\mathcal{O}\llbracket X \rrbracket}(X_\chi) = (G_\chi)$. -/
theorem forall_charIdeal_eq_span_of_fittingIdeal_and_coinvariant_sum
    {ι : Type*} {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) p] {S : Finset ι}
    {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module O⟦X⟧ (X i)]
    [∀ i, Module.Finite O⟦X⟧ (X i)] {G : ι → O⟦X⟧} {Δν : ℤ}
    (hfinX : ∀ i ∈ S, ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i)))
    (hfinG : ∀ i ∈ S, ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i})))
    (hG : ∀ i ∈ S, G i ≠ 0)
    (hfit : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.fittingIdeal O⟦X⟧ (X i) 0)
    (hasymp : ∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (X i))) : ℤ)) =
      (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ)) +
        Δν) :
    ∀ i ∈ S,
      Module.IsTorsion O⟦X⟧ (X i) ∧
      TauCeti.Iwasawa.muInvariant O (X i) = TauCeti.Iwasawa.seriesMu O (G i) ∧
      TauCeti.Iwasawa.lambdaInvariant O (X i) = TauCeti.Iwasawa.seriesLambda O (G i) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (X i) = Ideal.span {G i} := by
  have hufd : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hle : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ (X i) := fun i hi ↦ by
    have htors := Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries (hfinX i hi)
    exact (hfit i hi).trans (TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal htors)
  exact forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum hfinX hfinG hG hle hasymp

/-- Classical $\mathbb{Z}_p\llbracket X \rrbracket$ specialization of
`forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum` at $\Delta\nu = 0$. -/
theorem forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum_padicInt
    {ι : Type*} (p : ℕ) [Fact p.Prime] {S : Finset ι}
    {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℤ_[p]⟦X⟧ (X i)]
    [∀ i, Module.Finite ℤ_[p]⟦X⟧ (X i)] {G : ι → ℤ_[p]⟦X⟧}
    (hfinX : ∀ i ∈ S, ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (X i)))
    (hfinG : ∀ i ∈ S, ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G i})))
    (hG : ∀ i ∈ S, G i ≠ 0)
    (hle : ∀ i ∈ S, Ideal.span {G i} ≤ TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (X i))
    (hasymp : ∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (X i))) : ℤ)) =
      ∑ i ∈ S, (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {G i}))) :
          ℤ)) :
    ∀ i ∈ S,
      Module.IsTorsion ℤ_[p]⟦X⟧ (X i) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (X i) = TauCeti.Iwasawa.seriesMu ℤ_[p] (G i) ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (X i) = TauCeti.Iwasawa.seriesLambda ℤ_[p] (G i) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (X i) = Ideal.span {G i} := by
  refine forall_charIdeal_eq_span_of_asymptotic_coinvariant_sum (Δν := 0) hfinX hfinG hG hle ?_
  intro N
  obtain ⟨n, hn, heq⟩ := hasymp N
  exact ⟨n, hn, by rw [heq, add_zero]⟩

end AsymptoticAndFiniteLevelUpgrade

/-! ### 3. Multi-Character Classical Realizations and Trivial-Zero Sharpness -/

section MultiCharRealizationsAndSharpness

/-- **Ground realization 1: Regular-prime Bernoulli unit series over $\mathbb{Z}_p\llbracket X
\rrbracket$ for $p \ge 5$.** At every prime $p \ge 5$, both $3$ and $2$ are $p$-adic units in
$\mathbb{Z}_p$, so the analytic series $G_0 = C(3^{-1})(1 + X)$ and
$G_1 = C(2^{-1})(1 + \iota(X))$ corresponding to $-B_{1,\chi_{-3}}$ and $-B_{1,\chi_{-4}}$ are
units of $\mathbb{Z}_p\llbracket X \rrbracket$ with $\mu = \lambda = 0$ satisfying
$\mathrm{char}(0) = (1) = (G_i)$. -/
theorem padicRegularBernoulliUnit_upgrade (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ u₃ u₂ : ℤ_[p]ˣ,
      (3 : ℤ_[p]) * (u₃ : ℤ_[p]) = 1 ∧
      (2 : ℤ_[p]) * (u₂ : ℤ_[p]) = 1 ∧
      let G : Fin 2 → ℤ_[p]⟦X⟧ := fun i ↦
        if i = 0 then PowerSeries.C (u₃ : ℤ_[p]) * (1 + PowerSeries.X)
        else PowerSeries.C (u₂ : ℤ_[p]) * (1 + Iwasawa.involutionParam ℤ_[p])
      ∀ i : Fin 2,
        IsUnit (G i) ∧
        TauCeti.Iwasawa.seriesMu ℤ_[p] (G i) = 0 ∧
        TauCeti.Iwasawa.seriesLambda ℤ_[p] (G i) = 0 ∧
        TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ PUnit = Ideal.span {G i} := by
  have h3_ndvd : ¬ p ∣ 3 := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2_ndvd : ¬ p ∣ 2 := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hu3 : IsUnit (3 : ℤ_[p]) := isUnit_natCast_padicInt_of_not_dvd (n := 3) h3_ndvd
  have hu2 : IsUnit (2 : ℤ_[p]) := isUnit_natCast_padicInt_of_not_dvd (n := 2) h2_ndvd
  refine ⟨hu3.unit⁻¹, hu2.unit⁻¹, IsUnit.mul_val_inv hu3, IsUnit.mul_val_inv hu2, ?_⟩
  intro G
  have hG0 : G 0 = PowerSeries.C ((hu3.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (1 + PowerSeries.X) := rfl
  have hG1 : G 1 =
      PowerSeries.C ((hu2.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (1 + Iwasawa.involutionParam ℤ_[p]) := rfl
  have h1X_unit : IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv_unit : IsUnit (1 + Iwasawa.involutionParam ℤ_[p]) :=
    isUnit_iff_exists_inv.mpr ⟨1 + PowerSeries.X,
      (mul_comm _ _).trans (Iwasawa.one_add_X_mul_one_add_involutionParam ℤ_[p])⟩
  have hG_unit : ∀ i : Fin 2, IsUnit (G i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hG0]
      exact IsUnit.mul ((hu3.unit⁻¹.isUnit).map PowerSeries.C) h1X_unit
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hG1]
      exact IsUnit.mul ((hu2.unit⁻¹.isUnit).map PowerSeries.C) hinv_unit
  intro i
  have hui := hG_unit i
  refine ⟨hui, TauCeti.Iwasawa.seriesMu_of_isUnit hui,
    TauCeti.Iwasawa.seriesLambda_of_isUnit hui, ?_⟩
  rw [TauCeti.Iwasawa.charIdeal_of_subsingleton, Ideal.span_singleton_eq_top.mpr hui]

/-- **Ground realization 2: Nontrivial two-character vertical-plus-horizontal Weierstrass upgrade
over $\mathbb{Z}_p\llbracket X \rrbracket$.** For every odd prime $p$, let
$X_0 = \mathbb{Z}_p\llbracket X \rrbracket / (p)$ and
$X_1 = \mathbb{Z}_p\llbracket X \rrbracket / (X - p)$, and let
$G_0 = (1 + X) p$, $G_1 = (1 + \iota(X))(X - p)$. Then $G_0 G_1 = p(X - p)$, the minus-part
coinvariant valuation sum equals $p^n + n + 1$ for every $n \in \mathbb{N}$, and Wiles's
simultaneous upgrade yields $\mathrm{char}(X_i) = (G_i)$ for both $i \in \mathrm{Fin}\ 2$. -/
theorem padicVerticalHorizontal_simultaneous_upgrade (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    let f₀ : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p])
    let f₁ : ℤ_[p]⟦X⟧ := ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)
    let f : Fin 2 → ℤ_[p]⟦X⟧ := fun i ↦ if i = 0 then f₀ else f₁
    let G : Fin 2 → ℤ_[p]⟦X⟧ := fun i ↦
      if i = 0 then (1 + PowerSeries.X) * f₀ else (1 + Iwasawa.involutionParam ℤ_[p]) * f₁
    G 0 * G 1 = f 0 * f 1 ∧
      (∀ n : ℕ,
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f 0}))) +
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f 1}))) =
          p ^ n + (n + 1)) ∧
      ∀ i : Fin 2,
        Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f i}) ∧
        TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f i}) = Ideal.span {G i} := by
  intro f₀ f₁ f G
  have hf0 : f 0 = f₀ := rfl
  have hf1 : f 1 = f₁ := rfl
  have hG0 : G 0 = (1 + PowerSeries.X) * f₀ := rfl
  have hG1 : G 1 = (1 + Iwasawa.involutionParam ℤ_[p]) * f₁ := rfl
  have hmul_G : G 0 * G 1 = f 0 * f 1 := by
    rw [hG0, hG1, hf0, hf1]
    calc ((1 + PowerSeries.X) * f₀) * ((1 + Iwasawa.involutionParam ℤ_[p]) * f₁)
      _ = ((1 + PowerSeries.X) * (1 + Iwasawa.involutionParam ℤ_[p])) * (f₀ * f₁) := by ring
      _ = 1 * (f₀ * f₁) := by rw [Iwasawa.one_add_X_mul_one_add_involutionParam]
      _ = f₀ * f₁ := one_mul _
  obtain ⟨hnt₀, _, _, _, hval₀⟩ := Iwasawa.padicInt_vertical_growth_witness p
  obtain ⟨hnt₁, _, _, _, hval₁⟩ := Iwasawa.padicInt_horizontal_growth_witness p hp
  have hufd : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hf₀_ne : f₀ ≠ 0 :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hf₁_ne : f₁ ≠ 0 :=
    Polynomial.coe_eq_zero_iff.not.mpr (Polynomial.monic_X_sub_C (p : ℤ_[p])).ne_zero
  have h1X_unit : IsUnit (1 + PowerSeries.X : ℤ_[p]⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv_unit : IsUnit (1 + Iwasawa.involutionParam ℤ_[p]) :=
    isUnit_iff_exists_inv.mpr ⟨1 + PowerSeries.X,
      (mul_comm _ _).trans (Iwasawa.one_add_X_mul_one_add_involutionParam ℤ_[p])⟩
  have hG_ne : ∀ i ∈ (Finset.univ : Finset (Fin 2)), G i ≠ 0 := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      rw [hG0]
      exact mul_ne_zero h1X_unit.ne_zero hf₀_ne
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hG1]
      exact mul_ne_zero hinv_unit.ne_zero hf₁_ne
  have hdvd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), f i ∣ G i := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      rw [hf0, hG0]
      exact ⟨1 + PowerSeries.X, mul_comm _ _⟩
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hf1, hG1]
      exact ⟨1 + Iwasawa.involutionParam ℤ_[p], mul_comm _ _⟩
  have hprod_eq : (∏ i : Fin 2, f i) = ∏ i : Fin 2, G i := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hmul_G]
  have hassoc :=
    forall_associated_of_prod_associated_of_dvd hdvd hG_ne (hprod_eq ▸ Associated.refl _)
  refine ⟨hmul_G, fun n ↦ ?_, fun i ↦ ?_⟩
  · rw [hf0, hf1, (hval₀ n).2.2, (hval₁ n).2.2]
  · have ha := hassoc i (Finset.mem_univ i)
    by_cases hi : i = 0
    · subst hi
      rw [hf0]
      refine ⟨hnt₀, ?_⟩
      rw [TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf₀_ne]
      exact Ideal.span_singleton_eq_span_singleton.mpr (hf0 ▸ ha)
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hf1]
      refine ⟨hnt₁, ?_⟩
      rw [TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf₁_ne]
      exact Ideal.span_singleton_eq_span_singleton.mpr (hf1 ▸ ha)

/-- **Ground realization 3: Two-character polynomial family over $\mathbb{Z}[X]$ with non-equal
generators upgrading via product identity.** For $f_0 = X - 3, G_0 = -(X - 3)$ and
$f_1 = X^2 + 1, G_1 = -(X^2 + 1)$ in $\mathbb{Z}[X]$, one has $f_i \neq G_i$, $f_i \mid G_i$, and
$f_0 f_1 = G_0 G_1$, upgrading simultaneously to `Ideal.span {f i} = Ideal.span {G i}` for both
$i \in \mathrm{Fin}\ 2$. -/
theorem intPoly_twoChar_simultaneous_upgrade :
    let f : Fin 2 → ℤ[X] := fun i ↦
      if i = 0 then Polynomial.X - Polynomial.C 3 else Polynomial.X ^ 2 + 1
    let G : Fin 2 → ℤ[X] := fun i ↦
      if i = 0 then -(Polynomial.X - Polynomial.C 3) else -(Polynomial.X ^ 2 + 1)
    (∏ i : Fin 2, f i) = (∏ i : Fin 2, G i) ∧
      ∀ i : Fin 2,
        f i ≠ G i ∧
        Associated (f i) (G i) ∧
        Ideal.span {f i} = Ideal.span {G i} := by
  intro f G
  have hf0 : f 0 = Polynomial.X - Polynomial.C 3 := rfl
  have hf1 : f 1 = Polynomial.X ^ 2 + 1 := rfl
  have hG0 : G 0 = -(Polynomial.X - Polynomial.C 3) := rfl
  have hG1 : G 1 = -(Polynomial.X ^ 2 + 1) := rfl
  have hprod : (∏ i : Fin 2, f i) = ∏ i : Fin 2, G i := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hf0, hf1, hG0, hG1]
    ring
  have hdvd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), f i ∣ G i := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      rw [hf0, hG0]
      exact ⟨-1, by ring⟩
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hf1, hG1]
      exact ⟨-1, by ring⟩
  have hG_ne : ∀ i ∈ (Finset.univ : Finset (Fin 2)), G i ≠ 0 := by
    intro i _
    by_cases hi : i = 0
    · subst hi
      rw [hG0]
      exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C (3 : ℤ)).ne_zero
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hG1]
      intro h0
      have hc := congrArg (fun P : ℤ[X] ↦ P.eval 0) (neg_eq_zero.mp h0)
      simp at hc
  have hassoc :=
    forall_associated_of_prod_associated_of_dvd hdvd hG_ne (hprod ▸ Associated.refl _)
  refine ⟨hprod, fun i ↦ ?_⟩
  have ha := hassoc i (Finset.mem_univ i)
  refine ⟨?_, ha, Ideal.span_singleton_eq_span_singleton.mpr ha⟩
  by_cases hi : i = 0
  · subst hi
    rw [hf0, hG0]
    intro heq
    have hval := congrArg (fun P : ℤ[X] ↦ P.eval 0) heq
    simp at hval
  · have hi1 : i = 1 := by omega
    subst hi1
    rw [hf1, hG1]
    intro heq
    have hval := congrArg (fun P : ℤ[X] ↦ P.eval 0) heq
    simp at hval

/-- **Sharpness counterexample (ii-a): A trivial zero ($G_1 = 0$) destroys product cancellation
over $\mathbb{Z}[X]$.** On $\mathrm{Fin}\ 2$, setting $f_0 = 1, G_0 = X$ and $f_1 = 0, G_1 = 0$
satisfies $f_i \mid G_i$ for all $i$ and $\prod_i f_i = 0 = \prod_i G_i$, yet at the non-vanishing
index $i = 0$ ($f_0 \neq 0, G_0 \neq 0$) one has $\neg \mathrm{Associated}\ f_0\ G_0$ and
$(G_0) \subsetneq (f_0)$. -/
theorem trivial_zero_breaks_product_upgrade_poly_sharpness :
    let f : Fin 2 → ℤ[X] := fun i ↦ if i = 0 then 1 else 0
    let G : Fin 2 → ℤ[X] := fun i ↦ if i = 0 then Polynomial.X else 0
    (∀ i : Fin 2, f i ∣ G i) ∧
      (∏ i : Fin 2, f i) = 0 ∧
      (∏ i : Fin 2, G i) = 0 ∧
      Associated (∏ i : Fin 2, f i) (∏ i : Fin 2, G i) ∧
      f 0 ≠ 0 ∧
      G 0 ≠ 0 ∧
      ¬ Associated (f 0) (G 0) ∧
      Ideal.span {G 0} < Ideal.span {f 0} := by
  intro f G
  have hf0 : f 0 = 1 := rfl
  have hf1 : f 1 = 0 := rfl
  have hG0 : G 0 = Polynomial.X := rfl
  have hG1 : G 1 = 0 := rfl
  have hdvd : ∀ i : Fin 2, f i ∣ G i := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hf0]
      exact one_dvd _
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hG1]
      exact dvd_zero _
  have hprod : (∏ i : Fin 2, f i) = 0 ∧ (∏ i : Fin 2, G i) = 0 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hf1, hG1]
    exact ⟨mul_zero _, mul_zero _⟩
  have hnot_unit : ¬ IsUnit (Polynomial.X : ℤ[X]) := Polynomial.not_isUnit_X
  have hnot_assoc : ¬ Associated (f 0) (G 0) := by
    rw [hf0, hG0]
    exact fun h ↦ hnot_unit (associated_one_iff_isUnit.mp h.symm)
  have hlt : Ideal.span {G 0} < Ideal.span {f 0} := by
    rw [hf0, hG0, Ideal.span_singleton_one]
    exact lt_top_iff_ne_top.mpr (mt Ideal.span_singleton_eq_top.mp hnot_unit)
  have hassoc_prod : Associated (∏ i : Fin 2, f i) (∏ i : Fin 2, G i) := by
    rw [hprod.1, hprod.2]
  exact ⟨hdvd, hprod.1, hprod.2, hassoc_prod, hf0.symm ▸ one_ne_zero,
    hG0.symm ▸ Polynomial.X_ne_zero, hnot_assoc, hlt⟩

/-- **Sharpness counterexample (ii-b): A trivial zero ($G_1 = 0$) destroys product cancellation
over $\mathbb{Z}_p\llbracket X \rrbracket$.** On $\mathrm{Fin}\ 2$, setting $f_0 = 1, G_0 = X$ and
$f_1 = 0, G_1 = 0$ in $\mathbb{Z}_p\llbracket X \rrbracket$ satisfies $f_i \mid G_i$ for all $i$
and $\prod_i f_i = 0 = \prod_i G_i$, yet at $i = 0$ ($f_0 \neq 0, G_0 \neq 0$) one has
$\neg \mathrm{Associated}\ f_0\ G_0$ and $(G_0) \subsetneq (f_0)$. -/
theorem trivial_zero_breaks_product_upgrade_padic_sharpness (p : ℕ) [Fact p.Prime] :
    let f : Fin 2 → ℤ_[p]⟦X⟧ := fun i ↦ if i = 0 then 1 else 0
    let G : Fin 2 → ℤ_[p]⟦X⟧ := fun i ↦ if i = 0 then PowerSeries.X else 0
    (∀ i : Fin 2, f i ∣ G i) ∧
      (∏ i : Fin 2, f i) = 0 ∧
      (∏ i : Fin 2, G i) = 0 ∧
      Associated (∏ i : Fin 2, f i) (∏ i : Fin 2, G i) ∧
      f 0 ≠ 0 ∧
      G 0 ≠ 0 ∧
      ¬ Associated (f 0) (G 0) ∧
      Ideal.span {G 0} < Ideal.span {f 0} := by
  intro f G
  have hf0 : f 0 = 1 := rfl
  have hf1 : f 1 = 0 := rfl
  have hG0 : G 0 = PowerSeries.X := rfl
  have hG1 : G 1 = 0 := rfl
  have hdvd : ∀ i : Fin 2, f i ∣ G i := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hf0]
      exact one_dvd _
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [hG1]
      exact dvd_zero _
  have hprod : (∏ i : Fin 2, f i) = 0 ∧ (∏ i : Fin 2, G i) = 0 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hf1, hG1]
    exact ⟨mul_zero _, mul_zero _⟩
  have hnot_assoc_1X : ¬ Associated (1 : ℤ_[p]⟦X⟧) (PowerSeries.X : ℤ_[p]⟦X⟧) :=
    (TauCeti.Iwasawa.not_associated_one_X_padic p).2.2.2
  have hnot_assoc : ¬ Associated (f 0) (G 0) := by
    rwa [hf0, hG0]
  have hnot_unit : ¬ IsUnit (PowerSeries.X : ℤ_[p]⟦X⟧) :=
    fun hu ↦ hnot_assoc_1X (associated_one_iff_isUnit.mpr hu).symm
  have hlt : Ideal.span {G 0} < Ideal.span {f 0} := by
    rw [hf0, hG0, Ideal.span_singleton_one]
    exact lt_top_iff_ne_top.mpr (mt Ideal.span_singleton_eq_top.mp hnot_unit)
  have hassoc_prod : Associated (∏ i : Fin 2, f i) (∏ i : Fin 2, G i) := by
    rw [hprod.1, hprod.2]
  exact ⟨hdvd, hprod.1, hprod.2, hassoc_prod, hf0.symm ▸ one_ne_zero,
    hG0.symm ▸ PowerSeries.X_ne_zero, hnot_assoc, hlt⟩

end MultiCharRealizationsAndSharpness

end Iwasawa.CharacteristicClassnumberMatch
