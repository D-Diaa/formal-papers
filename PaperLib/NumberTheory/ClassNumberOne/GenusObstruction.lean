module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
public import TauCeti.NumberTheory.NumberField.ClassGroupElementaryTwoQuotient
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import PaperLib.NumberTheory.Zsqrtd.EulerRabinowitsch
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting

/-!
# Genus-Theory Obstructions, Prime Discriminants, and Hilbert Class Fields

This module establishes the genus-theoretic obstructions to class number one in imaginary quadratic
fields and the global class-field-theoretic characterizations of class number one for arbitrary
number fields:

1. **Vanishing $2$-rank, unique ramified prime, and prime-discriminant classification**: for any
   number field $F$ with $h_F = 1$, the elementary $2$-rank of $\mathrm{Cl}(\mathcal{O}_F)$ vanishes
   (`NumberField.twoRank_classGroup_eq_zero_of_classNumber_eq_one`). For an imaginary quadratic
   field $K$ with $h_K = 1$, Gauss's $2$-rank formula forces a unique ramified rational prime
   (`NumberField.ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one`,
   `NumberField.existsUnique_mem_ramifiedPrimes_of_classNumber_eq_one`), making $\mathrm{disc}(K)$ a
   negative prime discriminant in $\{-4, -8\} \cup \{-p : p \text{ prime}, p \equiv 3 \pmod 4\}$
   (`NumberField.isPrimeDiscriminant_discr_of_classNumber_eq_one`,
   `NumberField.discr_eq_neg_four_or_neg_eight_or_neg_prime_of_classNumber_eq_one`) and forcing the
   squarefree radicand $d < 0$ into $\{-1, -2\} \cup \{-p : p \text{ prime}, p \equiv 3 \pmod 4\}$.
2. **Congruence and composite-radicand obstructions**: for squarefree $d < -2$ with
   $d \not\equiv 1 \pmod 4$ (in particular $d = -p$ for a prime $p \equiv 1 \pmod 4$), $2$ divides
   $h_{\mathbb{Q}(\sqrt{d})}$ and $h_{\mathbb{Q}(\sqrt{d})} \ge 2$. More generally, if squarefree
   $d < 0$ has $k$ distinct prime divisors, then $2^{k - 1} \mid h_{\mathbb{Q}(\sqrt{d})}$, and
   $2^k \mid h_{\mathbb{Q}(\sqrt{d})}$ when $d \equiv 3 \pmod 4$.
3. **Dyadic congruence and inertness of $2$ beyond $d = -7$**: if squarefree $d < -7$ satisfies
   $h_{\mathbb{Q}(\sqrt{d})} = 1$, then $d \equiv 5 \pmod 8$ ($|d| \equiv 3 \pmod 8$ prime) and the
   rational prime $2$ is inert in $\mathbb{Q}(\sqrt{d})$.
4. **Hilbert class field triviality for arbitrary number fields**: for every number field $F$,
   $h_F = 1$, $[H_F : F] = 1$, $H_F = \bot$, $\mathrm{Subsingleton}\;\mathrm{Gal}(H_F/F)$, and
   complete splitting of every nonzero prime ideal of $\mathcal{O}_F$ in $H_F$ are equivalent
   (`TauCeti.ClassFieldTheory.tfae_classNumber_eq_one_hilbertClassField`).

## Main declarations

- `NumberField.twoRank_classGroup_eq_zero_of_classNumber_eq_one`: vanishing $2$-rank of
  $\mathrm{Cl}(\mathcal{O}_F)$ for any number field $F$ of class number $1$.
- `NumberField.ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one`,
  `NumberField.existsUnique_mem_ramifiedPrimes_of_classNumber_eq_one`: unique ramified rational
  prime in an imaginary quadratic field of class number $1$.
- `NumberField.isPrimeDiscriminant_discr_of_classNumber_eq_one`,
  `NumberField.discr_eq_neg_four_or_neg_eight_or_neg_prime_of_classNumber_eq_one`: prime
  discriminant classification of $\mathrm{disc}(K)$ when $h_K = 1$.
- `NumberField.radicand_eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one`,
  `QuadraticAlgebra.eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one`: squarefree radicand
  classification for $h_{\mathbb{Q}(\sqrt{d})} = 1$.
- `QuadraticAlgebra.two_dvd_classNumber_of_lt_neg_two_of_mod_four_ne_one`,
  `QuadraticAlgebra.two_dvd_classNumber_neg_prime_of_mod_four_eq_one`:
  $2 \mid h_{\mathbb{Q}(\sqrt{d})}$ for $d < -2$ with $d \not\equiv 1 \pmod 4$ and for $d = -p$ with
  $p \equiv 1 \pmod 4$.
- `QuadraticAlgebra.two_pow_card_primeFactors_sub_one_dvd_classNumber`,
  `QuadraticAlgebra.two_pow_card_primeFactors_dvd_classNumber_of_mod_four_eq_three`: $2$-power
  divisibility of $h_{\mathbb{Q}(\sqrt{d})}$ from prime factors of $|d|$.
- `QuadraticAlgebra.mod_eight_eq_five_of_lt_neg_seven_of_classNumber_eq_one`,
  `QuadraticAlgebra.isMaximal_span_two_of_lt_neg_seven_of_classNumber_eq_one`,
  `QuadraticAlgebra.ncard_primesOver_two_eq_one_of_lt_neg_seven_of_classNumber_eq_one`: dyadic
  congruence $d \equiv 5 \pmod 8$ and inertness of $2$ for $d < -7$ with class number $1$.
- `TauCeti.ClassFieldTheory.tfae_classNumber_eq_one_hilbertClassField`: five-way equivalence
  characterizing $h_F = 1$ via the Hilbert class field $H_F$ of an arbitrary number field $F$.
-/

@[expose] public section

open Polynomial NumberField
open scoped NumberField

/-! ### Part 1: Genus-theory necessity and prime-discriminant classification -/

namespace NumberField

section ArbitraryNumberField

variable {F : Type*} [Field F] [NumberField F]

/-- If a number field $F$ has class number $1$, the elementary $2$-rank of its ideal class group
$\mathrm{Cl}(\mathcal{O}_F)$ is $0$. -/
theorem twoRank_classGroup_eq_zero_of_classNumber_eq_one (hcl : NumberField.classNumber F = 1) :
    ClassGroup.twoRank (𝓞 F) = 0 := by
  have hle : 2 ^ ClassGroup.twoRank (𝓞 F) ≤ 1 := by
    simpa [hcl] using NumberField.two_pow_classGroupTwoRank_le_classNumber F
  exact Nat.eq_zero_of_not_pos fun hpos ↦ by
    have hpow : 2 ^ 1 ≤ 2 ^ ClassGroup.twoRank (𝓞 F) :=
      Nat.pow_le_pow_right (by omega) hpos
    omega

end ArbitraryNumberField

section ImaginaryQuadratic

private lemma eq_neg_one_or_neg_two_or_neg_prime_of_fundamentalDiscriminant_eq
    {d P : ℤ} (hd : d < 0) (hP : TauCeti.Multiquadratic.IsPrimeDiscriminant P)
    (hprod : P = TauCeti.Multiquadratic.fundamentalDiscriminant d) :
    (P = -4 ∧ d = -1) ∨ (P = -8 ∧ d = -2) ∨
      ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ P = -(p : ℤ) ∧ d = -(p : ℤ) := by
  rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP with hev | ⟨p, hp, hodd, rfl⟩
  · by_cases hd4 : d % 4 = 1
    · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4] at hprod
      rcases hev with rfl | rfl | rfl <;> omega
    · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hd4] at hprod
      rcases hev with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by omega⟩
      · omega
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · by_cases hd4 : d % 4 = 1
    · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4] at hprod
      have hneg : TauCeti.Multiquadratic.oddPrimeDiscriminant p < 0 := by omega
      have hp3 : p % 4 = 3 := (TauCeti.Multiquadratic.oddPrimeDiscriminant_neg_iff hodd).mp hneg
      have hpval : TauCeti.Multiquadratic.oddPrimeDiscriminant p = -(p : ℤ) :=
        TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hp3
      exact Or.inr (Or.inr ⟨p, hp, hp3, hpval, by omega⟩)
    · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hd4] at hprod
      have hmod := TauCeti.Multiquadratic.oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd
      omega

private lemma primeDiscriminant_of_ncard_ramifiedPrimes_eq_one
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : d < 0) (hram : (NumberField.ramifiedPrimes K).ncard = 1) :
    TauCeti.Multiquadratic.IsPrimeDiscriminant (NumberField.discr K) ∧
      ((NumberField.discr K = -4 ∧ d = -1) ∨
        (NumberField.discr K = -8 ∧ d = -2) ∨
        ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ NumberField.discr K = -(p : ℤ) ∧ d = -(p : ℤ)) := by
  obtain ⟨s, hs, hprod, hcard⟩ :=
    TauCeti.Multiquadratic.exists_finset_primeDiscriminant_ncard_ramifiedPrimes hmin hgen hsf
  have hscard : s.card = 1 := by omega
  obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hscard
  simp only [Finset.prod_singleton] at hprod
  have hP : TauCeti.Multiquadratic.IsPrimeDiscriminant P := hs P (Finset.mem_singleton_self P)
  have hdiscr : NumberField.discr K = P := by
    rw [TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf, ← hprod]
  refine ⟨hdiscr ▸ hP, ?_⟩
  rw [hdiscr]
  exact eq_neg_one_or_neg_two_or_neg_prime_of_fundamentalDiscriminant_eq hd hP hprod

variable {K : Type*} [Field K] [NumberField K]

/-- In an imaginary quadratic field $K$ of class number $1$, exactly one rational prime ramifies:
$\lvert \mathrm{Ram}(K/\mathbb{Q}) \rvert = 1$. -/
theorem ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hcl : NumberField.classNumber K = 1) :
    (NumberField.ramifiedPrimes K).ncard = 1 := by
  obtain ⟨θ, d, hmin, hgen, hsf, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have hrank : ClassGroup.twoRank (𝓞 K) = 0 :=
    twoRank_classGroup_eq_zero_of_classNumber_eq_one hcl
  have hgauss := TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hd
  have hne : (NumberField.ramifiedPrimes K).Nonempty :=
    NumberField.ramifiedPrimes_nonempty_iff.mpr (by omega)
  have hpos : 0 < (NumberField.ramifiedPrimes K).ncard :=
    (Set.ncard_pos NumberField.finite_ramifiedPrimes).mpr hne
  omega

/-- An imaginary quadratic field $K$ of class number $1$ has a unique ramified rational prime. -/
theorem existsUnique_mem_ramifiedPrimes_of_classNumber_eq_one [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hcl : NumberField.classNumber K = 1) :
    ∃! p : ℕ, p ∈ NumberField.ramifiedPrimes K := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp (ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one hK hcl)
  exact ⟨p, hp.symm ▸ Set.mem_singleton p, fun q hq ↦ Set.mem_singleton_iff.mp (hp ▸ hq)⟩

/-- Every imaginary quadratic field $K$ of class number $1$ has a prime discriminant. -/
theorem isPrimeDiscriminant_discr_of_classNumber_eq_one [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hcl : NumberField.classNumber K = 1) :
    TauCeti.Multiquadratic.IsPrimeDiscriminant (NumberField.discr K) := by
  obtain ⟨θ, d, hmin, hgen, hsf, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  exact (primeDiscriminant_of_ncard_ramifiedPrimes_eq_one hmin hgen hsf hd
    (ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one hK hcl)).1

/-- **Prime-discriminant classification for imaginary quadratic fields of class number one**:
if $[K : \mathbb{Q}] = 2$, $K$ is totally complex, and $h_K = 1$, then either
$\mathrm{disc}(K) = -4$, or $\mathrm{disc}(K) = -8$, or $\mathrm{disc}(K) = -p$ for a prime
$p \equiv 3 \pmod 4$. -/
theorem discr_eq_neg_four_or_neg_eight_or_neg_prime_of_classNumber_eq_one [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hcl : NumberField.classNumber K = 1) :
    NumberField.discr K = -4 ∨ NumberField.discr K = -8 ∨
      ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ NumberField.discr K = -(p : ℤ) := by
  obtain ⟨θ, d, hmin, hgen, hsf, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  rcases (primeDiscriminant_of_ncard_ramifiedPrimes_eq_one hmin hgen hsf hd
      (ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one hK hcl)).2 with
    ⟨hD, -⟩ | ⟨hD, -⟩ | ⟨p, hp, hp3, hD, -⟩
  · exact Or.inl hD
  · exact Or.inr (Or.inl hD)
  · exact Or.inr (Or.inr ⟨p, hp, hp3, hD⟩)

/-- **Squarefree-radicand classification for presented imaginary quadratic fields of class number
one**: if $K = \mathbb{Q}(\theta)$ with $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = X^2 - d$ for
squarefree $d < 0$ and $h_K = 1$, then $d = -1$, $d = -2$, or $d = -p$ for a prime
$p \equiv 3 \pmod 4$. -/
theorem radicand_eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : d < 0)
    (hcl : NumberField.classNumber K = 1) :
    d = -1 ∨ d = -2 ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ d = -(p : ℤ) := by
  have : IsTotallyComplex K := isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin hd
  have hK : Module.finrank ℚ K = 2 := finrank_rat_eq_two hmin hgen
  rcases (primeDiscriminant_of_ncard_ramifiedPrimes_eq_one hmin hgen hsf hd
      (ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one hK hcl)).2 with
    ⟨-, hd1⟩ | ⟨-, hd2⟩ | ⟨p, hp, hp3, -, hdp⟩
  · exact Or.inl hd1
  · exact Or.inr (Or.inl hd2)
  · exact Or.inr (Or.inr ⟨p, hp, hp3, hdp⟩)

/-- In a presented imaginary quadratic field $K = \mathbb{Q}(\sqrt{d})$ with squarefree $d < -1$
and $h_K = 1$, the absolute value $|d|$ is prime. -/
theorem prime_natAbs_radicand_of_lt_neg_one_of_classNumber_eq_one
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : d < -1)
    (hcl : NumberField.classNumber K = 1) : d.natAbs.Prime := by
  rcases radicand_eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one hmin hgen hsf
      (by omega) hcl with rfl | rfl | ⟨p, hp, -, rfl⟩
  · omega
  · exact Nat.prime_two
  · simpa using hp

/-- In a presented imaginary quadratic field $K = \mathbb{Q}(\sqrt{d})$ with squarefree $d < -2$
and $h_K = 1$, one has $d \equiv 1 \pmod 4$. -/
theorem radicand_mod_four_eq_one_of_lt_neg_two_of_classNumber_eq_one
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : d < -2)
    (hcl : NumberField.classNumber K = 1) : d % 4 = 1 := by
  rcases radicand_eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one hmin hgen hsf
      (by omega) hcl with rfl | rfl | ⟨p, -, hp3, rfl⟩
  · omega
  · omega
  · omega

end ImaginaryQuadratic

end NumberField

namespace QuadraticAlgebra

section RadicandClassification

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- **Squarefree-radicand classification on the canonical model $\mathbb{Q}(\sqrt{d})$**:
for squarefree $d < 0$ with $h_{\mathbb{Q}(\sqrt{d})} = 1$, either $d = -1$, or $d = -2$, or
$d = -p$ for a prime $p \equiv 3 \pmod 4$. -/
theorem eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one
    (hd : d < 0) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    d = -1 ∨ d = -2 ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ d = -(p : ℤ) :=
  NumberField.radicand_eq_neg_one_or_neg_two_or_neg_prime_of_classNumber_eq_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd hcl

/-- If squarefree $d < -1$ satisfies $h_{\mathbb{Q}(\sqrt{d})} = 1$, then $|d|$ is prime. -/
theorem prime_natAbs_of_lt_neg_one_of_classNumber_eq_one
    (hd : d < -1) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) : d.natAbs.Prime :=
  NumberField.prime_natAbs_radicand_of_lt_neg_one_of_classNumber_eq_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd hcl

/-- If squarefree $d < -2$ satisfies $h_{\mathbb{Q}(\sqrt{d})} = 1$, then $d \equiv 1 \pmod 4$. -/
theorem mod_four_eq_one_of_lt_neg_two_of_classNumber_eq_one
    (hd : d < -2) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) : d % 4 = 1 :=
  NumberField.radicand_mod_four_eq_one_of_lt_neg_two_of_classNumber_eq_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd hcl

end RadicandClassification

end QuadraticAlgebra

/-! ### Part 2: Congruence and composite-radicand obstructions -/

section CongruenceAndCompositeObstructions

private lemma mem_ramifiedPrimes_of_mem_primeFactors {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {p : ℕ}
    (hp : p ∈ d.natAbs.primeFactors) : p ∈ NumberField.ramifiedPrimes K := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : (p : ℤ) ∣ d :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp))
  rw [TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant hmin hgen hsf hpp,
    TauCeti.Multiquadratic.fundamentalDiscriminant_def]
  split_ifs
  · exact hdvd
  · exact hdvd.mul_left 4

private lemma two_mem_ramifiedPrimes_of_mod_four_ne_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    2 ∈ NumberField.ramifiedPrimes K := by
  rw [TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
      hmin hgen hsf Nat.prime_two,
    TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hd4]
  exact ⟨2 * d, by ring⟩

private lemma exists_odd_prime_dvd_of_lt_neg_two_of_squarefree {d : ℤ}
    (hd : d < -2) (hsf : Squarefree d) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∈ d.natAbs.primeFactors := by
  have habs3 : 3 ≤ d.natAbs := by omega
  have hsfn : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  by_cases h2 : 2 ∣ d.natAbs
  · obtain ⟨m, hm⟩ := h2
    have hm2 : 2 ≤ m := by omega
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmdvd : m.minFac ∣ d.natAbs := (Nat.minFac_dvd m).trans ⟨2, by omega⟩
    have hne2 : m.minFac ≠ 2 := by
      intro heq
      have h4 : 2 * 2 ∣ d.natAbs := by
        obtain ⟨k, hk⟩ := heq ▸ Nat.minFac_dvd m
        exact ⟨k, by omega⟩
      have hu : IsUnit (2 : ℕ) := hsfn 2 h4
      rw [Nat.isUnit_iff] at hu
      omega
    exact ⟨m.minFac, hp, hne2, Nat.mem_primeFactors.mpr ⟨hp, hmdvd, by omega⟩⟩
  · have hp : d.natAbs.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : d.natAbs.minFac ∣ d.natAbs := Nat.minFac_dvd d.natAbs
    have hne2 : d.natAbs.minFac ≠ 2 := fun heq ↦ h2 (heq ▸ hdvd)
    exact ⟨d.natAbs.minFac, hp, hne2, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- **Parity obstruction for $d < -2$ with $d \not\equiv 1 \pmod 4$**: if $K = \mathbb{Q}(\theta)$
has $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = X^2 - d$ with squarefree $d < -2$ and
$d \not\equiv 1 \pmod 4$, then $2 \mid h_K$. -/
theorem two_dvd_classNumber_of_lt_neg_two_of_mod_four_ne_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : d < -2) (hd4 : d % 4 ≠ 1) :
    2 ∣ NumberField.classNumber K := by
  obtain ⟨q, -, hq2, hqmem⟩ := exists_odd_prime_dvd_of_lt_neg_two_of_squarefree hd hsf
  have h2ram : 2 ∈ NumberField.ramifiedPrimes K :=
    two_mem_ramifiedPrimes_of_mod_four_ne_one hmin hgen hsf hd4
  have hqram : q ∈ NumberField.ramifiedPrimes K :=
    mem_ramifiedPrimes_of_mem_primeFactors hmin hgen hsf hqmem
  have hsub : ({2, q} : Set ℕ) ⊆ NumberField.ramifiedPrimes K := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxq
    · exact h2ram
    · exact Set.mem_singleton_iff.mp hxq ▸ hqram
  have hcard : 2 ≤ (NumberField.ramifiedPrimes K).ncard := by
    have hle := Set.ncard_le_ncard hsub NumberField.finite_ramifiedPrimes
    rwa [Set.ncard_pair hq2.symm] at hle
  have hgauss := TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one
    hmin hgen hsf (by omega)
  have h1le : 1 ≤ ClassGroup.twoRank (𝓞 K) := by omega
  exact (Nat.pow_dvd_pow 2 h1le).trans (NumberField.two_pow_classGroupTwoRank_dvd_classNumber K)

/-- For a presented imaginary quadratic field $K = \mathbb{Q}(\sqrt{d})$ with squarefree $d < -2$
and $d \not\equiv 1 \pmod 4$, one has $2 \le h_K$. -/
theorem two_le_classNumber_of_lt_neg_two_of_mod_four_ne_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : d < -2) (hd4 : d % 4 ≠ 1) :
    2 ≤ NumberField.classNumber K :=
  Nat.le_of_dvd (NumberField.classNumber_pos K)
    (two_dvd_classNumber_of_lt_neg_two_of_mod_four_ne_one hmin hgen hsf hd hd4)

/-- For a presented imaginary quadratic field $K = \mathbb{Q}(\sqrt{d})$ with squarefree $d < -2$
and $d \not\equiv 1 \pmod 4$, the class number $h_K$ is not $1$. -/
theorem classNumber_ne_one_of_lt_neg_two_of_mod_four_ne_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : d < -2) (hd4 : d % 4 ≠ 1) :
    NumberField.classNumber K ≠ 1 := by
  have hle := two_le_classNumber_of_lt_neg_two_of_mod_four_ne_one hmin hgen hsf hd hd4
  omega

end NumberField

namespace QuadraticAlgebra

section ModFourAndPrimes

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- For squarefree $d < -2$ with $d \not\equiv 1 \pmod 4$, $2 \mid h_{\mathbb{Q}(\sqrt{d})}$. -/
theorem two_dvd_classNumber_of_lt_neg_two_of_mod_four_ne_one
    (hd : d < -2) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  NumberField.two_dvd_classNumber_of_lt_neg_two_of_mod_four_ne_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd hd4

/-- For squarefree $d < -2$ with $d \not\equiv 1 \pmod 4$, $2 \le h_{\mathbb{Q}(\sqrt{d})}$. -/
theorem two_le_classNumber_of_lt_neg_two_of_mod_four_ne_one
    (hd : d < -2) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    2 ≤ NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  NumberField.two_le_classNumber_of_lt_neg_two_of_mod_four_ne_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd hd4

/-- For squarefree $d < -2$ with $d \not\equiv 1 \pmod 4$, $h_{\mathbb{Q}(\sqrt{d})} \ne 1$. -/
theorem classNumber_ne_one_of_lt_neg_two_of_mod_four_ne_one
    (hd : d < -2) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) ≠ 1 :=
  NumberField.classNumber_ne_one_of_lt_neg_two_of_mod_four_ne_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd hd4

/-- **Composite-radicand divisibility**: for squarefree $d < 0$ divisible by $k$ distinct rational
primes, $2^{k - 1}$ divides $h_{\mathbb{Q}(\sqrt{d})}$. -/
theorem two_pow_card_primeFactors_sub_one_dvd_classNumber (hd : d < 0) (hsf : Squarefree d) :
    2 ^ (d.natAbs.primeFactors.card - 1) ∣
      NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have hle : d.natAbs.primeFactors.card ≤
      (NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard
      (fun p hp ↦ mem_ramifiedPrimes_of_mem_primeFactors minpoly_integralSqrt_omega
        adjoin_integralSqrt_omega hsf (Finset.mem_coe.mp hp))
      NumberField.finite_ramifiedPrimes
  have hgauss := TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd
  have hrank : d.natAbs.primeFactors.card - 1 ≤
      ClassGroup.twoRank (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by omega
  exact (Nat.pow_dvd_pow 2 hrank).trans
    (NumberField.two_pow_classGroupTwoRank_dvd_classNumber (QuadraticAlgebra ℚ (d : ℚ) 0))

/-- **Strengthened composite-radicand divisibility for $d \equiv 3 \pmod 4$**: if squarefree
$d < 0$ satisfies $d \equiv 3 \pmod 4$ (so $2 \nmid d$ and $2$ also ramifies), then
$2^k \mid h_{\mathbb{Q}(\sqrt{d})}$, where $k$ is the number of distinct prime factors of $|d|$. -/
theorem two_pow_card_primeFactors_dvd_classNumber_of_mod_four_eq_three
    (hd : d < 0) (hsf : Squarefree d) (hd3 : d % 4 = 3) :
    2 ^ d.natAbs.primeFactors.card ∣
      NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have h2not : 2 ∉ d.natAbs.primeFactors := by
    intro h2
    have hdvd : (2 : ℤ) ∣ d :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors h2))
    omega
  have h2ram : 2 ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    two_mem_ramifiedPrimes_of_mod_four_ne_one minpoly_integralSqrt_omega
      adjoin_integralSqrt_omega hsf (by omega)
  have hsub : ↑(insert 2 d.natAbs.primeFactors) ⊆
      NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0) := by
    intro p hp
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hp'
    · exact h2ram
    · exact mem_ramifiedPrimes_of_mem_primeFactors minpoly_integralSqrt_omega
        adjoin_integralSqrt_omega hsf hp'
  have hle := Set.ncard_le_ncard hsub NumberField.finite_ramifiedPrimes
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem h2not] at hle
  have hgauss := TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hsf hd
  have hrank : d.natAbs.primeFactors.card ≤
      ClassGroup.twoRank (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by omega
  exact (Nat.pow_dvd_pow 2 hrank).trans
    (NumberField.two_pow_classGroupTwoRank_dvd_classNumber (QuadraticAlgebra ℚ (d : ℚ) 0))

/-- Whenever squarefree $d < 0$ has at least two distinct prime factors,
$2 \le h_{\mathbb{Q}(\sqrt{d})}$. -/
theorem two_le_classNumber_of_two_le_card_primeFactors
    (hd : d < 0) (hsf : Squarefree d) (hk : 2 ≤ d.natAbs.primeFactors.card) :
    2 ≤ NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have hdvd : 2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    (Nat.pow_dvd_pow 2 (show 1 ≤ d.natAbs.primeFactors.card - 1 by omega)).trans
      (two_pow_card_primeFactors_sub_one_dvd_classNumber hd hsf)
  exact Nat.le_of_dvd (NumberField.classNumber_pos _) hdvd

end ModFourAndPrimes

section PrimeOneModFour

/-- For every prime $p \equiv 1 \pmod 4$, $2$ divides $h_{\mathbb{Q}(\sqrt{-p})}$. -/
theorem two_dvd_classNumber_neg_prime_of_mod_four_eq_one {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp4 : p % 4 = 1) :
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ ((-p : ℤ) : ℚ) 0) := by
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hpne2 : p ≠ 2 := by omega
    have hpne3 : p ≠ 3 := by omega
    omega
  have hsf : Squarefree (-p : ℤ) := Int.squarefree_natAbs.mp (by simpa using hp.squarefree)
  exact two_dvd_classNumber_of_lt_neg_two_of_mod_four_ne_one (d := (-p : ℤ))
    (by omega) hsf (by omega)

/-- For every prime $p \equiv 1 \pmod 4$, $2 \le h_{\mathbb{Q}(\sqrt{-p})}$. -/
theorem two_le_classNumber_neg_prime_of_mod_four_eq_one {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp4 : p % 4 = 1) :
    2 ≤ NumberField.classNumber (QuadraticAlgebra ℚ ((-p : ℤ) : ℚ) 0) :=
  Nat.le_of_dvd (NumberField.classNumber_pos _)
    (two_dvd_classNumber_neg_prime_of_mod_four_eq_one hp hp4)

/-- For every prime $p \equiv 1 \pmod 4$, $\mathbb{Q}(\sqrt{-p})$ never has class number $1$. -/
theorem classNumber_neg_prime_ne_one_of_mod_four_eq_one {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp4 : p % 4 = 1) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-p : ℤ) : ℚ) 0) ≠ 1 := by
  have hle := two_le_classNumber_neg_prime_of_mod_four_eq_one hp hp4
  omega

end PrimeOneModFour

/-! ### Part 3: Dyadic congruence and inertness of `2` for `d < -7` -/

section DyadicObstruction

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- **Dyadic congruence necessity beyond $d = -7$**: if squarefree $d < -7$ satisfies
$h_{\mathbb{Q}(\sqrt{d})} = 1$, then $d \equiv 5 \pmod 8$. -/
theorem mod_eight_eq_five_of_lt_neg_seven_of_classNumber_eq_one
    (hd7 : d < -7) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    d % 8 = 5 := by
  have hd4 : d % 4 = 1 :=
    mod_four_eq_one_of_lt_neg_two_of_classNumber_eq_one (by omega) hsf hcl
  have hd8ne1 : d % 8 ≠ 1 := fun hd8 ↦
    not_uniqueFactorizationMonoid_of_mod_eight_eq_one hd7 hd8
      ((classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one hsf hd4).mp hcl)
  omega

/-- If squarefree $d < -7$ satisfies $h_{\mathbb{Q}(\sqrt{d})} = 1$, then $|d| \equiv 3 \pmod 8$
and $|d|$ is prime. -/
theorem natAbs_mod_eight_eq_three_of_lt_neg_seven_of_classNumber_eq_one
    (hd7 : d < -7) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    d.natAbs % 8 = 3 ∧ d.natAbs.Prime := by
  have hd8 := mod_eight_eq_five_of_lt_neg_seven_of_classNumber_eq_one hd7 hsf hcl
  exact ⟨by omega, prime_natAbs_of_lt_neg_one_of_classNumber_eq_one (by omega) hsf hcl⟩

/-- If squarefree $d < -7$ satisfies $h_{\mathbb{Q}(\sqrt{d})} = 1$, the principal ideal
$(2) \subseteq \mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ is maximal ($2$ is inert). -/
theorem isMaximal_span_two_of_lt_neg_seven_of_classNumber_eq_one
    (hd7 : d < -7) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd8 := mod_eight_eq_five_of_lt_neg_seven_of_classNumber_eq_one hd7 hsf hcl
  have hd4 : d % 4 = 1 := by omega
  have hiff := isMaximal_span_natCast_iff_of_mod_four_eq_one (p := 2) hsf hd4
  simpa using hiff.mpr fun r ⟨m, hm⟩ ↦ by
    have hr2 : 2 ∣ r ^ 2 - r := by
      rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨2 * t ^ 2 - t, by ring⟩
      · exact ⟨2 * t ^ 2 + t, by ring⟩
    obtain ⟨u, hu⟩ := hr2
    omega

/-- If squarefree $d < -7$ satisfies $h_{\mathbb{Q}(\sqrt{d})} = 1$, there is a unique prime ideal
of $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ lying over $(2) \subseteq \mathbb{Z}$. -/
theorem ncard_primesOver_two_eq_one_of_lt_neg_seven_of_classNumber_eq_one
    (hd7 : d < -7) (hsf : Squarefree d)
    (hcl : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1) :
    ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).ncard = 1 := by
  have hd8 := mod_eight_eq_five_of_lt_neg_seven_of_classNumber_eq_one hd7 hsf hcl
  have hd4 : d % 4 = 1 := by omega
  exact (NumberField.ncard_primesOver_two_eq_one_iff_of_mod_four_eq_one
    minpoly_integralSqrt_omega adjoin_integralSqrt_omega hd4).mpr hd8

/-- Contrapositive dyadic obstruction: if squarefree $d < -7$ satisfies $d \not\equiv 5 \pmod 8$,
then $h_{\mathbb{Q}(\sqrt{d})} \ne 1$. -/
theorem classNumber_ne_one_of_lt_neg_seven_of_mod_eight_ne_five
    (hd7 : d < -7) (hsf : Squarefree d) (hd8 : d % 8 ≠ 5) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) ≠ 1 := fun hcl ↦
  hd8 (mod_eight_eq_five_of_lt_neg_seven_of_classNumber_eq_one hd7 hsf hcl)

end DyadicObstruction

end QuadraticAlgebra

end CongruenceAndCompositeObstructions

/-! ### Part 4: Hilbert class field characterization of class number one -/

namespace TauCeti.ClassFieldTheory

section HilbertClassFieldCharacterization

variable {F : Type} [Field F] [NumberField F]

/-- For any number field $F$, $[H_F : F] = 1$ if and only if $h_F = 1$. -/
theorem finrank_hilbertClassField_eq_one_iff_classNumber_eq_one :
    Module.finrank F (hilbertClassField F) = 1 ↔ NumberField.classNumber F = 1 := by
  rw [finrank_hilbertClassField]

/-- For any number field $F$, the Hilbert class field $H_F$ equals $\bot$ as an intermediate field
of $F^{\mathrm{sep}}/F$ if and only if $h_F = 1$. -/
theorem hilbertClassField_eq_bot_iff_classNumber_eq_one :
    hilbertClassField F = ⊥ ↔ NumberField.classNumber F = 1 :=
  IntermediateField.finrank_eq_one_iff.symm.trans
    finrank_hilbertClassField_eq_one_iff_classNumber_eq_one

/-- For any number field $F$, the Galois group $\mathrm{Gal}(H_F/F)$ is a subsingleton if and only
if $h_F = 1$. -/
theorem subsingleton_gal_hilbertClassField_iff_classNumber_eq_one :
    Subsingleton Gal(hilbertClassField F/F) ↔ NumberField.classNumber F = 1 := by
  rw [← finrank_hilbertClassField_eq_one_iff_classNumber_eq_one, ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- For any number field $F$, every nonzero prime ideal of $\mathcal{O}_F$ splits completely in the
Hilbert class field $H_F$ if and only if $h_F = 1$. -/
theorem forall_primesOver_hilbertClassField_eq_finrank_iff_classNumber_eq_one :
    (∀ p : Ideal (𝓞 F), p ≠ ⊥ → p.IsPrime →
        (p.primesOver (𝓞 (hilbertClassField F))).ncard =
          Module.finrank F (hilbertClassField F)) ↔
      NumberField.classNumber F = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  refine ⟨fun h ↦ IsPrincipalIdealRing.of_prime_ne_bot fun p hprime hp ↦ ?_,
    fun h p hp hprime ↦ ?_⟩
  · have : p.IsPrime := hprime
    obtain ⟨α, hα⟩ :=
      (ncard_primesOver_hilbertClassField_eq_finrank_iff F p hp).mp (h p hp hprime)
    exact ⟨⟨α, by rw [Ideal.submodule_span_eq, hα]⟩⟩
  · have : p.IsPrime := hprime
    obtain ⟨α, hα⟩ := Submodule.IsPrincipal.principal p
    exact (ncard_primesOver_hilbertClassField_eq_finrank_iff F p hp).mpr
      ⟨α, by rwa [Ideal.submodule_span_eq] at hα⟩

variable (F) in
/-- **Hilbert class field characterization of class number one**: for an arbitrary number field $F$,
the following five conditions are equivalent:
1. $h_F = 1$;
2. $[H_F : F] = 1$;
3. $H_F = \bot$ in $F^{\mathrm{sep}}$;
4. $\mathrm{Gal}(H_F/F)$ is trivial (`Subsingleton`);
5. every nonzero prime ideal $\mathfrak{p}$ of $\mathcal{O}_F$ splits completely in $H_F$. -/
theorem tfae_classNumber_eq_one_hilbertClassField :
    List.TFAE
      [NumberField.classNumber F = 1,
       Module.finrank F (hilbertClassField F) = 1,
       hilbertClassField F = ⊥,
       Subsingleton Gal(hilbertClassField F/F),
       ∀ p : Ideal (𝓞 F), p ≠ ⊥ → p.IsPrime →
         (p.primesOver (𝓞 (hilbertClassField F))).ncard =
           Module.finrank F (hilbertClassField F)] := by
  tfae_have 2 ↔ 1 := finrank_hilbertClassField_eq_one_iff_classNumber_eq_one
  tfae_have 3 ↔ 1 := hilbertClassField_eq_bot_iff_classNumber_eq_one
  tfae_have 4 ↔ 1 := subsingleton_gal_hilbertClassField_iff_classNumber_eq_one
  tfae_have 5 ↔ 1 := forall_primesOver_hilbertClassField_eq_finrank_iff_classNumber_eq_one
  tfae_finish

end HilbertClassFieldCharacterization

end TauCeti.ClassFieldTheory

/-! ### Part 5: Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

namespace QuadraticAlgebra

/-- Non-vacuity witness for unique ramification: $\mathbb{Q}(i) = \mathbb{Q}(\sqrt{-1})$ is a
nontrivial imaginary quadratic field of class number $1$ with a single ramified prime. -/
theorem ncard_ramifiedPrimes_neg_one_eq_one :
    (NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (-(1 : ℕ) : ℤ) 0)).ncard = 1 := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ (-(1 : ℕ) : ℤ) 0) :=
    isTotallyComplex_iff.mpr (by norm_num)
  exact NumberField.ncard_ramifiedPrimes_eq_one_of_classNumber_eq_one
    (finrank_eq_two _ _)
    (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers (d := 1) (by simp))

/-- Non-vacuity witness for $p \equiv 1 \pmod 4$: $2 \mid h_{\mathbb{Q}(\sqrt{-5})}$ and
$h_{\mathbb{Q}(\sqrt{-5})} \ne 1$. -/
theorem classNumber_neg_five_ne_one :
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (-(5 : ℕ) : ℤ) 0) ∧
      NumberField.classNumber (QuadraticAlgebra ℚ (-(5 : ℕ) : ℤ) 0) ≠ 1 :=
  ⟨two_dvd_classNumber_neg_prime_of_mod_four_eq_one (p := 5) Nat.prime_five (by decide),
   classNumber_neg_prime_ne_one_of_mod_four_eq_one (p := 5) Nat.prime_five (by decide)⟩

/-- Non-vacuity witness for composite-radicand divisibility: $2 \mid h_{\mathbb{Q}(\sqrt{-15})}$. -/
theorem two_dvd_classNumber_neg_fifteen :
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (-(15 : ℕ) : ℤ) 0) := by
  have hsf : Squarefree (-(15 : ℕ) : ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have hsub : ({3, 5} : Finset ℕ) ⊆ (15 : ℕ).primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp5
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨5, rfl⟩, by omega⟩
    · rw [Finset.mem_singleton.mp hp5]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five, ⟨3, by omega⟩, by omega⟩
  have hcard : 2 ≤ (-(15 : ℕ) : ℤ).natAbs.primeFactors.card := by
    simpa using Finset.card_le_card hsub
  exact (Nat.pow_dvd_pow 2 (show 1 ≤ (-(15 : ℕ) : ℤ).natAbs.primeFactors.card - 1 by omega)).trans
    (two_pow_card_primeFactors_sub_one_dvd_classNumber (d := -(15 : ℕ)) (by omega) hsf)

/-- Non-vacuity witness for strengthened composite-radicand divisibility at $d \equiv 3 \pmod 4$:
$4 \mid h_{\mathbb{Q}(\sqrt{-21})}$. -/
theorem four_dvd_classNumber_neg_twentyOne :
    4 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (-(21 : ℕ) : ℤ) 0) := by
  have hsf : Squarefree (-(21 : ℕ) : ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have hp7 : Nat.Prime 7 := by decide
  have hsub : ({3, 7} : Finset ℕ) ⊆ (21 : ℕ).primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp7'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨7, rfl⟩, by omega⟩
    · rw [Finset.mem_singleton.mp hp7']
      exact Nat.mem_primeFactors.mpr ⟨hp7, ⟨3, by omega⟩, by omega⟩
  have hcard : 2 ≤ (-(21 : ℕ) : ℤ).natAbs.primeFactors.card := by
    simpa using Finset.card_le_card hsub
  exact (Nat.pow_dvd_pow 2 hcard).trans
    (two_pow_card_primeFactors_dvd_classNumber_of_mod_four_eq_three (d := -(21 : ℕ))
      (by omega) hsf (by decide))

/-- Non-vacuity witness for dyadic inertness beyond $d = -7$: in $\mathbb{Q}(\sqrt{-11})$, the
principal ideal $(2)$ is maximal. -/
theorem isMaximal_span_two_neg_eleven :
    (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (-(11 : ℕ) : ℤ) 0))}).IsMaximal := by
  have hsf : Squarefree (-(11 : ℕ) : ℤ) :=
    Int.squarefree_natAbs.mp
      (by simpa using TauCeti.squarefree_of_mem_heegnerNumbers (d := 11) (by simp))
  exact isMaximal_span_two_of_lt_neg_seven_of_classNumber_eq_one (d := -(11 : ℕ)) (by omega) hsf
    (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers (d := 11) (by simp))

end QuadraticAlgebra

namespace TauCeti.ClassFieldTheory

/-- Positive witness for Hilbert class field triviality: $H_{\mathbb{Q}(\sqrt{-7})} = \bot$. -/
theorem hilbertClassField_neg_seven_eq_bot :
    hilbertClassField (QuadraticAlgebra ℚ (-(7 : ℕ) : ℤ) 0) = ⊥ :=
  hilbertClassField_eq_bot_iff_classNumber_eq_one.mpr
    (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers (d := 7) (by simp))

/-- Negative (separation) witness for Hilbert class field triviality:
$H_{\mathbb{Q}(\sqrt{-5})} \ne \bot$. -/
theorem hilbertClassField_neg_five_ne_bot :
    hilbertClassField (QuadraticAlgebra ℚ (-(5 : ℕ) : ℤ) 0) ≠ ⊥ := fun h ↦
  QuadraticAlgebra.classNumber_neg_prime_ne_one_of_mod_four_eq_one (p := 5)
    Nat.prime_five (by decide) (hilbertClassField_eq_bot_iff_classNumber_eq_one.mp h)

end TauCeti.ClassFieldTheory

end ConcreteWitnesses
