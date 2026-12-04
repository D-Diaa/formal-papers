module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Tame Prime-to-$p$ Valuation Stability and Reynolds Averaging Foundations

This module establishes the foundational $\ell \neq p$ tame prime-to-$p$ order, $\ell$-adic
valuation stability, and Reynolds averaging exactness theorems along finite layers
$G_n \cong \mathbb{Z} / p^n \mathbb{Z}$ of a $\mathbb{Z}_p$-tower, following C. Soulé (1999),
*Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517**, 209–221 (§§1.1–1.2),
J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed., Springer,
Ch. VIII (§8.3) and Ch. X (§10.3), and L. C. Washington (1997), *Introduction to Cyclotomic
Fields*, 2nd ed., Springer, Ch. 16.

1. **Coprime prime-power invertibility and tame $\ell$-adic LTE stability**: for distinct primes
   $\ell \neq p$, $p$ and $p^n$ are units in $\mathbb{Z}_\ell$, in every commutative
   $\mathbb{Z}_\ell$-algebra $R$, and in $\mathbb{Z} / \ell^k \mathbb{Z}$. For any principal unit
   $u \in 1 + \ell \mathbb{Z}_\ell$ (with $u \in 1 + 4\mathbb{Z}_2$ when $\ell = 2$) and $u \neq 1$,
   every nonzero integer $i \in \mathbb{Z}$ satisfies $u^i \neq 1$ and
   $v_\ell(u^i - 1) = v_\ell(u - 1) + v_\ell(|i|)$, so $v_\ell(u^{i p^n} - 1) = v_\ell(u^i - 1)$
   is independent of $n \in \mathbb{N}$, whereas at $\ell = p$ one has the unbounded wild growth
   $v_p(u^{i p^n} - 1) = v_p(u^i - 1) + n$.
2. **Normalized Reynolds projector, direct-sum splitting, and exactness**: for any finite group $G$
   with $|G| \cdot 1_R \in R^\times$, the normalized Reynolds trace
   $e_G(m) = |G|_R^{-1} \sum_{g \in G} g m$ is an idempotent $R$-linear projection onto $M^G$ with
   kernel $I_G M$, decomposing $M \simeq_R M^G \times I_G M$, inducing the canonical isomorphism
   $M^G \simeq_R M_G$, and rendering both invariants and coinvariants strictly exact with
   multiplicative cardinalities along short exact sequences of $R[G]$-modules.
3. **Equal-prime sharpness counterexamples**: at $\ell = p = 3$, $3 \notin \mathbb{Z}_3^\times$,
   and the unipotent action of $\mathbb{Z}/3\mathbb{Z}$ on $(\mathbb{Z}/3\mathbb{Z})^2$ satisfies
   $M^G = I_G M$, refuting direct-sum splitting, surjectivity on invariants, injectivity on
   coinvariants, and cardinality multiplicativity.

## Main declarations

* `EtaleCohomology.TowerDescent.padicInt_isUnit_prime_pow`,
  `EtaleCohomology.TowerDescent.algebra_isUnit_prime_pow`,
  `EtaleCohomology.TowerDescent.zmod_isUnit_prime_pow`,
  `EtaleCohomology.TowerDescent.padicInt_valuation_pow_prime_pow_sub_one`,
  `EtaleCohomology.TowerDescent.padicInt_valuation_zpow_mul_prime_pow_sub_one`,
  `EtaleCohomology.TowerDescent.padicInt_wild_valuation_zpow_mul_prime_pow_sub_one`: coprime
  prime-power invertibility and tame valuation stability versus wild valuation growth.
* `EtaleCohomology.TowerDescent.reynoldsProj`,
  `EtaleCohomology.TowerDescent.isProj_reynoldsProj`,
  `EtaleCohomology.TowerDescent.ker_reynoldsProj`,
  `EtaleCohomology.TowerDescent.isCompl_invariants_coinvariantsKer`,
  `EtaleCohomology.TowerDescent.invariantsKerProdEquiv`,
  `EtaleCohomology.TowerDescent.invariantsEquivCoinvariants`: Reynolds projection, direct-sum
  splitting $M \simeq_R M^G \times I_G M$, and canonical isomorphism $M^G \simeq_R M_G$.
* `EtaleCohomology.TowerDescent.invariantsMap_surjective`,
  `EtaleCohomology.TowerDescent.coinvariantsMap_injective`,
  `EtaleCohomology.TowerDescent.natCard_invariants_eq_mul_of_exact`,
  `EtaleCohomology.TowerDescent.natCard_coinvariants_eq_mul_of_exact`: strict exactness and
  cardinality multiplicativity of tame invariants and coinvariants.
* `EtaleCohomology.TowerDescent.counterexample_three_not_isUnit`,
  `EtaleCohomology.TowerDescent.counterexample_three_unipotent_not_isCompl`,
  `EtaleCohomology.TowerDescent.counterexample_three_unipotent_exactness_failure`: sharpness
  counterexamples at $\ell = p = 3$.
-/

@[expose] public section

namespace EtaleCohomology.TowerDescent

/-! ### 1. Coprime Prime-Power Invertibility and Tame Valuation Invariance -/

section TameValuation

private lemma units_val_sub_one_ne_zero {R : Type*} [Ring R] {w : Rˣ} (hw : w ≠ 1) :
    (w : R) - 1 ≠ 0 :=
  fun h ↦ hw (Units.ext (sub_eq_zero.mp h))

/-- For distinct primes $\ell \neq p$, the prime $p$ is a unit in $\mathbb{Z}_\ell$. -/
theorem padicInt_isUnit_prime {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p) :
    IsUnit (p : ℤ_[ℓ]) :=
  PadicInt.isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out Fact.out).mpr hℓp)

/-- For distinct primes $\ell \neq p$ and every $n \in \mathbb{N}$, $p^n$ is a unit in
$\mathbb{Z}_\ell$. -/
theorem padicInt_isUnit_prime_pow {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    (n : ℕ) : IsUnit ((p : ℤ_[ℓ]) ^ n) :=
  (padicInt_isUnit_prime hℓp).pow n

/-- For distinct primes $\ell \neq p$ and every $n \in \mathbb{N}$, $v_\ell(p^n) = 0$ in
$\mathbb{Z}_\ell$. -/
theorem padicInt_valuation_prime_pow_eq_zero {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) (n : ℕ) : ((p : ℤ_[ℓ]) ^ n).valuation = 0 :=
  PadicInt.valuation_eq_zero_of_isUnit (padicInt_isUnit_prime_pow hℓp n)

/-- Over any commutative $\mathbb{Z}_\ell$-algebra $R$, if $\ell \neq p$ are distinct primes, then
$p$ is a unit in $R$. -/
theorem algebra_isUnit_prime {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] (hℓp : ℓ ≠ p) :
    IsUnit (p : R) := by
  have hu : IsUnit (algebraMap ℤ_[ℓ] R (p : ℤ_[ℓ])) :=
    (padicInt_isUnit_prime hℓp).map (algebraMap ℤ_[ℓ] R)
  rwa [map_natCast] at hu

/-- Over any commutative $\mathbb{Z}_\ell$-algebra $R$, if $\ell \neq p$ are distinct primes, then
$p^n$ is a unit in $R$ for every $n \in \mathbb{N}$. -/
theorem algebra_isUnit_prime_pow {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] (hℓp : ℓ ≠ p) (n : ℕ) :
    IsUnit ((p : R) ^ n) :=
  (algebra_isUnit_prime hℓp).pow n

/-- For distinct primes $\ell \neq p$ and every $k \in \mathbb{N}$, $p$ is a unit in
$\mathbb{Z} / \ell^k \mathbb{Z}$. -/
theorem zmod_isUnit_prime {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p) (k : ℕ) :
    IsUnit (p : ZMod (ℓ ^ k)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((Nat.coprime_primes Fact.out Fact.out).mpr hℓp.symm).pow_right k

/-- For distinct primes $\ell \neq p$ and all $n, k \in \mathbb{N}$, $p^n$ is a unit in
$\mathbb{Z} / \ell^k \mathbb{Z}$. -/
theorem zmod_isUnit_prime_pow {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    (n k : ℕ) : IsUnit ((p : ZMod (ℓ ^ k)) ^ n) :=
  (zmod_isUnit_prime hℓp k).pow n

private lemma dvd_pow_sub_one_of_dvd_sub_one {R : Type*} [CommRing R] {d x : R}
    (hx : d ∣ x - 1) (j : ℕ) : d ∣ x ^ j - 1 := by
  refine hx.trans ⟨∑ r ∈ Finset.range j, x ^ r, ?_⟩
  rw [mul_comm, geom_sum_mul]

/-- If $x \in \mathbb{Z}_\ell$ satisfies $\ell \mid (x - 1)$ and $m \in \mathbb{N}$ is coprime to
$\ell$, then the geometric sum $\sum_{j=0}^{m-1} x^j$ is a unit in $\mathbb{Z}_\ell$. -/
theorem padicInt_isUnit_geom_sum_of_coprime {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]}
    (hx : (ℓ : ℤ_[ℓ]) ∣ x - 1) {m : ℕ} (hm : ℓ.Coprime m) :
    IsUnit (∑ j ∈ Finset.range m, x ^ j) := by
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ ∑ j ∈ Finset.range m, (x ^ j - 1) :=
    Finset.dvd_sum fun j _hj ↦ dvd_pow_sub_one_of_dvd_sub_one hx j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at hdvd
  obtain ⟨z, hz⟩ := hdvd
  have hum : IsUnit (m : ℤ_[ℓ]) := PadicInt.isUnit_natCast_of_coprime hm
  have h1 : IsUnit (1 + ↑hum.unit⁻¹ * ((ℓ : ℤ_[ℓ]) * z)) :=
    PadicInt.isUnit_one_add_of_dvd ⟨↑hum.unit⁻¹ * z, by ring⟩
  have heq : ∑ j ∈ Finset.range m, x ^ j =
      (m : ℤ_[ℓ]) * (1 + ↑hum.unit⁻¹ * ((ℓ : ℤ_[ℓ]) * z)) := by
    calc
      ∑ j ∈ Finset.range m, x ^ j = (ℓ : ℤ_[ℓ]) * z + (m : ℤ_[ℓ]) := sub_eq_iff_eq_add.mp hz
      _ = ((m : ℤ_[ℓ]) * ↑hum.unit⁻¹) * ((ℓ : ℤ_[ℓ]) * z) + (m : ℤ_[ℓ]) := by
            rw [IsUnit.mul_val_inv, one_mul]
      _ = (m : ℤ_[ℓ]) * (1 + ↑hum.unit⁻¹ * ((ℓ : ℤ_[ℓ]) * z)) := by ring
  rw [heq]
  exact hum.mul h1

/-- If $\zeta \in \mathbb{Z}_\ell^\times$ is a nontrivial $p^n$-th root of unity ($\zeta^{p^n} = 1$,
$\zeta \neq 1$) with $\ell \neq p$, then $\zeta - 1$ is a unit in $\mathbb{Z}_\ell$. -/
theorem padicInt_isUnit_sub_one_of_pow_prime_pow_eq_one {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {ζ : ℤ_[ℓ]ˣ} {n : ℕ} (hpow : ζ ^ (p ^ n) = 1) (hζ : ζ ≠ 1) :
    IsUnit ((ζ : ℤ_[ℓ]) - 1) := by
  by_contra hnu
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ (ζ : ℤ_[ℓ]) - 1 := PadicInt.not_isUnit_iff_dvd.mp hnu
  have hcop : ℓ.Coprime (p ^ n) := ((Nat.coprime_primes Fact.out Fact.out).mpr hℓp).pow_right n
  have hS : IsUnit (∑ j ∈ Finset.range (p ^ n), (ζ : ℤ_[ℓ]) ^ j) :=
    padicInt_isUnit_geom_sum_of_coprime hdvd hcop
  have hzero : (∑ j ∈ Finset.range (p ^ n), (ζ : ℤ_[ℓ]) ^ j) * ((ζ : ℤ_[ℓ]) - 1) = 0 := by
    rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, sub_self]
  exact units_val_sub_one_ne_zero hζ ((mul_eq_zero.mp hzero).resolve_left hS.ne_zero)

/-- Any nontrivial $p^n$-th root of unity $\zeta \in \mathbb{Z}_\ell^\times$ ($\ell \neq p$)
satisfies $v_\ell(\zeta - 1) = 0$. -/
theorem padicInt_valuation_sub_one_of_pow_prime_pow_eq_one {ℓ p : ℕ} [Fact ℓ.Prime]
    [Fact p.Prime] (hℓp : ℓ ≠ p) {ζ : ℤ_[ℓ]ˣ} {n : ℕ} (hpow : ζ ^ (p ^ n) = 1) (hζ : ζ ≠ 1) :
    ((ζ : ℤ_[ℓ]) - 1).valuation = 0 :=
  PadicInt.valuation_eq_zero_of_isUnit
    (padicInt_isUnit_sub_one_of_pow_prime_pow_eq_one hℓp hpow hζ)

private lemma padicInt_valuation_eq_of_associated {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℤ_[ℓ]}
    (hab : Associated a b) : a.valuation = b.valuation := by
  obtain ⟨u, rfl⟩ := hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul]
  · have hb : a * (u : ℤ_[ℓ]) ≠ 0 := mul_ne_zero ha u.ne_zero
    have hle1 : (a * (u : ℤ_[ℓ])).valuation ≤ a.valuation := by
      rw [← PadicInt.mem_span_pow_iff_le_valuation a ha,
        ← PadicInt.span_singleton_eq_span_pow_valuation hb,
        Ideal.span_singleton_mul_right_unit u.isUnit]
      exact Ideal.mem_span_singleton_self a
    have hle2 : a.valuation ≤ (a * (u : ℤ_[ℓ])).valuation := by
      rw [← PadicInt.mem_span_pow_iff_le_valuation (a * (u : ℤ_[ℓ])) hb,
        ← PadicInt.span_singleton_eq_span_pow_valuation ha,
        ← Ideal.span_singleton_mul_right_unit u.isUnit]
      exact Ideal.mem_span_singleton_self (a * (u : ℤ_[ℓ]))
    exact le_antisymm hle2 hle1

/-- For $v \in 1 + \ell \mathbb{Z}_\ell$ and $m \in \mathbb{N}$ coprime to $\ell$, the elements
$v^m - 1$ and $v - 1$ are associated in $\mathbb{Z}_\ell$. -/
theorem padicInt_associated_pow_of_coprime_sub_one {ℓ : ℕ} [Fact ℓ.Prime] {v : ℤ_[ℓ]ˣ}
    (hv : (ℓ : ℤ_[ℓ]) ∣ (v : ℤ_[ℓ]) - 1) {m : ℕ} (hm : ℓ.Coprime m) :
    Associated (((v ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) ((v : ℤ_[ℓ]) - 1) := by
  have hS : IsUnit (∑ j ∈ Finset.range m, (v : ℤ_[ℓ]) ^ j) :=
    padicInt_isUnit_geom_sum_of_coprime hv hm
  refine Associated.symm ⟨hS.unit, ?_⟩
  rw [IsUnit.unit_spec, mul_comm, geom_sum_mul, Units.val_pow_eq_pow_val]

/-- For $v \in 1 + \ell \mathbb{Z}_\ell$ and $m \in \mathbb{N}$ coprime to $\ell$, the principal
ideals $(v^m - 1)$ and $(v - 1)$ in $\mathbb{Z}_\ell$ coincide. -/
theorem padicInt_ideal_span_pow_of_coprime_sub_one {ℓ : ℕ} [Fact ℓ.Prime] {v : ℤ_[ℓ]ˣ}
    (hv : (ℓ : ℤ_[ℓ]) ∣ (v : ℤ_[ℓ]) - 1) {m : ℕ} (hm : ℓ.Coprime m) :
    Ideal.span {(((v ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)} = Ideal.span {((v : ℤ_[ℓ]) - 1)} :=
  Ideal.span_singleton_eq_span_singleton.mpr
    (padicInt_associated_pow_of_coprime_sub_one hv hm)

/-- For $v \in 1 + \ell \mathbb{Z}_\ell$ and $m \in \mathbb{N}$ coprime to $\ell$, raising $v$ to
the $m$-th power preserves the $\ell$-adic valuation of $v - 1$. -/
theorem padicInt_valuation_pow_of_coprime_sub_one {ℓ : ℕ} [Fact ℓ.Prime] {v : ℤ_[ℓ]ˣ}
    (hv : (ℓ : ℤ_[ℓ]) ∣ (v : ℤ_[ℓ]) - 1) {m : ℕ} (hm : ℓ.Coprime m) :
    (((v ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation = ((v : ℤ_[ℓ]) - 1).valuation :=
  padicInt_valuation_eq_of_associated (padicInt_associated_pow_of_coprime_sub_one hv hm)

/-- For distinct primes $\ell \neq p$, the principal unit group $1 + \ell \mathbb{Z}_\ell$ has
trivial $p$-power torsion: $v^{p^n} = 1 \iff v = 1$ for every $n \in \mathbb{N}$. -/
theorem padicInt_pow_prime_pow_eq_one_iff {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    {v : ℤ_[ℓ]ˣ} (hv : (ℓ : ℤ_[ℓ]) ∣ (v : ℤ_[ℓ]) - 1) (n : ℕ) :
    v ^ (p ^ n) = 1 ↔ v = 1 := by
  refine ⟨fun hpow ↦ ?_, fun h1 ↦ by rw [h1, one_pow]⟩
  by_contra hne
  exact PadicInt.not_isUnit_iff_dvd.mpr hv
    (padicInt_isUnit_sub_one_of_pow_prime_pow_eq_one hℓp hpow hne)

/-- **Tame $\ell$-adic valuation invariance under $p$-power exponents**: for distinct primes
$\ell \neq p$, any $v \in 1 + \ell \mathbb{Z}_\ell$, and every $n \in \mathbb{N}$,
$v_\ell(v^{p^n} - 1) = v_\ell(v - 1)$. -/
theorem padicInt_valuation_pow_prime_pow_sub_one {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {v : ℤ_[ℓ]ˣ} (hv : (ℓ : ℤ_[ℓ]) ∣ (v : ℤ_[ℓ]) - 1) (n : ℕ) :
    (((v ^ (p ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation = ((v : ℤ_[ℓ]) - 1).valuation :=
  padicInt_valuation_pow_of_coprime_sub_one hv
    (((Nat.coprime_primes Fact.out Fact.out).mpr hℓp).pow_right n)

private lemma mem_unitsPrincipal_iff_le_valuation {ℓ : ℕ} [Fact ℓ.Prime] {w : ℤ_[ℓ]ˣ}
    (hw : w ≠ 1) (k : ℕ) :
    w ∈ TauCeti.unitsPrincipal ℓ k ↔ k ≤ ((w : ℤ_[ℓ]) - 1).valuation := by
  rw [TauCeti.mem_unitsPrincipal_iff, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ (units_val_sub_one_ne_zero hw)]

private lemma padicInt_pow_ne_one_and_valuation {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ}
    (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {k : ℕ} (hk : k ≠ 0) :
    u ^ k ≠ 1 ∧
      (((u ^ k : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation =
        ((u : ℤ_[ℓ]) - 1).valuation + padicValNat ℓ k := by
  set f := ((u : ℤ_[ℓ]) - 1).valuation
  have hf_pos : 0 < f := PadicInt.one_le_valuation_of_dvd (units_val_sub_one_ne_zero hu_ne) hu₁
  have hf_two : ℓ = 2 → 2 ≤ f := by
    intro h2
    subst h2
    have h4 : ((2 : ℤ_[2]) ^ 2) ∣ (u : ℤ_[2]) - 1 := by
      rw [show (2 : ℤ_[2]) ^ 2 = 4 by norm_num]
      exact hu₂ rfl
    exact (mem_unitsPrincipal_iff_le_valuation hu_ne 2).mp (TauCeti.mem_unitsPrincipal_iff.mpr h4)
  have hu_mem : u ∈ TauCeti.unitsPrincipal ℓ f :=
    (mem_unitsPrincipal_iff_le_valuation hu_ne f).mpr le_rfl
  have hu_nmem : u ∉ TauCeti.unitsPrincipal ℓ (f + 1) := by
    rw [mem_unitsPrincipal_iff_le_valuation hu_ne (f + 1)]
    omega
  set a := padicValNat ℓ k
  set m := k.divMaxPow ℓ
  have hm_cop : ℓ.Coprime m := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_divMaxPow (Fact.out : ℓ.Prime).one_lt hk)
  set w := u ^ (ℓ ^ a)
  have hw_mem : w ∈ TauCeti.unitsPrincipal ℓ (f + a) :=
    TauCeti.pow_pow_mem_unitsPrincipal hf_pos hu_mem a
  have hw_nmem : w ∉ TauCeti.unitsPrincipal ℓ (f + a + 1) :=
    TauCeti.pow_pow_notMem_unitsPrincipal hf_pos hf_two hu_mem hu_nmem a
  have hw_ne : w ≠ 1 := fun h1 ↦ hw_nmem (h1 ▸ Subgroup.one_mem _)
  have hw_le : f + a ≤ ((w : ℤ_[ℓ]) - 1).valuation :=
    (mem_unitsPrincipal_iff_le_valuation hw_ne (f + a)).mp hw_mem
  have hw_nle : ¬ f + a + 1 ≤ ((w : ℤ_[ℓ]) - 1).valuation := by
    rw [← mem_unitsPrincipal_iff_le_valuation hw_ne (f + a + 1)]
    exact hw_nmem
  have hw_val : ((w : ℤ_[ℓ]) - 1).valuation = f + a := by omega
  have hw_dvd : (ℓ : ℤ_[ℓ]) ∣ (w : ℤ_[ℓ]) - 1 := by
    have h1 := TauCeti.unitsPrincipal_antitone ℓ (by omega : 1 ≤ f + a) hw_mem
    simpa [pow_one] using TauCeti.mem_unitsPrincipal_iff.mp h1
  have huk_eq : u ^ k = w ^ m := by
    rw [← Nat.divMaxPow_mul_pow_padicValNat ℓ k, mul_comm, pow_mul]
  rw [huk_eq]
  have hassoc : Associated (((w ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) ((w : ℤ_[ℓ]) - 1) :=
    padicInt_associated_pow_of_coprime_sub_one hw_dvd hm_cop
  refine ⟨fun h1 ↦ ?_, (padicInt_valuation_eq_of_associated hassoc).trans hw_val⟩
  rw [h1, Units.val_one, sub_self] at hassoc
  obtain ⟨uz, huz⟩ := hassoc
  exact units_val_sub_one_ne_zero hw_ne (huz.symm.trans (zero_mul _))

private lemma associated_inv_sub_one {ℓ : ℕ} [Fact ℓ.Prime] (z : ℤ_[ℓ]ˣ) :
    Associated (((z⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) ((z : ℤ_[ℓ]) - 1) := by
  refine ⟨-z, ?_⟩
  rw [Units.val_neg, sub_mul, one_mul, mul_neg, Units.inv_mul]
  ring

/-- Any nontrivial principal unit $u \in 1 + \ell \mathbb{Z}_\ell$ ($u \in 1 + 4\mathbb{Z}_2$
when $\ell = 2$) has infinite multiplicative order: $u^i \neq 1$ for every nonzero
$i \in \mathbb{Z}$. -/
theorem padicInt_zpow_ne_one {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ}
    (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) : u ^ i ≠ 1 := by
  obtain ⟨hne, _hval⟩ :=
    padicInt_pow_ne_one_and_valuation hu₁ hu₂ hu_ne (Int.natAbs_ne_zero.mpr hi)
  rcases Int.natAbs_eq i with hpos | hneg
  · rw [hpos, zpow_natCast]
    exact hne
  · rw [hneg, zpow_neg, zpow_natCast]
    exact inv_ne_one.mpr hne

/-- **General $\ell$-adic lifting-the-exponent law for integer powers**: for
$u \in 1 + \ell\mathbb{Z}_\ell$ ($u \in 1 + 4\mathbb{Z}_2$ when $\ell = 2$), $u \neq 1$, and any
nonzero $i \in \mathbb{Z}$, $v_\ell(u^i - 1) = v_\ell(u - 1) + v_\ell(|i|)$. -/
theorem padicInt_valuation_zpow_sub_one {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ}
    (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) :
    (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation =
      ((u : ℤ_[ℓ]) - 1).valuation + padicValNat ℓ i.natAbs := by
  obtain ⟨_hne, hval⟩ :=
    padicInt_pow_ne_one_and_valuation hu₁ hu₂ hu_ne (Int.natAbs_ne_zero.mpr hi)
  rcases Int.natAbs_eq i with hpos | hneg
  · conv_lhs => rw [hpos, zpow_natCast]
    exact hval
  · conv_lhs => rw [hneg, zpow_neg, zpow_natCast]
    exact (padicInt_valuation_eq_of_associated (associated_inv_sub_one (u ^ i.natAbs))).trans hval

/-- For distinct primes $\ell \neq p$, $u \in 1 + \ell\mathbb{Z}_\ell$ ($u \in 1 + 4\mathbb{Z}_2$
if $\ell = 2$), $u \neq 1$, nonzero $i \in \mathbb{Z}$, and any $n \in \mathbb{N}$,
$(u^{i p^n} : \mathbb{Z}_\ell) - 1 \neq 0$. -/
theorem padicInt_zpow_mul_prime_pow_sub_one_ne_zero {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 ≠ 0 := by
  have hp0 : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact units_val_sub_one_ne_zero (padicInt_zpow_ne_one hu₁ hu₂ hu_ne (mul_ne_zero hi hp0))

/-- **Tame $\ell$-adic LTE stability law along $p$-power tower levels**: for distinct primes
$\ell \neq p$, $u \in 1 + \ell\mathbb{Z}_\ell$ ($u \in 1 + 4\mathbb{Z}_2$ if $\ell = 2$),
$u \neq 1$, nonzero $i \in \mathbb{Z}$, and every $n \in \mathbb{N}$,
$v_\ell(u^{i p^n} - 1) = v_\ell(u^i - 1)$. -/
theorem padicInt_valuation_zpow_mul_prime_pow_sub_one {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    (((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation =
      (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := by
  have hp_pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hp0 : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [padicInt_valuation_zpow_sub_one hu₁ hu₂ hu_ne (mul_ne_zero hi hp0),
    padicInt_valuation_zpow_sub_one hu₁ hu₂ hu_ne hi]
  have hna : (i * (p : ℤ) ^ n).natAbs = i.natAbs * p ^ n := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hna, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr hi) hp_pos.ne',
    multiplicity_prime_prime_pow n hℓp, add_zero]

/-- **Wild $p$-adic LTE growth contrast ($\ell = p$)**: for $u \in 1 + p\mathbb{Z}_p$
($u \in 1 + 4\mathbb{Z}_2$ if $p = 2$), $u \neq 1$, nonzero $i \in \mathbb{Z}$, and every
$n \in \mathbb{N}$, $v_p(u^{i p^n} - 1) = v_p(u^i - 1) + n$. -/
theorem padicInt_wild_valuation_zpow_mul_prime_pow_sub_one {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu₁ : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1)
    (hu₂ : p = 2 → (4 : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    (((u ^ (i * (p : ℤ) ^ n) : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation =
      (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation + n := by
  have hp_pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hp0 : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [padicInt_valuation_zpow_sub_one hu₁ hu₂ hu_ne (mul_ne_zero hi hp0),
    padicInt_valuation_zpow_sub_one hu₁ hu₂ hu_ne hi]
  have hna : (i * (p : ℤ) ^ n).natAbs = i.natAbs * p ^ n := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hna, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Int.natAbs_ne_zero.mpr hi) hp_pos.ne',
    Nat.multiplicity_prime_pow, add_assoc]

end TameValuation

/-! ### 2. Normalized Reynolds Projector, Splitting, and Exactness -/

section ReynoldsSplitting

variable {R G M M₁ M₂ M₃ : Type*} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-- The normalized Reynolds trace operator $e_G(m) = |G|_R^{-1} \sum_{g \in G} \rho(g)(m)$ of a
representation $\rho$ of a finite group $G$ over a commutative ring $R$. -/
noncomputable def reynoldsProj [Fintype G] (ρ : Representation R G M) : M →ₗ[R] M :=
  Ring.inverse (Fintype.card G : R) • ∑ g : G, ρ g

/-- Definitional expansion of `reynoldsProj`. -/
theorem reynoldsProj_def [Fintype G] (ρ : Representation R G M) :
    reynoldsProj ρ = Ring.inverse (Fintype.card G : R) • ∑ g : G, ρ g :=
  rfl

/-- Pointwise evaluation formula for `reynoldsProj`. -/
@[scoped simp]
theorem reynoldsProj_apply [Fintype G] (ρ : Representation R G M) (m : M) :
    reynoldsProj ρ m = Ring.inverse (Fintype.card G : R) • ∑ g : G, ρ g m := by
  rw [reynoldsProj_def, LinearMap.smul_apply, LinearMap.sum_apply]

/-- The $R$-linear map $f^G : M_1^G \to M_2^G$ induced on invariant submodules by an intertwining
map $f : M_1 \to M_2$. -/
noncomputable def invariantsMap {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) : ρ₁.invariants →ₗ[R] ρ₂.invariants :=
  (f.toLinearMap ∘ₗ ρ₁.invariants.subtype).codRestrict ρ₂.invariants fun x g ↦
    (LinearMap.congr_fun (f.isIntertwining' g) x.1).symm.trans (congrArg f (x.2 g))

/-- Definitional characterization of `invariantsMap`. -/
theorem invariantsMap_def {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (x : ρ₁.invariants) :
    (invariantsMap f x : M₂) = f x.1 :=
  rfl

/-- Coercion to the ambient module commutes with `invariantsMap`. -/
@[scoped simp]
theorem coe_invariantsMap_apply {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (x : ρ₁.invariants) :
    (invariantsMap f x : M₂) = f x.1 :=
  rfl

/-- Functorial identity law for `invariantsMap`. -/
@[scoped simp]
theorem invariantsMap_id (ρ : Representation R G M) :
    invariantsMap (Representation.IntertwiningMap.id ρ) = LinearMap.id := by
  ext x
  rfl

/-- Functorial composition law for `invariantsMap`. -/
theorem invariantsMap_comp {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    {ρ₃ : Representation R G M₃} (f : Representation.IntertwiningMap ρ₁ ρ₂)
    (g : Representation.IntertwiningMap ρ₂ ρ₃) :
    invariantsMap (g.comp f) = invariantsMap g ∘ₗ invariantsMap f := by
  ext x
  rfl

/-- Every value of `reynoldsProj` is $G$-invariant. -/
theorem reynoldsProj_mem_invariants [Fintype G] (ρ : Representation R G M) (m : M) :
    reynoldsProj ρ m ∈ ρ.invariants := by
  intro h
  rw [reynoldsProj_apply, map_smul, map_sum]
  congr 1
  have hsum : (∑ g : G, ρ h (ρ g m)) = ∑ g : G, ρ (h * g) m := by
    refine Finset.sum_congr rfl fun g _hg ↦ ?_
    rw [map_mul]
    rfl
  rw [hsum]
  exact Function.Bijective.sum_comp (Group.mulLeft_bijective h) (fun x ↦ ρ x m)

/-- `reynoldsProj` is constant along $G$-orbits: $e_G(\rho(h)(m)) = e_G(m)$. -/
theorem reynoldsProj_apply_ρ [Fintype G] (ρ : Representation R G M) (h : G) (m : M) :
    reynoldsProj ρ (ρ h m) = reynoldsProj ρ m := by
  rw [reynoldsProj_apply, reynoldsProj_apply]
  congr 1
  have hsum : (∑ g : G, ρ g (ρ h m)) = ∑ g : G, ρ (g * h) m := by
    refine Finset.sum_congr rfl fun g _hg ↦ ?_
    rw [map_mul]
    rfl
  rw [hsum]
  exact Function.Bijective.sum_comp (Group.mulRight_bijective h) (fun x ↦ ρ x m)

/-- When $|G| \cdot 1_R$ is a unit in $R$, `reynoldsProj` acts as the identity on $M^G$. -/
theorem reynoldsProj_apply_of_mem_invariants [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) {m : M} (hm : m ∈ ρ.invariants) :
    reynoldsProj ρ m = m := by
  rw [reynoldsProj_apply]
  have hsum : (∑ g : G, ρ g m) = (Fintype.card G : R) • m := by
    calc
      (∑ g : G, ρ g m) = ∑ _g : G, m := Finset.sum_congr rfl fun g _hg ↦ hm g
      _ = Fintype.card G • m := by rw [Finset.sum_const, Finset.card_univ]
      _ = (Fintype.card G : R) • m := (Nat.cast_smul_eq_nsmul R (Fintype.card G) m).symm
  rw [hsum, smul_smul, Ring.inverse_mul_cancel _ hcard, one_smul]

/-- When $|G| \cdot 1_R$ is a unit in $R$, `reynoldsProj` is a linear projection onto $M^G$. -/
theorem isProj_reynoldsProj [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    LinearMap.IsProj ρ.invariants (reynoldsProj ρ) :=
  ⟨reynoldsProj_mem_invariants ρ, fun _m hm ↦ reynoldsProj_apply_of_mem_invariants ρ hcard hm⟩

/-- Idempotence $e_G \circ e_G = e_G$ when $|G| \cdot 1_R \in R^\times$. -/
theorem reynoldsProj_comp_self [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    reynoldsProj ρ ∘ₗ reynoldsProj ρ = reynoldsProj ρ := by
  ext m
  exact reynoldsProj_apply_of_mem_invariants ρ hcard (reynoldsProj_mem_invariants ρ m)

/-- The image of `reynoldsProj` is $M^G$ when $|G| \cdot 1_R \in R^\times$. -/
theorem range_reynoldsProj [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    LinearMap.range (reynoldsProj ρ) = ρ.invariants := by
  ext m
  refine ⟨?_, fun hm ↦ ⟨m, reynoldsProj_apply_of_mem_invariants ρ hcard hm⟩⟩
  rintro ⟨x, rfl⟩
  exact reynoldsProj_mem_invariants ρ x

/-- When $|G| \cdot 1_R \in R^\times$, the kernel of `reynoldsProj` equals the augmentation
submodule $I_G M = \mathrm{ker}(M \to M_G)$. -/
theorem ker_reynoldsProj [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    LinearMap.ker (reynoldsProj ρ) = Representation.Coinvariants.ker ρ := by
  refine le_antisymm ?_ ?_
  · intro m hm
    rw [LinearMap.mem_ker, reynoldsProj_apply] at hm
    have hsum0 : (∑ g : G, ρ g m) = 0 := by
      calc
        (∑ g : G, ρ g m) =
            ((Fintype.card G : R) * Ring.inverse (Fintype.card G : R)) • ∑ g : G, ρ g m := by
              rw [Ring.mul_inverse_cancel _ hcard, one_smul]
        _ = (Fintype.card G : R) • (Ring.inverse (Fintype.card G : R) • ∑ g : G, ρ g m) :=
              mul_smul _ _ _
        _ = 0 := by rw [hm, smul_zero]
    have hcard_mem : (Fintype.card G : R) • m ∈ Representation.Coinvariants.ker ρ := by
      have heq : (Fintype.card G : R) • m = -(∑ g : G, (ρ g m - m)) := by
        rw [Finset.sum_sub_distrib, hsum0, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul R, zero_sub, neg_neg]
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun g _hg ↦
        Representation.Coinvariants.sub_mem_ker g m)
    have hsmul : Ring.inverse (Fintype.card G : R) • ((Fintype.card G : R) • m) ∈
        Representation.Coinvariants.ker ρ :=
      Submodule.smul_mem _ _ hcard_mem
    rwa [smul_smul, Ring.inverse_mul_cancel _ hcard, one_smul] at hsmul
  · rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, reynoldsProj_apply_ρ, sub_self]

/-- Internal direct-sum complementarity $M = M^G \oplus I_G M$ when $|G| \cdot 1_R \in R^\times$. -/
theorem isCompl_invariants_coinvariantsKer [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    IsCompl ρ.invariants (Representation.Coinvariants.ker ρ) := by
  rw [← ker_reynoldsProj ρ hcard]
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact (reynoldsProj_apply_of_mem_invariants ρ hcard hx.1).symm.trans hx.2
  · rw [eq_top_iff]
    intro x _hx
    have hmem2 : x - reynoldsProj ρ x ∈ LinearMap.ker (reynoldsProj ρ) := by
      rw [LinearMap.mem_ker, map_sub,
        reynoldsProj_apply_of_mem_invariants ρ hcard (reynoldsProj_mem_invariants ρ x), sub_self]
    have hsum := Submodule.add_mem_sup (reynoldsProj_mem_invariants ρ x) hmem2
    rwa [add_sub_cancel] at hsum

/-- Explicit $R$-linear direct-sum isomorphism $M \simeq_R M^G \times I_G M$ sending
$m \mapsto (e_G(m), m - e_G(m))$ when $|G| \cdot 1_R \in R^\times$. -/
noncomputable def invariantsKerProdEquiv [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    M ≃ₗ[R] ρ.invariants × Representation.Coinvariants.ker ρ :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod
      ((reynoldsProj ρ).codRestrict ρ.invariants (reynoldsProj_mem_invariants ρ))
      ((LinearMap.id - reynoldsProj ρ).codRestrict (Representation.Coinvariants.ker ρ) fun m ↦ by
        rw [← ker_reynoldsProj ρ hcard, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          map_sub,
          reynoldsProj_apply_of_mem_invariants ρ hcard (reynoldsProj_mem_invariants ρ m),
          sub_self]))
    (ρ.invariants.subtype.coprod (Representation.Coinvariants.ker ρ).subtype)
    (LinearMap.ext fun p ↦ by
      have hp1 : reynoldsProj ρ p.1.1 = p.1.1 :=
        reynoldsProj_apply_of_mem_invariants ρ hcard p.1.2
      have hp2 : reynoldsProj ρ p.2.1 = 0 := by
        have hk : p.2.1 ∈ LinearMap.ker (reynoldsProj ρ) := by
          rw [ker_reynoldsProj ρ hcard]
          exact p.2.2
        exact LinearMap.mem_ker.mp hk
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change reynoldsProj ρ (p.1.1 + p.2.1) = p.1.1
        rw [map_add, hp1, hp2, add_zero]
      · change (p.1.1 + p.2.1) - reynoldsProj ρ (p.1.1 + p.2.1) = p.2.1
        rw [map_add, hp1, hp2, add_zero, add_sub_cancel_left])
    (LinearMap.ext fun m ↦ by
      change reynoldsProj ρ m + (m - reynoldsProj ρ m) = m
      exact add_sub_cancel (reynoldsProj ρ m) m)

/-- **Canonical $R$-linear isomorphism $M^G \simeq_R M_G$** induced by the composite
$M^G \hookrightarrow M \twoheadrightarrow M_G$, with inverse $[m] \mapsto e_G(m)$, whenever
$|G| \cdot 1_R \in R^\times$. -/
noncomputable def invariantsEquivCoinvariants [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    ρ.invariants ≃ₗ[R] ρ.Coinvariants :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.mk ρ ∘ₗ ρ.invariants.subtype)
    (Representation.Coinvariants.lift ρ
      ((reynoldsProj ρ).codRestrict ρ.invariants (reynoldsProj_mem_invariants ρ))
      fun g ↦ LinearMap.ext fun m ↦ Subtype.ext (reynoldsProj_apply_ρ ρ g m))
    (LinearMap.ext fun q ↦
      Representation.Coinvariants.induction_on q fun m ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Representation.Coinvariants.lift_mk,
          Submodule.coe_subtype, LinearMap.codRestrict_apply, LinearMap.id_apply,
          Representation.Coinvariants.mk_eq_iff, ← ker_reynoldsProj ρ hcard, LinearMap.mem_ker,
          map_sub,
          reynoldsProj_apply_of_mem_invariants ρ hcard (reynoldsProj_mem_invariants ρ m),
          sub_self])
    (LinearMap.ext fun x ↦ Subtype.ext (reynoldsProj_apply_of_mem_invariants ρ hcard x.2))

/-- Forward evaluation of `invariantsEquivCoinvariants` sends $x \in M^G$ to its class $[x]$. -/
@[scoped simp]
theorem invariantsEquivCoinvariants_apply [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) (x : ρ.invariants) :
    invariantsEquivCoinvariants ρ hcard x = Representation.Coinvariants.mk ρ x.1 :=
  rfl

/-- Inverse evaluation of `invariantsEquivCoinvariants` on $[m]$ coincides in $M$ with $e_G(m)$. -/
@[scoped simp]
theorem coe_invariantsEquivCoinvariants_symm_mk [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) (m : M) :
    ((invariantsEquivCoinvariants ρ hcard).symm (Representation.Coinvariants.mk ρ m) : M) =
      reynoldsProj ρ m :=
  rfl

/-- Equality of cardinalities $|M^G| = |M_G|$ whenever $|G| \cdot 1_R \in R^\times$. -/
theorem natCard_invariants_eq_natCard_coinvariants [Fintype G] (ρ : Representation R G M)
    (hcard : IsUnit (Fintype.card G : R)) :
    Nat.card ρ.invariants = Nat.card ρ.Coinvariants :=
  Nat.card_congr (invariantsEquivCoinvariants ρ hcard).toEquiv

/-- Specialization of `isProj_reynoldsProj` to
$G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ over any commutative
$\mathbb{Z}_\ell$-algebra $A$ for distinct primes $\ell \neq p$. -/
theorem reynoldsProj_tame_padicInt_isProj {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    {n : ℕ} {A N : Type*} [CommRing A] [Algebra ℤ_[ℓ] A] [AddCommGroup N] [Module A N]
    (ρ : Representation A (Multiplicative (ZMod (p ^ n))) N) :
    LinearMap.IsProj ρ.invariants (reynoldsProj ρ) := by
  refine isProj_reynoldsProj ρ ?_
  rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_pow]
  exact algebra_isUnit_prime_pow hℓp n

/-- Canonical $A$-linear isomorphism $N^{G_n} \simeq_A N_{G_n}$ for
$G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ over any commutative
$\mathbb{Z}_\ell$-algebra $A$ when $\ell \neq p$. -/
noncomputable def tamePadicIntInvariantsEquivCoinvariants {ℓ p : ℕ} [Fact ℓ.Prime]
    [Fact p.Prime] (hℓp : ℓ ≠ p) {n : ℕ} {A N : Type*} [CommRing A] [Algebra ℤ_[ℓ] A]
    [AddCommGroup N] [Module A N]
    (ρ : Representation A (Multiplicative (ZMod (p ^ n))) N) :
    ρ.invariants ≃ₗ[A] ρ.Coinvariants := by
  have hcard : IsUnit (Fintype.card (Multiplicative (ZMod (p ^ n))) : A) := by
    rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_pow]
    exact algebra_isUnit_prime_pow hℓp n
  exact invariantsEquivCoinvariants ρ hcard

/-- Canonical $(\mathbb{Z}/\ell^k\mathbb{Z})$-linear isomorphism $N^{G_n} \simeq N_{G_n}$ for
$G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ over $\mathbb{Z}/\ell^k\mathbb{Z}$
when $\ell \neq p$. -/
noncomputable def tameZModInvariantsEquivCoinvariants {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {n k : ℕ} {N : Type*} [AddCommGroup N] [Module (ZMod (ℓ ^ k)) N]
    (ρ : Representation (ZMod (ℓ ^ k)) (Multiplicative (ZMod (p ^ n))) N) :
    ρ.invariants ≃ₗ[ZMod (ℓ ^ k)] ρ.Coinvariants := by
  have hcard : IsUnit (Fintype.card (Multiplicative (ZMod (p ^ n))) : ZMod (ℓ ^ k)) := by
    rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_pow]
    exact zmod_isUnit_prime_pow hℓp n k
  exact invariantsEquivCoinvariants ρ hcard

/-- Every $R[G]$-intertwining map commutes with `reynoldsProj`. -/
theorem intertwining_comp_reynoldsProj [Fintype G]
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) :
    f.toLinearMap ∘ₗ reynoldsProj ρ₁ = reynoldsProj ρ₂ ∘ₗ f.toLinearMap := by
  ext m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, reynoldsProj_apply, reynoldsProj_apply,
    map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _hg ↦ LinearMap.congr_fun (f.isIntertwining' g) m

/-- Naturality of `invariantsEquivCoinvariants` with respect to any $R[G]$-intertwining map. -/
theorem coinvariantsMap_comp_invariantsEquiv [Fintype G]
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (hcard : IsUnit (Fintype.card G : R)) :
    Representation.Coinvariants.map ρ₁ ρ₂ f ∘ₗ
        (invariantsEquivCoinvariants ρ₁ hcard).toLinearMap =
      (invariantsEquivCoinvariants ρ₂ hcard).toLinearMap ∘ₗ invariantsMap f :=
  LinearMap.ext fun x ↦ Representation.Coinvariants.map_mk f x.1

/-- An injective $R[G]$-intertwining map induces an injective map on invariants. -/
theorem invariantsMap_injective {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    {f : Representation.IntertwiningMap ρ₁ ρ₂} (hf : Function.Injective f) :
    Function.Injective (invariantsMap f) := by
  intro x y hxy
  ext1
  exact hf (congrArg Subtype.val hxy)

/-- Left-exactness at the middle term on invariants: if
$M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3$ is exact with $f$ injective, then
$M_1^G \xrightarrow{f^G} M_2^G \xrightarrow{g^G} M_3^G$ is exact. -/
theorem invariantsMap_exact {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂}
    {ρ₃ : Representation R G M₃} {f : Representation.IntertwiningMap ρ₁ ρ₂}
    {g : Representation.IntertwiningMap ρ₂ ρ₃} (hf : Function.Injective f)
    (hfg : Function.Exact f.toLinearMap g.toLinearMap) :
    Function.Exact (invariantsMap f) (invariantsMap g) := by
  intro x₂
  refine ⟨fun hx₂ ↦ ?_, ?_⟩
  · have hg0 : g.toLinearMap x₂.1 = 0 := congrArg Subtype.val hx₂
    obtain ⟨m₁, hm₁⟩ := (hfg x₂.1).mp hg0
    have hm₁_inv : m₁ ∈ ρ₁.invariants := by
      intro s
      apply hf
      calc
        f (ρ₁ s m₁) = ρ₂ s (f.toLinearMap m₁) := LinearMap.congr_fun (f.isIntertwining' s) m₁
        _ = ρ₂ s x₂.1 := by rw [hm₁]
        _ = x₂.1 := x₂.2 s
        _ = f m₁ := hm₁.symm
    exact ⟨⟨m₁, hm₁_inv⟩, Subtype.ext hm₁⟩
  · rintro ⟨x₁, rfl⟩
    exact Subtype.ext ((hfg (f x₁.1)).mpr ⟨x₁.1, rfl⟩)

/-- **Surjectivity of tame invariants (vanishing of connecting homology defect)**: when
$|G| \cdot 1_R \in R^\times$, a surjective $R[G]$-intertwining map $g : M_2 \twoheadrightarrow M_3$
induces a surjective map $g^G : M_2^G \twoheadrightarrow M_3^G$. -/
theorem invariantsMap_surjective [Fintype G] {ρ₂ : Representation R G M₂}
    {ρ₃ : Representation R G M₃} {g : Representation.IntertwiningMap ρ₂ ρ₃}
    (hcard : IsUnit (Fintype.card G : R)) (hg : Function.Surjective g) :
    Function.Surjective (invariantsMap g) := by
  intro x₃
  obtain ⟨m₂, hm₂⟩ := hg x₃.1
  refine ⟨⟨reynoldsProj ρ₂ m₂, reynoldsProj_mem_invariants ρ₂ m₂⟩, Subtype.ext ?_⟩
  calc
    (invariantsMap g ⟨reynoldsProj ρ₂ m₂, reynoldsProj_mem_invariants ρ₂ m₂⟩ : M₃) =
        (g.toLinearMap ∘ₗ reynoldsProj ρ₂) m₂ := rfl
    _ = (reynoldsProj ρ₃ ∘ₗ g.toLinearMap) m₂ := by rw [intertwining_comp_reynoldsProj g]
    _ = reynoldsProj ρ₃ x₃.1 := by
          change reynoldsProj ρ₃ (g m₂) = reynoldsProj ρ₃ x₃.1
          rw [hm₂]
    _ = x₃.1 := reynoldsProj_apply_of_mem_invariants ρ₃ hcard x₃.2

/-- **Injectivity of tame coinvariants**: when $|G| \cdot 1_R \in R^\times$, an injective
$R[G]$-intertwining map $f : M_1 \hookrightarrow M_2$ induces an injective map
$f_G : (M_1)_G \hookrightarrow (M_2)_G$. -/
theorem coinvariantsMap_injective [Fintype G] {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {f : Representation.IntertwiningMap ρ₁ ρ₂}
    (hcard : IsUnit (Fintype.card G : R)) (hf : Function.Injective f) :
    Function.Injective (Representation.Coinvariants.map ρ₁ ρ₂ f) := by
  have heq : Representation.Coinvariants.map ρ₁ ρ₂ f =
      (invariantsEquivCoinvariants ρ₂ hcard).toLinearMap ∘ₗ invariantsMap f ∘ₗ
        (invariantsEquivCoinvariants ρ₁ hcard).symm.toLinearMap :=
    LinearMap.ext fun q ↦ by
      have hcomp := DFunLike.congr_fun (coinvariantsMap_comp_invariantsEquiv f hcard)
        ((invariantsEquivCoinvariants ρ₁ hcard).symm q)
      simpa using hcomp
  rw [heq, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (invariantsEquivCoinvariants ρ₂ hcard).injective.comp
    ((invariantsMap_injective hf).comp (invariantsEquivCoinvariants ρ₁ hcard).symm.injective)

/-- Exactness at the middle term of tame coinvariants $(M_1)_G \to (M_2)_G \to (M_3)_G$ when
$|G| \cdot 1_R \in R^\times$. -/
theorem coinvariantsMap_exact [Fintype G] {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    {f : Representation.IntertwiningMap ρ₁ ρ₂} {g : Representation.IntertwiningMap ρ₂ ρ₃}
    (hcard : IsUnit (Fintype.card G : R)) (hf : Function.Injective f)
    (hfg : Function.Exact f.toLinearMap g.toLinearMap) :
    Function.Exact (Representation.Coinvariants.map ρ₁ ρ₂ f)
      (Representation.Coinvariants.map ρ₂ ρ₃ g) := by
  intro q₂
  set e₁ := invariantsEquivCoinvariants ρ₁ hcard
  set e₂ := invariantsEquivCoinvariants ρ₂ hcard
  set e₃ := invariantsEquivCoinvariants ρ₃ hcard
  have hmap_f : ∀ x, Representation.Coinvariants.map ρ₁ ρ₂ f (e₁ x) = e₂ (invariantsMap f x) :=
    fun x ↦ DFunLike.congr_fun (coinvariantsMap_comp_invariantsEquiv f hcard) x
  have hmap_g : ∀ x, Representation.Coinvariants.map ρ₂ ρ₃ g (e₂ x) = e₃ (invariantsMap g x) :=
    fun x ↦ DFunLike.congr_fun (coinvariantsMap_comp_invariantsEquiv g hcard) x
  refine ⟨fun hq₂ ↦ ?_, ?_⟩
  · have hx₂ : e₂ (e₂.symm q₂) = q₂ := e₂.apply_symm_apply q₂
    rw [← hx₂, hmap_g] at hq₂
    have hg0 : invariantsMap g (e₂.symm q₂) = 0 := e₃.injective (hq₂.trans (map_zero e₃).symm)
    obtain ⟨x₁, hx₁⟩ := (invariantsMap_exact hf hfg (e₂.symm q₂)).mp hg0
    exact ⟨e₁ x₁, by rw [hmap_f, hx₁, hx₂]⟩
  · rintro ⟨q₁, rfl⟩
    rw [← e₁.apply_symm_apply q₁, hmap_f, hmap_g,
      (invariantsMap_exact hf hfg _).mpr ⟨e₁.symm q₁, rfl⟩, map_zero]

/-- Surjectivity of coinvariants along any surjective $R[G]$-intertwining map. -/
theorem coinvariantsMap_surjective {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    {g : Representation.IntertwiningMap ρ₂ ρ₃} (hg : Function.Surjective g) :
    Function.Surjective (Representation.Coinvariants.map ρ₂ ρ₃ g) := by
  intro q₃
  refine Representation.Coinvariants.induction_on q₃ fun m₃ ↦ ?_
  obtain ⟨m₂, rfl⟩ := hg m₃
  exact ⟨Representation.Coinvariants.mk ρ₂ m₂, rfl⟩

/-- **Multiplicativity of invariant cardinalities** $|M_2^G| = |M_1^G| \cdot |M_3^G|$ along any
short exact sequence $0 \to M_1 \to M_2 \to M_3 \to 0$ when $|G| \cdot 1_R \in R^\times$. -/
theorem natCard_invariants_eq_mul_of_exact [Fintype G] {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    {f : Representation.IntertwiningMap ρ₁ ρ₂} {g : Representation.IntertwiningMap ρ₂ ρ₃}
    (hcard : IsUnit (Fintype.card G : R)) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f.toLinearMap g.toLinearMap) :
    Nat.card ρ₂.invariants = Nat.card ρ₁.invariants * Nat.card ρ₃.invariants := by
  have h := LinearMap.card_eq_card_range_mul_card_ker (invariantsMap g)
  have hrange : LinearMap.range (invariantsMap g) = ⊤ :=
    LinearMap.range_eq_top.mpr (invariantsMap_surjective hcard hg)
  have hker : LinearMap.ker (invariantsMap g) = LinearMap.range (invariantsMap f) :=
    (invariantsMap_exact hf hfg).linearMap_ker_eq
  have hcard_range : Nat.card (LinearMap.range (invariantsMap g)) = Nat.card ρ₃.invariants := by
    rw [hrange]
    exact Nat.card_congr Submodule.topEquiv.toEquiv
  have hcard_ker : Nat.card (LinearMap.ker (invariantsMap g)) = Nat.card ρ₁.invariants := by
    rw [hker]
    exact (Nat.card_congr (LinearEquiv.ofInjective (invariantsMap f)
      (invariantsMap_injective hf)).toEquiv).symm
  rw [h, hcard_range, hcard_ker, mul_comm]

/-- **Multiplicativity of coinvariant cardinalities** $|(M_2)_G| = |(M_1)_G| \cdot |(M_3)_G|$
along any short exact sequence $0 \to M_1 \to M_2 \to M_3 \to 0$ when
$|G| \cdot 1_R \in R^\times$. -/
theorem natCard_coinvariants_eq_mul_of_exact [Fintype G] {ρ₁ : Representation R G M₁}
    {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    {f : Representation.IntertwiningMap ρ₁ ρ₂} {g : Representation.IntertwiningMap ρ₂ ρ₃}
    (hcard : IsUnit (Fintype.card G : R)) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f.toLinearMap g.toLinearMap) :
    Nat.card ρ₂.Coinvariants = Nat.card ρ₁.Coinvariants * Nat.card ρ₃.Coinvariants := by
  rw [← natCard_invariants_eq_natCard_coinvariants ρ₁ hcard,
    ← natCard_invariants_eq_natCard_coinvariants ρ₂ hcard,
    ← natCard_invariants_eq_natCard_coinvariants ρ₃ hcard]
  exact natCard_invariants_eq_mul_of_exact hcard hf hg hfg

end ReynoldsSplitting

/-! ### 3. Equal-Prime Sharpness for Coprime Invertibility and Reynolds Exactness -/

section OrderSharpness

/-- **Equal-prime sharpness 1 ($\ell = p = 3$)**: the prime $3$ is not a unit in $\mathbb{Z}_3$. -/
theorem counterexample_three_not_isUnit : ¬ IsUnit (3 : ℤ_[3]) :=
  PadicInt.not_isUnit_iff_dvd.mpr dvd_rfl

/-- Unipotent $\mathbb{Z}/3\mathbb{Z}$-representation $[a] \cdot (x, y) = (x + a y, y)$ on
$(\mathbb{Z}/3\mathbb{Z})^2$ in equal characteristic $\ell = p = 3$. -/
def unipotentThreeRep :
    Representation (ZMod 3) (Multiplicative (ZMod 3)) (Fin 2 → ZMod 3) where
  toFun g :=
    { toFun := fun v ↦ ![v 0 + Multiplicative.toAdd g * v 1, v 1]
      map_add' := fun u v ↦ by
        ext j
        fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply]
          ring
        · simp
      map_smul' := fun r v ↦ by
        ext j
        fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring
        · simp }
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    fin_cases j
    · simp
    · simp
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    fin_cases j
    · change v 0 + Multiplicative.toAdd (g * h) * v 1 =
        (v 0 + Multiplicative.toAdd h * v 1) + Multiplicative.toAdd g * v 1
      rw [toAdd_mul]
      ring
    · rfl

/-- **Equal-prime sharpness 2a**: on `unipotentThreeRep`, the invariant submodule
$M^G$ and the augmentation submodule $I_G M$ coincide identically. -/
theorem counterexample_three_unipotent_invariants_eq_ker :
    unipotentThreeRep.invariants =
      Representation.Coinvariants.ker unipotentThreeRep := by
  have hinv : ∀ v : Fin 2 → ZMod 3,
      v ∈ unipotentThreeRep.invariants ↔ v 1 = 0 := by
    intro v
    refine ⟨fun hv ↦ ?_, fun hv1 g ↦ funext fun j ↦ ?_⟩
    · have h0 := congrFun (hv (Multiplicative.ofAdd (1 : ZMod 3))) 0
      simpa [unipotentThreeRep] using h0
    · fin_cases j
      · simp [unipotentThreeRep, hv1]
      · simp [unipotentThreeRep]
  refine le_antisymm ?_ ?_
  · intro v hv
    have hv1 : v 1 = 0 := (hinv v).mp hv
    have heq : unipotentThreeRep (Multiplicative.ofAdd (1 : ZMod 3)) ![0, v 0] -
        ![0, v 0] = v := by
      ext j
      fin_cases j
      · simp [unipotentThreeRep]
      · simp [unipotentThreeRep, hv1]
    exact Representation.Coinvariants.mem_ker_of_eq (Multiplicative.ofAdd (1 : ZMod 3)) ![0, v 0]
      v heq
  · rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, x⟩, rfl⟩
    rw [SetLike.mem_coe, hinv]
    simp [unipotentThreeRep]

/-- **Equal-prime sharpness 2b**: on `unipotentThreeRep`, direct-sum splitting
$M = M^G \oplus I_G M$ fails (`¬ IsCompl`). -/
theorem counterexample_three_unipotent_not_isCompl :
    ¬ IsCompl unipotentThreeRep.invariants
      (Representation.Coinvariants.ker unipotentThreeRep) := by
  intro hc
  rw [← counterexample_three_unipotent_invariants_eq_ker] at hc
  have hbot : unipotentThreeRep.invariants = ⊥ :=
    inf_idem (a := unipotentThreeRep.invariants) ▸ hc.inf_eq_bot
  have hmem : (![1, 0] : Fin 2 → ZMod 3) ∈ unipotentThreeRep.invariants := by
    intro g
    ext j
    fin_cases j
    · simp [unipotentThreeRep]
    · simp [unipotentThreeRep]
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 0)

private def unipotentSubIncl :
    Representation.IntertwiningMap
      (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3))
      unipotentThreeRep where
  toFun x := ![x, 0]
  map_add' x y := by
    ext j
    fin_cases j
    · simp
    · simp
  map_smul' r x := by
    ext j
    fin_cases j
    · simp
    · simp
  isIntertwining' g := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    fin_cases j
    · simp [unipotentThreeRep]
    · simp [unipotentThreeRep]

private def unipotentQuotProj :
    Representation.IntertwiningMap
      unipotentThreeRep
      (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)) where
  toFun v := v 1
  map_add' _u _v := rfl
  map_smul' _r _v := rfl
  isIntertwining' _g := by
    refine LinearMap.ext fun v ↦ ?_
    simp [unipotentThreeRep]

/-- **Equal-prime sharpness 2c (exactness and cardinality failure at $\ell = p = 3$)**: along
$0 \to \mathbb{Z}/3\mathbb{Z} \to (\mathbb{Z}/3\mathbb{Z})^2 \to \mathbb{Z}/3\mathbb{Z} \to 0$,
$g^G$ is not surjective, $f_G$ is not injective, and $|M_2^G| \neq |M_1^G| \cdot |M_3^G|$. -/
theorem counterexample_three_unipotent_exactness_failure :
    ∃ (f : Representation.IntertwiningMap
          (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3))
          unipotentThreeRep)
      (g : Representation.IntertwiningMap
          unipotentThreeRep
          (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3))),
      Function.Injective f ∧ Function.Surjective g ∧
        Function.Exact f.toLinearMap g.toLinearMap ∧
        ¬ Function.Surjective (invariantsMap g) ∧
        ¬ Function.Injective (Representation.Coinvariants.map _ _ f) ∧
        Nat.card unipotentThreeRep.invariants ≠
          Nat.card
            (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)).invariants *
          Nat.card
            (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)).invariants := by
  refine ⟨unipotentSubIncl, unipotentQuotProj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simpa [unipotentSubIncl] using congrFun hxy 0
  · intro y
    exact ⟨![0, y], by simp [unipotentQuotProj]⟩
  · intro v
    refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
    · ext j
      fin_cases j
      · simp [unipotentSubIncl]
      · simpa [unipotentSubIncl, unipotentQuotProj] using hv.symm
    · rintro ⟨x, rfl⟩
      simp [unipotentSubIncl, unipotentQuotProj]
  · intro hsurj
    have hmem1 : (1 : ZMod 3) ∈
        (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)).invariants :=
      fun _g ↦ rfl
    obtain ⟨⟨v, hv⟩, hv_eq⟩ := hsurj ⟨1, hmem1⟩
    have hv1 : v 1 = 1 := congrArg Subtype.val hv_eq
    have hv0 := congrFun (hv (Multiplicative.ofAdd (1 : ZMod 3))) 0
    simp [unipotentThreeRep, hv1] at hv0
  · intro hinj
    have hker : unipotentSubIncl (1 : ZMod 3) ∈
        Representation.Coinvariants.ker unipotentThreeRep := by
      rw [← counterexample_three_unipotent_invariants_eq_ker]
      intro g
      ext j
      fin_cases j
      · change (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) 0 +
          Multiplicative.toAdd g * (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) 1 = 1
        simp
      · rfl
    have hmap0 : Representation.Coinvariants.map _ _ unipotentSubIncl
        (Representation.Coinvariants.mk _ (1 : ZMod 3)) = 0 := by
      rw [Representation.Coinvariants.map_mk, Representation.Coinvariants.mk_eq_zero]
      exact hker
    rw [← map_zero (Representation.Coinvariants.map _ _ unipotentSubIncl)] at hmap0
    have hmk0 := hinj hmap0
    rw [Representation.Coinvariants.mk_eq_zero] at hmk0
    have hbot : Representation.Coinvariants.ker
        (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)) = ⊥ := by
      rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
      rintro _ ⟨⟨g, x⟩, rfl⟩
      simp
    rw [hbot, Submodule.mem_bot] at hmk0
    exact one_ne_zero hmk0
  · have htriv : (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)).invariants =
        ⊤ := Representation.invariants_eq_top _
    have hcard_triv :
        Nat.card
          (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)).invariants = 3 := by
      rw [htriv, Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_zmod]
    have hle : Nat.card unipotentThreeRep.invariants ≤ 3 := by
      have hinj : Function.Injective
          (fun x : unipotentThreeRep.invariants ↦ x.1 0) := by
        intro a b hab
        ext j
        fin_cases j
        · exact hab
        · have ha0 := congrFun (a.2 (Multiplicative.ofAdd (1 : ZMod 3))) 0
          have hb0 := congrFun (b.2 (Multiplicative.ofAdd (1 : ZMod 3))) 0
          have ha1 : a.1 1 = 0 := by simpa [unipotentThreeRep] using ha0
          have hb1 : b.1 1 = 0 := by simpa [unipotentThreeRep] using hb0
          exact ha1.trans hb1.symm
      simpa [Nat.card_zmod] using Nat.card_le_card_of_injective _ hinj
    rw [hcard_triv]
    omega

end OrderSharpness

end EtaleCohomology.TowerDescent
