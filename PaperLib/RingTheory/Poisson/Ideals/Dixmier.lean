module

public import PaperLib.RingTheory.Poisson.Ideals.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.RingTheory.Derivation.Prime
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Dixmier's Factorial Derivation Law, Dixmier–Goodearl Theorems, and Witnesses

Building on `PaperLib.RingTheory.Poisson.Ideals.Basic`, this module proves Dixmier's universal
factorial derivation law, the characteristic-zero Dixmier–Goodearl radical, minimal-prime, and
Poisson-prime theorems, and concrete positive/negative separation witnesses (including non-principal
ideal-bracket failure and characteristic-`2` counterexamples on `MvPolynomial (Fin 2) (ZMod 2)`).

## Main declarations

- `Derivation.factorial_mul_pow_mem_of_pow_mem`,
  `Derivation.factorial_smul_pow_mem_of_pow_mem`,
  `Derivation.factorial_mul_pow_mem_of_pow_mem_int`: Dixmier's universal factorial derivation law
  and its additive scalar-multiple and `ℤ`-linear specializations.
- `LinearMap.IsPoissonIdeal.of_mem_minimalPrimes_of_intCast_mem_imp_zero`,
  `LinearMap.IsPoissonIdeal.radical`, `LinearMap.IsPoissonBracket.isPoissonIdeal_nilradical`,
  `LinearMap.IsPoissonIdeal.of_mem_minimalPrimes`,
  `LinearMap.IsPoissonBracket.isPoissonIdeal_of_mem_minimalPrimes`,
  `LinearMap.IsPoissonBracket.isPoissonPrime_iff_isPrime_and_isPoissonIdeal`: residual-char-`0`
  minimal primes, radical and nilradical closure, and the Goodearl–Dixmier theorem over Noetherian
  `ℚ`-algebras.
- `LinearMap.isPoissonIdeal_span_XY_and_not_idealBracket_le_sq`,
  `LinearMap.charTwo_span_X0_sq_not_isPoissonIdeal_radical`,
  `LinearMap.charTwo_span_X0_sq_X1_sq_isPoissonSimple_and_isPoissonPrime`,
  `LinearMap.isPoissonPrime_span_two_int`, `LinearMap.not_isPoissonPrime_span_four_int`:
  non-principal adic-bracket, characteristic-`2`, and `(ℤ, 0)` separation witnesses.
-/

public section

/-! ### Dixmier's universal factorial derivation law -/

namespace Derivation

section DixmierFactorial

variable {R P : Type*} [CommSemiring R] [CommRing P] [Algebra R P]

private lemma descFactorial_mul_pow_mem_of_pow_mem (D : Derivation R P P) {I : Ideal P}
    (hDI : ∀ x ∈ I, D x ∈ I) {a : P} {n : ℕ} (ha : a ^ n ∈ I) :
    ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
      (n.descFactorial k : P) * a ^ (n - k) * (D a) ^ (2 * k - 1) ∈ I := by
  intro k hk₁ hkn
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [Nat.descFactorial_one, smul_eq_mul, nsmul_eq_mul, mul_assoc, mul_comm,
        mul_left_comm] using hDI (a ^ n) ha
    | succ k =>
      have hu : (n.descFactorial (k + 1) : P) * a ^ (n - (k + 1)) *
          (D a) ^ (2 * (k + 1) - 1) ∈ I :=
        ih (Nat.succ_pos k) (Nat.le_of_succ_le hkn)
      have hDu : D a * D ((n.descFactorial (k + 1) : P) *
          (a ^ (n - (k + 1)) * (D a) ^ (2 * (k + 1) - 1))) ∈ I :=
        I.mul_mem_left (D a) (hDI _ (by simpa [mul_assoc] using hu))
      set m := n - (k + 2)
      have hnk : n - (k + 1) = m + 1 := by omega
      set r := 2 * (k + 1) - 1
      have hr_succ : (r - 1) + 1 = r := by omega
      have h2k : 2 * (k + 2) - 1 = r + 2 := by omega
      have hexp :
          D a * D ((n.descFactorial (k + 1) : P) * (a ^ (m + 1) * (D a) ^ r)) =
            (n.descFactorial (k + 2) : P) * a ^ m * (D a) ^ (r + 2) +
              ((r : P) * D (D a)) *
                ((n.descFactorial (k + 1) : P) * a ^ (m + 1) * (D a) ^ r) := by
        rw [D.leibniz, D.map_natCast, smul_zero, add_zero, D.leibniz, D.leibniz_pow,
          D.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        have hpow : D a * (D a) ^ (r - 1) = (D a) ^ r := by
          conv_rhs => rw [← hr_succ, pow_succ']
        have hdesc : (n.descFactorial (k + 2) : P) =
            ((m + 1 : ℕ) : P) * (n.descFactorial (k + 1) : P) := by
          rw [Nat.descFactorial_succ, ← hnk, Nat.cast_mul]
        rw [hdesc]
        calc
          D a * ((n.descFactorial (k + 1) : P) *
              (a ^ (m + 1) * ((r : P) * ((D a) ^ (r - 1) * D (D a))) +
                (D a) ^ r * (((m + 1 : ℕ) : P) * (a ^ m * D a))))
            = ((r : P) * D (D a)) *
                  ((n.descFactorial (k + 1) : P) * a ^ (m + 1) * (D a * (D a) ^ (r - 1))) +
                (((m + 1 : ℕ) : P) * (n.descFactorial (k + 1) : P)) * a ^ m *
                  ((D a) ^ r * D a * D a) := by ring
          _ = (((m + 1 : ℕ) : P) * (n.descFactorial (k + 1) : P)) * a ^ m * (D a) ^ (r + 2) +
                ((r : P) * D (D a)) *
                  ((n.descFactorial (k + 1) : P) * a ^ (m + 1) * (D a) ^ r) := by
                rw [hpow]; ring
      rw [hnk] at hu hDu; rw [hexp] at hDu; rw [h2k]
      simpa using I.sub_mem hDu (I.mul_mem_left ((r : P) * D (D a)) hu)

/-- Dixmier's universal factorial derivation law: for any commutative ring `P`, ideal `I : Ideal P`,
and derivation `D : Derivation R P P` preserving `I` (`∀ x ∈ I, D x ∈ I`), if `1 ≤ n` and
`a ^ n ∈ I`, then `(n.factorial : P) * (D a) ^ (2 * n - 1) ∈ I`. -/
theorem factorial_mul_pow_mem_of_pow_mem (D : Derivation R P P) {I : Ideal P}
    (hDI : ∀ x ∈ I, D x ∈ I) {a : P} {n : ℕ} (hn : 1 ≤ n) (ha : a ^ n ∈ I) :
    (n.factorial : P) * (D a) ^ (2 * n - 1) ∈ I := by
  simpa only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] using
    D.descFactorial_mul_pow_mem_of_pow_mem hDI ha hn le_rfl

/-- Additive scalar-multiple form of Dixmier's universal factorial derivation law: if `D` preserves
`I`, `1 ≤ n`, and `a ^ n ∈ I`, then `n.factorial • (D a) ^ (2 * n - 1) ∈ I`. -/
theorem factorial_smul_pow_mem_of_pow_mem (D : Derivation R P P) {I : Ideal P}
    (hDI : ∀ x ∈ I, D x ∈ I) {a : P} {n : ℕ} (hn : 1 ≤ n) (ha : a ^ n ∈ I) :
    n.factorial • (D a) ^ (2 * n - 1) ∈ I :=
  nsmul_eq_mul n.factorial ((D a) ^ (2 * n - 1)) ▸ D.factorial_mul_pow_mem_of_pow_mem hDI hn ha

end DixmierFactorial

/-- Additive (`ℤ`-linear) derivation specialization of Dixmier's universal factorial law. -/
theorem factorial_mul_pow_mem_of_pow_mem_int {P : Type*} [CommRing P] (D : Derivation ℤ P P)
    {I : Ideal P} (hDI : ∀ x ∈ I, D x ∈ I) {a : P} {n : ℕ} (hn : 1 ≤ n) (ha : a ^ n ∈ I) :
    (n.factorial : P) * (D a) ^ (2 * n - 1) ∈ I :=
  D.factorial_mul_pow_mem_of_pow_mem hDI hn ha

end Derivation

/-! ### Dixmier-Goodearl theorems on minimal primes, radicals, and Poisson prime ideals -/

namespace LinearMap

section DixmierGoodearl

private lemma isPoissonIdeal_iff_forall_isDifferential {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) {I : Ideal P} :
    B.IsPoissonIdeal I ↔ ∀ f : P, I.IsDifferential (hB.hamiltonianDerivation f) := by
  simp only [isPoissonIdeal_iff, Ideal.isDifferential_iff,
    IsPoissonBracket.hamiltonianDerivation_apply]

/-- For any Poisson ideal `I` of `(P, B)`, every minimal prime `p ∈ I.minimalPrimes` of residual
characteristic zero (`∀ m : ℤ, (m : P) ∈ p → m = 0`) is a Poisson ideal of `P`. -/
theorem IsPoissonIdeal.of_mem_minimalPrimes_of_intCast_mem_imp_zero {R P : Type*} [CommRing R]
    [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) {I p : Ideal P}
    (hI : B.IsPoissonIdeal I) (hp_min : p ∈ I.minimalPrimes)
    (hchar : ∀ m : ℤ, (m : P) ∈ p → m = 0) :
    B.IsPoissonIdeal p :=
  (isPoissonIdeal_iff_forall_isDifferential hB).mpr fun f ↦
    Ideal.IsDifferential.of_mem_minimalPrimes_of_intCast_mem_imp_zero
      ((isPoissonIdeal_iff_forall_isDifferential hB).mp hI f) hp_min hchar

section RatAlgebra

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] [Algebra ℚ P]

/-- Over a commutative `ℚ`-algebra `P` equipped with a Poisson bracket `B` over `R`, the radical
`I.radical` of every Poisson ideal `I` is a Poisson ideal. -/
theorem IsPoissonIdeal.radical {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) {I : Ideal P}
    (hI : B.IsPoissonIdeal I) : B.IsPoissonIdeal I.radical :=
  (isPoissonIdeal_iff_forall_isDifferential hB).mpr fun f ↦
    ((isPoissonIdeal_iff_forall_isDifferential hB).mp hI f).radical

/-- Over a commutative `ℚ`-algebra `P` equipped with a Poisson bracket `B` over `R`, the
nilradical `nilradical P` is a Poisson ideal. -/
theorem IsPoissonBracket.isPoissonIdeal_nilradical {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) : B.IsPoissonIdeal (nilradical P) :=
  (isPoissonIdeal_bot B).radical hB

/-- Over a commutative `ℚ`-algebra `P` equipped with a Poisson bracket `B` over `R`, every minimal
prime `p ∈ I.minimalPrimes` over a Poisson ideal `I` is a Poisson ideal. -/
theorem IsPoissonIdeal.of_mem_minimalPrimes {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    {I p : Ideal P} (hI : B.IsPoissonIdeal I) (hp : p ∈ I.minimalPrimes) :
    B.IsPoissonIdeal p :=
  (isPoissonIdeal_iff_forall_isDifferential hB).mpr fun f ↦
    ((isPoissonIdeal_iff_forall_isDifferential hB).mp hI f).of_mem_minimalPrimes hp

/-- Over a commutative `ℚ`-algebra `P` equipped with a Poisson bracket `B` over `R`, every minimal
prime ideal `p ∈ minimalPrimes P` of `P` is a Poisson ideal. -/
theorem IsPoissonBracket.isPoissonIdeal_of_mem_minimalPrimes {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {p : Ideal P} (hp : p ∈ minimalPrimes P) :
    B.IsPoissonIdeal p :=
  (isPoissonIdeal_bot B).of_mem_minimalPrimes hB hp

/-- Goodearl-Dixmier Theorem: over a Noetherian commutative `ℚ`-algebra `P` equipped with a Poisson
bracket `B` over `R`, an ideal `p : Ideal P` is a Poisson prime ideal if and only if `p` is both a
prime ideal and a Poisson ideal. -/
theorem IsPoissonBracket.isPoissonPrime_iff_isPrime_and_isPoissonIdeal [IsNoetherianRing P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) {p : Ideal P} :
    B.IsPoissonPrime p ↔ p.IsPrime ∧ B.IsPoissonIdeal p := by
  refine ⟨fun hp ↦ ⟨?_, hp.isPoissonIdeal⟩, fun ⟨hp, hpoiss⟩ ↦ hpoiss.isPoissonPrime_of_isPrime⟩
  have hrad_poiss : B.IsPoissonIdeal p.radical := hp.isPoissonIdeal.radical hB
  obtain ⟨m, hm⟩ := p.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  have hrad_eq : p.radical = p := le_antisymm (hp.le_of_pow_le hB hrad_poiss hm) Ideal.le_radical
  have hfin : p.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing P p
  classical
  let S : Finset (Ideal P) := hfin.toFinset
  have hprod_le : ∏ q ∈ S, q ≤ p := by
    refine Ideal.prod_le_inf.trans ?_
    rw [← hrad_eq, ← Ideal.sInf_minimalPrimes]
    exact le_sInf fun q hq ↦ Finset.inf_le (hfin.mem_toFinset.mpr hq)
  have hS_poiss : ∀ q ∈ S, B.IsPoissonIdeal q := fun q hq ↦
    hp.isPoissonIdeal.of_mem_minimalPrimes hB (hfin.mem_toFinset.mp hq)
  obtain ⟨q, hqS, hqp⟩ := hp.exists_le_of_finset_prod_le hB hS_poiss hprod_le
  have hq : q ∈ p.minimalPrimes := hfin.mem_toFinset.mp hqS
  exact (le_antisymm hqp hq.le).symm ▸ hq.isPrime

end RatAlgebra

end DixmierGoodearl

/-! ### Counterexamples and `[Nontrivial]` separation witnesses -/

section CounterexamplesAndWitnesses

/-- Non-principal Poisson ideal counterexample over any `[Nontrivial R]`: on
`MvPolynomial (Fin 2) R` equipped with `{f, g} = X 0 * (pderiv 0 f * pderiv 1 g - pderiv 1 f *
pderiv 0 g)`, the maximal ideal `I = Ideal.span {X 0, X 1}` is a Poisson ideal satisfying
`¬ B.idealBracket I I ≤ I ^ 2`. -/
theorem isPoissonIdeal_span_XY_and_not_idealBracket_le_sq (R : Type*) [CommRing R]
    [Nontrivial R] :
    let P := MvPolynomial (Fin 2) R
    let B : P →ₗ[R] P →ₗ[R] P :=
      casimirScale (MvPolynomial.X 0)
        (compl₁₂ (LinearMap.mul R P)
            (MvPolynomial.pderiv 0).toLinearMap (MvPolynomial.pderiv 1).toLinearMap -
          compl₁₂ (LinearMap.mul R P)
            (MvPolynomial.pderiv 1).toLinearMap (MvPolynomial.pderiv 0).toLinearMap)
    let I : Ideal P := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
    B.IsPoissonBracket ∧
      (∀ f g : P, B f g =
        MvPolynomial.X 0 *
          (MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
            MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g)) ∧
      B.IsPoissonIdeal I ∧
      ¬ B.idealBracket I I ≤ I ^ 2 := by
  intro P B I
  have hB_eq : B = casimirScale (MvPolynomial.X 0)
      (derivPairBracket (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1)) := by
    dsimp only [B]; rw [derivPairBracket_def]
  have hB : B.IsPoissonBracket :=
    hB_eq ▸ isPoissonBracket_casimirScale_derivPairBracket
      (MvPolynomial.pderiv_comm 0 1) (MvPolynomial.X 0)
  have hB_apply : ∀ f g : P, B f g =
      MvPolynomial.X 0 *
        (MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
          MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g) := fun f g ↦ by
    rw [hB_eq, casimirScale_apply, derivPairBracket_apply]
  have hI : B.IsPoissonIdeal I := by
    rw [isPoissonIdeal_iff]; intro f g _; rw [hB_apply]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span (Or.inl rfl))
  refine ⟨hB, hB_apply, hI, fun hle ↦ ?_⟩
  have hX0_mem : (MvPolynomial.X 0 : P) ∈ I ^ 2 := by
    have hbr : B (MvPolynomial.X 0) (MvPolynomial.X 1) ∈ I ^ 2 :=
      hle (B.apply_mem_idealBracket (Ideal.subset_span (Or.inl rfl))
        (Ideal.subset_span (Or.inr rfl)))
    have hval : B (MvPolynomial.X 0) (MvPolynomial.X 1) = MvPolynomial.X 0 := by
      simp only [hB_apply, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    rwa [hval] at hbr
  have h1 : (1 : P) ∈ I := by
    simpa using (MvPolynomial.pderiv (R := R) (0 : Fin 2)).apply_mem_of_mem_sq hX0_mem
  have hker : I ≤ RingHom.ker (MvPolynomial.constantCoeff (R := R) (σ := Fin 2)) := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx1
    · exact MvPolynomial.constantCoeff_X R (0 : Fin 2)
    · rw [Set.mem_singleton_iff.mp hx1]
      exact MvPolynomial.constantCoeff_X R (1 : Fin 2)
  exact one_ne_zero (α := R) (map_one (MvPolynomial.constantCoeff (R := R) (σ := Fin 2)) ▸ hker h1)

private abbrev PCharTwo := MvPolynomial (Fin 2) (ZMod 2)

private lemma charTwo_pderiv_X_sq (i j : Fin 2) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : PCharTwo) ^ 2) = 0 := by
  have : CharP PCharTwo 2 := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) 2
  rw [MvPolynomial.pderiv_pow, mul_assoc, ← nsmul_eq_mul, CharTwo.two_nsmul]

/-- Positive-characteristic failure of radical and minimal-prime Poisson closure: on
`P = MvPolynomial (Fin 2) (ZMod 2)` with canonical bracket
`{f, g} = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g`, `I = Ideal.span {X 0 ^ 2}` is a
Poisson ideal with `I.radical = Ideal.span {X 0}` and `Ideal.span {X 0} ∈ I.minimalPrimes`, yet
`Ideal.span {X 0}` (and hence `I.radical`) is not a Poisson ideal. -/
theorem charTwo_span_X0_sq_not_isPoissonIdeal_radical :
    let P := MvPolynomial (Fin 2) (ZMod 2)
    let B : P →ₗ[ZMod 2] P →ₗ[ZMod 2] P :=
      compl₁₂ (LinearMap.mul (ZMod 2) P)
          (MvPolynomial.pderiv 0).toLinearMap (MvPolynomial.pderiv 1).toLinearMap -
        compl₁₂ (LinearMap.mul (ZMod 2) P)
          (MvPolynomial.pderiv 1).toLinearMap (MvPolynomial.pderiv 0).toLinearMap
    let I : Ideal P := Ideal.span {MvPolynomial.X 0 ^ 2}
    let p : Ideal P := Ideal.span {MvPolynomial.X 0}
    B.IsPoissonBracket ∧
      B.IsPoissonIdeal I ∧
      I.radical = p ∧
      ¬ B.IsPoissonIdeal I.radical ∧
      p ∈ I.minimalPrimes ∧
      ¬ B.IsPoissonIdeal p := by
  intro P B I p
  have hB_eq : B = derivPairBracket (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) :=
    (derivPairBracket_def _ _).symm
  have hB : B.IsPoissonBracket :=
    hB_eq ▸ isPoissonBracket_derivPairBracket (MvPolynomial.pderiv_comm 0 1)
  have hz0 : (MvPolynomial.X 0 : P) ^ 2 ∈ hB.poissonCenter := by
    rw [hB.mem_poissonCenter_iff]; intro g
    rw [hB_eq, derivPairBracket_apply, charTwo_pderiv_X_sq, charTwo_pderiv_X_sq, zero_mul,
      zero_mul, sub_zero]
  have hI : B.IsPoissonIdeal I := hB.isPoissonIdeal_span_singleton_of_mem_poissonCenter hz0
  have hp_prime : p.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (0 : Fin 2))).mpr MvPolynomial.prime_X
  have hI_le_p : I ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hrad : I.radical = p := by
    refine le_antisymm (hp_prime.radical_le_iff.mpr hI_le_p) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩
  have hp_min : p ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad,
      @Ideal.minimalPrimes_eq_subsingleton_self _ _ p hp_prime]
    exact Set.mem_singleton p
  have hnot_p : ¬ B.IsPoissonIdeal p := by
    rw [isPoissonIdeal_iff]; intro hp_poiss
    have hmem : B (MvPolynomial.X 1) (MvPolynomial.X 0) ∈ p :=
      hp_poiss (MvPolynomial.X 1) (MvPolynomial.X 0) (Ideal.subset_span (Set.mem_singleton _))
    have hval : B (MvPolynomial.X 1) (MvPolynomial.X 0) = -1 := by
      rw [hB_eq]; dsimp only [P]
      simp only [derivPairBracket_apply, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
    exact hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr (by simpa [hval] using p.neg_mem hmem))
  exact ⟨hB, hI, hrad, hrad ▸ hnot_p, hp_min, hnot_p⟩

private lemma charTwo_X0_notMem_span_sq_XY :
    (MvPolynomial.X 0 : PCharTwo) ∉
      (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Ideal PCharTwo) := by
  intro hx
  let ev : PCharTwo →ₐ[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2) :=
    MvPolynomial.aeval ![TrivSqZeroExt.inr (1 : ZMod 2), 0]
  have hle : (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Ideal PCharTwo) ≤
      RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl)
    · change ev (MvPolynomial.X 0 ^ 2) = 0
      simp [ev, sq, TrivSqZeroExt.inr_mul_inr (ZMod 2)]
    · change ev (MvPolynomial.X 1 ^ 2) = 0; simp [ev, sq]
  have hsnd := congrArg TrivSqZeroExt.snd (hle hx : ev (MvPolynomial.X 0) = 0)
  simp [ev] at hsnd

private lemma charTwo_quotient_basis_expansion
    (u : PCharTwo ⧸ (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Ideal PCharTwo)) :
    let q : Ideal PCharTwo := Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}
    let xbar := Ideal.Quotient.mk q (MvPolynomial.X 0)
    let ybar := Ideal.Quotient.mk q (MvPolynomial.X 1)
    ∃ c₀ c₁ c₂ c₃ : ZMod 2,
      u = algebraMap (ZMod 2) _ c₀ + algebraMap (ZMod 2) _ c₁ * xbar +
        algebraMap (ZMod 2) _ c₂ * ybar + algebraMap (ZMod 2) _ c₃ * (xbar * ybar) := by
  intro q xbar ybar
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hx2 : xbar * xbar = 0 := by
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Or.inl rfl)
  have hy2 : ybar * ybar = 0 := by
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Or.inr rfl)
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r, 0, 0, 0, ?_⟩
    simp only [map_zero, zero_mul, add_zero]
    rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk (ZMod 2), AlgHom.commutes]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨a₀, a₁, a₂, a₃, hp₁⟩ := ih₁
    obtain ⟨b₀, b₁, b₂, b₃, hp₂⟩ := ih₂
    refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, ?_⟩
    rw [map_add, hp₁, hp₂]; simp only [map_add]; ring
  | mul_X p i ih =>
    obtain ⟨a₀, a₁, a₂, a₃, hp⟩ := ih
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
    · refine ⟨0, a₀, 0, a₂, ?_⟩
      change Ideal.Quotient.mk q p * xbar = _
      have hring : ∀ c d e g : PCharTwo ⧸ q,
          (c + d * xbar + e * ybar + g * (xbar * ybar)) * xbar =
            c * xbar + e * (xbar * ybar) + (d + g * ybar) * (xbar * xbar) := fun _ _ _ _ ↦ by ring
      rw [hp, hring, hx2, mul_zero, add_zero]; simp
    · rw [Fin.succ_zero_eq_one]
      refine ⟨0, 0, a₀, a₁, ?_⟩
      change Ideal.Quotient.mk q p * ybar = _
      have hring : ∀ c d e g : PCharTwo ⧸ q,
          (c + d * xbar + e * ybar + g * (xbar * ybar)) * ybar =
            c * ybar + d * (xbar * ybar) + (e + g * xbar) * (ybar * ybar) := fun _ _ _ _ ↦ by ring
      rw [hp, hring, hy2, mul_zero, add_zero]; simp

/-- Positive-characteristic failure of Goodearl-Dixmier prime equivalence: on
`P = MvPolynomial (Fin 2) (ZMod 2)` with canonical bracket
`{f, g} = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g`, the ideal
`q = Ideal.span {X 0 ^ 2, X 1 ^ 2}` is a Poisson ideal whose quotient `P ⧸ q` is Poisson-simple;
consequently `q` is a Poisson prime ideal, yet `q` is neither prime nor radical. -/
theorem charTwo_span_X0_sq_X1_sq_isPoissonSimple_and_isPoissonPrime :
    let P := MvPolynomial (Fin 2) (ZMod 2)
    let B : P →ₗ[ZMod 2] P →ₗ[ZMod 2] P :=
      compl₁₂ (LinearMap.mul (ZMod 2) P)
          (MvPolynomial.pderiv 0).toLinearMap (MvPolynomial.pderiv 1).toLinearMap -
        compl₁₂ (LinearMap.mul (ZMod 2) P)
          (MvPolynomial.pderiv 1).toLinearMap (MvPolynomial.pderiv 0).toLinearMap
    let q : Ideal P := Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}
    ∃ (hB : B.IsPoissonBracket) (hq : B.IsPoissonIdeal q),
      (hB.quotient q hq).IsPoissonSimple ∧
        B.IsPoissonPrime q ∧
        ¬ q.IsPrime ∧
        ¬ q.IsRadical := by
  intro P B q
  have : CharP P 2 := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) 2
  have hB_eq : B = derivPairBracket (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) :=
    (derivPairBracket_def _ _).symm
  have hB : B.IsPoissonBracket :=
    hB_eq ▸ isPoissonBracket_derivPairBracket (MvPolynomial.pderiv_comm 0 1)
  have hq : B.IsPoissonIdeal q := by
    rw [hB.isPoissonIdeal_span_iff]
    rintro f _ (rfl | rfl) <;>
    · rw [hB_eq, derivPairBracket_apply, charTwo_pderiv_X_sq, charTwo_pderiv_X_sq, mul_zero,
        mul_zero, sub_zero]
      exact Ideal.zero_mem _
  have hnt : Nontrivial (P ⧸ q) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      have hmem : (MvPolynomial.X 0 : P) ∈ q := htop.symm ▸ Submodule.mem_top
      exact charTwo_X0_notMem_span_sq_XY hmem
  let BQ := hB.quotient q hq
  have hBQ : BQ.IsPoissonBracket := hB.isPoissonBracket_quotient q hq
  let xbar : P ⧸ q := Ideal.Quotient.mk q (MvPolynomial.X 0)
  let ybar : P ⧸ q := Ideal.Quotient.mk q (MvPolynomial.X 1)
  have hb_xy : BQ xbar ybar = 1 := by
    dsimp [BQ, xbar, ybar]; rw [hB.quotient_mk_mk]
    have hval : B (MvPolynomial.X 0) (MvPolynomial.X 1) = 1 := by
      rw [hB_eq]; dsimp only [P]
      simp only [derivPairBracket_apply, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    rw [hval, map_one]
  have hb_yx : BQ ybar xbar = 1 := by
    dsimp [BQ, xbar, ybar]; rw [hB.quotient_mk_mk]
    have hval : B (MvPolynomial.X 1) (MvPolynomial.X 0) = 1 := by
      rw [hB_eq]; dsimp only [P]
      simp only [derivPairBracket_apply, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_mul, one_mul, zero_sub,
        CharTwo.neg_eq]
    rw [hval, map_one]
  have hb_x_xy : BQ xbar (xbar * ybar) = xbar := by
    rw [hBQ.leibniz_right, hBQ.apply_self, zero_mul, zero_add, hb_xy, mul_one]
  have hb_y_xy : BQ ybar (xbar * ybar) = ybar := by
    rw [hBQ.leibniz_right, hb_yx, one_mul, hBQ.apply_self, mul_zero, add_zero]
  have hscalar : ∀ (a : P ⧸ q) (c : ZMod 2), BQ a (algebraMap (ZMod 2) (P ⧸ q) c) = 0 :=
    fun a c ↦ hBQ.apply_algebraMap_right a c
  have hmul_scalar : ∀ (a b : P ⧸ q) (c : ZMod 2),
      BQ a (algebraMap (ZMod 2) (P ⧸ q) c * b) = algebraMap (ZMod 2) (P ⧸ q) c * BQ a b := by
    intro a b c; rw [← Algebra.smul_def c b, LinearMap.map_smul, Algebra.smul_def c (BQ a b)]
  have hsimp : BQ.IsPoissonSimple := by
    rw [isPoissonSimple_iff]
    refine ⟨hnt, fun K hK ↦ or_iff_not_imp_left.mpr fun hKne ↦ ?_⟩
    have hK' := (isPoissonIdeal_iff BQ K).mp hK
    obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    obtain ⟨c₀, c₁, c₂, c₃, hu_eq⟩ := charTwo_quotient_basis_expansion u
    have hu1K : BQ xbar u ∈ K := hK' xbar u huK
    have hu2K : BQ ybar u ∈ K := hK' ybar u huK
    have hu1_eq :
        BQ xbar u = algebraMap (ZMod 2) (P ⧸ q) c₂ + algebraMap (ZMod 2) (P ⧸ q) c₃ * xbar := by
      rw [hu_eq, map_add, map_add, map_add, hscalar, hmul_scalar, hmul_scalar, hmul_scalar,
        hBQ.apply_self, hb_xy, hb_x_xy, mul_zero, mul_one, zero_add, zero_add]
    have hu2_eq :
        BQ ybar u = algebraMap (ZMod 2) (P ⧸ q) c₁ + algebraMap (ZMod 2) (P ⧸ q) c₃ * ybar := by
      rw [hu_eq, map_add, map_add, map_add, hscalar, hmul_scalar, hmul_scalar, hmul_scalar,
        hb_yx, hBQ.apply_self, hb_y_xy, mul_one, mul_zero, zero_add, add_zero]
    have hu3K : BQ xbar (BQ ybar u) ∈ K := hK' xbar _ hu2K
    have hu3_eq : BQ xbar (BQ ybar u) = algebraMap (ZMod 2) (P ⧸ q) c₃ := by
      rw [hu2_eq, map_add, hscalar, hmul_scalar, hb_xy, mul_one, zero_add]
    have hunit_top : ∀ {c : ZMod 2}, c ≠ 0 → algebraMap (ZMod 2) (P ⧸ q) c ∈ K → K = ⊤ :=
      fun hc hcK ↦ Ideal.eq_top_of_isUnit_mem K hcK
        ((IsUnit.mk0 _ hc).map (algebraMap (ZMod 2) (P ⧸ q)))
    by_cases hc₃ : c₃ = 0
    · by_cases hc₂ : c₂ = 0
      · by_cases hc₁ : c₁ = 0
        · have hc₀ : c₀ ≠ 0 := fun hc₀ ↦ hu0 (by simp [hu_eq, hc₀, hc₁, hc₂, hc₃])
          exact hunit_top hc₀ (by simpa [hu_eq, hc₁, hc₂, hc₃] using huK)
        · exact hunit_top hc₁ (by simpa [hu2_eq, hc₃] using hu2K)
      · exact hunit_top hc₂ (by simpa [hu1_eq, hc₃] using hu1K)
    · exact hunit_top hc₃ (hu3_eq ▸ hu3K)
  have hq_pprime : B.IsPoissonPrime q := hq.isPoissonPrime_of_isPoissonSimple_quotient hB hsimp
  have hnot_prime : ¬ q.IsPrime := fun hpr ↦ by
    have hx2 : (MvPolynomial.X 0 : P) * MvPolynomial.X 0 ∈ q := by
      dsimp only [q]; rw [← sq]; exact Ideal.subset_span (Or.inl rfl)
    exact charTwo_X0_notMem_span_sq_XY ((hpr.mem_or_mem hx2).elim _root_.id _root_.id)
  have hnot_rad : ¬ q.IsRadical := fun hrad ↦
    charTwo_X0_notMem_span_sq_XY (hrad ⟨2, Ideal.subset_span (Or.inl rfl)⟩)
  exact ⟨hB, hq, hsimp, hq_pprime, hnot_prime, hnot_rad⟩

/-- Positive witness for `LinearMap.IsPoissonPrime` on `(ℤ, 0)`: `Ideal.span {(2 : ℤ)}` is a
Poisson prime ideal. -/
theorem isPoissonPrime_span_two_int :
    (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ).IsPoissonPrime (Ideal.span {(2 : ℤ)}) := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  exact ((isPoissonIdeal_iff _ _).mpr fun _ _ _ ↦ by simp).isPoissonPrime_of_isPrime

/-- Negative witness for `LinearMap.IsPoissonPrime` on `(ℤ, 0)`: `Ideal.span {(4 : ℤ)}` is a
proper Poisson ideal that fails to be a Poisson prime ideal. -/
theorem not_isPoissonPrime_span_four_int :
    (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ).IsPoissonIdeal (Ideal.span {(4 : ℤ)}) ∧
      (Ideal.span {(4 : ℤ)} : Ideal ℤ) ≠ ⊤ ∧
      ¬ (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ).IsPoissonPrime (Ideal.span {(4 : ℤ)}) := by
  have hpoiss2 : (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ).IsPoissonIdeal (Ideal.span {(2 : ℤ)}) :=
    (isPoissonIdeal_iff _ _).mpr fun _ _ _ ↦ by simp
  have hpoiss4 : (0 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ).IsPoissonIdeal (Ideal.span {(4 : ℤ)}) :=
    (isPoissonIdeal_iff _ _).mpr fun _ _ _ ↦ by simp
  have h2_not_le : ¬ (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≤ Ideal.span {(4 : ℤ)} := fun hle ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span (Set.mem_singleton 2)))
    omega
  refine ⟨hpoiss4, fun htop ↦ h2_not_le (htop ▸ le_top), fun hp ↦ ?_⟩
  have hmul : (Ideal.span {(2 : ℤ)} : Ideal ℤ) * Ideal.span {(2 : ℤ)} ≤ Ideal.span {(4 : ℤ)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  exact (hp.mul_le hpoiss2 hpoiss2 hmul).elim h2_not_le h2_not_le

end CounterexamplesAndWitnesses

end LinearMap
