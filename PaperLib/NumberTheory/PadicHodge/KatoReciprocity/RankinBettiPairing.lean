module

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import PaperLib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Hecke Newforms, Plus/Minus Canonical Periods, and Rankin–Petersson Cup-Product Unfolding

This module develops the modular, period-theoretic, and Galois harmonic-analysis foundations for
Kato's explicit reciprocity law over a general characteristic-zero Hecke coefficient field $E$
under standard Lean axioms:

1. **Pro-$p$ Tower Modulus Arithmetic and Normalized Hecke Newforms**:
   * `NumberTheory.RankinBettiPairing.towerModulus`,
     `NumberTheory.RankinBettiPairing.coprime_towerModulus_iff`,
     `NumberTheory.RankinBettiPairing.IsCriticalTwist`: tower modulus $N p^n$ ($n \ge 1$) and
     critical strip $1 \le r \le k - 1$ with functional-equation duality $r \mapsto k - r$.
   * `NumberTheory.RankinBettiPairing.HeckeNewform`,
     `NumberTheory.RankinBettiPairing.heckeNewformOfPrimeEigenvalues`,
     `NumberTheory.RankinBettiPairing.ellipticLevel11Newform`,
     `NumberTheory.RankinBettiPairing.ellipticLevel14Newform`,
     `NumberTheory.RankinBettiPairing.weightFourLevel5Newform`: normalized weight-$k \ge 2$
     cuspidal Hecke newforms, bad-prime complete multiplicativity, prime-factorization extension,
     and explicit weight-$2$ and weight-$4$ realizations.
   * `NumberTheory.RankinBettiPairing.heckeEulerPoly`,
     `NumberTheory.RankinBettiPairing.heckeEulerPoly_mul_geom_sum`,
     `NumberTheory.RankinBettiPairing.twistedEulerFactorAtP`,
     `NumberTheory.RankinBettiPairing.untwistedEulerFactorAtP`: formal Hecke telescoping
     identity and local $p$-Euler factor $1 - a_p p^{-r} + \varepsilon(p) p^{k - 1 - 2r}$.
2. **Plus/Minus Canonical Periods, Sign Selection, and Tame/Wild Tower Splitting**:
   * `NumberTheory.RankinBettiPairing.PlusMinusSign`,
     `NumberTheory.RankinBettiPairing.PlusMinusPeriods`,
     `NumberTheory.RankinBettiPairing.twistParitySign`,
     `NumberTheory.RankinBettiPairing.MatchesPeriodSign`,
     `NumberTheory.RankinBettiPairing.selectSign`,
     `NumberTheory.RankinBettiPairing.unitSum_eq_zero_of_opposite_parity`: canonical Betti
     period pairs $(\Omega_f^+, \Omega_f^-)$, parity sign $(-1)^{r - 1}\chi(-1) \in \{\pm 1\}$, and
     involutive cancellation on the opposite period component.
   * `NumberTheory.RankinBettiPairing.tameComponent`,
     `NumberTheory.RankinBettiPairing.wildComponent`,
     `NumberTheory.RankinBettiPairing.wildComponent_eq_one_iff_eq_changeLevel`: Chinese Remainder
     splitting $(\mathbb{Z}/N p^n\mathbb{Z})^\times \simeq (\mathbb{Z}/N\mathbb{Z})^\times \times
     (\mathbb{Z}/p^n\mathbb{Z})^\times$.
3. **$(c, d)$-Smoothing Group-Ring Operators and Rankin–Petersson Cup-Product Unfolding**:
   * `NumberTheory.RankinBettiPairing.smoothingFactorC`,
     `NumberTheory.RankinBettiPairing.smoothingFactorD`,
     `NumberTheory.RankinBettiPairing.smoothingFactorCD`,
     `NumberTheory.RankinBettiPairing.galoisSmoothCD`,
     `NumberTheory.RankinBettiPairing.sum_char_mul_galoisSmoothCD`: Galois $(c, d)$-smoothing
     operators on $(\mathbb{Z}/N p^n\mathbb{Z})^\times$ and exact character-sum factorization.
   * `NumberTheory.RankinBettiPairing.eisensteinFourierPairing`,
     `NumberTheory.RankinBettiPairing.depletedTwistedPartialL`,
     `NumberTheory.RankinBettiPairing.rankinPetersson_fourier_unfolding`,
     `NumberTheory.RankinBettiPairing.orthogonality_extract_galois_orbit`,
     `NumberTheory.RankinBettiPairing.ModularBettiSymbols`,
     `NumberTheory.RankinBettiPairing.rankinPetersson_cupProduct_unfolding`: Rankin–Petersson
     Fourier–Mellin and Birch–Manin cup-product unfolding into
     $\tau(\chi)\,L_{\{p\}}(f, \chi^{-1}, r) / \Omega_f^{\pm}$.

## References

* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290, Theorems 6.6 and 9.7.
* G. Kings, *Eisenstein classes, elliptic Soulé elements and the $\ell$-adic elliptic
  polylogarithm*, London Math. Soc. Lecture Note Ser. 427 (2015), 239–296, §5.
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.RankinBettiPairing

/-! ### 1. Tower Level Arithmetic, Normalized Hecke Newforms, and Local $p$-Euler Factors -/

section TowerAndNewform

/-- The pro-$p$ modular tower modulus $M_n = N p^n$ at tame level $N$ and tower depth $n$. -/
abbrev towerModulus (N p n : ℕ) : ℕ := N * p ^ n

@[scoped simp]
theorem towerModulus_zero (N p : ℕ) : towerModulus N p 0 = N := by
  simp [towerModulus]

@[scoped simp]
theorem towerModulus_one (N p : ℕ) : towerModulus N p 1 = N * p := by
  simp [towerModulus]

theorem towerModulus_dvd_of_le {N p m n : ℕ} (hmn : m ≤ n) :
    towerModulus N p m ∣ towerModulus N p n :=
  mul_dvd_mul_left N (pow_dvd_pow p hmn)

theorem tame_dvd_towerModulus (N p n : ℕ) : N ∣ towerModulus N p n :=
  Nat.dvd_mul_right N (p ^ n)

theorem coprime_tame_prime_pow {N p : ℕ} (hNp : Nat.Coprime N p) (n : ℕ) :
    Nat.Coprime N (p ^ n) :=
  hNp.pow_right n

/-- For every pro-$p$ tower level $n \ge 1$, coprimality to $N p^n$ coincides with coprimality to
$N p$, ensuring uniform $p$-depletion of Fourier modes across all levels $n \ge 1$. -/
theorem coprime_towerModulus_iff {N p n m : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime m (towerModulus N p n) ↔ Nat.Coprime m (N * p) := by
  unfold towerModulus
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero (Nat.ne_of_gt hn))]

/-- Predicate asserting that $r$ lies in Deligne's critical strip $1 \le r \le k - 1$ for a
modular form of weight $k \ge 2$. -/
def IsCriticalTwist (k r : ℕ) : Prop := 1 ≤ r ∧ r ≤ k - 1

@[scoped simp]
theorem isCriticalTwist_iff (k r : ℕ) : IsCriticalTwist k r ↔ 1 ≤ r ∧ r ≤ k - 1 :=
  Iff.rfl

/-- Functional-equation symmetry $r \mapsto k - r$ preserves the critical strip $1 \le r \le k - 1$
for every weight $k \ge 2$. -/
theorem IsCriticalTwist.dual {k r : ℕ} (hk : 2 ≤ k) (hr : IsCriticalTwist k r) :
    IsCriticalTwist k (k - r) := by
  rcases hr with ⟨hr1, hr2⟩
  exact ⟨by omega, by omega⟩

/-- Concrete critical twist $r = 1$ at weight $k = 2$. -/
theorem isCriticalTwist_two_one : IsCriticalTwist 2 1 := ⟨le_rfl, le_rfl⟩

/-- Concrete central critical twist $r = 2$ at weight $k = 4$. -/
theorem isCriticalTwist_four_two : IsCriticalTwist 4 2 := ⟨by omega, by omega⟩

/-- Concrete critical twists $r = 1, 2, 3$ at weight $k = 4$. -/
theorem isCriticalTwist_four_all :
    IsCriticalTwist 4 1 ∧ IsCriticalTwist 4 2 ∧ IsCriticalTwist 4 3 :=
  ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- A normalized weight-$k$ ($k \ge 2$) cuspidal Hecke newform of tame level $N \ge 1$ over a
commutative ring $E$, equipped with its nebentypus character $\varepsilon$ modulo $N$, normalized
leading Fourier coefficient $a_1 = 1$, coprime multiplicativity, and quadratic prime-power Hecke
recurrence $a_{q^{j+2}} = a_q a_{q^{j+1}} - \varepsilon(q) q^{k - 1} a_{q^j}$. -/
structure HeckeNewform (E : Type*) [CommRing E] (N k : ℕ) where
  /-- Tame nebentypus Dirichlet character modulo $N$. -/
  nebentypus : DirichletCharacter E N
  /-- Normalized $q$-expansion / Hecke eigenvalue sequence $m \mapsto a_m(f)$. -/
  coeff : ℕ → E
  /-- Positive tame level $N \ge 1$. -/
  level_pos : 1 ≤ N
  /-- Modular weight $k \ge 2$. -/
  weight_ge_two : 2 ≤ k
  /-- Cuspidality at infinity $a_0(f) = 0$. -/
  coeff_zero : coeff 0 = 0
  /-- Normalization $a_1(f) = 1$. -/
  coeff_one : coeff 1 = 1
  /-- Multiplicativity on coprime indices. -/
  coeff_mul_coprime : ∀ {m₁ m₂ : ℕ}, Nat.Coprime m₁ m₂ → coeff (m₁ * m₂) = coeff m₁ * coeff m₂
  /-- Prime-power Hecke operator recurrence at every prime $q$. -/
  coeff_prime_pow_succ : ∀ {q : ℕ}, q.Prime → ∀ j : ℕ,
    coeff (q ^ (j + 2)) =
      coeff q * coeff (q ^ (j + 1)) - nebentypus q * (q : E) ^ (k - 1) * coeff (q ^ j)

@[scoped simp]
theorem HeckeNewform.coeff_zero_eq {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) : f.coeff 0 = 0 := f.coeff_zero

@[scoped simp]
theorem HeckeNewform.coeff_one_eq {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) : f.coeff 1 = 1 := f.coeff_one

open scoped HeckeNewform

theorem HeckeNewform.coeff_prime_sq {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) {q : ℕ} (hq : q.Prime) :
    f.coeff (q ^ 2) = f.coeff q ^ 2 - f.nebentypus q * (q : E) ^ (k - 1) := by
  have hrec := f.coeff_prime_pow_succ hq 0
  simp only [zero_add, pow_one, pow_zero, f.coeff_one, mul_one] at hrec
  rw [hrec, sq]

/-- At any prime $q \mid N$, the nebentypus vanishes automatically, so the prime-power Hecke
coefficients satisfy $a_{q^j}(f) = a_q(f)^j$ for all $j \ge 0$. -/
theorem HeckeNewform.coeff_prime_pow_of_dvd_level {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) (j : ℕ) :
    f.coeff (q ^ j) = f.coeff q ^ j := by
  have hnot_cop : ¬ q.Coprime N := by
    intro hcop
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqN)
  have hneb : f.nebentypus q = 0 :=
    f.nebentypus.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp [f.coeff_one]
    · simp
    · rw [f.coeff_prime_pow_succ hq m, hneb, zero_mul, zero_mul, sub_zero,
        ih (m + 1) (by omega)]
      ring

/-- Recursive prime-power Hecke sequence $F_0 = 1$, $F_1 = a_q$,
$F_{j+2} = a_q F_{j+1} - \varepsilon(q) q^{k - 1} F_j$. -/
def primePowerHeckeCoeff {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) (q : ℕ) : ℕ → E
  | 0 => 1
  | 1 => ap q
  | j + 2 =>
      ap q * primePowerHeckeCoeff ε k ap q (j + 1) -
        ε q * (q : E) ^ (k - 1) * primePowerHeckeCoeff ε k ap q j

@[scoped simp]
theorem primePowerHeckeCoeff_zero {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) (q : ℕ) :
    primePowerHeckeCoeff ε k ap q 0 = 1 := rfl

@[scoped simp]
theorem primePowerHeckeCoeff_one {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) (q : ℕ) :
    primePowerHeckeCoeff ε k ap q 1 = ap q := rfl

/-- Multiplicative extension of prime Hecke eigenvalues $q \mapsto a_q$ to all natural numbers via
prime factorization $m = \prod_q q^{v_q(m)}$. -/
noncomputable def multiplicativeHeckeCoeff {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) (m : ℕ) : E :=
  if m = 0 then 0 else m.factorization.prod (fun q e => primePowerHeckeCoeff ε k ap q e)

@[scoped simp]
theorem multiplicativeHeckeCoeff_zero {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) :
    multiplicativeHeckeCoeff ε k ap 0 = 0 := rfl

@[scoped simp]
theorem multiplicativeHeckeCoeff_one {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) :
    multiplicativeHeckeCoeff ε k ap 1 = 1 := by
  simp [multiplicativeHeckeCoeff]

theorem multiplicativeHeckeCoeff_prime_pow {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    multiplicativeHeckeCoeff ε k ap (q ^ e) = primePowerHeckeCoeff ε k ap q e := by
  have hne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  simp only [multiplicativeHeckeCoeff, hne, ↓reduceIte, hq.factorization_pow]
  exact Finsupp.prod_single_index rfl

theorem multiplicativeHeckeCoeff_mul_coprime {E : Type*} [CommRing E] {N : ℕ}
    (ε : DirichletCharacter E N) (k : ℕ) (ap : ℕ → E) {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    multiplicativeHeckeCoeff ε k ap (m₁ * m₂) =
      multiplicativeHeckeCoeff ε k ap m₁ * multiplicativeHeckeCoeff ε k ap m₂ := by
  by_cases hm₁ : m₁ = 0
  · subst hm₁
    simp [multiplicativeHeckeCoeff]
  · by_cases hm₂ : m₂ = 0
    · subst hm₂
      simp [multiplicativeHeckeCoeff]
    · have hm₁₂ : m₁ * m₂ ≠ 0 := mul_ne_zero hm₁ hm₂
      have hdisj : Disjoint m₁.factorization.support m₂.factorization.support := by
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        have hmem₁ : q ∈ m₁.primeFactors := Nat.support_factorization m₁ ▸ hq₁
        have hmem₂ : q ∈ m₂.primeFactors := Nat.support_factorization m₂ ▸ hq₂
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hmem₁
        have hdvd : q ∣ Nat.gcd m₁ m₂ :=
          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem₁) (Nat.dvd_of_mem_primeFactors hmem₂)
        exact hq.not_dvd_one (hcop.gcd_eq_one ▸ hdvd)
      simp only [multiplicativeHeckeCoeff, hm₁, hm₂, hm₁₂, ↓reduceIte,
        Nat.factorization_mul hm₁ hm₂]
      exact Finsupp.prod_add_index_of_disjoint hdisj (fun q e => primePowerHeckeCoeff ε k ap q e)

/-- Canonical constructor building a `HeckeNewform E N k` from any tame level $N \ge 1$, weight
$k \ge 2$, nebentypus $\varepsilon$, and prime Hecke eigenvalue sequence $q \mapsto a_q$. -/
noncomputable def heckeNewformOfPrimeEigenvalues {E : Type*} [CommRing E]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (ε : DirichletCharacter E N) (ap : ℕ → E) :
    HeckeNewform E N k where
  nebentypus := ε
  coeff := multiplicativeHeckeCoeff ε k ap
  level_pos := hN
  weight_ge_two := hk
  coeff_zero := rfl
  coeff_one := multiplicativeHeckeCoeff_one ε k ap
  coeff_mul_coprime hcop := multiplicativeHeckeCoeff_mul_coprime ε k ap hcop
  coeff_prime_pow_succ := fun {q} hq j => by
    have hp1 : multiplicativeHeckeCoeff ε k ap q = primePowerHeckeCoeff ε k ap q 1 := by
      simpa using multiplicativeHeckeCoeff_prime_pow ε k ap hq 1
    rw [multiplicativeHeckeCoeff_prime_pow ε k ap hq (j + 2),
      multiplicativeHeckeCoeff_prime_pow ε k ap hq (j + 1),
      multiplicativeHeckeCoeff_prime_pow ε k ap hq j, hp1]
    rfl

@[scoped simp]
theorem heckeNewformOfPrimeEigenvalues_nebentypus {E : Type*} [CommRing E]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (ε : DirichletCharacter E N) (ap : ℕ → E) :
    (heckeNewformOfPrimeEigenvalues hN hk ε ap).nebentypus = ε := rfl

@[scoped simp]
theorem heckeNewformOfPrimeEigenvalues_coeff_prime {E : Type*} [CommRing E]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (ε : DirichletCharacter E N) (ap : ℕ → E)
    {q : ℕ} (hq : q.Prime) :
    (heckeNewformOfPrimeEigenvalues hN hk ε ap).coeff q = ap q := by
  have hp1 := multiplicativeHeckeCoeff_prime_pow ε k ap hq 1
  rw [pow_one, primePowerHeckeCoeff_one] at hp1
  exact hp1

/-- Weight-$2$, tame-level-$11$ cuspidal newform ($X_0(11)$ eigenvalues $a_2 = -2, a_3 = -1,
a_5 = 1, a_7 = -2, a_{11} = 1$). -/
noncomputable def ellipticLevel11Newform (E : Type*) [CommRing E] : HeckeNewform E 11 2 :=
  heckeNewformOfPrimeEigenvalues (by decide) (by decide) 1
    (fun q => if q = 2 then -2 else if q = 3 then -1 else if q = 5 then 1
      else if q = 7 then -2 else if q = 11 then 1 else 0)

/-- Weight-$2$, tame-level-$14$ cuspidal newform ($X_0(14)$ eigenvalues $a_2 = -1, a_3 = -2,
a_5 = 0, a_7 = 1$). -/
noncomputable def ellipticLevel14Newform (E : Type*) [CommRing E] : HeckeNewform E 14 2 :=
  heckeNewformOfPrimeEigenvalues (by decide) (by decide) 1
    (fun q => if q = 2 then -1 else if q = 3 then -2 else if q = 7 then 1 else 0)

/-- Weight-$4$, tame-level-$5$ cuspidal newform ($\eta(\tau)^4\eta(5\tau)^4 \in S_4(\Gamma_0(5))$
with $a_2 = -4, a_3 = 2, a_5 = -5, a_7 = 6$). -/
noncomputable def weightFourLevel5Newform (E : Type*) [CommRing E] : HeckeNewform E 5 4 :=
  heckeNewformOfPrimeEigenvalues (by decide) (by decide) 1
    (fun q => if q = 2 then -4 else if q = 3 then 2 else if q = 5 then -5
      else if q = 7 then 6 else 0)

/-- Closed rational weight-$2$ level-$11$ newform ground realization. -/
noncomputable def ratEllipticLevel11Newform : HeckeNewform ℚ 11 2 :=
  ellipticLevel11Newform ℚ

/-- Closed rational weight-$4$ level-$5$ newform ground realization. -/
noncomputable def ratWeightFourLevel5Newform : HeckeNewform ℚ 5 4 :=
  weightFourLevel5Newform ℚ

theorem ratEllipticLevel11Newform_coeff_two : ratEllipticLevel11Newform.coeff 2 = -2 := by
  change (heckeNewformOfPrimeEigenvalues (E := ℚ) (N := 11) (k := 2)
    (by decide) (by decide) 1 _).coeff 2 = -2
  rw [heckeNewformOfPrimeEigenvalues_coeff_prime _ _ _ _ (by decide : Nat.Prime 2)]
  simp

theorem ratWeightFourLevel5Newform_coeff_seven : ratWeightFourLevel5Newform.coeff 7 = 6 := by
  change (heckeNewformOfPrimeEigenvalues (E := ℚ) (N := 5) (k := 4)
    (by decide) (by decide) 1 _).coeff 7 = 6
  rw [heckeNewformOfPrimeEigenvalues_coeff_prime _ _ _ _ (by decide : Nat.Prime 7)]
  simp

/-- The local Hecke Euler polynomial $P_p(f, X) = 1 - a_p(f) X + \varepsilon(p) p^{k - 1} X^2$. -/
def heckeEulerPoly {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) (p : ℕ) (X : E) : E :=
  1 - f.coeff p * X + f.nebentypus p * (p : E) ^ (k - 1) * X ^ 2

@[scoped simp]
theorem heckeEulerPoly_zero {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) (p : ℕ) : heckeEulerPoly f p 0 = 1 := by
  simp [heckeEulerPoly]

/-- Formal Hecke Euler telescoping identity: multiplying $\sum_{j=0}^{M+1} a_{p^j}(f) X^j$ by
$1 - a_p(f) X + \varepsilon(p) p^{k - 1} X^2$ cancels every interior prime-power coefficient. -/
theorem heckeEulerPoly_mul_geom_sum {E : Type*} [CommRing E] {N k : ℕ}
    (f : HeckeNewform E N k) {p : ℕ} (hp : p.Prime) (X : E) (M : ℕ) :
    heckeEulerPoly f p X * (∑ j ∈ Finset.range (M + 2), f.coeff (p ^ j) * X ^ j) =
      1 - f.coeff (p ^ (M + 2)) * X ^ (M + 2) +
        f.nebentypus p * (p : E) ^ (k - 1) * f.coeff (p ^ (M + 1)) * X ^ (M + 3) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, f.coeff_one, mul_one, pow_one, zero_add]
    unfold heckeEulerPoly
    rw [f.coeff_prime_sq hp]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 2), mul_add, ih]
    have hrec := f.coeff_prime_pow_succ hp (m + 1)
    have hm3 : m + 1 + 2 = m + 3 := by omega
    have hm2 : m + 1 + 1 = m + 2 := by omega
    rw [hm3, hm2] at hrec
    unfold heckeEulerPoly
    rw [hm3, hm2, hrec]
    ring

/-- Twisted local $p$-Euler factor
$\mathcal{E}_p(f, \chi_0^{-1}, r) = 1 - a_p(f)\chi_0^{-1}(p) p^{-r} +
\varepsilon(p)\chi_0^{-2}(p) p^{k - 1 - 2r}$ for a tame character $\chi_0$ modulo $N$. -/
noncomputable def twistedEulerFactorAtP {E : Type*} [Field E] {N k : ℕ}
    (f : HeckeNewform E N k) (χ₀ : DirichletCharacter E N) (p r : ℕ) : E :=
  heckeEulerPoly f p (χ₀⁻¹ p * ((p : E) ^ r)⁻¹)

theorem twistedEulerFactorAtP_def {E : Type*} [Field E] {N k : ℕ}
    (f : HeckeNewform E N k) (χ₀ : DirichletCharacter E N) (p r : ℕ) :
    twistedEulerFactorAtP f χ₀ p r =
      1 - f.coeff p * (χ₀⁻¹ p * ((p : E) ^ r)⁻¹) +
        f.nebentypus p * (p : E) ^ (k - 1) * (χ₀⁻¹ p * ((p : E) ^ r)⁻¹) ^ 2 := rfl

/-- Untwisted local $p$-Euler factor $1 - a_p(f) p^{-r} + \varepsilon(p) p^{k - 1 - 2r}$. -/
def untwistedEulerFactorAtP {E : Type*} [Field E] {N k : ℕ}
    (f : HeckeNewform E N k) (p r : ℕ) : E :=
  1 - f.coeff p * ((p : E) ^ r)⁻¹ +
    f.nebentypus p * (p : E) ^ ((k - 1 : ℤ) - 2 * (r : ℤ))

theorem untwistedEulerFactorAtP_def {E : Type*} [Field E] {N k : ℕ}
    (f : HeckeNewform E N k) (p r : ℕ) :
    untwistedEulerFactorAtP f p r =
      1 - f.coeff p * ((p : E) ^ r)⁻¹ +
        f.nebentypus p * (p : E) ^ ((k - 1 : ℤ) - 2 * (r : ℤ)) := rfl

/-- At the principal tame character $\chi_0 = 1$ with $\gcd(N, p) = 1$, `twistedEulerFactorAtP`
equals $1 - a_p(f) p^{-r} + \varepsilon(p) p^{k - 1 - 2r}$. -/
theorem twistedEulerFactorAtP_one_eq_untwisted {E : Type*} [Field E] [CharZero E] {N k : ℕ}
    (f : HeckeNewform E N k) {p : ℕ} (hp : p.Prime) (hNp : Nat.Coprime N p) (r : ℕ) :
    twistedEulerFactorAtP f 1 p r = untwistedEulerFactorAtP f p r := by
  unfold twistedEulerFactorAtP untwistedEulerFactorAtP heckeEulerPoly
  have hp_unit : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).mpr hNp.symm
  have hone : (1 : DirichletCharacter E N)⁻¹ p = 1 := by
    rw [inv_one, MulChar.one_apply hp_unit]
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hk : 2 ≤ k := f.weight_ge_two
  rw [hone, one_mul]
  congr 1
  rw [mul_assoc, inv_pow, ← pow_mul, ← zpow_natCast (p : E) (k - 1),
    ← zpow_natCast (p : E) (r * 2), ← zpow_neg, ← zpow_add₀ hp_ne]
  congr 2
  omega

end TowerAndNewform

/-! ### 2. Plus/Minus Canonical Periods, Parity Selection, and Tame/Wild Tower Splitting -/

section PeriodsAndSplitting

/-- Choice of Betti complex-conjugation eigenspace sign $\pm \in \{+, -\}$. -/
inductive PlusMinusSign where
  | plus : PlusMinusSign
  | minus : PlusMinusSign

/-- Opposite Betti eigenspace sign swaps $+$ and $-$. -/
def PlusMinusSign.opposite : PlusMinusSign → PlusMinusSign
  | .plus => .minus
  | .minus => .plus

/-- Closed ground producer #1 for `PlusMinusSign`: the even/plus Betti sign $+$. -/
def plusBettiSign : PlusMinusSign := .plus

/-- Closed ground producer #2 for `PlusMinusSign`: the odd/minus Betti sign $-$. -/
def minusBettiSign : PlusMinusSign := .minus

@[scoped simp]
theorem PlusMinusSign.opposite_opposite (s : PlusMinusSign) : s.opposite.opposite = s := by
  cases s
  · rfl
  · rfl

/-- Scalar realization $+1$ or $-1$ of a `PlusMinusSign` in a ring $E$. -/
def PlusMinusSign.signScalar (E : Type*) [Ring E] : PlusMinusSign → E
  | .plus => 1
  | .minus => -1

@[scoped simp]
theorem PlusMinusSign.signScalar_plus (E : Type*) [Ring E] :
    PlusMinusSign.plus.signScalar E = 1 := rfl

@[scoped simp]
theorem PlusMinusSign.signScalar_minus (E : Type*) [Ring E] :
    PlusMinusSign.minus.signScalar E = -1 := rfl

open scoped PlusMinusSign

theorem PlusMinusSign.signScalar_opposite (E : Type*) [Ring E] (s : PlusMinusSign) :
    s.opposite.signScalar E = -s.signScalar E := by
  cases s
  · rfl
  · exact (neg_neg 1).symm

theorem PlusMinusSign.signScalar_sq (E : Type*) [CommRing E] (s : PlusMinusSign) :
    (s.signScalar E) ^ 2 = 1 := by
  cases s
  · simp
  · simp

/-- Canonical non-zero Betti–de Rham plus/minus period pair $(\Omega_f^+, \Omega_f^-)$ in
$E^\times$. -/
structure PlusMinusPeriods (E : Type*) [Field E] where
  /-- Even/plus canonical period $\Omega_f^+ \neq 0$. -/
  omegaPlus : E
  /-- Odd/minus canonical period $\Omega_f^- \neq 0$. -/
  omegaMinus : E
  /-- Non-vanishing of $\Omega_f^+$. -/
  omegaPlus_ne_zero : omegaPlus ≠ 0
  /-- Non-vanishing of $\Omega_f^-$. -/
  omegaMinus_ne_zero : omegaMinus ≠ 0

/-- Period $\Omega_f^s$ indexed by `s : PlusMinusSign`. -/
def PlusMinusPeriods.period {E : Type*} [Field E]
    (Ω : PlusMinusPeriods E) : PlusMinusSign → E
  | .plus => Ω.omegaPlus
  | .minus => Ω.omegaMinus

@[scoped simp]
theorem PlusMinusPeriods.period_plus {E : Type*} [Field E] (Ω : PlusMinusPeriods E) :
    Ω.period .plus = Ω.omegaPlus := rfl

@[scoped simp]
theorem PlusMinusPeriods.period_minus {E : Type*} [Field E] (Ω : PlusMinusPeriods E) :
    Ω.period .minus = Ω.omegaMinus := rfl

open scoped PlusMinusPeriods

theorem PlusMinusPeriods.period_ne_zero {E : Type*} [Field E]
    (Ω : PlusMinusPeriods E) (s : PlusMinusSign) : Ω.period s ≠ 0 := by
  cases s
  · exact Ω.omegaPlus_ne_zero
  · exact Ω.omegaMinus_ne_zero

/-- Normalized unit period pair $(\Omega^+, \Omega^-) = (1, 1)$. -/
def unitPlusMinusPeriods (E : Type*) [Field E] : PlusMinusPeriods E where
  omegaPlus := 1
  omegaMinus := 1
  omegaPlus_ne_zero := one_ne_zero
  omegaMinus_ne_zero := one_ne_zero

/-- Scaled canonical period pair $(\Omega^+, \Omega^-) = (a, b)$ from non-zero scalars. -/
def scaledPlusMinusPeriods {E : Type*} [Field E] {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) : PlusMinusPeriods E where
  omegaPlus := a
  omegaMinus := b
  omegaPlus_ne_zero := ha
  omegaMinus_ne_zero := hb

/-- Closed rational unit period pair $(\Omega^+, \Omega^-) = (1, 1)$. -/
def ratUnitPeriods : PlusMinusPeriods ℚ :=
  unitPlusMinusPeriods ℚ

/-- Closed rational asymmetric period pair $(\Omega^+, \Omega^-) = (2, -3)$. -/
def asymmetricRatPeriods : PlusMinusPeriods ℚ :=
  scaledPlusMinusPeriods (a := 2) (b := -3) (by norm_num) (by norm_num)

/-- Closed rational prime period pair $(\Omega^+, \Omega^-) = (5, -7)$. -/
def primeRatPeriods : PlusMinusPeriods ℚ :=
  scaledPlusMinusPeriods (a := 5) (b := -7) (by norm_num) (by norm_num)

@[scoped simp]
theorem ratUnitPeriods_omegaPlus : ratUnitPeriods.omegaPlus = 1 := rfl

@[scoped simp]
theorem asymmetricRatPeriods_omegaPlus : asymmetricRatPeriods.omegaPlus = 2 := rfl

@[scoped simp]
theorem asymmetricRatPeriods_omegaMinus : asymmetricRatPeriods.omegaMinus = -3 := rfl

/-- Critical twist parity sign $(-1)^{r - 1} \chi(-1)$ governing plus/minus period selection. -/
def twistParitySign {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) : E :=
  (-1 : E) ^ (r - 1) * χ (-1)

theorem twistParitySign_def {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) :
    twistParitySign χ r = (-1 : E) ^ (r - 1) * χ (-1) := rfl

theorem twistParitySign_sq_eq_one {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) :
    (twistParitySign χ r) ^ 2 = 1 := by
  have hχ : (χ (-1)) ^ 2 = 1 := by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
  unfold twistParitySign
  rw [mul_pow, hχ, mul_one, ← pow_mul]
  have heven : Even ((r - 1) * 2) := by
    rw [mul_comm]
    exact even_two_mul (r - 1)
  exact heven.neg_one_pow

theorem twistParitySign_eq_one_or_neg_one {E : Type*} [Field E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) :
    twistParitySign χ r = 1 ∨ twistParitySign χ r = -1 :=
  sq_eq_one_iff.mp (twistParitySign_sq_eq_one χ r)

theorem twistParitySign_changeLevel {E : Type*} [CommRing E] {M₁ M₂ : ℕ}
    (h : M₁ ∣ M₂) (χ : DirichletCharacter E M₁) (r : ℕ) :
    twistParitySign (DirichletCharacter.changeLevel h χ) r = twistParitySign χ r := by
  unfold twistParitySign
  rw [DirichletCharacter.changeLevel_apply_neg_one]

/-- Predicate asserting that the critical twist parity $(-1)^{r - 1}\chi(-1)$ matches the chosen
Betti period component $s \in \{+, -\}$. -/
def MatchesPeriodSign {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) (s : PlusMinusSign) : Prop :=
  twistParitySign χ r = s.signScalar E

@[scoped simp]
theorem matchesPeriodSign_iff {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) (s : PlusMinusSign) :
    MatchesPeriodSign χ r s ↔ twistParitySign χ r = s.signScalar E :=
  Iff.rfl

/-- Concrete parity-matching realization at $r = 1$ for the principal character on `.plus`. -/
theorem matchesPeriodSign_principal_one (E : Type*) [Field E] (M : ℕ) :
    MatchesPeriodSign (1 : DirichletCharacter E M) 1 .plus := by
  simp [MatchesPeriodSign, twistParitySign, MulChar.one_apply isUnit_one.neg]

/-- Concrete parity-matching realization at $r = 2$ for the principal character on `.minus`. -/
theorem matchesPeriodSign_principal_two (E : Type*) [Field E] (M : ℕ) :
    MatchesPeriodSign (1 : DirichletCharacter E M) 2 .minus := by
  simp [MatchesPeriodSign, twistParitySign, MulChar.one_apply isUnit_one.neg]

/-- Closed ground witness #1: principal character modulo $5$ over $\mathbb{Q}$ matches $+$ at
$r = 1$. -/
theorem matchesPeriodSign_rat_mod5_one :
    MatchesPeriodSign (1 : DirichletCharacter ℚ 5) 1 .plus :=
  matchesPeriodSign_principal_one ℚ 5

/-- Closed ground witness #2: principal character modulo $7$ over $\mathbb{Q}$ matches $-$ at
$r = 2$. -/
theorem matchesPeriodSign_rat_mod7_two :
    MatchesPeriodSign (1 : DirichletCharacter ℚ 7) 2 .minus :=
  matchesPeriodSign_principal_two ℚ 7

/-- Canonical Betti sign selector picking `.plus` when $(-1)^{r - 1}\chi(-1) = 1$ and `.minus`
when $(-1)^{r - 1}\chi(-1) = -1$. -/
def selectSign {E : Type*} [CommRing E] [DecidableEq E] {M : ℕ}
    (χ : DirichletCharacter E M) (r : ℕ) : PlusMinusSign :=
  if twistParitySign χ r = 1 then .plus else .minus

/-- Canonical period $\Omega_f^{\pm}$ selected by the parity of $(-1)^{r - 1}\chi(-1)$. -/
def PlusMinusPeriods.selectedPeriod {E : Type*} [Field E] [DecidableEq E]
    (Ω : PlusMinusPeriods E) {M : ℕ} (χ : DirichletCharacter E M) (r : ℕ) : E :=
  Ω.period (selectSign χ r)

theorem PlusMinusPeriods.selectedPeriod_eq_omegaPlus {E : Type*} [Field E] [DecidableEq E]
    (Ω : PlusMinusPeriods E) {M : ℕ} {χ : DirichletCharacter E M} {r : ℕ}
    (h : twistParitySign χ r = 1) : Ω.selectedPeriod χ r = Ω.omegaPlus := by
  simp [PlusMinusPeriods.selectedPeriod, selectSign, h]

theorem PlusMinusPeriods.selectedPeriod_eq_omegaMinus
    {E : Type*} [Field E] [CharZero E] [DecidableEq E]
    (Ω : PlusMinusPeriods E) {M : ℕ} {χ : DirichletCharacter E M} {r : ℕ}
    (h : twistParitySign χ r = -1) : Ω.selectedPeriod χ r = Ω.omegaMinus := by
  have hne : (-1 : E) ≠ 1 := by norm_num
  simp [PlusMinusPeriods.selectedPeriod, selectSign, h, hne]

theorem matchesPeriodSign_selectSign {E : Type*} [Field E] [DecidableEq E]
    {M : ℕ} (χ : DirichletCharacter E M) (r : ℕ) :
    MatchesPeriodSign χ r (selectSign χ r) := by
  unfold MatchesPeriodSign selectSign
  rcases twistParitySign_eq_one_or_neg_one χ r with hpos | hneg
  · simp [hpos]
  · by_cases h1 : (-1 : E) = 1
    · rw [hneg, h1]
      simp
    · simp [hneg, h1]

/-- Involutive Galois cancellation on the opposite Betti period component: if $\phi$ transforms
under $u \mapsto -u$ by $s.\mathrm{signScalar}\,E \cdot (-1)^{r - 1}$ and
$(-1)^{r - 1}\chi(-1) = -s.\mathrm{signScalar}\,E$, then $\sum_u \chi(u)\,\phi(u) = 0$. -/
theorem unitSum_eq_zero_of_opposite_parity {E : Type*} [Field E] [CharZero E]
    {M : ℕ} [NeZero M] (χ : DirichletCharacter E M) (r : ℕ) (s : PlusMinusSign)
    (ϕ : (ZMod M)ˣ → E)
    (hconj : ∀ u : (ZMod M)ˣ, ϕ (-u) = s.signScalar E * (-1 : E) ^ (r - 1) * ϕ u)
    (hopp : twistParitySign χ r = -s.signScalar E) :
    ∑ u : (ZMod M)ˣ, χ u * ϕ u = 0 := by
  set S : E := ∑ u : (ZMod M)ˣ, χ u * ϕ u
  have hbij : S = ∑ u : (ZMod M)ˣ, χ ((-(u : (ZMod M)ˣ) : (ZMod M)ˣ) : ZMod M) * ϕ (-u) :=
    (Equiv.sum_comp (Equiv.neg (ZMod M)ˣ) (fun u : (ZMod M)ˣ => χ u * ϕ u)).symm
  have hneg_sum :
      ∑ u : (ZMod M)ˣ, χ ((-(u : (ZMod M)ˣ) : (ZMod M)ˣ) : ZMod M) * ϕ (-u) = -S := by
    have hstep :
        ∑ u : (ZMod M)ˣ, χ ((-(u : (ZMod M)ˣ) : (ZMod M)ˣ) : ZMod M) * ϕ (-u) =
          (s.signScalar E * twistParitySign χ r) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hval : (-(u : ZMod M)) = (-1 : ZMod M) * (u : ZMod M) := neg_eq_neg_one_mul _
      rw [Units.val_neg, hval, map_mul, hconj u]
      unfold twistParitySign
      ring
    have hprod : s.signScalar E * twistParitySign χ r = -1 := by
      rw [hopp, mul_neg, ← sq, PlusMinusSign.signScalar_sq]
    rw [hstep, hprod, neg_one_mul]
  have heq : S = -S := hbij.trans hneg_sum
  have hdouble : S + S = 0 := by
    rw [← neg_add_cancel S]
    exact congrArg (· + S) heq
  have htwo : (2 : E) * S = 0 := by rwa [two_mul]
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Tame $(\mathbb{Z}/N\mathbb{Z})^\times$-component $\chi_N$ of a tower character modulo
$N p^n$. -/
noncomputable def tameComponent {E : Type*} [CommMonoidWithZero E] {N p : ℕ}
    (hNp : Nat.Coprime N p) (n : ℕ)
    (χ : DirichletCharacter E (towerModulus N p n)) : DirichletCharacter E N :=
  ((DirichletCharacter.chineseRemainderMulEquiv (coprime_tame_prime_pow hNp n)).symm χ).1

/-- Wild $(\mathbb{Z}/p^n\mathbb{Z})^\times$-component $\chi_p$ of a tower character modulo
$N p^n$. -/
noncomputable def wildComponent {E : Type*} [CommMonoidWithZero E] {N p : ℕ}
    (hNp : Nat.Coprime N p) (n : ℕ)
    (χ : DirichletCharacter E (towerModulus N p n)) : DirichletCharacter E (p ^ n) :=
  ((DirichletCharacter.chineseRemainderMulEquiv (coprime_tame_prime_pow hNp n)).symm χ).2

@[scoped simp]
theorem wildComponent_changeLevel_tame {E : Type*} [CommMonoidWithZero E] {N p : ℕ}
    (hNp : Nat.Coprime N p) (n : ℕ) (χ₀ : DirichletCharacter E N) :
    wildComponent hNp n (DirichletCharacter.changeLevel (tame_dvd_towerModulus N p n) χ₀) = 1 := by
  unfold wildComponent
  rw [← DirichletCharacter.chineseRemainderProd_one_right (coprime_tame_prime_pow hNp n) χ₀,
    DirichletCharacter.chineseRemainderMulEquiv_symm_chineseRemainderProd]

/-- Characterization of the unramified $\chi_p = 1$ regime: a tower character $\chi$ modulo $N p^n$
has $\chi_p = 1$ if and only if $\chi$ is level-raised from its tame component $\chi_N$ mod $N$. -/
theorem wildComponent_eq_one_iff_eq_changeLevel {E : Type*} [CommMonoidWithZero E] {N p : ℕ}
    (hNp : Nat.Coprime N p) (n : ℕ) (χ : DirichletCharacter E (towerModulus N p n)) :
    wildComponent hNp n χ = 1 ↔
      χ = DirichletCharacter.changeLevel (tame_dvd_towerModulus N p n) (tameComponent hNp n χ) := by
  constructor
  · intro hw
    have happ :=
      (DirichletCharacter.chineseRemainderMulEquiv
        (coprime_tame_prime_pow hNp n)).apply_symm_apply χ
    rw [DirichletCharacter.chineseRemainderMulEquiv_apply] at happ
    have hcrt :
        DirichletCharacter.chineseRemainderProd (coprime_tame_prime_pow hNp n)
          (tameComponent hNp n χ) (wildComponent hNp n χ) = χ := happ
    rw [hw, DirichletCharacter.chineseRemainderProd_one_right] at hcrt
    exact hcrt.symm
  · intro hχ
    conv_lhs => rw [hχ]
    exact wildComponent_changeLevel_tame hNp n (tameComponent hNp n χ)

end PeriodsAndSplitting
open scoped PlusMinusSign PlusMinusPeriods

/-! ### 3. $(c, d)$-Smoothing Operators and Rankin–Petersson Cup-Product Unfolding -/

section SmoothingAndUnfolding

/-- First trace-stabilization smoothing factor $c^2 (1 - c^{k - 1 - r} \chi(c))$. -/
def smoothingFactorC {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (k r c : ℕ) : E :=
  (c : E) ^ 2 * (1 - (c : E) ^ (k - 1 - r) * χ c)

theorem smoothingFactorC_def {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) (k r c : ℕ) :
    smoothingFactorC χ k r c = (c : E) ^ 2 * (1 - (c : E) ^ (k - 1 - r) * χ c) := rfl

/-- Second trace-stabilization smoothing factor $d^2 (1 - d^{r - 1} \varepsilon(d) \chi(d))$. -/
def smoothingFactorD {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M) (r d : ℕ) : E :=
  (d : E) ^ 2 * (1 - (d : E) ^ (r - 1) * ε d * χ d)

theorem smoothingFactorD_def {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M) (r d : ℕ) :
    smoothingFactorD ε χ r d = (d : E) ^ 2 * (1 - (d : E) ^ (r - 1) * ε d * χ d) := rfl

/-- Combined $(c, d)$-smoothing factor on Kato's Beilinson–Eisenstein cup product. -/
def smoothingFactorCD {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M) (k r c d : ℕ) : E :=
  smoothingFactorC χ k r c * smoothingFactorD ε χ r d

theorem smoothingFactorCD_def {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M) (k r c d : ℕ) :
    smoothingFactorCD ε χ k r c d = smoothingFactorC χ k r c * smoothingFactorD ε χ r d := rfl

/-- In the critical strip $1 \le r \le k - 1$, `smoothingFactorC` equals
$c^2 - c^{k + 1 - r}\chi(c)$. -/
theorem smoothingFactorC_eq_sq_sub {E : Type*} [CommRing E] {M : ℕ}
    (χ : DirichletCharacter E M) {k r : ℕ} (hr : IsCriticalTwist k r) (c : ℕ) :
    smoothingFactorC χ k r c = (c : E) ^ 2 - (c : E) ^ (k + 1 - r) * χ c := by
  rcases hr with ⟨_, hr2⟩
  have hexp : k + 1 - r = 2 + (k - 1 - r) := by omega
  unfold smoothingFactorC
  rw [hexp, pow_add]
  ring

/-- Vanishing criterion for `smoothingFactorC` at $c \ge 1$: in characteristic zero,
`smoothingFactorC χ k r c = 0` if and only if $c^{k - 1 - r}\chi(c) = 1$. -/
theorem smoothingFactorC_eq_zero_iff {E : Type*} [Field E] [CharZero E] {M : ℕ}
    (χ : DirichletCharacter E M) (k r : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    smoothingFactorC χ k r c = 0 ↔ (c : E) ^ (k - 1 - r) * χ c = 1 := by
  unfold smoothingFactorC
  have hc_ne : (c : E) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))
  rw [mul_eq_zero, or_iff_right hc_ne, sub_eq_zero, eq_comm]

theorem smoothingFactorD_eq_zero_iff {E : Type*} [Field E] [CharZero E] {N M : ℕ}
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M) (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    smoothingFactorD ε χ r d = 0 ↔ (d : E) ^ (r - 1) * ε d * χ d = 1 := by
  unfold smoothingFactorD
  have hd_ne : (d : E) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
  rw [mul_eq_zero, or_iff_right hd_ne, sub_eq_zero, eq_comm]

theorem smoothingFactorCD_changeLevel {E : Type*} [CommRing E] {N M₁ M₂ : ℕ}
    (h : M₁ ∣ M₂) (ε : DirichletCharacter E N) (χ : DirichletCharacter E M₁)
    (k r : ℕ) {c d : ℕ} (hc : c.Coprime M₂) (hd : d.Coprime M₂) :
    smoothingFactorCD ε (DirichletCharacter.changeLevel h χ) k r c d =
      smoothingFactorCD ε χ k r c d := by
  unfold smoothingFactorCD smoothingFactorC smoothingFactorD
  rw [DirichletCharacter.changeLevel_natCast_of_coprime h χ hc,
    DirichletCharacter.changeLevel_natCast_of_coprime h χ hd]

/-- Galois group-ring $c$-smoothing operator on $(\mathbb{Z}/M\mathbb{Z})^\times$. -/
def galoisSmoothC {E : Type*} [CommRing E] {M : ℕ}
    (k r c : ℕ) (hc : c.Coprime M) (z : (ZMod M)ˣ → E) (u : (ZMod M)ˣ) : E :=
  (c : E) ^ 2 * (z u - (c : E) ^ (k - 1 - r) * z (u * (ZMod.unitOfCoprime c hc)⁻¹))

/-- Galois group-ring $d$-smoothing operator on $(\mathbb{Z}/M\mathbb{Z})^\times$. -/
def galoisSmoothD {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (r d : ℕ) (hd : d.Coprime M)
    (z : (ZMod M)ˣ → E) (u : (ZMod M)ˣ) : E :=
  (d : E) ^ 2 * (z u - (d : E) ^ (r - 1) * ε d * z (u * (ZMod.unitOfCoprime d hd)⁻¹))

/-- Combined Galois $(c, d)$-smoothing operator $S_d \circ S_c$ on
$(\mathbb{Z}/M\mathbb{Z})^\times$. -/
def galoisSmoothCD {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (k r c d : ℕ) (hc : c.Coprime M) (hd : d.Coprime M)
    (z : (ZMod M)ˣ → E) : (ZMod M)ˣ → E :=
  galoisSmoothD ε r d hd (galoisSmoothC k r c hc z)

theorem galoisSmoothCD_neg_apply {E : Type*} [CommRing E] {N M : ℕ}
    (ε : DirichletCharacter E N) (k r c d : ℕ) (hc : c.Coprime M) (hd : d.Coprime M)
    (z : (ZMod M)ˣ → E) (η : E) (hz : ∀ u : (ZMod M)ˣ, z (-u) = η * z u) (u : (ZMod M)ˣ) :
    galoisSmoothCD ε k r c d hc hd z (-u) = η * galoisSmoothCD ε k r c d hc hd z u := by
  have hc_neg : ∀ v : (ZMod M)ˣ,
      galoisSmoothC k r c hc z (-v) = η * galoisSmoothC k r c hc z v := by
    intro v
    unfold galoisSmoothC
    rw [neg_mul, hz v, hz (v * (ZMod.unitOfCoprime c hc)⁻¹)]
    ring
  unfold galoisSmoothCD galoisSmoothD
  rw [neg_mul, hc_neg u, hc_neg (u * (ZMod.unitOfCoprime d hd)⁻¹)]
  ring

private lemma sum_char_mul_galoisSmoothC {E : Type*} [CommRing E] {M : ℕ} [NeZero M]
    (χ : DirichletCharacter E M) (k r c : ℕ) (hc : c.Coprime M) (z : (ZMod M)ˣ → E) :
    ∑ u : (ZMod M)ˣ, χ u * galoisSmoothC k r c hc z u =
      smoothingFactorC χ k r c * ∑ u : (ZMod M)ˣ, χ u * z u := by
  set uc : (ZMod M)ˣ := ZMod.unitOfCoprime c hc
  have hshift :
      ∑ u : (ZMod M)ˣ, χ u * z (u * uc⁻¹) = χ c * ∑ v : (ZMod M)ˣ, χ v * z v := by
    have hbij :
        ∑ v : (ZMod M)ˣ, χ (v * uc) * z ((v * uc) * uc⁻¹) =
          ∑ u : (ZMod M)ˣ, χ u * z (u * uc⁻¹) :=
      Equiv.sum_comp (Equiv.mulRight uc) (fun u : (ZMod M)ˣ => χ u * z (u * uc⁻¹))
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have huc_val : (uc : ZMod M) = (c : ZMod M) := ZMod.coe_unitOfCoprime c hc
    rw [mul_inv_cancel_right, map_mul, huc_val]
    ring
  have hexpand :
      ∑ u : (ZMod M)ˣ, χ u * galoisSmoothC k r c hc z u =
        (c : E) ^ 2 * (∑ u : (ZMod M)ˣ, χ u * z u) -
          (c : E) ^ 2 * (c : E) ^ (k - 1 - r) * (∑ u : (ZMod M)ˣ, χ u * z (u * uc⁻¹)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold galoisSmoothC
    ring
  rw [hexpand, hshift]
  unfold smoothingFactorC
  ring

private lemma sum_char_mul_galoisSmoothD {E : Type*} [CommRing E] {N M : ℕ} [NeZero M]
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M)
    (r d : ℕ) (hd : d.Coprime M) (z : (ZMod M)ˣ → E) :
    ∑ u : (ZMod M)ˣ, χ u * galoisSmoothD ε r d hd z u =
      smoothingFactorD ε χ r d * ∑ u : (ZMod M)ˣ, χ u * z u := by
  set ud : (ZMod M)ˣ := ZMod.unitOfCoprime d hd
  have hshift :
      ∑ u : (ZMod M)ˣ, χ u * z (u * ud⁻¹) = χ d * ∑ v : (ZMod M)ˣ, χ v * z v := by
    have hbij :
        ∑ v : (ZMod M)ˣ, χ (v * ud) * z ((v * ud) * ud⁻¹) =
          ∑ u : (ZMod M)ˣ, χ u * z (u * ud⁻¹) :=
      Equiv.sum_comp (Equiv.mulRight ud) (fun u : (ZMod M)ˣ => χ u * z (u * ud⁻¹))
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hud_val : (ud : ZMod M) = (d : ZMod M) := ZMod.coe_unitOfCoprime d hd
    rw [mul_inv_cancel_right, map_mul, hud_val]
    ring
  have hexpand :
      ∑ u : (ZMod M)ˣ, χ u * galoisSmoothD ε r d hd z u =
        (d : E) ^ 2 * (∑ u : (ZMod M)ˣ, χ u * z u) -
          (d : E) ^ 2 * (d : E) ^ (r - 1) * ε d * (∑ u : (ZMod M)ˣ, χ u * z (u * ud⁻¹)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold galoisSmoothD
    ring
  rw [hexpand, hshift]
  unfold smoothingFactorD
  ring

/-- **Galois $(c, d)$-Smoothing Factorization**: summing $\chi(u)$ against `galoisSmoothCD` over
$(\mathbb{Z}/M\mathbb{Z})^\times$ factors out `smoothingFactorCD ε χ k r c d`. -/
theorem sum_char_mul_galoisSmoothCD {E : Type*} [CommRing E] {N M : ℕ} [NeZero M]
    (ε : DirichletCharacter E N) (χ : DirichletCharacter E M)
    (k r c d : ℕ) (hc : c.Coprime M) (hd : d.Coprime M) (z : (ZMod M)ˣ → E) :
    ∑ u : (ZMod M)ˣ, χ u * galoisSmoothCD ε k r c d hc hd z u =
      smoothingFactorCD ε χ k r c d * ∑ u : (ZMod M)ˣ, χ u * z u := by
  unfold galoisSmoothCD smoothingFactorCD
  rw [sum_char_mul_galoisSmoothD, sum_char_mul_galoisSmoothC]
  ring

/-- Summing $\chi(u)\,e(u \cdot a)$ over units $u \in (\mathbb{Z}/M\mathbb{Z})^\times$ equals the
full-ring shifted Gauss sum `gaussSum χ (e.mulShift a)`. -/
theorem sum_units_char_mul_addChar_eq_gaussSum_mulShift {E : Type*} [CommRing E]
    {M : ℕ} [NeZero M] (χ : DirichletCharacter E M) (e : AddChar (ZMod M) E) (a : ZMod M) :
    ∑ u : (ZMod M)ˣ, χ u * e ((u : ZMod M) * a) = gaussSum χ (e.mulShift a) := by
  let emb : (ZMod M)ˣ ↪ ZMod M := ⟨Units.val, fun _ _ h => Units.ext h⟩
  have hmap :
      ∑ u : (ZMod M)ˣ, χ u * e ((u : ZMod M) * a) =
        ∑ x ∈ (Finset.univ : Finset (ZMod M)ˣ).map emb, χ x * (e.mulShift a) x := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [AddChar.mulShift_apply, mul_comm a]
    rfl
  rw [hmap]
  unfold gaussSum
  refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
  have hnu : ¬ IsUnit x := by
    intro hunit
    apply hx
    rw [Finset.mem_map]
    exact ⟨hunit.unit, Finset.mem_univ _, hunit.unit_spec⟩
  rw [χ.map_nonunit hnu, zero_mul]

/-- Partial Fourier–Mellin convolution $\sum_{m=1}^B a_m(f)\,e_{N p^n}(u m)\,m^{-r}$ at Galois
element $u \in (\mathbb{Z}/N p^n\mathbb{Z})^\times$. -/
def eisensteinFourierPairing {E : Type*} [Field E] {N k p n : ℕ}
    (f : HeckeNewform E N k) (e : AddChar (ZMod (towerModulus N p n)) E)
    (r B : ℕ) (u : (ZMod (towerModulus N p n))ˣ) : E :=
  ∑ m ∈ Finset.Icc 1 B,
    f.coeff m * e ((u : ZMod (towerModulus N p n)) * (m : ZMod (towerModulus N p n))) *
      ((m : E) ^ r)⁻¹

/-- Partial $p$-depleted twisted Dirichlet $L$-sum
$\sum_{1 \le m \le B,\, \gcd(m, N p) = 1} a_m(f)\,\chi^{-1}(m)\,m^{-r}$. -/
noncomputable def depletedTwistedPartialL {E : Type*} [Field E] {N k p n : ℕ}
    (f : HeckeNewform E N k) (χ : DirichletCharacter E (towerModulus N p n)) (r B : ℕ) : E :=
  ∑ m ∈ (Finset.Icc 1 B).filter (fun m => Nat.Coprime m (N * p)),
    f.coeff m * χ⁻¹ m * ((m : E) ^ r)⁻¹

/-- **Rankin–Petersson Fourier–Mellin Convolution Unfolding**: for any pro-$p$ tower level
$n \ge 1$ and any primitive Dirichlet character $\chi$ modulo $N p^n$, summing $\chi(u)$ against
`eisensteinFourierPairing` over $u \in (\mathbb{Z}/N p^n\mathbb{Z})^\times$ kills every Fourier
mode not coprime to $N p$ and factors out $\tau(\chi, e)$. -/
theorem rankinPetersson_fourier_unfolding {E : Type*} [Field E] {N k p n : ℕ}
    [NeZero (towerModulus N p n)] (hn : 1 ≤ n)
    (f : HeckeNewform E N k) (e : AddChar (ZMod (towerModulus N p n)) E)
    {χ : DirichletCharacter E (towerModulus N p n)} (hχ : χ.IsPrimitive) (r B : ℕ) :
    ∑ u : (ZMod (towerModulus N p n))ˣ, χ u * eisensteinFourierPairing f e r B u =
      gaussSum χ e * depletedTwistedPartialL f χ r B := by
  have hswap :
      ∑ u : (ZMod (towerModulus N p n))ˣ, χ u * eisensteinFourierPairing f e r B u =
        ∑ m ∈ Finset.Icc 1 B, f.coeff m * ((m : E) ^ r)⁻¹ *
          (∑ u : (ZMod (towerModulus N p n))ˣ,
            χ u * e ((u : ZMod (towerModulus N p n)) * (m : ZMod (towerModulus N p n)))) := by
    trans ∑ u : (ZMod (towerModulus N p n))ˣ, ∑ m ∈ Finset.Icc 1 B,
        χ u * (f.coeff m * e ((u : ZMod (towerModulus N p n)) * (m : ZMod (towerModulus N p n))) *
          ((m : E) ^ r)⁻¹)
    · exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
  have hgauss :
      ∑ m ∈ Finset.Icc 1 B, f.coeff m * ((m : E) ^ r)⁻¹ *
          (∑ u : (ZMod (towerModulus N p n))ˣ,
            χ u * e ((u : ZMod (towerModulus N p n)) * (m : ZMod (towerModulus N p n)))) =
        gaussSum χ e * ∑ m ∈ Finset.Icc 1 B, f.coeff m * χ⁻¹ m * ((m : E) ^ r)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [sum_units_char_mul_addChar_eq_gaussSum_mulShift,
      gaussSum_mulShift_of_isPrimitive e hχ (m : ZMod (towerModulus N p n))]
    ring
  rw [hswap, hgauss]
  congr 1
  unfold depletedTwistedPartialL
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hnot => ?_)
  have hncop_Np : ¬ Nat.Coprime m (N * p) := fun hcop => hnot (Finset.mem_filter.mpr ⟨hm, hcop⟩)
  have hncop_M : ¬ Nat.Coprime m (towerModulus N p n) := by rwa [coprime_towerModulus_iff hn]
  have hnu : ¬ IsUnit (m : ZMod (towerModulus N p n)) := by rwa [ZMod.isUnit_iff_coprime]
  rw [χ⁻¹.map_nonunit hnu, mul_zero, zero_mul]

/-- **Galois Character Orthogonality Inversion**: when $E$ has enough roots of unity for
$(\mathbb{Z}/N p^n\mathbb{Z})^\times$, averaging $\chi(u_0)^{-1}$ against $\sum_u \chi(u) z(u)$
over all $\chi$ recovers $\varphi(N p^n) \cdot z(u_0)$. -/
theorem orthogonality_extract_galois_orbit {E : Type*} [Field E] {N p n : ℕ}
    [NeZero (towerModulus N p n)]
    [HasEnoughRootsOfUnity E (Monoid.exponent (ZMod (towerModulus N p n))ˣ)]
    (z : (ZMod (towerModulus N p n))ˣ → E) (u₀ : (ZMod (towerModulus N p n))ˣ) :
    ∑ χ : DirichletCharacter E (towerModulus N p n),
        χ (u₀ : ZMod (towerModulus N p n))⁻¹ *
          (∑ u : (ZMod (towerModulus N p n))ˣ, χ u * z u) =
      ((towerModulus N p n).totient : E) * z u₀ := by
  trans ∑ u : (ZMod (towerModulus N p n))ˣ,
      z u * (∑ χ : DirichletCharacter E (towerModulus N p n),
        χ (u₀ : ZMod (towerModulus N p n))⁻¹ * χ u)
  · trans ∑ χ : DirichletCharacter E (towerModulus N p n),
        ∑ u : (ZMod (towerModulus N p n))ˣ,
          (χ (u₀ : ZMod (towerModulus N p n))⁻¹ * χ u) * z u
    · refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  · have horth :
        ∑ u : (ZMod (towerModulus N p n))ˣ,
            z u * (∑ χ : DirichletCharacter E (towerModulus N p n),
              χ (u₀ : ZMod (towerModulus N p n))⁻¹ * χ u) =
          ∑ u : (ZMod (towerModulus N p n))ˣ,
            if u = u₀ then z u * ((towerModulus N p n).totient : E) else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [DirichletCharacter.sum_char_inv_mul_char_eq E u₀.isUnit (u : ZMod (towerModulus N p n))]
      by_cases heq : u = u₀
      · subst heq
        simp
      · have hval_ne : (u₀ : ZMod (towerModulus N p n)) ≠ (u : ZMod (towerModulus N p n)) :=
          fun hv => heq (Units.ext hv.symm)
        simp [heq, hval_ne]
    rw [horth, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u₀), mul_comm]

/-- Plus/minus Betti cuspidal modular symbol pair $(\mu^+, \mu^-)$ on $\mathbb{Z}/M\mathbb{Z}$ at
critical twist $r$, satisfying complex-conjugation equivariance
$\mu^{\pm}(-x) = \pm (-1)^{r - 1}\mu^{\pm}(x)$. -/
structure ModularBettiSymbols (E : Type*) [CommRing E] (M r : ℕ) where
  /-- Plus-component Betti modular symbol $x \mapsto \mu^+(x)$. -/
  symbolPlus : ZMod M → E
  /-- Minus-component Betti modular symbol $x \mapsto \mu^-(x)$. -/
  symbolMinus : ZMod M → E
  /-- Complex-conjugation equivariance on `.plus`. -/
  symbolPlus_neg : ∀ x : ZMod M, symbolPlus (-x) = (-1 : E) ^ (r - 1) * symbolPlus x
  /-- Complex-conjugation equivariance on `.minus`. -/
  symbolMinus_neg : ∀ x : ZMod M, symbolMinus (-x) = -((-1 : E) ^ (r - 1) * symbolMinus x)

/-- Component selector $\mu^s : \mathbb{Z}/M\mathbb{Z} \to E$ for `s : PlusMinusSign`. -/
def ModularBettiSymbols.sym {E : Type*} [CommRing E] {M r : ℕ}
    (μ : ModularBettiSymbols E M r) : PlusMinusSign → ZMod M → E
  | .plus => μ.symbolPlus
  | .minus => μ.symbolMinus

@[scoped simp]
theorem ModularBettiSymbols.sym_plus {E : Type*} [CommRing E] {M r : ℕ}
    (μ : ModularBettiSymbols E M r) : μ.sym .plus = μ.symbolPlus := rfl

@[scoped simp]
theorem ModularBettiSymbols.sym_minus {E : Type*} [CommRing E] {M r : ℕ}
    (μ : ModularBettiSymbols E M r) : μ.sym .minus = μ.symbolMinus := rfl

open scoped ModularBettiSymbols

theorem ModularBettiSymbols.sym_neg {E : Type*} [CommRing E] {M r : ℕ}
    (μ : ModularBettiSymbols E M r) (s : PlusMinusSign) (x : ZMod M) :
    μ.sym s (-x) = s.signScalar E * (-1 : E) ^ (r - 1) * μ.sym s x := by
  cases s
  · simp [μ.symbolPlus_neg x]
  · simp [μ.symbolMinus_neg x]

/-- Symmetrized producer constructing `ModularBettiSymbols E M r` from any seed
$\beta : \mathbb{Z}/M\mathbb{Z} \to E$ via $\frac{1}{2}(\beta(x) \pm (-1)^{r - 1}\beta(-x))$. -/
def symmetrizedBettiSymbols {E : Type*} [Field E] [CharZero E] (M r : ℕ)
    (β : ZMod M → E) : ModularBettiSymbols E M r where
  symbolPlus x := (2 : E)⁻¹ * (β x + (-1 : E) ^ (r - 1) * β (-x))
  symbolMinus x := (2 : E)⁻¹ * (β x - (-1 : E) ^ (r - 1) * β (-x))
  symbolPlus_neg x := by
    set η : E := (-1 : E) ^ (r - 1)
    have hsq : η ^ 2 = 1 := by
      dsimp only [η]
      rw [← pow_mul]
      have hev : Even ((r - 1) * 2) := by
        rw [mul_comm]
        exact even_two_mul (r - 1)
      exact hev.neg_one_pow
    change (2 : E)⁻¹ * (β (-x) + η * β (- -x)) = η * ((2 : E)⁻¹ * (β x + η * β (-x)))
    rw [neg_neg]
    calc
      (2 : E)⁻¹ * (β (-x) + η * β x) = (2 : E)⁻¹ * (η ^ 2 * β (-x) + η * β x) := by
        rw [hsq, one_mul]
      _ = η * ((2 : E)⁻¹ * (β x + η * β (-x))) := by ring
  symbolMinus_neg x := by
    set η : E := (-1 : E) ^ (r - 1)
    have hsq : η ^ 2 = 1 := by
      dsimp only [η]
      rw [← pow_mul]
      have hev : Even ((r - 1) * 2) := by
        rw [mul_comm]
        exact even_two_mul (r - 1)
      exact hev.neg_one_pow
    change (2 : E)⁻¹ * (β (-x) - η * β (- -x)) = -(η * ((2 : E)⁻¹ * (β x - η * β (-x))))
    rw [neg_neg]
    calc
      (2 : E)⁻¹ * (β (-x) - η * β x) = (2 : E)⁻¹ * (η ^ 2 * β (-x) - η * β x) := by
        rw [hsq, one_mul]
      _ = -(η * ((2 : E)⁻¹ * (β x - η * β (-x)))) := by ring

/-- Character-eigenmode producer constructing `ModularBettiSymbols E M r` from a Dirichlet
character $\psi$ modulo $M$. -/
def charEigenBettiSymbols {E : Type*} [Field E] [CharZero E] {M : ℕ}
    (ψ : DirichletCharacter E M) (r : ℕ) : ModularBettiSymbols E M r :=
  symmetrizedBettiSymbols M r (fun x => ψ x)

/-- Closed ground Betti symbol pair on $\mathbb{Z}/5\mathbb{Z}$ at critical twist $r = 1$. -/
def level5Twist1BettiSymbols : ModularBettiSymbols ℚ 5 1 :=
  symmetrizedBettiSymbols 5 1 (fun x => if x = 1 then 2 else if x = 2 then 1 else 0)

/-- Closed ground Betti symbol pair on $\mathbb{Z}/7\mathbb{Z}$ at critical twist $r = 2$. -/
def level7Twist2BettiSymbols : ModularBettiSymbols ℚ 7 2 :=
  symmetrizedBettiSymbols 7 2 (fun x => if x = 1 then 4 else if x = 3 then -2 else 0)

theorem level5Twist1BettiSymbols_eval_one :
    level5Twist1BettiSymbols.symbolPlus 1 = 1 ∧
      level5Twist1BettiSymbols.symbolMinus 1 = 1 := by
  have h1 : (-1 : ZMod 5) ≠ 1 := by decide
  have h2 : (-1 : ZMod 5) ≠ 2 := by decide
  unfold level5Twist1BettiSymbols symmetrizedBettiSymbols
  dsimp only
  simp only [ite_eq_right h1, ite_eq_right h2]
  norm_num

theorem level7Twist2BettiSymbols_eval_one :
    level7Twist2BettiSymbols.symbolPlus 1 = 2 ∧
      level7Twist2BettiSymbols.symbolMinus 1 = 2 := by
  have h1 : (-1 : ZMod 7) ≠ 1 := by decide
  have h3 : (-1 : ZMod 7) ≠ 3 := by decide
  unfold level7Twist2BettiSymbols symmetrizedBettiSymbols
  dsimp only
  simp only [ite_eq_right h1, ite_eq_right h3]
  norm_num

/-- Birch–Manin algebraic critical twisted $L$-value
$L_{\{p\}}(f, \chi^{-1}, r, s) = \sum_{x \in \mathbb{Z}/M\mathbb{Z}} \chi^{-1}(x)\,\mu^s(x)$. -/
noncomputable def ModularBettiSymbols.twistedCriticalLValue {E : Type*} [Field E]
    {M r : ℕ} [NeZero M] (μ : ModularBettiSymbols E M r)
    (χ : DirichletCharacter E M) (s : PlusMinusSign) : E :=
  ∑ x : ZMod M, χ⁻¹ x * μ.sym s x

/-- Algebraic critical twisted $L$-ratio $L_{\{p\}}(f, \chi^{-1}, r, s) / \Omega_f^s \in E$. -/
noncomputable def ModularBettiSymbols.algebraicCriticalRatio {E : Type*} [Field E]
    {M r : ℕ} [NeZero M] (μ : ModularBettiSymbols E M r) (Ω : PlusMinusPeriods E)
    (χ : DirichletCharacter E M) (s : PlusMinusSign) : E :=
  μ.twistedCriticalLValue χ s / Ω.period s

theorem ModularBettiSymbols.algebraicCriticalRatio_def {E : Type*} [Field E]
    {M r : ℕ} [NeZero M] (μ : ModularBettiSymbols E M r) (Ω : PlusMinusPeriods E)
    (χ : DirichletCharacter E M) (s : PlusMinusSign) :
    μ.algebraicCriticalRatio Ω χ s = μ.twistedCriticalLValue χ s / Ω.period s := rfl

/-- Exact evaluation of `charEigenBettiSymbols` on its matched sign component: the algebraic
critical twisted $L$-value equals Euler's totient $\varphi(M) \neq 0$. -/
theorem charEigenBettiSymbols_twistedCriticalLValue_eq_totient
    {E : Type*} [Field E] [CharZero E] {M : ℕ} [NeZero M]
    (χ : DirichletCharacter E M) (r : ℕ) {s : PlusMinusSign}
    (hs : MatchesPeriodSign χ r s) :
    (charEigenBettiSymbols χ r).twistedCriticalLValue χ s = (M.totient : E) := by
  have hsym : ∀ x : ZMod M, (charEigenBettiSymbols χ r).sym s x = χ x := by
    intro x
    have hx_neg : χ (-x) = χ (-1) * χ x := by
      rw [neg_eq_neg_one_mul, map_mul]
    cases s
    · have hp : twistParitySign χ r = 1 := hs
      unfold charEigenBettiSymbols symmetrizedBettiSymbols ModularBettiSymbols.sym
      dsimp only
      rw [hx_neg]
      have hmul : (-1 : E) ^ (r - 1) * (χ (-1) * χ x) = twistParitySign χ r * χ x := by
        unfold twistParitySign
        ring
      rw [hmul, hp, one_mul, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
    · have hm : twistParitySign χ r = -1 := hs
      unfold charEigenBettiSymbols symmetrizedBettiSymbols ModularBettiSymbols.sym
      dsimp only
      rw [hx_neg]
      have hmul : (-1 : E) ^ (r - 1) * (χ (-1) * χ x) = twistParitySign χ r * χ x := by
        unfold twistParitySign
        ring
      rw [hmul, hm, neg_one_mul, sub_neg_eq_add, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
  unfold ModularBettiSymbols.twistedCriticalLValue
  have hunit_sum :
      ∑ x : ZMod M, χ⁻¹ x * (charEigenBettiSymbols χ r).sym s x =
        ∑ _u : (ZMod M)ˣ, (1 : E) := by
    let emb : (ZMod M)ˣ ↪ ZMod M := ⟨Units.val, fun _ _ h => Units.ext h⟩
    have hsub :
        ∑ x ∈ (Finset.univ : Finset (ZMod M)ˣ).map emb,
            χ⁻¹ x * (charEigenBettiSymbols χ r).sym s x =
          ∑ x : ZMod M, χ⁻¹ x * (charEigenBettiSymbols χ r).sym s x := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
      have hnu : ¬ IsUnit x := fun hu =>
        hx (Finset.mem_map.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩)
      rw [χ⁻¹.map_nonunit hnu, zero_mul]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    change χ⁻¹ (u : ZMod M) * (charEigenBettiSymbols χ r).sym s (u : ZMod M) = 1
    rw [hsym (u : ZMod M), ← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply_coe]
  rw [hunit_sum, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_one]

/-- Unsmoothed Eisenstein–newform cup-product pairing
$\frac{1}{\Omega_f^s} \sum_{x \in \mathbb{Z}/M\mathbb{Z}} e(u x)\,\mu^s(x)$. -/
def ModularBettiSymbols.rawCupPairing {E : Type*} [Field E] {M r : ℕ} [NeZero M]
    (μ : ModularBettiSymbols E M r) (Ω : PlusMinusPeriods E)
    (e : AddChar (ZMod M) E) (s : PlusMinusSign) (u : (ZMod M)ˣ) : E :=
  (∑ x : ZMod M, e ((u : ZMod M) * x) * μ.sym s x) / Ω.period s

/-- $(c, d)$-smoothed Eisenstein–newform cup-product pairing on $X_1(M)$. -/
def ModularBettiSymbols.smoothedCupPairing {E : Type*} [Field E] {N M k r : ℕ} [NeZero M]
    (ε : DirichletCharacter E N) (μ : ModularBettiSymbols E M r) (Ω : PlusMinusPeriods E)
    (e : AddChar (ZMod M) E) (c d : ℕ) (hc : c.Coprime M) (hd : d.Coprime M)
    (s : PlusMinusSign) : (ZMod M)ˣ → E :=
  galoisSmoothCD ε k r c d hc hd (μ.rawCupPairing Ω e s)

theorem ModularBettiSymbols.smoothedCupPairing_neg {E : Type*} [Field E] {N M k r : ℕ} [NeZero M]
    (ε : DirichletCharacter E N) (μ : ModularBettiSymbols E M r) (Ω : PlusMinusPeriods E)
    (e : AddChar (ZMod M) E) (c d : ℕ) (hc : c.Coprime M) (hd : d.Coprime M)
    (s : PlusMinusSign) (u : (ZMod M)ˣ) :
    μ.smoothedCupPairing (k := k) ε Ω e c d hc hd s (-u) =
      s.signScalar E * (-1 : E) ^ (r - 1) * μ.smoothedCupPairing (k := k) ε Ω e c d hc hd s u := by
  refine galoisSmoothCD_neg_apply ε k r c d hc hd (μ.rawCupPairing Ω e s)
    (s.signScalar E * (-1 : E) ^ (r - 1)) (fun v => ?_) u
  unfold ModularBettiSymbols.rawCupPairing
  have hbij :
      ∑ x : ZMod M, e (((-v : (ZMod M)ˣ) : ZMod M) * x) * μ.sym s x =
        ∑ y : ZMod M, e (((-v : (ZMod M)ˣ) : ZMod M) * (-y)) * μ.sym s (-y) :=
    (Equiv.sum_comp (Equiv.neg (ZMod M))
      (fun x : ZMod M => e (((-v : (ZMod M)ˣ) : ZMod M) * x) * μ.sym s x)).symm
  rw [hbij]
  have hsum :
      ∑ y : ZMod M, e (((-v : (ZMod M)ˣ) : ZMod M) * (-y)) * μ.sym s (-y) =
        s.signScalar E * (-1 : E) ^ (r - 1) * ∑ y : ZMod M, e ((v : ZMod M) * y) * μ.sym s y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Units.val_neg, neg_mul_neg, μ.sym_neg s y]
    ring
  rw [hsum, mul_div_assoc]

/-- **Rankin–Petersson / Birch–Manin Cup-Product Unfolding Theorem (Kato Theorem 6.6)**:
for any primitive character $\chi$ modulo $M$, summing $\chi(u)$ against the $(c, d)$-smoothed
cup-product pairing unfolds into $\mathrm{smoothingFactorCD} \cdot \tau(\chi, e) \cdot
L_{\{p\}}(f, \chi^{-1}, r, s) / \Omega_f^s$. -/
theorem rankinPetersson_cupProduct_unfolding {E : Type*} [Field E] {N M k r : ℕ} [NeZero M]
    (ε : DirichletCharacter E N) (μ : ModularBettiSymbols E M r) (Ω : PlusMinusPeriods E)
    (e : AddChar (ZMod M) E) {χ : DirichletCharacter E M} (hχ : χ.IsPrimitive)
    (c d : ℕ) (hc : c.Coprime M) (hd : d.Coprime M) (s : PlusMinusSign) :
    ∑ u : (ZMod M)ˣ, χ u * μ.smoothedCupPairing (k := k) ε Ω e c d hc hd s u =
      smoothingFactorCD ε χ k r c d * gaussSum χ e * μ.algebraicCriticalRatio Ω χ s := by
  unfold ModularBettiSymbols.smoothedCupPairing
  rw [sum_char_mul_galoisSmoothCD]
  have hraw :
      ∑ u : (ZMod M)ˣ, χ u * μ.rawCupPairing Ω e s u =
        gaussSum χ e * μ.algebraicCriticalRatio Ω χ s := by
    unfold ModularBettiSymbols.rawCupPairing ModularBettiSymbols.algebraicCriticalRatio
      ModularBettiSymbols.twistedCriticalLValue
    have hdiv :
        ∑ u : (ZMod M)ˣ, χ u * ((∑ x : ZMod M, e ((u : ZMod M) * x) * μ.sym s x) / Ω.period s) =
          (∑ u : (ZMod M)ˣ, χ u * (∑ x : ZMod M, e ((u : ZMod M) * x) * μ.sym s x)) /
            Ω.period s := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun _ _ => (mul_div_assoc _ _ _).symm)
    rw [hdiv, ← mul_div_assoc]
    congr 1
    trans ∑ x : ZMod M, μ.sym s x * (∑ u : (ZMod M)ˣ, χ u * e ((u : ZMod M) * x))
    · trans ∑ u : (ZMod M)ˣ, ∑ x : ZMod M, χ u * (e ((u : ZMod M) * x) * μ.sym s x)
      · exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [sum_units_char_mul_addChar_eq_gaussSum_mulShift,
        gaussSum_mulShift_of_isPrimitive e hχ x]
      ring
  rw [hraw, mul_assoc]

end SmoothingAndUnfolding

end NumberTheory.RankinBettiPairing
