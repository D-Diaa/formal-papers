module

public import PaperLib.NumberTheory.Zsqrtd.EulerRabinowitsch

import TauCeti.NumberTheory.ClassNumberOne.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

/-!
# Rabinowitsch's Criterion and Prime-Generating Quadratic Polynomials

This module establishes the full bidirectional Rabinowitsch class-number-one criterion for
imaginary quadratic fields of radicand $d \equiv 1 \pmod{4}$ and the resulting prime-generating
characterization of the odd Heegner radicands:

1. **Rabinowitsch threshold and prime-generating predicate**: `Zsqrtd.rabinowitschBound`
   ($B(d) = \max(0, \lfloor(1 - d)/4\rfloor - 1)$) and `Zsqrtd.IsRabinowitschPrimeGenerating`,
   with decidability (`Zsqrtd.instDecidablePredIsRabinowitschPrimeGenerating`), interval
   equivalences, concrete evaluations at $-3, -7, -11, -19, -43, -67, -163$, and non-vacuity and
   non-tautology witnesses on $\mathbb{Z}$.
2. **Monotonicity, endpoint square identity, and small-prime modular obstruction**: strict
   monotonicity of `Zsqrtd.eulerRabinowitschPoly` on $[0, \infty)$, sharp lower and upper bounds on
   $[0, (1 - d)/4 - 2]$, the composite square value $e_d((1 - d)/4 - 1) = e_d(-(1 - d)/4) =
   ((1 - d)/4)^2$, equivalence with primality on the symmetric interval $[1 - (1 - d)/4,
   (1 - d)/4 - 2]$, and absence of modular roots of $X^2 - X + (1 - d)/4$ modulo any prime
   $p < (1 - d)/4$.
3. **Rabinowitsch's class-number-one theorem (both directions)**: using Minkowski's bound
   $\frac{2}{\pi}\sqrt{\lvert d \rvert} < \frac{1 - d}{4}$ for $d \le -7$ together with the
   Kummer–Dedekind classification of prime ideals above $p < (1 - d)/4$, we prove that inertness of
   all primes below $(1 - d)/4$ forces $\mathcal{O}_K$ to be a principal ideal domain, yielding the
   full equivalence `QuadraticAlgebra.tfae_classNumber_eq_one_rabinowitsch`,
   `QuadraticAlgebra.classNumber_eq_one_iff_isRabinowitschPrimeGenerating`, and the model-agnostic
   `NumberField.classNumber_eq_one_iff_isRabinowitschPrimeGenerating` for any imaginary quadratic
   field of discriminant $d \equiv 1 \pmod{4}$.
4. **Prime-generating characterization of the odd Heegner radicands**: verification of
   `Zsqrtd.IsRabinowitschPrimeGenerating` across `TauCeti.heegnerNumbers` with $-d \equiv 1
   \pmod{4}$, Euler's polynomial $k^2 + k + 41$ on $[-40, 39]$ (and compositeness at $k = 40$), and
   the complete classification `Zsqrtd.isRabinowitschPrimeGenerating_iff_mem_of_gt_neg_fifty_one`
   identifying $\{-3, -7, -11, -19, -43\}$ among squarefree $d \in (-51, 0)$ with
   $d \equiv 1 \pmod{4}$.

## Main declarations

- `Zsqrtd.rabinowitschBound`, `Zsqrtd.coe_rabinowitschBound_of_le_neg_three`,
  `Zsqrtd.rabinowitschBound_eq_zero_iff`, `Zsqrtd.rabinowitschBound_pos_iff`.
- `Zsqrtd.IsRabinowitschPrimeGenerating`,
  `Zsqrtd.instDecidablePredIsRabinowitschPrimeGenerating`,
  `Zsqrtd.isRabinowitschPrimeGenerating_iff_forall_int_le`,
  `Zsqrtd.isRabinowitschPrimeGenerating_iff_forall_symm`.
- `Zsqrtd.eulerRabinowitschPoly_lt_eulerRabinowitschPoly_of_lt`,
  `Zsqrtd.strictMonoOn_eulerRabinowitschPoly`,
  `Zsqrtd.ediv_four_le_eulerRabinowitschPoly`,
  `Zsqrtd.eulerRabinowitschPoly_le_sq_sub`,
  `Zsqrtd.eulerRabinowitschPoly_lt_sq`,
  `Zsqrtd.eulerRabinowitschPoly_sub_one_eq_sq`,
  `Zsqrtd.eulerRabinowitschPoly_neg_eq_sq`,
  `Zsqrtd.not_prime_eulerRabinowitschPoly_sub_one`,
  `Zsqrtd.not_dvd_sq_sub_add_ediv_four_of_isRabinowitschPrimeGenerating`,
  `Zsqrtd.not_dvd_sq_sub_sub_ediv_four_of_isRabinowitschPrimeGenerating`.
- `QuadraticAlgebra.isPrincipalIdealRing_of_isMaximal_span_natCast_of_lt`,
  `QuadraticAlgebra.classNumber_eq_one_of_isMaximal_span_natCast_of_lt`,
  `QuadraticAlgebra.isMaximal_span_natCast_of_isRabinowitschPrimeGenerating`,
  `QuadraticAlgebra.tfae_classNumber_eq_one_rabinowitsch`,
  `QuadraticAlgebra.classNumber_eq_one_iff_isRabinowitschPrimeGenerating`,
  `QuadraticAlgebra.classNumber_eq_one_iff_forall_prime_lt_isMaximal`,
  `NumberField.classNumber_eq_one_iff_isRabinowitschPrimeGenerating`.
- `Zsqrtd.isRabinowitschPrimeGenerating_neg_of_mem_heegnerNumbers`,
  `Zsqrtd.prime_sq_add_add_forty_one`,
  `Zsqrtd.not_prime_forty_sq_add_forty_add_forty_one`,
  `Zsqrtd.isRabinowitschPrimeGenerating_iff_mem_of_gt_neg_fifty_one`.
-/

@[expose] public section

open scoped NumberField Real

section RabinowitschThresholdAndPredicate

namespace Zsqrtd

/-- The **Rabinowitsch threshold** $B(d) = \max(0, \lfloor(1 - d)/4\rfloor - 1) \in \mathbb{N}$
bounding the testing range $0 \le k < B(d)$ of the Euler–Rabinowitsch polynomial $e_d(k)$. -/
def rabinowitschBound (d : ℤ) : ℕ := Int.natAbs (max 0 ((1 - d) / 4 - 1))

/-- Definitional formula for `Zsqrtd.rabinowitschBound`. -/
lemma rabinowitschBound_def (d : ℤ) :
    rabinowitschBound d = Int.natAbs (max 0 ((1 - d) / 4 - 1)) := rfl

/-- For every integer $d \le -3$, casting `Zsqrtd.rabinowitschBound d` to $\mathbb{Z}$ gives
$\lfloor(1 - d)/4\rfloor - 1$. -/
@[simp, grind =]
theorem coe_rabinowitschBound_of_le_neg_three {d : ℤ} (hd : d ≤ -3) :
    (rabinowitschBound d : ℤ) = (1 - d) / 4 - 1 := by
  rw [rabinowitschBound_def, max_eq_right (by omega), Int.natAbs_of_nonneg (by omega)]

/-- `Zsqrtd.rabinowitschBound d` vanishes if and only if $d > -7$. -/
@[simp, grind =]
theorem rabinowitschBound_eq_zero_iff {d : ℤ} :
    rabinowitschBound d = 0 ↔ -7 < d := by
  rw [rabinowitschBound_def, Int.natAbs_eq_zero]
  omega

/-- `Zsqrtd.rabinowitschBound d` is strictly positive if and only if $d \le -7$. -/
theorem rabinowitschBound_pos_iff {d : ℤ} :
    0 < rabinowitschBound d ↔ d ≤ -7 := by
  have h := @rabinowitschBound_eq_zero_iff d
  omega

/-- At $d = -3$, the Rabinowitsch threshold is $0$. -/
@[simp] theorem rabinowitschBound_neg_three : rabinowitschBound (-3) = 0 := by decide

/-- At $d = -7$, the Rabinowitsch threshold is $1$. -/
@[simp] theorem rabinowitschBound_neg_seven : rabinowitschBound (-7) = 1 := by decide

/-- At $d = -11$, the Rabinowitsch threshold is $2$. -/
@[simp] theorem rabinowitschBound_neg_eleven : rabinowitschBound (-11) = 2 := by decide

/-- At $d = -19$, the Rabinowitsch threshold is $4$. -/
@[simp] theorem rabinowitschBound_neg_nineteen : rabinowitschBound (-19) = 4 := by decide

/-- At $d = -43$, the Rabinowitsch threshold is $10$. -/
@[simp] theorem rabinowitschBound_neg_forty_three : rabinowitschBound (-43) = 10 := by decide

/-- At $d = -67$, the Rabinowitsch threshold is $16$. -/
@[simp] theorem rabinowitschBound_neg_sixty_seven : rabinowitschBound (-67) = 16 := by decide

/-- At $d = -163$, the Rabinowitsch threshold is $40$. -/
@[simp] theorem rabinowitschBound_neg_one_hundred_sixty_three :
    rabinowitschBound (-163) = 40 := by decide

/-- An integer $d \in \mathbb{Z}$ satisfies the **Rabinowitsch prime-generating property** if the
Euler–Rabinowitsch polynomial $e_d(k) = k^2 + k + \lfloor(1 - d)/4\rfloor$ takes prime values in
$\mathbb{Z}$ for every natural number $k < B(d)$. -/
def IsRabinowitschPrimeGenerating (d : ℤ) : Prop :=
  ∀ k : ℕ, k < rabinowitschBound d → Prime (eulerRabinowitschPoly d (k : ℤ))

/-- Definitional formula for `Zsqrtd.IsRabinowitschPrimeGenerating`. -/
lemma isRabinowitschPrimeGenerating_def (d : ℤ) :
    IsRabinowitschPrimeGenerating d =
      (∀ k : ℕ, k < rabinowitschBound d → Prime (eulerRabinowitschPoly d (k : ℤ))) := rfl

/-- Characterization of `Zsqrtd.IsRabinowitschPrimeGenerating d` as primality of
`Zsqrtd.eulerRabinowitschPoly d k` for all natural numbers $k < B(d)$. -/
@[grind =]
theorem isRabinowitschPrimeGenerating_iff {d : ℤ} :
    IsRabinowitschPrimeGenerating d ↔
      ∀ k : ℕ, k < rabinowitschBound d → Prime (eulerRabinowitschPoly d (k : ℤ)) := Iff.rfl

/-- Equivalence between `Zsqrtd.IsRabinowitschPrimeGenerating d` and primality of
`Zsqrtd.eulerRabinowitschPoly d k` on the integer interval
$0 \le k \le \lfloor(1 - d)/4\rfloor - 2$. -/
theorem isRabinowitschPrimeGenerating_iff_forall_int_le {d : ℤ} :
    IsRabinowitschPrimeGenerating d ↔
      ∀ k : ℤ, 0 ≤ k → k ≤ (1 - d) / 4 - 2 → Prime (eulerRabinowitschPoly d k) := by
  rw [isRabinowitschPrimeGenerating_iff]
  constructor
  · intro h k hk0 hkle
    have hd3 : d ≤ -3 := by omega
    have hk_eq : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk0
    have hlt : k.natAbs < rabinowitschBound d := by
      have hcoe : ((k.natAbs : ℕ) : ℤ) < (rabinowitschBound d : ℤ) := by
        rw [hk_eq, coe_rabinowitschBound_of_le_neg_three hd3]
        omega
      exact_mod_cast hcoe
    simpa [hk_eq] using h k.natAbs hlt
  · intro h k hk
    have hd7 : d ≤ -7 := rabinowitschBound_pos_iff.mp ((Nat.zero_le k).trans_lt hk)
    have hcoe : (k : ℤ) < (rabinowitschBound d : ℤ) := by exact_mod_cast hk
    rw [coe_rabinowitschBound_of_le_neg_three (by omega)] at hcoe
    exact h (k : ℤ) (Nat.cast_nonneg k) (by omega)

/-- Whenever $d > -7$, the Rabinowitsch testing interval is empty and
`Zsqrtd.IsRabinowitschPrimeGenerating d` holds vacuously. -/
theorem isRabinowitschPrimeGenerating_of_gt_neg_seven {d : ℤ} (hd : -7 < d) :
    IsRabinowitschPrimeGenerating d := by
  rw [isRabinowitschPrimeGenerating_iff, rabinowitschBound_eq_zero_iff.mpr hd]
  intro k hk
  omega

/-- Decidability of `Zsqrtd.IsRabinowitschPrimeGenerating d` by bounded trial division up to
`rabinowitschBound d` across $0 \le k < B(d)$. -/
instance instDecidablePredIsRabinowitschPrimeGenerating :
    DecidablePred IsRabinowitschPrimeGenerating := fun d ↦
  decidable_of_iff
    (((List.range (rabinowitschBound d)).all fun k ↦
      let p := (eulerRabinowitschPoly d (k : ℤ)).natAbs
      decide (2 ≤ p) &&
        (List.range (rabinowitschBound d + 1)).all fun m ↦
          decide (p < m * m) || decide ¬(2 ≤ m ∧ m ∣ p)) = true)
    (by
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, not_and, isRabinowitschPrimeGenerating_iff, Int.prime_iff_natAbs_prime]
      refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
      have hd7 : d ≤ -7 := rabinowitschBound_pos_iff.mp ((Nat.zero_le k).trans_lt hk)
      have hkZ : (k : ℤ) < (1 - d) / 4 - 1 := by
        have hcoe : (k : ℤ) < (rabinowitschBound d : ℤ) := by exact_mod_cast hk
        rwa [coe_rabinowitschBound_of_le_neg_three (by omega)] at hcoe
      have he_nonneg : 0 ≤ eulerRabinowitschPoly d (k : ℤ) := by
        rw [eulerRabinowitschPoly_def]
        have hsq : 0 ≤ (k : ℤ) ^ 2 := sq_nonneg _
        omega
      have hp_lt_sq : (eulerRabinowitschPoly d (k : ℤ)).natAbs <
          (rabinowitschBound d + 1) * (rabinowitschBound d + 1) := by
        have h1 : eulerRabinowitschPoly d (k : ℤ) < ((1 - d) / 4) ^ 2 := by
          rw [eulerRabinowitschPoly_def]
          have hk0 : 0 ≤ (k : ℤ) := Nat.cast_nonneg k
          nlinarith
        have h2 : ((rabinowitschBound d + 1 : ℕ) : ℤ) = (1 - d) / 4 := by
          push_cast
          rw [coe_rabinowitschBound_of_le_neg_three (by omega)]
          ring
        have h3 : ((eulerRabinowitschPoly d (k : ℤ)).natAbs : ℤ) <
            (((rabinowitschBound d + 1) * (rabinowitschBound d + 1) : ℕ) : ℤ) := by
          rw [Int.natAbs_of_nonneg he_nonneg, Nat.cast_mul, h2]
          nlinarith
        exact_mod_cast h3
      rw [Nat.prime_def_le_sqrt]
      refine and_congr_right fun _ ↦ ⟨fun h m hm2 hms ↦ ?_, fun h m _ ↦ ?_⟩
      · have hm_sq : m * m ≤ (eulerRabinowitschPoly d (k : ℤ)).natAbs := Nat.le_sqrt.mp hms
        have hm_lt : m < rabinowitschBound d + 1 := by nlinarith
        rcases h m hm_lt with hlt | hndvd
        · omega
        · exact hndvd hm2
      · by_cases hlt : (eulerRabinowitschPoly d (k : ℤ)).natAbs < m * m
        · exact Or.inl hlt
        · exact Or.inr fun hm2 ↦ h m hm2 (Nat.le_sqrt.mpr (Nat.not_lt.mp hlt)))

/-- Non-vacuity witness: $d = -7$ satisfies `Zsqrtd.IsRabinowitschPrimeGenerating` ($e_{-7}(0) = 2$
is prime). -/
theorem isRabinowitschPrimeGenerating_neg_seven : IsRabinowitschPrimeGenerating (-7) := by decide

/-- Non-vacuity witness: $d = -163$ satisfies `Zsqrtd.IsRabinowitschPrimeGenerating` ($k^2 + k + 41$
is prime for $0 \le k < 40$). -/
theorem isRabinowitschPrimeGenerating_neg_one_hundred_sixty_three :
    IsRabinowitschPrimeGenerating (-163) := by decide

/-- Non-tautology witness: $d = -15$ ($-15 \equiv 1 \pmod{4}$, squarefree) does not satisfy
`Zsqrtd.IsRabinowitschPrimeGenerating` ($e_{-15}(0) = 4$ is composite). -/
theorem not_isRabinowitschPrimeGenerating_neg_fifteen :
    ¬ IsRabinowitschPrimeGenerating (-15) := by decide

/-- Non-tautology witness: $d = -23$ ($-23 \equiv 1 \pmod{4}$, prime discriminant) does not satisfy
`Zsqrtd.IsRabinowitschPrimeGenerating` ($e_{-23}(0) = 6$ is composite). -/
theorem not_isRabinowitschPrimeGenerating_neg_twenty_three :
    ¬ IsRabinowitschPrimeGenerating (-23) := by decide

/-- Existential non-vacuity witness for `Zsqrtd.IsRabinowitschPrimeGenerating` below $-3$. -/
theorem exists_lt_neg_three_isRabinowitschPrimeGenerating :
    ∃ d : ℤ, d < -3 ∧ IsRabinowitschPrimeGenerating d :=
  ⟨-7, by decide, isRabinowitschPrimeGenerating_neg_seven⟩

/-- Existential non-tautology witness for `Zsqrtd.IsRabinowitschPrimeGenerating` among integers
$d < -3$ with $d \equiv 1 \pmod{4}$. -/
theorem exists_lt_neg_three_mod_four_eq_one_not_isRabinowitschPrimeGenerating :
    ∃ d : ℤ, d < -3 ∧ d % 4 = 1 ∧ ¬ IsRabinowitschPrimeGenerating d :=
  ⟨-15, by decide, by decide, not_isRabinowitschPrimeGenerating_neg_fifteen⟩

end Zsqrtd

end RabinowitschThresholdAndPredicate

section SmallPrimesInertAndBounds

namespace Zsqrtd

/-- `Zsqrtd.eulerRabinowitschPoly d` is strictly increasing on nonnegative integers:
$0 \le j < k \implies e_d(j) < e_d(k)$. -/
theorem eulerRabinowitschPoly_lt_eulerRabinowitschPoly_of_lt {d j k : ℤ}
    (hj : 0 ≤ j) (hjk : j < k) :
    eulerRabinowitschPoly d j < eulerRabinowitschPoly d k := by
  rw [eulerRabinowitschPoly_def, eulerRabinowitschPoly_def]
  nlinarith

/-- `Zsqrtd.eulerRabinowitschPoly d` is strictly monotone on $\mathrm{Ici}(0) \subseteq
\mathbb{Z}$. -/
theorem strictMonoOn_eulerRabinowitschPoly (d : ℤ) :
    StrictMonoOn (eulerRabinowitschPoly d) (Set.Ici 0) :=
  fun _ hj _ _ hjk ↦ eulerRabinowitschPoly_lt_eulerRabinowitschPoly_of_lt hj hjk

/-- Lower bound $\lfloor(1 - d)/4\rfloor \le e_d(k)$ for every integer $d$ and $k$. -/
theorem ediv_four_le_eulerRabinowitschPoly (d k : ℤ) :
    (1 - d) / 4 ≤ eulerRabinowitschPoly d k := by
  rw [eulerRabinowitschPoly_def]
  rcases le_or_gt 0 k with hk | hk
  · nlinarith
  · have hk1 : k ≤ -1 := by omega
    nlinarith

/-- Sharp upper bound $e_d(k) \le M^2 - M$ ($M = \lfloor(1 - d)/4\rfloor$) for integers
$0 \le k \le M - 2$. -/
theorem eulerRabinowitschPoly_le_sq_sub {d k : ℤ}
    (hk0 : 0 ≤ k) (hkm : k ≤ (1 - d) / 4 - 2) :
    eulerRabinowitschPoly d k ≤ ((1 - d) / 4) ^ 2 - (1 - d) / 4 := by
  rw [eulerRabinowitschPoly_def]
  have hM : 2 ≤ (1 - d) / 4 := by omega
  nlinarith

/-- Strict upper bound $e_d(k) < M^2$ ($M = \lfloor(1 - d)/4\rfloor$) for integers
$0 \le k \le M - 2$. -/
theorem eulerRabinowitschPoly_lt_sq {d k : ℤ}
    (hk0 : 0 ≤ k) (hkm : k ≤ (1 - d) / 4 - 2) :
    eulerRabinowitschPoly d k < ((1 - d) / 4) ^ 2 := by
  have hle := eulerRabinowitschPoly_le_sq_sub hk0 hkm
  have hM : 2 ≤ (1 - d) / 4 := by omega
  linarith

/-- Endpoint square identity: at the first integer $k = \lfloor(1 - d)/4\rfloor - 1$ past the
Rabinowitsch interval, $e_d(\lfloor(1 - d)/4\rfloor - 1) = \lfloor(1 - d)/4\rfloor^2$. -/
@[simp]
theorem eulerRabinowitschPoly_sub_one_eq_sq (d : ℤ) :
    eulerRabinowitschPoly d ((1 - d) / 4 - 1) = ((1 - d) / 4) ^ 2 := by
  rw [eulerRabinowitschPoly_def]
  ring

/-- Symmetric endpoint square identity: $e_d(-\lfloor(1 - d)/4\rfloor) =
\lfloor(1 - d)/4\rfloor^2$. -/
@[simp]
theorem eulerRabinowitschPoly_neg_eq_sq (d : ℤ) :
    eulerRabinowitschPoly d (-((1 - d) / 4)) = ((1 - d) / 4) ^ 2 := by
  rw [eulerRabinowitschPoly_def]
  ring

/-- Sharpness of the Rabinowitsch bound: for every $d \le -7$, the endpoint value
$e_d(\lfloor(1 - d)/4\rfloor - 1) = \lfloor(1 - d)/4\rfloor^2$ is composite (not prime in
$\mathbb{Z}$). -/
theorem not_prime_eulerRabinowitschPoly_sub_one {d : ℤ} (hd7 : d ≤ -7) :
    ¬ Prime (eulerRabinowitschPoly d ((1 - d) / 4 - 1)) := by
  rw [eulerRabinowitschPoly_sub_one_eq_sq, sq]
  intro hp
  have hM : 2 ≤ (1 - d) / 4 := by omega
  have hnu : ¬ IsUnit ((1 - d) / 4) := by
    rw [Int.isUnit_iff]
    omega
  exact (hp.irreducible.isUnit_or_isUnit rfl).elim hnu hnu

/-- Symmetric-interval characterization: for $d \le -3$, `Zsqrtd.IsRabinowitschPrimeGenerating d`
holds if and only if $e_d(k)$ is prime for all integers $1 - M \le k \le M - 2$
($M = \lfloor(1 - d)/4\rfloor$). -/
theorem isRabinowitschPrimeGenerating_iff_forall_symm {d : ℤ} (hd3 : d ≤ -3) :
    IsRabinowitschPrimeGenerating d ↔
      ∀ k : ℤ, 1 - (1 - d) / 4 ≤ k → k ≤ (1 - d) / 4 - 2 → Prime (eulerRabinowitschPoly d k) := by
  rw [isRabinowitschPrimeGenerating_iff_forall_int_le]
  have hM : 1 ≤ (1 - d) / 4 := by omega
  constructor
  · intro h k hk_lo hk_hi
    rcases le_or_gt 0 k with hk0 | hk_neg
    · exact h k hk0 hk_hi
    · rw [← eulerRabinowitschPoly_neg_sub_one]
      exact h (-k - 1) (by omega) (by omega)
  · intro h k hk0 hk_hi
    exact h k (by omega) hk_hi

/-- Modular root obstruction: if $d \le -7$ satisfies `Zsqrtd.IsRabinowitschPrimeGenerating d`,
then for every prime $p \in \mathbb{N}$ with $p < \lfloor(1 - d)/4\rfloor$ and every integer
$r \in \mathbb{Z}$, $p \nmid (r^2 - r + \lfloor(1 - d)/4\rfloor)$. -/
theorem not_dvd_sq_sub_add_ediv_four_of_isRabinowitschPrimeGenerating {d : ℤ}
    (hd7 : d ≤ -7) (hrab : IsRabinowitschPrimeGenerating d) {p : ℕ} (hp : p.Prime)
    (hp_lt : (p : ℤ) < (1 - d) / 4) (r : ℤ) :
    ¬ (p : ℤ) ∣ r ^ 2 - r + (1 - d) / 4 := by
  intro hdvd
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  let r₀ : ℤ := (-r) % (p : ℤ)
  have hr₀_nonneg : 0 ≤ r₀ := Int.emod_nonneg (-r) hp_pos.ne'
  have hr₀_lt_p : r₀ < (p : ℤ) := Int.emod_lt_of_pos (-r) hp_pos
  have hr₀_le : r₀ ≤ (1 - d) / 4 - 2 := by omega
  have hprime_e : Prime (eulerRabinowitschPoly d r₀) :=
    (isRabinowitschPrimeGenerating_iff_forall_int_le.mp hrab) r₀ hr₀_nonneg hr₀_le
  have hdvd_diff : (p : ℤ) ∣ eulerRabinowitschPoly d r₀ - (r ^ 2 - r + (1 - d) / 4) := by
    obtain ⟨q, hq⟩ : (p : ℤ) ∣ r₀ + r :=
      ⟨-((-r) / (p : ℤ)), by
        have hdiv := Int.mul_ediv_add_emod (-r) (p : ℤ)
        dsimp only [r₀]
        linarith⟩
    refine ⟨q * (r₀ - r + 1), ?_⟩
    rw [eulerRabinowitschPoly_def]
    linear_combination (r₀ - r + 1) * hq
  have hdvd_e : (p : ℤ) ∣ eulerRabinowitschPoly d r₀ := by
    have hsum := dvd_add hdvd_diff hdvd
    simpa only [sub_add_cancel] using hsum
  have he_ge_M : (1 - d) / 4 ≤ eulerRabinowitschPoly d r₀ :=
    ediv_four_le_eulerRabinowitschPoly d r₀
  have hp_lt_e : p < (eulerRabinowitschPoly d r₀).natAbs := by
    have hZ : (p : ℤ) < ((eulerRabinowitschPoly d r₀).natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg (by omega)]
      omega
    exact_mod_cast hZ
  have hdvd_nat : p ∣ (eulerRabinowitschPoly d r₀).natAbs := by
    rw [← Int.natCast_dvd]
    exact hdvd_e
  have hnat_prime : (eulerRabinowitschPoly d r₀).natAbs.Prime :=
    Int.prime_iff_natAbs_prime.mp hprime_e
  rcases hnat_prime.eq_one_or_self_of_dvd p hdvd_nat with rfl | heq
  · exact Nat.not_prime_one hp
  · omega

/-- Equivalent Kummer–Dedekind modular obstruction: when $d \le -7$, $d \equiv 1 \pmod{4}$, and
`Zsqrtd.IsRabinowitschPrimeGenerating d`, no integer $r$ satisfies
$p \mid (r^2 - r - (d - 1)/4)$ for a prime $p < (1 - d)/4$. -/
theorem not_dvd_sq_sub_sub_ediv_four_of_isRabinowitschPrimeGenerating {d : ℤ}
    (hd7 : d ≤ -7) (hd4 : d % 4 = 1) (hrab : IsRabinowitschPrimeGenerating d)
    {p : ℕ} (hp : p.Prime) (hp_lt : (p : ℤ) < (1 - d) / 4) (r : ℤ) :
    ¬ (p : ℤ) ∣ r ^ 2 - r - (d - 1) / 4 := by
  have heq : r ^ 2 - r - (d - 1) / 4 = r ^ 2 - r + (1 - d) / 4 := by omega
  rw [heq]
  exact not_dvd_sq_sub_add_ediv_four_of_isRabinowitschPrimeGenerating hd7 hrab hp hp_lt r

end Zsqrtd

end SmallPrimesInertAndBounds

section RabinowitschEquivalence

namespace QuadraticAlgebra

section FixedRadicand

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- Minkowski bound comparison for imaginary quadratic fields with $d \le -7$ and
$d \equiv 1 \pmod{4}$: the Minkowski constant $\frac{2}{\pi}\sqrt{\lvert d \rvert}$ of
$\mathbb{Q}(\sqrt{d})$ is strictly less than $\frac{1 - d}{4}$. -/
private lemma minkowskiBound_lt_ediv_four (hsf : Squarefree d) (hd7 : d ≤ -7) (hd4 : d % 4 = 1) :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (QuadraticAlgebra ℚ (d : ℚ) 0) *
      ((Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0)).factorial /
        (Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0)) ^
          Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) *
        √|((NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) : ℤ) : ℝ)|) <
      ((1 - d) / 4 : ℤ) := by
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hfin : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : NumberField.discr K = d := QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4
  have hr : NumberField.InfinitePlace.nrComplexPlaces K = 1 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero (by omega) (by omega)
  rw [hfin, hr, hdisc]
  have hdR : (d : ℝ) ≤ -7 := by exact_mod_cast hd7
  have habs : |(d : ℝ)| = -(d : ℝ) := abs_of_neg (by linarith)
  have hM : (((1 - d) / 4 : ℤ) : ℝ) = (1 - (d : ℝ)) / 4 := by
    have hdiv : 4 * ((1 - d) / 4) = 1 - d := by omega
    have hdivR : (4 : ℝ) * (((1 - d) / 4 : ℤ) : ℝ) = 1 - (d : ℝ) := by exact_mod_cast hdiv
    linarith
  rw [habs, hM]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : √(-(d : ℝ)) < 3 * (1 - (d : ℝ)) / 8 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hpos : 0 < √(-(d : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have h2pi : 2 / Real.pi < 2 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  norm_num [Nat.factorial]
  have hsimp : 4 / Real.pi * (1 / 2 * √(-(d : ℝ))) = 2 / Real.pi * √(-(d : ℝ)) := by ring
  nlinarith

/-- **Converse Minkowski–Dedekind step**: for squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, if
every prime $p < (1 - d)/4$ generates a maximal ideal $p\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$, then
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isMaximal_span_natCast_of_lt
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1)
    (hmax : ∀ p : ℕ, p.Prime → (p : ℤ) < (1 - d) / 4 →
      (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal) :
    IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
  by_cases hd7 : d ≤ -7
  · open NumberField.RingOfIntegers in
    refine isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
      fun p hpmem hp P ⟨hPprime, hPlies⟩ _ ↦ ?_
    have hltM : ((⌊(4 / Real.pi) ^
          NumberField.InfinitePlace.nrComplexPlaces (QuadraticAlgebra ℚ (d : ℚ) 0) *
        ((Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0)).factorial /
          (Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0)) ^
            Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) *
          √|((NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) : ℤ) : ℝ)|)⌋₊ : ℕ) : ℝ) <
        ((1 - d) / 4 : ℤ) :=
      (Nat.floor_le (by positivity)).trans_lt (minkowskiBound_lt_ediv_four hsf hd7 hd4)
    have hp_le_floor := (Finset.mem_Icc.mp hpmem).2
    have hp_lt : (p : ℤ) < (1 - d) / 4 := by
      have hpR : (p : ℝ) < ((1 - d) / 4 : ℤ) :=
        lt_of_le_of_lt (by exact_mod_cast hp_le_floor) hltM
      exact_mod_cast hpR
    have hspan_max := hmax p hp hp_lt
    have hp_mem : (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ P := by
      have hpZ : (p : ℤ) ∈ P.under ℤ := by
        rw [← hPlies.over]
        exact Ideal.mem_span_singleton_self (p : ℤ)
      simpa using hpZ
    have hle : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ≤ P :=
      (Ideal.span_singleton_le_iff_mem P).mpr hp_mem
    rw [← hspan_max.eq_of_le hPprime.ne_top hle]
    exact ⟨⟨_, rfl⟩⟩
  · have hd3 : d = -3 := by omega
    subst hd3
    exact NumberField.classNumber_eq_one_iff.mp
      (classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine (by decide) (by decide))

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, inertness of all rational primes
$p < (1 - d)/4$ implies `NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1`. -/
theorem classNumber_eq_one_of_isMaximal_span_natCast_of_lt
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1)
    (hmax : ∀ p : ℕ, p.Prime → (p : ℤ) < (1 - d) / 4 →
      (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 :=
  NumberField.classNumber_eq_one_iff.mpr
    (isPrincipalIdealRing_of_isMaximal_span_natCast_of_lt hsf hd0 hd4 hmax)

/-- **Rabinowitsch prime-generating implies small primes are inert**: for squarefree $d < 0$ with
$d \equiv 1 \pmod{4}$ satisfying `Zsqrtd.IsRabinowitschPrimeGenerating d`, every prime
$p < (1 - d)/4$ generates a maximal ideal in $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem isMaximal_span_natCast_of_isRabinowitschPrimeGenerating
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1)
    (hrab : Zsqrtd.IsRabinowitschPrimeGenerating d) {p : ℕ} (hp : p.Prime)
    (hp_lt : (p : ℤ) < (1 - d) / 4) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal := by
  by_cases hd7 : d ≤ -7
  · have : Fact p.Prime := ⟨hp⟩
    rw [isMaximal_span_natCast_iff_of_mod_four_eq_one hsf hd4]
    exact Zsqrtd.not_dvd_sq_sub_sub_ediv_four_of_isRabinowitschPrimeGenerating
      hd7 hd4 hrab hp hp_lt
  · have hp2 : 2 ≤ p := hp.two_le
    omega

/-- **Rabinowitsch's class-number-one criterion (`List.TFAE`)**: for a negative squarefree integer
$d < 0$ with $d \equiv 1 \pmod{4}$ and $K = \mathbb{Q}(\sqrt{d})$, the following are equivalent:
1. $h_K = 1$;
2. $\mathcal{O}_K$ is a principal ideal ring;
3. the integral model $\mathbb{Z}[\frac{1 + \sqrt{d}}{2}]$ is a principal ideal ring;
4. the integral model $\mathbb{Z}[\frac{1 + \sqrt{d}}{2}]$ is a unique factorization domain;
5. $d$ satisfies `Zsqrtd.IsRabinowitschPrimeGenerating d`;
6. every prime $p < (1 - d)/4$ is inert ($p\mathcal{O}_K$ is maximal). -/
theorem tfae_classNumber_eq_one_rabinowitsch
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    [NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1,
      IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
      IsPrincipalIdealRing (QuadraticAlgebra ℤ ((d - 1) / 4) 1),
      UniqueFactorizationMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1),
      Zsqrtd.IsRabinowitschPrimeGenerating d,
      ∀ p : ℕ, p.Prime → (p : ℤ) < (1 - d) / 4 →
        (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal].TFAE := by
  tfae_have 1 ↔ 2 := NumberField.classNumber_eq_one_iff
  tfae_have 1 ↔ 3 := classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_eq_one hsf hd4
  tfae_have 1 ↔ 4 := classNumber_eq_one_iff_uniqueFactorizationMonoid_of_mod_four_eq_one hsf hd4
  tfae_have 1 → 5 := fun hcl ↦ by
    by_cases hd7 : d ≤ -7
    · rw [Zsqrtd.isRabinowitschPrimeGenerating_iff_forall_int_le]
      intro k hk0 hkm
      exact prime_eulerRabinowitschPoly_of_classNumber_eq_one_of_le hsf hd7 hd4 hcl hk0 hkm
    · exact Zsqrtd.isRabinowitschPrimeGenerating_of_gt_neg_seven (by omega)
  tfae_have 5 → 6 := fun hrab p hp hp_lt ↦
    isMaximal_span_natCast_of_isRabinowitschPrimeGenerating hsf hd0 hd4 hrab hp hp_lt
  tfae_have 6 → 1 := classNumber_eq_one_of_isMaximal_span_natCast_of_lt hsf hd0 hd4
  tfae_finish

/-- **Rabinowitsch's theorem**: for squarefree $d < 0$ with $d \equiv 1 \pmod{4}$,
$\mathbb{Q}(\sqrt{d})$ has class number one if and only if $d$ satisfies
`Zsqrtd.IsRabinowitschPrimeGenerating d`. -/
theorem classNumber_eq_one_iff_isRabinowitschPrimeGenerating
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      Zsqrtd.IsRabinowitschPrimeGenerating d :=
  (tfae_classNumber_eq_one_rabinowitsch hsf hd0 hd4).out 1 5

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ is a
principal ideal ring if and only if `Zsqrtd.IsRabinowitschPrimeGenerating d`. -/
theorem isPrincipalIdealRing_ringOfIntegers_iff_isRabinowitschPrimeGenerating
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) ↔
      Zsqrtd.IsRabinowitschPrimeGenerating d :=
  (tfae_classNumber_eq_one_rabinowitsch hsf hd0 hd4).out 2 5

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, the integral model
$\mathbb{Z}[\frac{1 + \sqrt{d}}{2}]$ is a principal ideal ring if and only if
`Zsqrtd.IsRabinowitschPrimeGenerating d`. -/
theorem isPrincipalIdealRing_iff_isRabinowitschPrimeGenerating
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    IsPrincipalIdealRing (QuadraticAlgebra ℤ ((d - 1) / 4) 1) ↔
      Zsqrtd.IsRabinowitschPrimeGenerating d :=
  (tfae_classNumber_eq_one_rabinowitsch hsf hd0 hd4).out 3 5

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, the integral model
$\mathbb{Z}[\frac{1 + \sqrt{d}}{2}]$ is a unique factorization domain if and only if
`Zsqrtd.IsRabinowitschPrimeGenerating d`. -/
theorem uniqueFactorizationMonoid_iff_isRabinowitschPrimeGenerating
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    UniqueFactorizationMonoid (QuadraticAlgebra ℤ ((d - 1) / 4) 1) ↔
      Zsqrtd.IsRabinowitschPrimeGenerating d :=
  (tfae_classNumber_eq_one_rabinowitsch hsf hd0 hd4).out 4 5

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, $\mathbb{Q}(\sqrt{d})$ has class number one
if and only if every prime $p < (1 - d)/4$ generates a maximal ideal in
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem classNumber_eq_one_iff_forall_prime_lt_isMaximal
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1 ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) < (1 - d) / 4 →
        (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal :=
  (tfae_classNumber_eq_one_rabinowitsch hsf hd0 hd4).out 1 6

/-- For squarefree $d < 0$ with $d \equiv 1 \pmod{4}$, `Zsqrtd.IsRabinowitschPrimeGenerating d`
holds if and only if every prime $p < (1 - d)/4$ generates a maximal ideal in
$\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$. -/
theorem isRabinowitschPrimeGenerating_iff_forall_prime_lt_isMaximal
    (hsf : Squarefree d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    Zsqrtd.IsRabinowitschPrimeGenerating d ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) < (1 - d) / 4 →
        (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal :=
  (tfae_classNumber_eq_one_rabinowitsch hsf hd0 hd4).out 5 6

end FixedRadicand

end QuadraticAlgebra

namespace NumberField

/-- **Model-agnostic Rabinowitsch theorem**: for any quadratic number field $K$ ($[K : \mathbb{Q}]
= 2$) whose discriminant $d = \mathrm{disc}(K)$ satisfies $d < 0$ and $d \equiv 1 \pmod{4}$, $K$
has class number one if and only if $d$ satisfies `Zsqrtd.IsRabinowitschPrimeGenerating d`. -/
theorem classNumber_eq_one_iff_isRabinowitschPrimeGenerating
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {d : ℤ} (hdisc : NumberField.discr K = d) (hd0 : d < 0) (hd4 : d % 4 = 1) :
    NumberField.classNumber K = 1 ↔ Zsqrtd.IsRabinowitschPrimeGenerating d := by
  obtain ⟨θ, e, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have heq : TauCeti.Multiquadratic.fundamentalDiscriminant e = d := by
    rw [← TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf, hdisc]
  have he4 : e % 4 = 1 := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_def] at heq
    split_ifs at heq with h
    · exact h
    · omega
  rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one he4] at heq
  subst heq
  have : Fact (¬ IsSquare e) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  obtain ⟨φ⟩ := NumberField.nonempty_algEquiv_quadraticAlgebra hK hmin
  rw [RingEquiv.classNumber_eq φ.toRingEquiv]
  exact QuadraticAlgebra.classNumber_eq_one_iff_isRabinowitschPrimeGenerating hsf hd0 hd4

end NumberField

end RabinowitschEquivalence

section HeegnerCharacterization

namespace Zsqrtd

/-- Every Heegner number $d \in \mathrm{TauCeti.heegnerNumbers}$ with $-d \equiv 1 \pmod{4}$
(namely $d \in \{3, 7, 11, 19, 43, 67, 163\}$) satisfies
`Zsqrtd.IsRabinowitschPrimeGenerating (-d)`. -/
theorem isRabinowitschPrimeGenerating_neg_of_mem_heegnerNumbers {d : ℕ}
    (hd : d ∈ TauCeti.heegnerNumbers) (hd4 : (-(d : ℤ)) % 4 = 1) :
    IsRabinowitschPrimeGenerating (-(d : ℤ)) := by
  rw [isRabinowitschPrimeGenerating_iff_forall_int_le]
  intro k hk0 hkm
  exact prime_eulerRabinowitschPoly_neg_of_mem_heegnerNumbers hd hd4 hk0
    (by simpa only [sub_neg_eq_add] using hkm)

/-- At $d = 163 \in \mathrm{TauCeti.heegnerNumbers}$, $e_{-163}(k)$ is prime in $\mathbb{Z}$ for
all $40$ integers $0 \le k \le 39$. -/
theorem prime_eulerRabinowitschPoly_neg_one_hundred_sixty_three_of_nonneg {k : ℤ}
    (hk0 : 0 ≤ k) (hk_hi : k ≤ 39) :
    Prime (eulerRabinowitschPoly (-163) k) :=
  prime_eulerRabinowitschPoly_neg_of_mem_heegnerNumbers (d := 163) (by simp) (by decide)
    hk0 (by omega)

/-- At $d = 163 \in \mathrm{TauCeti.heegnerNumbers}$, $e_{-163}(k)$ is prime in $\mathbb{Z}$ for
all $80$ integers $-40 \le k \le 39$. -/
theorem prime_eulerRabinowitschPoly_neg_one_hundred_sixty_three {k : ℤ}
    (hk_lo : -40 ≤ k) (hk_hi : k ≤ 39) :
    Prime (eulerRabinowitschPoly (-163) k) := by
  have hrab : IsRabinowitschPrimeGenerating (-163) :=
    isRabinowitschPrimeGenerating_neg_of_mem_heegnerNumbers (d := 163) (by simp) (by decide)
  exact (isRabinowitschPrimeGenerating_iff_forall_symm (by decide)).mp hrab k
    (by omega) (by omega)

/-- **Euler's prime-generating polynomial**: $k^2 + k + 41$ is prime in $\mathbb{Z}$ for every
integer $-40 \le k \le 39$. -/
theorem prime_sq_add_add_forty_one {k : ℤ} (hk_lo : -40 ≤ k) (hk_hi : k ≤ 39) :
    Prime (k ^ 2 + k + 41) := by
  have heq : k ^ 2 + k + 41 = eulerRabinowitschPoly (-163) k := by
    rw [eulerRabinowitschPoly_def]
    omega
  rw [heq]
  exact prime_eulerRabinowitschPoly_neg_one_hundred_sixty_three hk_lo hk_hi

/-- At the first integer $k = 40$ outside $[-40, 39]$, Euler's polynomial evaluates to
$40^2 + 40 + 41 = 41^2 = 1681$, which is composite. -/
theorem not_prime_forty_sq_add_forty_add_forty_one :
    ¬ Prime ((40 : ℤ) ^ 2 + 40 + 41) := by
  have heq : (40 : ℤ) ^ 2 + 40 + 41 = eulerRabinowitschPoly (-163) ((1 - (-163)) / 4 - 1) := by
    rw [eulerRabinowitschPoly_def]
    decide
  rw [heq]
  exact not_prime_eulerRabinowitschPoly_sub_one (by decide)

/-- **Small-discriminant characterization of Rabinowitsch prime-generating radicands**: for any
squarefree integer $d$ with $-51 < d < 0$ and $d \equiv 1 \pmod{4}$, $d$ satisfies
`Zsqrtd.IsRabinowitschPrimeGenerating d` if and only if $d \in \{-3, -7, -11, -19, -43\}$. -/
theorem isRabinowitschPrimeGenerating_iff_mem_of_gt_neg_fifty_one {d : ℤ}
    (hd51 : -51 < d) (hd0 : d < 0) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    IsRabinowitschPrimeGenerating d ↔ d ∈ ({-3, -7, -11, -19, -43} : Finset ℤ) := by
  have : Fact (¬ IsSquare d) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  rw [← QuadraticAlgebra.classNumber_eq_one_iff_isRabinowitschPrimeGenerating hsf hd0 hd4]
  have hdisc : NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = -(d.natAbs : ℤ) := by
    rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4]
    omega
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  rw [TauCeti.NumberField.classNumber_eq_one_iff_of_neg_fifty_one_lt_discr hfin hdisc (by omega),
    TauCeti.mem_heegnerDiscriminants]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Zsqrtd

end HeegnerCharacterization
