module

public import PaperLib.Computability.ProofComplexity.CountPrinciple
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Computability.ProofComplexity.Count2Frege
import PaperLib.Computability.ProofComplexity.CountPrinciplePCR
import PaperLib.Computability.ProofComplexity.CountPrincipleSOS

/-!
# Size Lower Bounds for the Perfect Matching Principle (`Count₂`)

This module establishes the three classical exponential and sub-exponential refutation size lower
bounds for the odd-order perfect matching principle `Count₂(n)` (`count2CNF n`) in Polynomial
Calculus Resolution over fields of characteristic different from `2`, Sum-of-Squares over `ℝ`,
and bounded-depth Frege (`AC⁰`-Frege), together with base cases and oddness sharpness results.

All definitions and theorems in this file are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.count2CNF_pcr_base_one`: `count2CNF 1` has a size-`1` PCR refutation.
* `PaperLib.ProofComplexity.count2CNF_ac0Frege_base_one`: `count2CNF 1` has a depth-`2`,
  size-`12` `AC⁰`-Frege refutation.
* `PaperLib.ProofComplexity.count2CNF_pcr_sharpness_even`: for every even `n`, `count2CNF n` has
  no PCR refutation over any nontrivial commutative ring.
* `PaperLib.ProofComplexity.count2CNF_sos_sharpness_even`: for every even `n`, `count2CNF n` has
  no Sum-of-Squares refutation over `ℝ`.
* `PaperLib.ProofComplexity.count2CNF_ac0Frege_sharpness_even`: for every even `n`, `count2CNF n`
  has no bounded-depth Frege refutation.
* `PaperLib.ProofComplexity.count2CNF_pcr_size_lower_bound`: exponential PCR size lower bound
  over every field of characteristic `≠ 2` for odd `n`.
* `PaperLib.ProofComplexity.count2CNF_sos_size_lower_bound`: exponential Sum-of-Squares size lower
  bound over `ℝ` for odd `n`.
* `PaperLib.ProofComplexity.count2CNF_ac0Frege_size_lower_bound`: sub-exponential `AC⁰`-Frege
  size lower bound for every fixed depth `d` and odd `n`.

## References

* S. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*, Journal of Symbolic Logic 66(1), 2001, pp. 1–25,
  doi:10.2307/2694910.
* M. Clegg, J. Edmonds, and R. Impagliazzo, *Using the Groebner basis algorithm to find proofs of
  unsatisfiability*, STOC 1996, pp. 174–183, doi:10.1145/237814.237860.
* R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm*, Computational Complexity 8(2), 1999, pp. 127–144,
  doi:10.1007/s000370050024.
* D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*, Theoretical Computer Science 259(1–2), 2001, pp. 613–622,
  doi:10.1016/S0304-3975(00)00157-2.
* G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*, FOCS 2008,
  pp. 593–602, doi:10.1109/FOCS.2008.74.
* A. Atserias and T. Hakoniemi, *Size-degree trade-offs for sums-of-squares and Positivstellensatz
  proofs*, CCC 2019, LIPIcs 137, pp. 24:1–24:20, doi:10.4230/LIPIcs.CCC.2019.24.
* J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
  University Press, 1995, Theorem 12.6.1, ISBN 978-0-521-45205-2.
* P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák, *Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs*, FOCS 1994, pp. 794–806, doi:10.1109/SFCS.1994.365714.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib.Logic.PL

universe u

/-! ### Base cases and sharpness witnesses -/

/-- Base case (`n = 1`): `count2CNF 1` has a size-`1` PCR refutation over every commutative ring,
confirming that an asymptotic threshold `N₀` is required for any exponential lower bound
`2 ^ (c * n) ≤ s` with `c > 0`. -/
theorem count2CNF_pcr_base_one (R : Type*) [CommRing R] :
    PC.RefutableInSize ((count2CNF 1).toPCRPolys R) 1 :=
  count2CNF_one_pcr_refutable R

/-- Sharpness of oddness for PCR: for every even `n` and every nontrivial commutative ring `R`,
`count2CNF n` has no PCR refutation of any size. -/
theorem count2CNF_pcr_sharpness_even (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : Even n) (s : ℕ) : ¬ PC.RefutableInSize ((count2CNF n).toPCRPolys R) s := by
  rintro ⟨ls, hls, h1, _⟩
  exact CNF.not_satisfiable_of_pcr hls h1 ((satisfiable_count2CNF_iff n).2 hn)

/-- Sharpness of oddness for Sum-of-Squares: for every even `n`, `count2CNF n` has no
Sum-of-Squares refutation over `ℝ` of any size. -/
theorem count2CNF_sos_sharpness_even {n : ℕ} (hn : Even n) (s : ℕ) :
    ¬ SOSRefutableInSize ((count2CNF n).toPCRPolys ℝ) s :=
  fun h => not_satisfiable_of_sosRefutableInSize h ((satisfiable_count2CNF_iff n).2 hn)

/-- Sharpness of oddness for `AC⁰`-Frege: for every even `n`, `count2CNF n` has no bounded-depth
Frege refutation of any depth and size. -/
theorem count2CNF_ac0Frege_sharpness_even {n : ℕ} (hn : Even n) (d s : ℕ) :
    ¬ AC0FregeRefutableInDepthSize (count2CNF n) d s :=
  fun h => not_satisfiable_of_ac0Frege_refutation h ((satisfiable_count2CNF_iff n).2 hn)

/-- Base case (`n = 1`) for `AC⁰`-Frege: `count2CNF 1` has a depth-`2`, size-`12` refutation
(matching the empty coverage clause `⋁ []`). -/
theorem count2CNF_ac0Frege_base_one : AC0FregeRefutableInDepthSize (count2CNF 1) 2 12 :=
  count2CNF_one_ac0Frege_refutable

/-! ### Unconditional `Count₂` Size Lower Bounds -/

/-- **Exponential PCR size lower bound for `Count₂(n)` in characteristic `≠ 2`**
(S. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
polynomial calculus modulo distinct primes*, *Journal of Symbolic Logic* 66(1), 2001, pp. 1–25;
M. Clegg, J. Edmonds, and R. Impagliazzo, *STOC 1996*, pp. 174–183; R. Impagliazzo, P. Pudlák,
and J. Sgall, *Computational Complexity* 8(2), 1999, pp. 127–144).

There exist absolute constants `c > 0` and `N₀ : ℕ` such that for every field `K` with
`(2 : K) ≠ 0`, every odd `n ≥ N₀`, and every `PCR_K` refutation of `count2CNF n` of size `s`,
`2 ^ (c * n) ≤ s`. -/
theorem count2CNF_pcr_size_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
      ∀ (n : ℕ), N₀ ≤ n → Odd n → ∀ s : ℕ,
        PC.RefutableInSize ((count2CNF n).toPCRPolys K) s →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (s : ℝ) :=
  count2CNF_pcr_size_lower_bound_proved

/-- **Exponential Sum-of-Squares size lower bound for `Count₂(n)`**
(D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
parity*, *Theoretical Computer Science* 259(1–2), 2001, pp. 613–622; G. Schoenebeck, *FOCS 2008*,
pp. 593–602; A. Atserias and T. Hakoniemi, *Size-degree trade-offs for sums-of-squares and
Positivstellensatz proofs*, *CCC 2019*, LIPIcs 137, pp. 24:1–24:20).

There exist absolute constants `c > 0` and `N₀ : ℕ` such that for every odd `n ≥ N₀` and every
Sum-of-Squares refutation of `count2CNF n` over `ℝ` of monomial size `s`, `2 ^ (c * n) ≤ s`. -/
theorem count2CNF_sos_size_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → Odd n → ∀ s : ℕ,
      SOSRefutableInSize ((count2CNF n).toPCRPolys ℝ) s →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (s : ℝ) :=
  count2CNF_sos_size_lower_bound_proved

/-- **Sub-exponential `AC⁰`-Frege size lower bound for `Count₂(n)`**
(J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge
University Press, 1995, Theorem 12.6.1; P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and
P. Pudlák, *Lower bounds on Hilbert's Nullstellensatz and propositional proofs*, *FOCS 1994*,
pp. 794–806).

For every constant depth `d : ℕ`, there exist constants `c > 0` and `N₀ : ℕ` such that for every
odd `n ≥ N₀` and every depth-`d` `AC⁰`-Frege refutation of `count2CNF n` of size `s`,
`2 ^ (n ^ c) ≤ s`. -/
theorem count2CNF_ac0Frege_size_lower_bound :
    ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → Odd n → ∀ s : ℕ,
      AC0FregeRefutableInDepthSize (count2CNF n) d s →
        (2 : ℝ) ^ ((n : ℝ) ^ c) ≤ (s : ℝ) :=
  count2CNF_ac0Frege_size_lower_bound_proved

/-! ### Private non-vacuity and sharpness sanity checks -/

private example : ¬ (count2CNF 3).Satisfiable :=
  not_satisfiable_count2CNF_of_odd ⟨1, rfl⟩

private example : (count2CNF 2).Satisfiable :=
  (satisfiable_count2CNF_iff 2).2 ⟨1, rfl⟩

end PaperLib.ProofComplexity
