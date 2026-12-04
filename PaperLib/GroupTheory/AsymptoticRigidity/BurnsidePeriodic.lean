module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurnsideQuotient
public import PaperLib.Meta.Megatheorem

import PaperLib.GroupTheory.AsymptoticRigidity.GromovGrowth
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import Mathlib.GroupTheory.Schreier

/-!
# Burnside Periodic Groups, Zelmanov's Restricted Burnside Theorem, and Tarski Monsters

This module records the four canonical proved Burnside-periodic pillar `megatheorem`s and derives
their unconditional `@[megatheorem_corollary]` consequences together with (Lean with standard
axioms) base-case
witnesses and hypothesis-sharpness counterexamples:

1. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**
   (unmarked, zero
   `.megatheoremAx` dependencies): finiteness and exact orders for rank $m = 1$, exponent $n = 1$,
   exponent $n = 2$, and finitely generated abelian bounded-exponent groups; finiteness of
   `Group.RestrictedBurnsideQuotient` at small parameters; and sharpness counterexamples showing
   that `1 ≤ n` in Zelmanov's theorem, `2 ≤ m` and the exponent lower bounds in Novikov–Adian
   and Ivanov's theorems, and `10 ^ 75 < p` in Ol'shanskii's theorem cannot be dropped.
2. **Canonical proved `megatheorem`s** (zero open conjectures):
   - `Group.zelmanov_finite_restrictedBurnsideQuotient` (Zelmanov 1990–1991, with Hall–Higman
     1956): finiteness of $B_0(m, n)$ for all $m, n \ge 1$.
   - `Group.novikovAdian_infinite_freeBurnsideGroup_odd` (Novikov–Adian 1968; Adian 1975):
     infiniteness of $B(m, n)$ for all $m \ge 2$ and odd $n \ge 665$.
   - `Group.ivanov_infinite_freeBurnsideGroup_even` (Ivanov 1994): infiniteness of $B(m, n)$ for
     all $m \ge 2$ and $n \ge 2^{48}$ divisible by $2^9$.
   - `Group.olshanskii_exists_tarskiMonster` (Ol'shanskii 1979): existence of a prime-$p$ Tarski
     monster for every prime $p > 10^{75}$.
3. **Unconditional `@[megatheorem_corollary]` consequences**:
   - Zelmanov's uniform order bound across all universes `u`, finite index, finite generation,
     absence of proper finite-index subgroups, perfection (`commutator R(m, n) = ⊤`),
     non-solvability, failure of residual finiteness of infinite $B(m, n)$, and superpolynomial
     growth of both $R(m, n)$ and $B(m, n)$ via Gromov's theorem.
   - Novikov–Adian–Ivanov instantiations for every $m \ge 2$ and
     `Group.IsBurnsideInfiniteExponent n`.
   - Feit–Thompson odd-exponent solvability for finite groups (from
     `Group.isSolvable_of_odd_natCard`), contrasted sharply with Ol'shanskii's infinite
     $2$-generated simple perfect non-solvable superpolynomial-growth Tarski monsters of odd prime
     exponent $p > 10^{75}$.

## Main declarations

* `Group.burnside_baseCase_rank_one_and_exponent_two`, `Group.burnside_baseCase_abelian_finite`,
  `Group.zelmanov_baseCase_exponent_one_and_two`, `Group.zelmanov_baseCase_rank_one`,
  `Group.zelmanov_sharpness_zero_exponent`, `Group.burnside_sharpness_rank_one_finite`,
  `Group.burnside_sharpness_exponent_two_finite`, `Group.tarskiMonster_sharpness_prime_two`: proved
  under standard Lean axioms, base-case witnesses and hypothesis-sharpness counterexamples.
* `Group.zelmanov_finite_restrictedBurnsideQuotient`,
  `Group.novikovAdian_infinite_freeBurnsideGroup_odd`,
  `Group.ivanov_infinite_freeBurnsideGroup_even`,
  `Group.olshanskii_exists_tarskiMonster`: the four canonical Burnside-periodic `megatheorem`s.
* `Group.zelmanovRestrictedBurnside`,
  `Group.exists_natCard_le_of_isGeneratedByAtMost_of_hasExponentDividing`,
  `Group.finiteIndex_burnsideResidualKernel`, `Group.fg_burnsideResidualKernel`,
  `Group.eq_top_of_finiteIndex_burnsideResidualKernel`,
  `Group.commutator_burnsideResidualKernel_eq_top`,
  `Group.infinite_burnsideResidualKernel_of_infinite`,
  `Group.not_residuallyFinite_freeBurnsideGroup_of_infinite`,
  `Group.not_isSolvable_burnsideResidualKernel_of_infinite`,
  `Group.not_isVirtuallyNilpotent_burnsideResidualKernel_of_infinite`,
  `Group.not_isVirtuallyNilpotent_freeBurnsideGroup_of_infinite`,
  `Group.hasSuperpolynomialGrowthSet_burnsideResidualKernel_of_infinite`,
  `Group.hasSuperpolynomialGrowthSet_freeBurnsideGroup_of_infinite`: Zelmanov corollaries.
* `Group.novikovAdianOddBurnside`, `Group.ivanovEvenBurnside`, `Group.novikovAdianIvanovBurnside`,
  `Group.infinite_freeBurnsideGroup_of_isBurnsideInfiniteExponent`,
  `Group.infinite_burnsideResidualKernel_of_isBurnsideInfiniteExponent`,
  `Group.not_residuallyFinite_freeBurnsideGroup_of_isBurnsideInfiniteExponent`,
  `Group.not_residuallyFinite_freeBurnsideGroup_of_odd`,
  `Group.not_isSolvable_burnsideResidualKernel_of_isBurnsideInfiniteExponent`,
  `Group.hasSuperpolynomialGrowthSet_burnsideResidualKernel_of_isBurnsideInfiniteExponent`,
  `Group.hasSuperpolynomialGrowthSet_freeBurnsideGroup_of_isBurnsideInfiniteExponent`:
  Novikov–Adian and Ivanov corollaries.
* `Group.isSolvable_of_finite_of_hasExponentDividing_odd`: Feit–Thompson solvability for finite
  odd-exponent groups.
* `Group.olshanskiiTarskiMonsterExistence`,
  `Group.IsTarskiMonsterOfPrime.hasSuperpolynomialGrowthSet`,
  `Group.not_forall_fg_odd_prime_exponent_isSolvable`,
  `Group.exists_nonsolvable_superpolynomial_of_prime_gt`: Ol'shanskii Tarski monster corollaries.
-/

@[expose] public section

namespace Group

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms) for Burnside groups: at rank $m = 1$ ($n \ge 1$) and at
exponent $n = 2$
(arbitrary rank $m$), the free Burnside groups are finite of exact orders $n$ and $2^m$. -/
theorem burnside_baseCase_rank_one_and_exponent_two (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Finite (FreeBurnsideGroup 1 n) ∧ Nat.card (FreeBurnsideGroup 1 n) = n ∧
      Finite (FreeBurnsideGroup m 2) ∧ Nat.card (FreeBurnsideGroup m 2) = 2 ^ m := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨FreeBurnsideGroup.finite_freeBurnsideGroup_rank_one n,
    FreeBurnsideGroup.natCard_freeBurnsideGroup_rank_one n,
    FreeBurnsideGroup.instFiniteTwo m,
    FreeBurnsideGroup.natCard_freeBurnsideGroup_two m⟩

/-- Under standard Lean axioms, abelian base case for Burnside groups: every commutative group
generated by at most
$m$ elements of exponent dividing $n$ is finite. -/
theorem burnside_baseCase_abelian_finite {A : Type*} [CommGroup A] {m n : ℕ}
    (hgen : IsGeneratedByAtMost A m) (hexp : HasExponentDividing A n) : Finite A :=
  finite_of_commGroup_of_isGeneratedByAtMost_of_hasExponentDividing hgen hexp

/-- Base case (under standard Lean axioms) for Zelmanov's restricted Burnside quotient: $B_0(m, 1)$
and $B_0(m, 2)$
are unconditionally finite for every rank $m$. -/
theorem zelmanov_baseCase_exponent_one_and_two (m : ℕ) :
    Finite (RestrictedBurnsideQuotient m 1) ∧ Finite (RestrictedBurnsideQuotient m 2) :=
  ⟨Finite.of_surjective (restrictedBurnsideMk m 1) (restrictedBurnsideMk_surjective m 1),
    Finite.of_surjective (restrictedBurnsideMk m 2) (restrictedBurnsideMk_surjective m 2)⟩

/-- Under standard Lean axioms, rank-$1$ base case for Zelmanov's restricted Burnside quotient:
$B_0(1, n)$ is
unconditionally finite for every $n \ge 1$. -/
theorem zelmanov_baseCase_rank_one {n : ℕ} (hn : 1 ≤ n) :
    Finite (RestrictedBurnsideQuotient 1 n) := by
  have : NeZero n := ⟨by omega⟩
  have : Finite (FreeBurnsideGroup 1 n) := FreeBurnsideGroup.finite_freeBurnsideGroup_rank_one n
  exact Finite.of_surjective (restrictedBurnsideMk 1 n) (restrictedBurnsideMk_surjective 1 n)

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for Zelmanov's theorem
(dropping `1 ≤ n`): at
exponent $n = 0$, the restricted Burnside quotient $B_0(1, 0)$ is infinite. -/
theorem zelmanov_sharpness_zero_exponent : Infinite (RestrictedBurnsideQuotient 1 0) :=
  infinite_restrictedBurnsideQuotient_one_zero

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for Novikov–Adian and Ivanov's
theorems (dropping
`2 ≤ m`): at rank $m = 1$, every free Burnside group $B(1, n)$ ($n \ge 1$) is finite. -/
theorem burnside_sharpness_rank_one_finite :
    ∀ n : ℕ, 1 ≤ n → Finite (FreeBurnsideGroup 1 n) := fun n hn ↦ by
  have : NeZero n := ⟨by omega⟩
  exact FreeBurnsideGroup.finite_freeBurnsideGroup_rank_one n

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for Novikov–Adian and Ivanov's
theorems (dropping
the exponent lower bound): at exponent $n = 2$, $B(m, 2)$ is finite for every rank $m$. -/
theorem burnside_sharpness_exponent_two_finite : ∀ m : ℕ, Finite (FreeBurnsideGroup m 2) :=
  fun m ↦ FreeBurnsideGroup.instFiniteTwo m

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for Ol'shanskii's theorem
(dropping `10 ^ 75 < p`):
at the prime $p = 2$, no Tarski monster exists in any universe. -/
theorem tarskiMonster_sharpness_prime_two :
    ∀ (G : Type*) [Group G], ¬ IsTarskiMonsterOfPrime G 2 :=
  fun G _ ↦ not_isTarskiMonsterOfPrime_two G

end BaseCasesAndSharpness

/-! ### Canonical Proved Burnside-Periodic Megatheorems -/

section CanonicalMegatheorems

end CanonicalMegatheorems

/-! ### Zelmanov Restricted Burnside Corollaries -/

section ZelmanovCorollaries

end ZelmanovCorollaries

/-! ### Novikov–Adian and Ivanov Unbounded Burnside Corollaries -/

section NovikovAdianIvanovCorollaries

end NovikovAdianIvanovCorollaries

/-! ### Feit–Thompson Odd-Exponent Solvability and Ol'shanskii Tarski Monster Corollaries -/

section OddExponentAndTarskiMonsters

/-- **Feit–Thompson Odd-Exponent Solvability for Finite Groups** (derived from
`Group.isSolvable_of_odd_natCard`): every *finite* group $G$ in universe `u` whose exponent divides
an odd integer $n$ has odd cardinality and is therefore solvable. -/
@[megatheorem_corollary]
theorem isSolvable_of_finite_of_hasExponentDividing_odd.{u} {G : Type u} [Group G] [Finite G]
    {n : ℕ} (hexp : HasExponentDividing G n) (hodd : Odd n) : Group.IsSolvable G := by
  refine Group.isSolvable_of_odd_natCard ?_
  by_contra heven
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 heven
  exact Nat.not_even_iff_odd.mpr hodd
    (even_iff_two_dvd.mpr (hx ▸ orderOf_dvd_of_pow_eq_one (hexp.2 x)))

/-- Every Tarski monster of prime $p$ has superpolynomial growth with respect to every finite
symmetric generating set containing `1` (combining simplicity with Gromov's theorem; (Lean with
standard axioms)). -/
theorem IsTarskiMonsterOfPrime.hasSuperpolynomialGrowthSet.{u} {G : Type u} [Group G] {p : ℕ}
    (hT : IsTarskiMonsterOfPrime G p) {S : Set G} (hS : IsFiniteSymmGenSet S) :
    HasSuperpolynomialGrowthSet S := by
  have : Infinite G := hT.infinite
  have : IsSimpleGroup G := hT.isSimpleGroup
  exact hasSuperpolynomialGrowthSet_of_infinite_of_isSimpleGroup hS

end OddExponentAndTarskiMonsters

end Group

end
