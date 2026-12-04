module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inert-Prime Jacobowitz–Shimura Polynomials and Root-Number Central Vanishing

At an odd rational prime $p$ that remains inert in an imaginary quadratic field $K / \mathbb{Q}$,
the local quadratic extension $K_p / \mathbb{Q}_p$ is unramified of norm index $2$, and the local
norm character is $(-1)^{\mathrm{ord}_p(\det B)}$. Following Jacobowitz (1962) and Shimura (1997,
CBMS Regional Conference Series in Mathematics, Vol. 93, Chapter 3, Theorem 13.6 and Chapter 5,
Section 19), a nondegenerate local Hermitian matrix $B$ over $\mathcal{O}_{K_p}$ admits a diagonal
Jordan normal form with nondecreasing integer valuations $0 \le b_0 \le b_1 \le \dots \le b_{r-1}$.
Compared with the split-prime Siegel polynomial, the inert-prime local Siegel polynomial substitutes
$-q$ for $q$ across successive Jordan strata, introducing alternating powers $(-q)^{i+1}$ that
reflect the local quadratic character.

This sign alternation produces three arithmetic phenomena absent at split primes:
1. **Alternating Euler telescoping**: in rank one, multiplication by the inert norm Euler factor
   $1 + q X$ telescopes $f_{\mathrm{inert}}^{(1)}(e, q, X) = \sum_{j=0}^{e} (-q X)^j$ to
   $1 - (-q X)^{e+1}$, and in rank $r$ the shifted Cauchy–Siegel Euler product telescopes
   $f_{\mathrm{inert}}(L, q, X)$ to $\prod_{i=0}^{r-1} (1 - ((-q)^{i+1} X)^{b_i + 1})$.
2. **Root-number central parity dichotomy and Kudla height derivative**: at the central symmetry
   point $x = q^{-1} \in \mathbb{Q}$ ($q \neq 0$), the rank-one polynomial evaluates to $0$ when
   $e = 2 m + 1$ is odd (local root number $-1$) and to $1$ when $e = 2 m$ is even (local root
   number $+1$). When $e = 2 m + 1$, the first derivative at $x = q^{-1}$ equals
   $-(m + 1) q \neq 0$, establishing simplicity of the forced central zero and exhibiting the
   local arithmetic intersection multiplicity factor of Kudla (1997).
3. **Signed functional equation and positivity failure**: under $u \mapsto q^{-2} u^{-1}$, the
   rank-one polynomial satisfies $(-q u)^e f_{\mathrm{inert}}^{(1)}(e, q, q^{-2} u^{-1}) =
   f_{\mathrm{inert}}^{(1)}(e, q, u)$. While even-valuation polynomials $f_{\mathrm{inert}}^{(1)}
   (2 m, q, x)$ remain strictly positive for every $x \in \mathbb{Q}$, odd-valuation polynomials
   cross zero at their unique rational root $x = q^{-1}$ and become strictly negative for
   $x > q^{-1}$ (for instance at $e = 1, q = 3, x = 1$, where the value is $-2 < 0$).

## Main definitions

* `UnitaryShimura.InertSiegelSeries.InertJordanLadder`: monotone nondecreasing valuation sequence
  $b : \mathrm{Fin}\,r \to \mathbb{N}$ of an inert local Hermitian Jordan decomposition.
* `UnitaryShimura.InertSiegelSeries.unimodularInertLadder`,
  `UnitaryShimura.InertSiegelSeries.anisotropicRankOneLadder`,
  `UnitaryShimura.InertSiegelSeries.rankTwoInertLadder`,
  `UnitaryShimura.InertSiegelSeries.klingenInertBoundary`,
  `UnitaryShimura.InertSiegelSeries.truncateInertLadder`,
  `UnitaryShimura.InertSiegelSeries.shiftInertLadder`: concrete ground producers and parabolic
  truncation/twist combinators on inert Jordan ladders.
* `UnitaryShimura.InertSiegelSeries.totalValuation`,
  `UnitaryShimura.InertSiegelSeries.weightedValuation`: determinant valuation $\sum_i b_i$
  (governing the $X$-degree) and weighted valuation $\sum_i (i + 1) b_i$ (governing the $(-q)$-power
  leading coefficient) of an inert Jordan ladder.
* `UnitaryShimura.InertSiegelSeries.inertEulerDenominator`: local Cauchy–Siegel Euler denominator
  $D_{\mathrm{inert}}(r, q, X) = \prod_{i=0}^{r-1} (1 - (-q)^i X) \in \mathbb{Z}[X]$.
* `UnitaryShimura.InertSiegelSeries.rankOneInertPoly`: rank-one inert local Siegel polynomial
  $f_{\mathrm{inert}}^{(1)}(e, q, X) = \sum_{j=0}^{e} (-q X)^j \in \mathbb{Z}[X]$.
* `UnitaryShimura.InertSiegelSeries.inertSiegelPoly`: rank-$r$ inert Jordan Siegel polynomial
  $f_{\mathrm{inert}}(L, q, X) = \prod_{i=0}^{r-1} \sum_{j=0}^{b_i} ((-q)^{i+1} X)^j$.

## Main results

* `UnitaryShimura.InertSiegelSeries.constantCoeff_inertSiegelPoly`,
  `UnitaryShimura.InertSiegelSeries.inertSiegelPoly_unimodular`: normalization at $X = 0$ and
  triviality on unimodular lattices.
* `UnitaryShimura.InertSiegelSeries.coeff_rankOneInertPoly`,
  `UnitaryShimura.InertSiegelSeries.natDegree_rankOneInertPoly`,
  `UnitaryShimura.InertSiegelSeries.natDegree_inertSiegelPoly`,
  `UnitaryShimura.InertSiegelSeries.leadingCoeff_inertSiegelPoly`: exact alternating coefficient
  formulas, exact polynomial degrees, and $(-q)$-power leading coefficients for $q \neq 0$.
* `UnitaryShimura.InertSiegelSeries.one_add_qX_mul_rankOneInertPoly`,
  `UnitaryShimura.InertSiegelSeries.inertEulerDenominator_succ_mul_inertSiegelPoly`: rank-one and
  higher-rank alternating Euler telescoping identities.
* `UnitaryShimura.InertSiegelSeries.eval_rankOneInertPoly_central_odd`,
  `UnitaryShimura.InertSiegelSeries.eval_rankOneInertPoly_central_even`,
  `UnitaryShimura.InertSiegelSeries.eval_derivative_rankOneInertPoly_central_odd`: central parity
  dichotomy at $x = q^{-1}$ and exact nonvanishing Kudla central derivative $-(m + 1) q$.
* `UnitaryShimura.InertSiegelSeries.rankOneInertPoly_signed_fe`: signed local functional equation
  under $u \mapsto q^{-2} u^{-1}$.
* `UnitaryShimura.InertSiegelSeries.eval_rankOneInertPoly_even_pos`,
  `UnitaryShimura.InertSiegelSeries.eval_rankOneInertPoly_odd_neg_of_inv_lt`,
  `UnitaryShimura.InertSiegelSeries.exists_inert_negative_eval`: global rational positivity for
  even $e$, exact sign trichotomy across $q^{-1}$ for odd $e$, and concrete negative witness.

## References

* R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. **84** (1962), 441–465.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics, Vol. 93, American Mathematical Society, 1997, Chapter 3 (§13.6) and Chapter 5 (§19).
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), 545–646.
-/

@[expose] public section

namespace UnitaryShimura.InertSiegelSeries

open Finset Polynomial

/-! ### Section 1: Inert Jordan Ladders, Ground Producers, and Parabolic Combinators -/

/-- An inert Jordan ladder of rank `r` records the monotone nondecreasing local valuation exponents
`0 ≤ b₀ ≤ b₁ ≤ ⋯ ≤ b_{r-1}` of a diagonalized Hermitian lattice over the unramified quadratic
integer ring at an inert prime (Jacobowitz 1962). -/
structure InertJordanLadder (r : ℕ) where
  /-- Nondecreasing sequence of local Jordan valuation exponents indexed by `Fin r`. -/
  steps : Fin r → ℕ
  /-- Monotonicity of the valuation profile `i ≤ j → steps i ≤ steps j`. -/
  monotone_steps : Monotone steps

/-- Two inert Jordan ladders of the same rank are equal iff their valuation profiles agree
pointwise. -/
theorem InertJordanLadder.ext {r : ℕ} {L₁ L₂ : InertJordanLadder r}
    (h : ∀ i : Fin r, L₁.steps i = L₂.steps i) :
    L₁ = L₂ := by
  cases L₁ with
  | mk s₁ m₁ =>
    cases L₂ with
    | mk s₂ m₂ =>
      have hs : s₁ = s₂ := funext h
      subst hs
      rfl

/-- Pointwise order monotonicity for an inert Jordan ladder `L`. -/
theorem InertJordanLadder.steps_le_of_le {r : ℕ} (L : InertJordanLadder r) {i j : Fin r}
    (hij : i ≤ j) :
    L.steps i ≤ L.steps j :=
  L.monotone_steps hij

/-- In positive rank `r + 1`, the initial valuation `L.steps 0` bounds every valuation step from
below, and the final valuation `L.steps (Fin.last r)` bounds every valuation step from above. -/
theorem InertJordanLadder.steps_zero_le_and_le_last {r : ℕ} (L : InertJordanLadder (r + 1))
    (i : Fin (r + 1)) :
    L.steps 0 ≤ L.steps i ∧ L.steps i ≤ L.steps (Fin.last r) := by
  refine ⟨?_, ?_⟩
  · exact L.monotone_steps (Fin.zero_le i)
  · exact L.monotone_steps (Fin.le_last i)

/-- The unimodular inert Jordan ladder `(0, …, 0)` of rank `r`, corresponding to a self-dual
Hermitian lattice at an unramified inert prime. -/
def unimodularInertLadder (r : ℕ) : InertJordanLadder r where
  steps := fun _ => 0
  monotone_steps := monotone_const

/-- Every step of `unimodularInertLadder r` vanishes. -/
@[scoped simp]
theorem unimodularInertLadder_steps (r : ℕ) (i : Fin r) :
    (unimodularInertLadder r).steps i = 0 :=
  rfl

/-- The rank-one inert Jordan ladder `(e)` with single valuation exponent `e : ℕ`, representing
a rank-one local Hermitian form of norm valuation `e`. -/
def anisotropicRankOneLadder (e : ℕ) : InertJordanLadder 1 where
  steps := fun _ => e
  monotone_steps := monotone_const

/-- Every index in `Fin 1` evaluates to `e` on `anisotropicRankOneLadder e`. -/
@[scoped simp]
theorem anisotropicRankOneLadder_steps (e : ℕ) (i : Fin 1) :
    (anisotropicRankOneLadder e).steps i = e :=
  rfl

/-- At valuation zero, `anisotropicRankOneLadder 0` coincides with `unimodularInertLadder 1`. -/
theorem anisotropicRankOneLadder_zero_eq_unimodular :
    anisotropicRankOneLadder 0 = unimodularInertLadder 1 := by
  apply InertJordanLadder.ext
  intro i
  rfl

/-- The rank-two inert Jordan ladder `![a, b]` associated to ordered exponents `a ≤ b`. -/
def rankTwoInertLadder (a b : ℕ) (hab : a ≤ b) : InertJordanLadder 2 where
  steps := ![a, b]
  monotone_steps := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact le_rfl
      · exact hab
    · fin_cases j
      · exfalso
        exact absurd hij (by decide)
      · exact le_rfl

/-- First valuation step `(rankTwoInertLadder a b hab).steps 0 = a`. -/
@[scoped simp]
theorem rankTwoInertLadder_steps_zero (a b : ℕ) (hab : a ≤ b) :
    (rankTwoInertLadder a b hab).steps 0 = a :=
  rfl

/-- Second valuation step `(rankTwoInertLadder a b hab).steps 1 = b`. -/
@[scoped simp]
theorem rankTwoInertLadder_steps_one (a b : ℕ) (hab : a ≤ b) :
    (rankTwoInertLadder a b hab).steps 1 = b :=
  rfl

/-- When both exponents vanish, `rankTwoInertLadder 0 0 (le_refl 0)` equals the unimodular
rank-two ladder. -/
theorem rankTwoInertLadder_zero_zero :
    rankTwoInertLadder 0 0 (le_refl 0) = unimodularInertLadder 2 := by
  apply InertJordanLadder.ext
  intro i
  fin_cases i
  · rfl
  · rfl

/-- The Klingen parabolic boundary ladder `(0, …, 0, m)` of rank `r + 1`, pairing a rank-`r`
unimodular Levi block with a single anisotropic cusp step `m` at `Fin.last r`. -/
def klingenInertBoundary (r m : ℕ) : InertJordanLadder (r + 1) where
  steps := Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) m
  monotone_steps := by
    intro i j
    refine Fin.lastCases ?_ ?_ j
    · refine Fin.lastCases ?_ ?_ i
      · intro _
        exact le_rfl
      · intro _ _
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Nat.zero_le m
    · intro j₀
      refine Fin.lastCases ?_ ?_ i
      · intro hij
        exfalso
        exact absurd (lt_of_le_of_lt hij (Fin.castSucc_lt_last j₀)) (lt_irrefl (Fin.last r))
      · intro _ _
        simp only [Fin.snoc_castSucc]
        exact le_rfl

/-- On the initial `r` coordinates `Fin.castSucc i`, `klingenInertBoundary r m` vanishes. -/
@[scoped simp]
theorem klingenInertBoundary_steps_castSucc (r m : ℕ) (i : Fin r) :
    (klingenInertBoundary r m).steps (Fin.castSucc i) = 0 := by
  change Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) m (Fin.castSucc i) = 0
  simp only [Fin.snoc_castSucc]

/-- On the final coordinate `Fin.last r`, `klingenInertBoundary r m` equals `m`. -/
@[scoped simp]
theorem klingenInertBoundary_steps_last (r m : ℕ) :
    (klingenInertBoundary r m).steps (Fin.last r) = m := by
  change Fin.snoc (α := fun _ => ℕ) (fun _ : Fin r => 0) m (Fin.last r) = m
  simp only [Fin.snoc_last]

/-- At `m = 0`, `klingenInertBoundary r 0` reduces to `unimodularInertLadder (r + 1)`. -/
theorem klingenInertBoundary_zero_right (r : ℕ) :
    klingenInertBoundary r 0 = unimodularInertLadder (r + 1) := by
  apply InertJordanLadder.ext
  intro i
  refine Fin.lastCases ?_ ?_ i
  · rw [klingenInertBoundary_steps_last, unimodularInertLadder_steps]
  · intro i₀
    rw [klingenInertBoundary_steps_castSucc, unimodularInertLadder_steps]

/-- At `r = 0`, `klingenInertBoundary 0 m` coincides with `anisotropicRankOneLadder m`. -/
theorem klingenInertBoundary_zero_left (m : ℕ) :
    klingenInertBoundary 0 m = anisotropicRankOneLadder m := by
  apply InertJordanLadder.ext
  intro i
  fin_cases i
  change (klingenInertBoundary 0 m).steps (Fin.last 0) = (anisotropicRankOneLadder m).steps 0
  rw [klingenInertBoundary_steps_last, anisotropicRankOneLadder_steps]

/-- At `r = 1`, `klingenInertBoundary 1 m` coincides with `rankTwoInertLadder 0 m (Nat.zero_le m)`.
-/
theorem klingenInertBoundary_one_left (m : ℕ) :
    klingenInertBoundary 1 m = rankTwoInertLadder 0 m (Nat.zero_le m) := by
  apply InertJordanLadder.ext
  intro i
  fin_cases i
  · change (klingenInertBoundary 1 m).steps (Fin.castSucc 0) =
      (rankTwoInertLadder 0 m (Nat.zero_le m)).steps 0
    rw [klingenInertBoundary_steps_castSucc, rankTwoInertLadder_steps_zero]
  · change (klingenInertBoundary 1 m).steps (Fin.last 1) =
      (rankTwoInertLadder 0 m (Nat.zero_le m)).steps 1
    rw [klingenInertBoundary_steps_last, rankTwoInertLadder_steps_one]

/-- Parabolic truncation of a rank-`(r + 1)` inert Jordan ladder to its leading `r` valuation
steps via `Fin.castSucc`. -/
def truncateInertLadder {r : ℕ} (L : InertJordanLadder (r + 1)) : InertJordanLadder r where
  steps := fun i => L.steps (Fin.castSucc i)
  monotone_steps := by
    intro i j hij
    exact L.monotone_steps (Fin.castSucc_le_castSucc_iff.mpr hij)

/-- Step evaluation for `truncateInertLadder`. -/
@[scoped simp]
theorem truncateInertLadder_steps {r : ℕ} (L : InertJordanLadder (r + 1)) (i : Fin r) :
    (truncateInertLadder L).steps i = L.steps (Fin.castSucc i) :=
  rfl

/-- Truncating `unimodularInertLadder (r + 1)` yields `unimodularInertLadder r`. -/
@[scoped simp]
theorem truncateInertLadder_unimodular (r : ℕ) :
    truncateInertLadder (unimodularInertLadder (r + 1)) = unimodularInertLadder r := by
  apply InertJordanLadder.ext
  intro i
  rfl

/-- Truncating `klingenInertBoundary r m` recovers the unimodular Levi block
`unimodularInertLadder r`. -/
@[scoped simp]
theorem truncateInertLadder_klingenInertBoundary (r m : ℕ) :
    truncateInertLadder (klingenInertBoundary r m) = unimodularInertLadder r := by
  apply InertJordanLadder.ext
  intro i
  rw [truncateInertLadder_steps, klingenInertBoundary_steps_castSucc, unimodularInertLadder_steps]

/-- Uniform valuation shift `b_i ↦ b_i + d` corresponding to scaling a Hermitian matrix `B` by
`p^d` at an inert prime `p`. -/
def shiftInertLadder {r : ℕ} (d : ℕ) (L : InertJordanLadder r) : InertJordanLadder r where
  steps := fun i => L.steps i + d
  monotone_steps := by
    intro i j hij
    exact Nat.add_le_add_right (L.monotone_steps hij) d

/-- Step evaluation for `shiftInertLadder`. -/
@[scoped simp]
theorem shiftInertLadder_steps {r : ℕ} (d : ℕ) (L : InertJordanLadder r) (i : Fin r) :
    (shiftInertLadder d L).steps i = L.steps i + d :=
  rfl

/-- Shifting by `0` acts as the identity on `InertJordanLadder r`. -/
@[scoped simp]
theorem shiftInertLadder_zero {r : ℕ} (L : InertJordanLadder r) :
    shiftInertLadder 0 L = L := by
  apply InertJordanLadder.ext
  intro i
  exact Nat.add_zero (L.steps i)

/-- Total determinant valuation `∑ i, b_i = ord_p(det B)` of an inert Jordan ladder `L`, which
equals the `X`-degree of `inertSiegelPoly L q` for `q ≠ 0` and whose parity determines the local
Hermitian root number `(-1)^(∑ i, b_i)`. -/
def totalValuation {r : ℕ} (L : InertJordanLadder r) : ℕ :=
  ∑ i : Fin r, L.steps i

/-- Total valuation of `unimodularInertLadder r` vanishes. -/
@[scoped simp]
theorem totalValuation_unimodular (r : ℕ) :
    totalValuation (unimodularInertLadder r) = 0 := by
  unfold totalValuation
  simp only [unimodularInertLadder_steps, sum_const_zero]

/-- Total valuation of `anisotropicRankOneLadder e` equals `e`. -/
@[scoped simp]
theorem totalValuation_anisotropicRankOne (e : ℕ) :
    totalValuation (anisotropicRankOneLadder e) = e := by
  unfold totalValuation
  rw [Fin.sum_univ_one, anisotropicRankOneLadder_steps]

/-- Total valuation of `rankTwoInertLadder a b hab` equals `a + b`. -/
@[scoped simp]
theorem totalValuation_rankTwo (a b : ℕ) (hab : a ≤ b) :
    totalValuation (rankTwoInertLadder a b hab) = a + b := by
  unfold totalValuation
  rw [Fin.sum_univ_two, rankTwoInertLadder_steps_zero, rankTwoInertLadder_steps_one]

/-- Total valuation decomposes along `truncateInertLadder` plus the final cusp exponent. -/
theorem totalValuation_succ_truncate {r : ℕ} (L : InertJordanLadder (r + 1)) :
    totalValuation L =
      totalValuation (truncateInertLadder L) + L.steps (Fin.last r) := by
  unfold totalValuation
  rw [Fin.sum_univ_castSucc]
  simp only [truncateInertLadder_steps]

/-- Total valuation of `klingenInertBoundary r m` equals the cusp exponent `m`. -/
@[scoped simp]
theorem totalValuation_klingenInertBoundary (r m : ℕ) :
    totalValuation (klingenInertBoundary r m) = m := by
  rw [totalValuation_succ_truncate, truncateInertLadder_klingenInertBoundary,
    totalValuation_unimodular, zero_add, klingenInertBoundary_steps_last]

/-- Uniformly shifting `L` by `d` adds `r * d` to `totalValuation L`. -/
theorem totalValuation_shiftInertLadder {r : ℕ} (d : ℕ) (L : InertJordanLadder r) :
    totalValuation (shiftInertLadder d L) = totalValuation L + r * d := by
  unfold totalValuation
  simp_rw [shiftInertLadder_steps]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Weighted Jordan valuation `∑ i : Fin r, (i + 1) * b_i`, which equals the `(-q)`-power exponent
in the leading coefficient of `inertSiegelPoly L q` for `q ≠ 0`. -/
def weightedValuation {r : ℕ} (L : InertJordanLadder r) : ℕ :=
  ∑ i : Fin r, (i.val + 1) * L.steps i

/-- Weighted valuation of `unimodularInertLadder r` vanishes. -/
@[scoped simp]
theorem weightedValuation_unimodular (r : ℕ) :
    weightedValuation (unimodularInertLadder r) = 0 := by
  unfold weightedValuation
  simp only [unimodularInertLadder_steps, mul_zero, sum_const_zero]

/-- Weighted valuation of `anisotropicRankOneLadder e` equals `e`. -/
@[scoped simp]
theorem weightedValuation_anisotropicRankOne (e : ℕ) :
    weightedValuation (anisotropicRankOneLadder e) = e := by
  unfold weightedValuation
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, one_mul, anisotropicRankOneLadder_steps]

/-- Weighted valuation of `rankTwoInertLadder a b hab` equals `a + 2 * b`. -/
@[scoped simp]
theorem weightedValuation_rankTwo (a b : ℕ) (hab : a ≤ b) :
    weightedValuation (rankTwoInertLadder a b hab) = a + 2 * b := by
  unfold weightedValuation
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, one_mul, rankTwoInertLadder_steps_zero,
    Fin.val_one, rankTwoInertLadder_steps_one]

/-- Weighted valuation of a rank-`(r + 1)` ladder decomposes via `truncateInertLadder` plus
`(r + 1) * L.steps (Fin.last r)`. -/
theorem weightedValuation_succ_truncate {r : ℕ} (L : InertJordanLadder (r + 1)) :
    weightedValuation L =
      weightedValuation (truncateInertLadder L) + (r + 1) * L.steps (Fin.last r) := by
  unfold weightedValuation
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, truncateInertLadder_steps, Fin.val_last]

/-- Weighted valuation of `klingenInertBoundary r m` equals `(r + 1) * m`. -/
@[scoped simp]
theorem weightedValuation_klingenInertBoundary (r m : ℕ) :
    weightedValuation (klingenInertBoundary r m) = (r + 1) * m := by
  rw [weightedValuation_succ_truncate, truncateInertLadder_klingenInertBoundary,
    weightedValuation_unimodular, zero_add, klingenInertBoundary_steps_last]

/-! ### Section 2: Inert Cauchy–Siegel Euler Denominator -/

/-- The inert-prime local Cauchy–Siegel Euler denominator
`D_inert(r, q, X) = ∏_{i = 0}^{r - 1} (1 - (-q)^i X) ∈ ℤ[X]` (Shimura 1997, §19), alternating
between standard Euler factors `1 - q^{2k} X` at even indices and twisted norm Euler factors
`1 + q^{2k+1} X` at odd indices. -/
noncomputable def inertEulerDenominator (r : ℕ) (q : ℤ) : Polynomial ℤ :=
  ∏ i : Fin r, (1 - Polynomial.C ((-q) ^ i.val) * Polynomial.X)

/-- In rank zero, `inertEulerDenominator 0 q = 1`. -/
@[scoped simp]
theorem inertEulerDenominator_zero (q : ℤ) :
    inertEulerDenominator 0 q = 1 := by
  unfold inertEulerDenominator
  exact Fin.prod_univ_zero _

/-- In rank one, `inertEulerDenominator 1 q = 1 - X`. -/
theorem inertEulerDenominator_one (q : ℤ) :
    inertEulerDenominator 1 q = 1 - Polynomial.X := by
  unfold inertEulerDenominator
  rw [Fin.prod_univ_one]
  simp only [Fin.val_zero, pow_zero, map_one, one_mul]

/-- In rank two, `inertEulerDenominator 2 q = (1 - X) * (1 + C q * X)`. -/
theorem inertEulerDenominator_two (q : ℤ) :
    inertEulerDenominator 2 q = (1 - Polynomial.X) * (1 + Polynomial.C q * Polynomial.X) := by
  unfold inertEulerDenominator
  rw [Fin.prod_univ_two]
  simp only [Fin.val_zero, pow_zero, map_one, one_mul, Fin.val_one, pow_one, map_neg, neg_mul]
  ring

/-- Right-step recursion peeling off the final factor `1 - (-q)^r X` from
`inertEulerDenominator (r + 1) q`. -/
theorem inertEulerDenominator_succ_castSucc (r : ℕ) (q : ℤ) :
    inertEulerDenominator (r + 1) q =
      inertEulerDenominator r q * (1 - Polynomial.C ((-q) ^ r) * Polynomial.X) := by
  unfold inertEulerDenominator
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- Left-step recursion separating the leading `(1 - X)` factor from the shifted Euler product
`∏_{i = 0}^{r - 1} (1 - (-q)^{i+1} X)`. -/
theorem inertEulerDenominator_succ_succ (r : ℕ) (q : ℤ) :
    inertEulerDenominator (r + 1) q =
      (1 - Polynomial.X) *
        ∏ i : Fin r, (1 - Polynomial.C ((-q) ^ (i.val + 1)) * Polynomial.X) := by
  unfold inertEulerDenominator
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, map_one, one_mul, Fin.val_succ]

/-- The constant coefficient of `inertEulerDenominator r q` equals `1` for all `r` and `q`. -/
@[scoped simp]
theorem constantCoeff_inertEulerDenominator (r : ℕ) (q : ℤ) :
    Polynomial.constantCoeff (inertEulerDenominator r q) = 1 := by
  unfold inertEulerDenominator
  rw [map_prod]
  apply prod_eq_one
  intro i _
  simp only [map_sub, map_one, map_mul, constantCoeff_apply, coeff_X_zero, mul_zero, sub_zero]

/-- `inertEulerDenominator r q` is never the zero polynomial. -/
theorem inertEulerDenominator_ne_zero (r : ℕ) (q : ℤ) :
    inertEulerDenominator r q ≠ 0 := by
  intro hzero
  have h1 : Polynomial.constantCoeff (inertEulerDenominator r q) = 1 :=
    constantCoeff_inertEulerDenominator r q
  rw [hzero, map_zero] at h1
  exact zero_ne_one h1

/-- Helper: degree of a linear Euler factor `1 - C a * X` equals `1` whenever `a ≠ 0`. -/
private lemma natDegree_one_sub_C_mul_X {a : ℤ} (ha : a ≠ 0) :
    natDegree (1 - Polynomial.C a * Polynomial.X) = 1 := by
  have hdeg_mul : natDegree (Polynomial.C a * Polynomial.X) = 1 := by
    rw [natDegree_C_mul ha, natDegree_X]
  have hrew : (1 : Polynomial ℤ) - Polynomial.C a * Polynomial.X =
      -(Polynomial.C a * Polynomial.X) + 1 := by
    ring
  rw [hrew]
  have hlt : natDegree (1 : Polynomial ℤ) < natDegree (-(Polynomial.C a * Polynomial.X)) := by
    rw [natDegree_neg, hdeg_mul, natDegree_one]
    exact Nat.zero_lt_one
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_neg, hdeg_mul]

/-- Helper: a linear Euler factor `1 - C a * X` is always nonzero in `ℤ[X]`. -/
private lemma one_sub_C_mul_X_ne_zero (a : ℤ) :
    (1 : Polynomial ℤ) - Polynomial.C a * Polynomial.X ≠ 0 := by
  intro h
  have hc : Polynomial.constantCoeff ((1 : Polynomial ℤ) - Polynomial.C a * Polynomial.X) = 0 := by
    rw [h, map_zero]
  simp only [map_sub, map_one, map_mul, constantCoeff_apply, coeff_X_zero, mul_zero, sub_zero] at hc
  exact one_ne_zero hc

/-- For `q ≠ 0`, `inertEulerDenominator r q` has exact polynomial degree `r`. -/
theorem natDegree_inertEulerDenominator (r : ℕ) {q : ℤ} (hq : q ≠ 0) :
    natDegree (inertEulerDenominator r q) = r := by
  unfold inertEulerDenominator
  have hne : ∀ i ∈ (univ : Finset (Fin r)),
      (1 : Polynomial ℤ) - Polynomial.C ((-q) ^ i.val) * Polynomial.X ≠ 0 := by
    intro i _
    exact one_sub_C_mul_X_ne_zero ((-q) ^ i.val)
  rw [natDegree_prod univ _ hne]
  have hdeg : ∀ i : Fin r,
      natDegree ((1 : Polynomial ℤ) - Polynomial.C ((-q) ^ i.val) * Polynomial.X) = 1 := by
    intro i
    apply natDegree_one_sub_C_mul_X
    exact pow_ne_zero i.val (neg_ne_zero.mpr hq)
  simp_rw [hdeg]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### Section 3: Rank-One Inert Siegel Polynomial, Sign Duality, Coefficients, and Degree -/

/-- The rank-one inert local Siegel polynomial
`f_inert^(1)(e, q, X) = ∑_{j = 0}^e (-q X)^j ∈ ℤ[X]` associated to a rank-one Hermitian lattice
of norm valuation `e` at an inert prime of base residue cardinality `q` (Shimura 1997, §13.6). -/
noncomputable def rankOneInertPoly (e : ℕ) (q : ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (e + 1), (Polynomial.C (-q) * Polynomial.X) ^ j

/-- At valuation `e = 0`, `rankOneInertPoly 0 q = 1`. -/
@[scoped simp]
theorem rankOneInertPoly_zero_left (q : ℤ) :
    rankOneInertPoly 0 q = 1 := by
  unfold rankOneInertPoly
  rw [sum_range_one, pow_zero]

/-- At `q = 0`, `rankOneInertPoly e 0 = 1` for every `e : ℕ`. -/
@[scoped simp]
theorem rankOneInertPoly_zero_right (e : ℕ) :
    rankOneInertPoly e 0 = 1 := by
  induction e with
  | zero =>
    exact rankOneInertPoly_zero_left 0
  | succ k ih =>
    unfold rankOneInertPoly at ih ⊢
    rw [sum_range_succ, ih]
    simp only [neg_zero, map_zero, zero_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, add_zero]

/-- At valuation `e = 1`, `rankOneInertPoly 1 q = 1 - C q * X`. -/
theorem rankOneInertPoly_one_left (q : ℤ) :
    rankOneInertPoly 1 q = 1 - Polynomial.C q * Polynomial.X := by
  unfold rankOneInertPoly
  rw [sum_range_succ, sum_range_one, pow_zero, pow_one, map_neg, neg_mul]
  ring

/-- Top-term recurrence `f_inert^(1)(e + 1, q, X) = f_inert^(1)(e, q, X) + (-q X)^{e + 1}`. -/
theorem rankOneInertPoly_succ (e : ℕ) (q : ℤ) :
    rankOneInertPoly (e + 1) q =
      rankOneInertPoly e q + (Polynomial.C (-q) * Polynomial.X) ^ (e + 1) := by
  unfold rankOneInertPoly
  exact sum_range_succ (fun j => (Polynomial.C (-q) * Polynomial.X) ^ j) (e + 1)

/-- Horner recurrence `f_inert^(1)(e + 1, q, X) = 1 + (-q X) f_inert^(1)(e, q, X)`. -/
theorem rankOneInertPoly_succ_horner (e : ℕ) (q : ℤ) :
    rankOneInertPoly (e + 1) q =
      1 + (Polynomial.C (-q) * Polynomial.X) * rankOneInertPoly e q := by
  unfold rankOneInertPoly
  rw [sum_range_succ', pow_zero, mul_sum]
  have hpow : ∀ j : ℕ,
      (Polynomial.C (-q) * Polynomial.X) * (Polynomial.C (-q) * Polynomial.X) ^ j =
        (Polynomial.C (-q) * Polynomial.X) ^ (j + 1) := by
    intro j
    rw [← pow_succ']
  simp_rw [hpow]
  exact add_comm _ 1

/-- Double-negation involutivity of `rankOneInertPoly` in the base parameter `q`. -/
theorem rankOneInertPoly_neg_neg (e : ℕ) (q : ℤ) :
    rankOneInertPoly e (-(-q)) = rankOneInertPoly e q := by
  rw [neg_neg]

/-- Sign-duality bridge (`q ↦ -q`): negating `q` converts `rankOneInertPoly` into the positive
split-type geometric polynomial `∑_{j = 0}^e (q X)^j`. -/
theorem rankOneInertPoly_neg_right (e : ℕ) (q : ℤ) :
    rankOneInertPoly e (-q) =
      ∑ j ∈ Finset.range (e + 1), (Polynomial.C q * Polynomial.X) ^ j := by
  unfold rankOneInertPoly
  rw [neg_neg]

/-- Helper: evaluating an integer constant polynomial `C a` in `ℚ` yields `(a : ℚ)`. -/
private lemma aeval_C_int (x : ℚ) (a : ℤ) :
    Polynomial.aeval x (Polynomial.C a) = (a : ℚ) := by
  rw [eq_intCast, map_intCast]

/-- Evaluating `rankOneInertPoly e q` at `-x` agrees with evaluating the sign-dual polynomial
`rankOneInertPoly e (-q)` at `x`. -/
theorem aeval_rankOneInertPoly_neg_arg (e : ℕ) (q : ℤ) (x : ℚ) :
    Polynomial.aeval (-x) (rankOneInertPoly e q) =
      Polynomial.aeval x (rankOneInertPoly e (-q)) := by
  unfold rankOneInertPoly
  simp only [map_sum, map_pow, map_mul, aeval_C_int, Int.cast_neg, aeval_X,
    neg_neg, mul_neg, neg_mul]

/-- Constant coefficient normalization `f_inert^(1)(e, q, 0) = 1`. -/
@[scoped simp]
theorem constantCoeff_rankOneInertPoly (e : ℕ) (q : ℤ) :
    Polynomial.constantCoeff (rankOneInertPoly e q) = 1 := by
  induction e with
  | zero =>
    rw [rankOneInertPoly_zero_left, map_one]
  | succ k ih =>
    rw [rankOneInertPoly_succ, map_add, ih, map_pow, map_mul]
    simp only [constantCoeff_apply, coeff_X_zero, mul_zero,
      zero_pow (Nat.succ_ne_zero k), add_zero]

/-- `rankOneInertPoly e q` is unconditionally nonzero in `ℤ[X]` for all `e` and `q`. -/
theorem rankOneInertPoly_ne_zero (e : ℕ) (q : ℤ) :
    rankOneInertPoly e q ≠ 0 := by
  intro hzero
  have hc : Polynomial.constantCoeff (rankOneInertPoly e q) = 1 :=
    constantCoeff_rankOneInertPoly e q
  rw [hzero, map_zero] at hc
  exact zero_ne_one hc

/-- Helper: rewriting `(C a * X)^j` as `C (a^j) * X^j`. -/
private lemma C_mul_X_pow (a : ℤ) (j : ℕ) :
    (Polynomial.C a * Polynomial.X) ^ j = Polynomial.C (a ^ j) * Polynomial.X ^ j := by
  rw [mul_pow, ← map_pow]

/-- Exact coefficient formula for `rankOneInertPoly e q`: the `j`-th coefficient equals `(-q)^j`
for `j ≤ e` and `0` for `j > e`. -/
theorem coeff_rankOneInertPoly (e j : ℕ) (q : ℤ) :
    (rankOneInertPoly e q).coeff j = if j ≤ e then (-q) ^ j else 0 := by
  unfold rankOneInertPoly
  simp_rw [C_mul_X_pow (-q), finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  have hterm : ∀ i : ℕ,
      (-q) ^ i * (if j = i then (1 : ℤ) else 0) = if i = j then (-q) ^ j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hji, hij, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  rw [sum_ite_eq']
  simp only [mem_range, Nat.lt_succ_iff]

/-- Below or at the valuation bound `j ≤ e`, the `j`-th coefficient of `rankOneInertPoly e q`
equals `(-q)^j`. -/
theorem coeff_rankOneInertPoly_of_le {e j : ℕ} (hj : j ≤ e) (q : ℤ) :
    (rankOneInertPoly e q).coeff j = (-q) ^ j := by
  rw [coeff_rankOneInertPoly, ite_eq_left hj]

/-- Strictly above the valuation bound `e < j`, the `j`-th coefficient of `rankOneInertPoly e q`
vanishes. -/
theorem coeff_rankOneInertPoly_of_lt {e j : ℕ} (hj : e < j) (q : ℤ) :
    (rankOneInertPoly e q).coeff j = 0 := by
  rw [coeff_rankOneInertPoly, ite_eq_right (not_le_of_gt hj)]

/-- Degree upper bound `natDegree (rankOneInertPoly e q) ≤ e`, valid for all `q : ℤ`. -/
theorem natDegree_rankOneInertPoly_le (e : ℕ) (q : ℤ) :
    natDegree (rankOneInertPoly e q) ≤ e := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact coeff_rankOneInertPoly_of_lt hN q

/-- For `q ≠ 0`, `rankOneInertPoly e q` has exact polynomial degree `e`. -/
theorem natDegree_rankOneInertPoly (e : ℕ) {q : ℤ} (hq : q ≠ 0) :
    natDegree (rankOneInertPoly e q) = e := by
  apply le_antisymm
  · exact natDegree_rankOneInertPoly_le e q
  · apply le_natDegree_of_ne_zero
    rw [coeff_rankOneInertPoly_of_le le_rfl]
    exact pow_ne_zero e (neg_ne_zero.mpr hq)

/-- Leading coefficient of `rankOneInertPoly e q` for `q ≠ 0` equals `(-q)^e`. -/
theorem leadingCoeff_rankOneInertPoly (e : ℕ) {q : ℤ} (hq : q ≠ 0) :
    leadingCoeff (rankOneInertPoly e q) = (-q) ^ e := by
  rw [leadingCoeff, natDegree_rankOneInertPoly e hq, coeff_rankOneInertPoly_of_le le_rfl]

/-! ### Section 4: Rank-`r` Inert Siegel Polynomial, Factorization, and Euler Telescoping -/

/-- The rank-`r` inert local Jordan Siegel polynomial
`f_inert(L, q, X) = ∏_{i = 0}^{r - 1} ∑_{j = 0}^{b_i} ((-q)^{i + 1} X)^j ∈ ℤ[X]` associated to an
inert Jordan ladder `L` (Jacobowitz 1962, Shimura 1997, Theorem 13.6 and §19). -/
noncomputable def inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) : Polynomial ℤ :=
  ∏ i : Fin r, ∑ j ∈ Finset.range (L.steps i + 1),
    (Polynomial.C ((-q) ^ (i.val + 1)) * Polynomial.X) ^ j

/-- Helper: algebraic sign shift `-(q * (-q)^k) = (-q)^(k + 1)`. -/
private lemma neg_mul_neg_pow (q : ℤ) (k : ℕ) :
    -(q * (-q) ^ k) = (-q) ^ (k + 1) := by
  rw [pow_succ]
  ring

/-- Factorization of `inertSiegelPoly L q` into shifted rank-one inert Siegel polynomials
`∏_{i = 0}^{r - 1} f_inert^(1)(b_i, q (-q)^i, X)`. -/
theorem inertSiegelPoly_eq_prod_rankOneInertPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    inertSiegelPoly L q =
      ∏ i : Fin r, rankOneInertPoly (L.steps i) (q * (-q) ^ i.val) := by
  unfold inertSiegelPoly rankOneInertPoly
  apply prod_congr rfl
  intro i _
  rw [neg_mul_neg_pow]

/-- In rank zero, `inertSiegelPoly L q = 1`. -/
@[scoped simp]
theorem inertSiegelPoly_rank_zero (L : InertJordanLadder 0) (q : ℤ) :
    inertSiegelPoly L q = 1 := by
  unfold inertSiegelPoly
  exact Fin.prod_univ_zero _

/-- Constant coefficient normalization `f_inert(L, q, 0) = 1` for every rank `r`, ladder `L`,
and integer `q`. -/
@[scoped simp]
theorem constantCoeff_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    Polynomial.constantCoeff (inertSiegelPoly L q) = 1 := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, map_prod]
  apply prod_eq_one
  intro i _
  exact constantCoeff_rankOneInertPoly (L.steps i) (q * (-q) ^ i.val)

/-- Evaluating `inertSiegelPoly L q` at `X = 0` yields `1`. -/
@[scoped simp]
theorem aeval_zero_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    Polynomial.aeval (0 : ℚ) (inertSiegelPoly L q) = 1 := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, map_prod]
  apply prod_eq_one
  intro i _
  unfold rankOneInertPoly
  rw [sum_range_succ', pow_zero]
  simp only [map_add, map_sum, map_pow, map_mul, aeval_X, mul_zero,
    zero_pow (Nat.succ_ne_zero _), sum_const_zero, zero_add, map_one]

/-- `inertSiegelPoly L q` is unconditionally nonzero in `ℤ[X]`. -/
theorem inertSiegelPoly_ne_zero {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    inertSiegelPoly L q ≠ 0 := by
  intro hzero
  have hc : Polynomial.constantCoeff (inertSiegelPoly L q) = 1 :=
    constantCoeff_inertSiegelPoly L q
  rw [hzero, map_zero] at hc
  exact zero_ne_one hc

/-- Unimodular triviality `f_inert(0, q, X) = 1`: on a self-dual unimodular Hermitian lattice at an
inert prime, the local Jordan Siegel polynomial equals `1` identically. -/
@[scoped simp]
theorem inertSiegelPoly_unimodular (r : ℕ) (q : ℤ) :
    inertSiegelPoly (unimodularInertLadder r) q = 1 := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly]
  apply prod_eq_one
  intro i _
  rw [unimodularInertLadder_steps, rankOneInertPoly_zero_left]

/-- On `anisotropicRankOneLadder e`, the rank-one `inertSiegelPoly` agrees identically with
`rankOneInertPoly e q`. -/
@[scoped simp]
theorem inertSiegelPoly_anisotropicRankOne (e : ℕ) (q : ℤ) :
    inertSiegelPoly (anisotropicRankOneLadder e) q = rankOneInertPoly e q := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, Fin.prod_univ_one]
  simp only [anisotropicRankOneLadder_steps, Fin.val_zero, pow_zero, mul_one]

/-- On `rankTwoInertLadder a b hab`, `inertSiegelPoly` factors into the alternating first block
`rankOneInertPoly a q` times the positive-coefficient second block `rankOneInertPoly b (-q^2)`. -/
theorem inertSiegelPoly_rankTwo (a b : ℕ) (hab : a ≤ b) (q : ℤ) :
    inertSiegelPoly (rankTwoInertLadder a b hab) q =
      rankOneInertPoly a q * rankOneInertPoly b (-q ^ 2) := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, Fin.prod_univ_two]
  simp only [rankTwoInertLadder_steps_zero, Fin.val_zero, pow_zero, mul_one,
    rankTwoInertLadder_steps_one, Fin.val_one, pow_one]
  have hsq : q * -q = -q ^ 2 := by
    ring
  rw [hsq]

/-- Parabolic inductive decomposition of `inertSiegelPoly` along `truncateInertLadder`. -/
theorem inertSiegelPoly_succ_truncate {r : ℕ} (L : InertJordanLadder (r + 1)) (q : ℤ) :
    inertSiegelPoly L q =
      inertSiegelPoly (truncateInertLadder L) q *
        rankOneInertPoly (L.steps (Fin.last r)) (q * (-q) ^ r) := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, inertSiegelPoly_eq_prod_rankOneInertPoly,
    Fin.prod_univ_castSucc]
  simp only [truncateInertLadder_steps, Fin.val_castSucc, Fin.val_last]

/-- Klingen parabolic collapse: on `klingenInertBoundary r m`, the rank-`(r + 1)` inert Siegel
polynomial reduces to the single cusp factor `rankOneInertPoly m (q * (-q)^r)`. -/
theorem inertSiegelPoly_klingenInertBoundary (r m : ℕ) (q : ℤ) :
    inertSiegelPoly (klingenInertBoundary r m) q =
      rankOneInertPoly m (q * (-q) ^ r) := by
  rw [inertSiegelPoly_succ_truncate, truncateInertLadder_klingenInertBoundary,
    inertSiegelPoly_unimodular, one_mul, klingenInertBoundary_steps_last]

/-- Alternating Euler telescoping in rank one: multiplying `rankOneInertPoly e q` by the inert norm
Euler factor `1 + q X` yields `1 - (-q X)^{e + 1}`. -/
theorem one_add_qX_mul_rankOneInertPoly (e : ℕ) (q : ℤ) :
    (1 + Polynomial.C q * Polynomial.X) * rankOneInertPoly e q =
      1 - (Polynomial.C (-q) * Polynomial.X) ^ (e + 1) := by
  unfold rankOneInertPoly
  have hfac : (1 : Polynomial ℤ) + Polynomial.C q * Polynomial.X =
      1 - Polynomial.C (-q) * Polynomial.X := by
    rw [map_neg, neg_mul]
    ring
  rw [hfac, mul_comm]
  exact geom_sum_mul_neg (Polynomial.C (-q) * Polynomial.X) (e + 1)

/-- Higher-rank shifted Euler telescoping: multiplying `inertSiegelPoly L q` by the shifted inert
Euler product `∏_{i = 0}^{r - 1} (1 - (-q)^{i + 1} X)` telescopes every Jordan block simultaneously
to `∏_{i = 0}^{r - 1} (1 - ((-q)^{i + 1} X)^{b_i + 1})`. -/
theorem prod_eulerShift_mul_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    (∏ i : Fin r, (1 - Polynomial.C ((-q) ^ (i.val + 1)) * Polynomial.X)) *
        inertSiegelPoly L q =
      ∏ i : Fin r,
        (1 - (Polynomial.C ((-q) ^ (i.val + 1)) * Polynomial.X) ^ (L.steps i + 1)) := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hsub : (1 : Polynomial ℤ) - Polynomial.C ((-q) ^ (i.val + 1)) * Polynomial.X =
      1 + Polynomial.C (q * (-q) ^ i.val) * Polynomial.X := by
    rw [← neg_mul_neg_pow, map_neg, neg_mul]
    ring
  rw [hsub, one_add_qX_mul_rankOneInertPoly, neg_mul_neg_pow]

/-- Full Cauchy–Siegel denominator telescoping: multiplying `inertEulerDenominator (r + 1) q` by
`inertSiegelPoly L q` produces `(1 - X) * ∏_{i = 0}^{r - 1} (1 - ((-q)^{i + 1} X)^{b_i + 1})`. -/
theorem inertEulerDenominator_succ_mul_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    inertEulerDenominator (r + 1) q * inertSiegelPoly L q =
      (1 - Polynomial.X) *
        ∏ i : Fin r,
          (1 - (Polynomial.C ((-q) ^ (i.val + 1)) * Polynomial.X) ^ (L.steps i + 1)) := by
  rw [inertEulerDenominator_succ_succ, mul_assoc, prod_eulerShift_mul_inertSiegelPoly]

/-- Unconditional upper bound `natDegree (inertSiegelPoly L q) ≤ totalValuation L`. -/
theorem natDegree_inertSiegelPoly_le {r : ℕ} (L : InertJordanLadder r) (q : ℤ) :
    natDegree (inertSiegelPoly L q) ≤ totalValuation L := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly]
  apply le_trans (natDegree_prod_le univ _)
  unfold totalValuation
  apply sum_le_sum
  intro i _
  exact natDegree_rankOneInertPoly_le (L.steps i) (q * (-q) ^ i.val)

/-- For `q ≠ 0`, the polynomial `X`-degree of `inertSiegelPoly L q` equals `totalValuation L`. -/
theorem natDegree_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) {q : ℤ} (hq : q ≠ 0) :
    natDegree (inertSiegelPoly L q) = totalValuation L := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly]
  have hne : ∀ i ∈ (univ : Finset (Fin r)),
      rankOneInertPoly (L.steps i) (q * (-q) ^ i.val) ≠ 0 := by
    intro i _
    exact rankOneInertPoly_ne_zero (L.steps i) (q * (-q) ^ i.val)
  rw [natDegree_prod univ _ hne]
  unfold totalValuation
  apply sum_congr rfl
  intro i _
  have hqi : q * (-q) ^ i.val ≠ 0 :=
    mul_ne_zero hq (pow_ne_zero i.val (neg_ne_zero.mpr hq))
  exact natDegree_rankOneInertPoly (L.steps i) hqi

/-- Under `shiftInertLadder d L`, the polynomial degree of `inertSiegelPoly` increases by `r * d`
for `q ≠ 0`. -/
theorem natDegree_inertSiegelPoly_shift {r : ℕ} (d : ℕ) (L : InertJordanLadder r) {q : ℤ}
    (hq : q ≠ 0) :
    natDegree (inertSiegelPoly (shiftInertLadder d L) q) = totalValuation L + r * d := by
  rw [natDegree_inertSiegelPoly (shiftInertLadder d L) hq, totalValuation_shiftInertLadder]

/-- For `q ≠ 0`, the leading coefficient of `inertSiegelPoly L q` equals
`(-q) ^ (weightedValuation L)`. -/
theorem leadingCoeff_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) {q : ℤ} (hq : q ≠ 0) :
    leadingCoeff (inertSiegelPoly L q) = (-q) ^ weightedValuation L := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, leadingCoeff_prod]
  have hterm : ∀ i : Fin r,
      leadingCoeff (rankOneInertPoly (L.steps i) (q * (-q) ^ i.val)) =
        (-q) ^ ((i.val + 1) * L.steps i) := by
    intro i
    have hqi : q * (-q) ^ i.val ≠ 0 :=
      mul_ne_zero hq (pow_ne_zero i.val (neg_ne_zero.mpr hq))
    rw [leadingCoeff_rankOneInertPoly (L.steps i) hqi, neg_mul_neg_pow, ← pow_mul]
  simp_rw [hterm]
  rw [prod_pow_eq_pow_sum]
  rfl

/-! ### Section 5: Root-Number Central Parity Dichotomy and Kudla Central Derivative -/

/-- Explicit rational evaluation formula
`f_inert^(1)(e, q, x) = ∑_{j = 0}^e (-q x)^j` for `x : ℚ`. -/
theorem aeval_rankOneInertPoly (e : ℕ) (q : ℤ) (x : ℚ) :
    Polynomial.aeval x (rankOneInertPoly e q) =
      ∑ j ∈ Finset.range (e + 1), (-(q : ℚ) * x) ^ j := by
  unfold rankOneInertPoly
  simp only [map_sum, map_pow, map_mul, aeval_C_int, Int.cast_neg, aeval_X]

/-- Rational evaluation of the alternating Euler telescoping identity:
`(1 + q x) f_inert^(1)(e, q, x) = 1 - (-q x)^{e + 1}`. -/
theorem one_add_mul_aeval_rankOneInertPoly (e : ℕ) (q : ℤ) (x : ℚ) :
    (1 + (q : ℚ) * x) * Polynomial.aeval x (rankOneInertPoly e q) =
      1 - (-(q : ℚ) * x) ^ (e + 1) := by
  have hcongr := congrArg (Polynomial.aeval x) (one_add_qX_mul_rankOneInertPoly e q)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, aeval_C_int,
    Int.cast_neg, aeval_X] at hcongr
  exact hcongr

/-- Helper: at the central symmetry point `x = q⁻¹` for `q ≠ 0`, `-(q : ℚ) * (q : ℚ)⁻¹ = -1`. -/
private lemma neg_cast_mul_inv {q : ℤ} (hq : q ≠ 0) :
    -(q : ℚ) * (q : ℚ)⁻¹ = -1 := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [neg_mul, mul_inv_cancel₀ hqQ]

/-- Helper: at `x = q⁻¹` for `q ≠ 0`, the inert norm factor `1 + q x` evaluates to `2`. -/
private lemma one_add_cast_mul_inv {q : ℤ} (hq : q ≠ 0) :
    1 + (q : ℚ) * (q : ℚ)⁻¹ = 2 := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [mul_inv_cancel₀ hqQ]
  norm_num

/-- Unified closed form at the central point `x = q⁻¹` (`q ≠ 0`):
`f_inert^(1)(e, q, q⁻¹) = (1 - (-1)^{e + 1}) / 2`. -/
theorem eval_rankOneInertPoly_central (e : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly e q) =
      (1 - (-1 : ℚ) ^ (e + 1)) / 2 := by
  have htel := one_add_mul_aeval_rankOneInertPoly e q ((q : ℚ)⁻¹)
  rw [one_add_cast_mul_inv hq, neg_cast_mul_inv hq] at htel
  linarith

/-- Root-number forced central zero (odd valuation `e = 2 m + 1`, local root number `-1`):
for every `m : ℕ` and `q ≠ 0`, `f_inert^(1)(2 m + 1, q, q⁻¹) = 0`. -/
theorem eval_rankOneInertPoly_central_odd (m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly (2 * m + 1) q) = 0 := by
  rw [eval_rankOneInertPoly_central (2 * m + 1) hq]
  have heven : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
  rw [heven.neg_one_pow]
  norm_num

/-- Root-number central nonvanishing (even valuation `e = 2 m`, local root number `+1`):
for every `m : ℕ` and `q ≠ 0`, `f_inert^(1)(2 m, q, q⁻¹) = 1`. -/
theorem eval_rankOneInertPoly_central_even (m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly (2 * m) q) = 1 := by
  rw [eval_rankOneInertPoly_central (2 * m) hq]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [hodd.neg_one_pow]
  norm_num

/-- Exact parity criterion for central vanishing at `x = q⁻¹` (`q ≠ 0`):
`f_inert^(1)(e, q, q⁻¹) = 0` holds if and only if `e` is odd. -/
theorem eval_rankOneInertPoly_central_eq_zero_iff (e : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly e q) = 0 ↔ Odd e := by
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by
      ring
    rw [h2m, eval_rankOneInertPoly_central_even m hq]
    refine ⟨fun h10 => absurd h10 one_ne_zero, ?_⟩
    intro hodd
    have hev : Even (2 * m) := ⟨m, by ring⟩
    exact absurd hodd (Nat.not_odd_iff_even.mpr hev)
  · refine ⟨fun _ => ⟨m, rfl⟩, ?_⟩
    intro _
    exact eval_rankOneInertPoly_central_odd m hq

/-- Exact parity criterion for central unit normalization at `x = q⁻¹` (`q ≠ 0`):
`f_inert^(1)(e, q, q⁻¹) = 1` holds if and only if `e` is even. -/
theorem eval_rankOneInertPoly_central_eq_one_iff (e : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly e q) = 1 ↔ Even e := by
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by
      ring
    rw [h2m, eval_rankOneInertPoly_central_even m hq]
    exact ⟨fun _ => ⟨m, by ring⟩, fun _ => rfl⟩
  · rw [eval_rankOneInertPoly_central_odd m hq]
    refine ⟨fun h01 => absurd h01 zero_ne_one, ?_⟩
    intro hev
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    exact absurd hodd (Nat.not_odd_iff_even.mpr hev)

/-- Differentiated alternating telescoping identity in `ℤ[X]`: applying `Polynomial.derivative`
to `(1 + q X) f_inert^(1)(e, q, X) = 1 - (-q X)^{e + 1}` relates `f'` to `f` and `X^e`. -/
theorem derivative_telescoped_rankOneInertPoly (e : ℕ) (q : ℤ) :
    Polynomial.C q * rankOneInertPoly e q +
        (1 + Polynomial.C q * Polynomial.X) * Polynomial.derivative (rankOneInertPoly e q) =
      -Polynomial.C ((-q) ^ (e + 1) * (e + 1 : ℤ)) * Polynomial.X ^ e := by
  have hdiff := congrArg Polynomial.derivative (one_add_qX_mul_rankOneInertPoly e q)
  rw [C_mul_X_pow (-q) (e + 1)] at hdiff
  rw [derivative_mul, derivative_add, derivative_one, derivative_C_mul_X, zero_add] at hdiff
  rw [derivative_sub, derivative_one, zero_sub, derivative_C_mul] at hdiff
  have hdx : Polynomial.derivative (Polynomial.X ^ (e + 1) : Polynomial ℤ) =
      Polynomial.C (e + 1 : ℤ) * Polynomial.X ^ e := by
    rw [derivative_X_pow]
    push_cast
    rfl
  rw [hdx, ← mul_assoc, ← map_mul, ← neg_mul] at hdiff
  exact hdiff

/-- Kudla's central arithmetic intersection derivative at an odd valuation `e = 2 m + 1`:
at the central zero `x = q⁻¹` (`q ≠ 0`), the first derivative of `rankOneInertPoly (2 * m + 1) q`
evaluates to `-((m + 1) * q)`. -/
theorem eval_derivative_rankOneInertPoly_central_odd (m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (Polynomial.derivative (rankOneInertPoly (2 * m + 1) q)) =
      -((m + 1 : ℚ) * (q : ℚ)) := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hd := congrArg (Polynomial.aeval ((q : ℚ)⁻¹))
    (derivative_telescoped_rankOneInertPoly (2 * m + 1) q)
  simp only [map_add, map_mul, map_neg, map_pow, map_one, aeval_C_int, aeval_X] at hd
  push_cast at hd
  rw [eval_rankOneInertPoly_central_odd m hq, mul_zero, zero_add,
    one_add_cast_mul_inv hq] at hd
  have hpow_even : (-(q : ℚ)) ^ (2 * m + 1 + 1) = (q : ℚ) * (q : ℚ) ^ (2 * m + 1) := by
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
    rw [hev.neg_pow, pow_succ']
  have hcancel : (q : ℚ) ^ (2 * m + 1) * ((q : ℚ)⁻¹) ^ (2 * m + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hqQ, one_pow]
  rw [hpow_even] at hd
  have hrhs : -((q : ℚ) * (q : ℚ) ^ (2 * m + 1) * (2 * (m : ℚ) + 1 + 1)) *
      ((q : ℚ)⁻¹) ^ (2 * m + 1) =
      -((2 * (m : ℚ) + 2) * (q : ℚ) * ((q : ℚ) ^ (2 * m + 1) * ((q : ℚ)⁻¹) ^ (2 * m + 1))) := by
    ring
  rw [hrhs, hcancel, mul_one] at hd
  linarith

/-- Simplicity of the forced central zero: for `q ≠ 0`, the central first derivative of
`rankOneInertPoly (2 * m + 1) q` at `x = q⁻¹` never vanishes. -/
theorem eval_derivative_rankOneInertPoly_central_odd_ne_zero (m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (Polynomial.derivative (rankOneInertPoly (2 * m + 1) q)) ≠ 0 := by
  rw [eval_derivative_rankOneInertPoly_central_odd m hq, neg_ne_zero]
  apply mul_ne_zero
  · positivity
  · exact Int.cast_ne_zero.mpr hq

/-- Even-valuation central derivative: at `x = q⁻¹` (`q ≠ 0`), the first derivative of
`rankOneInertPoly (2 * m) q` evaluates to `m * q`. -/
theorem eval_derivative_rankOneInertPoly_central_even (m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (Polynomial.derivative (rankOneInertPoly (2 * m) q)) =
      (m : ℚ) * (q : ℚ) := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hd := congrArg (Polynomial.aeval ((q : ℚ)⁻¹))
    (derivative_telescoped_rankOneInertPoly (2 * m) q)
  simp only [map_add, map_mul, map_neg, map_pow, map_one, aeval_C_int, aeval_X] at hd
  push_cast at hd
  rw [eval_rankOneInertPoly_central_even m hq, mul_one,
    one_add_cast_mul_inv hq] at hd
  have hpow_odd : (-(q : ℚ)) ^ (2 * m + 1) = -((q : ℚ) * (q : ℚ) ^ (2 * m)) := by
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [hodd.neg_pow, pow_succ']
  have hcancel : (q : ℚ) ^ (2 * m) * ((q : ℚ)⁻¹) ^ (2 * m) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hqQ, one_pow]
  rw [hpow_odd] at hd
  have hrhs : -(-((q : ℚ) * (q : ℚ) ^ (2 * m)) * (2 * (m : ℚ) + 1)) * ((q : ℚ)⁻¹) ^ (2 * m) =
      (2 * (m : ℚ) + 1) * (q : ℚ) * ((q : ℚ) ^ (2 * m) * ((q : ℚ)⁻¹) ^ (2 * m)) := by
    ring
  rw [hrhs, hcancel, mul_one] at hd
  linarith

/-! ### Section 6: Signed Local Functional Equation and Higher-Rank Central Vanishing -/

/-- Signed local functional equation for `rankOneInertPoly` (Shimura 1997, §13.6 & §19):
for all `e : ℕ` and nonzero `q : ℤ`, `u : ℚ`,
`(-q u)^e * f_inert^(1)(e, q, (q^2 u)⁻¹) = f_inert^(1)(e, q, u)`. -/
theorem rankOneInertPoly_signed_fe (e : ℕ) {q : ℤ} {u : ℚ} (hq : q ≠ 0) (hu : u ≠ 0) :
    (-(q : ℚ) * u) ^ e *
        Polynomial.aeval (((q : ℚ) ^ 2 * u)⁻¹) (rankOneInertPoly e q) =
      Polynomial.aeval u (rankOneInertPoly e q) := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hq2u : (q : ℚ) ^ 2 * u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hqQ) hu
  have hprod_one : (-(q : ℚ) * u) * (-(q : ℚ) * ((q : ℚ) ^ 2 * u)⁻¹) = 1 := by
    have hrew : (-(q : ℚ) * u) * (-(q : ℚ) * ((q : ℚ) ^ 2 * u)⁻¹) =
        ((q : ℚ) ^ 2 * u) * ((q : ℚ) ^ 2 * u)⁻¹ := by
      ring
    rw [hrew, mul_inv_cancel₀ hq2u]
  induction e with
  | zero =>
    rw [rankOneInertPoly_zero_left, pow_zero, one_mul, map_one, map_one]
  | succ k ih =>
    nth_rw 1 [rankOneInertPoly_succ k q]
    rw [map_add, map_pow, map_mul, aeval_C_int, Int.cast_neg, aeval_X]
    rw [mul_add, pow_succ', mul_assoc, ih]
    rw [← pow_succ', ← mul_pow, hprod_one, one_pow]
    rw [rankOneInertPoly_succ_horner k q]
    simp only [map_add, map_one, map_mul, aeval_C_int, Int.cast_neg, aeval_X]
    ring

/-- Specializing `rankOneInertPoly_signed_fe` to `u = q⁻¹` recovers the local root-number
eigenvalue identity `(-1)^e * f_inert^(1)(e, q, q⁻¹) = f_inert^(1)(e, q, q⁻¹)`. -/
theorem rankOneInertPoly_central_root_eigenvalue (e : ℕ) {q : ℤ} (hq : q ≠ 0) :
    (-1 : ℚ) ^ e * Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly e q) =
      Polynomial.aeval ((q : ℚ)⁻¹) (rankOneInertPoly e q) := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hu : (q : ℚ)⁻¹ ≠ 0 := inv_ne_zero hqQ
  have hfe := rankOneInertPoly_signed_fe e hq hu
  have hinv_sq : ((q : ℚ) ^ 2 * (q : ℚ)⁻¹)⁻¹ = (q : ℚ)⁻¹ := by
    have h1 : (q : ℚ) ^ 2 * (q : ℚ)⁻¹ = (q : ℚ) := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hqQ, mul_one]
    rw [h1]
  rw [neg_cast_mul_inv hq, hinv_sq] at hfe
  exact hfe

/-- Rational evaluation of `inertSiegelPoly L q` factors across its `r` shifted rank-one blocks. -/
theorem aeval_inertSiegelPoly {r : ℕ} (L : InertJordanLadder r) (q : ℤ) (x : ℚ) :
    Polynomial.aeval x (inertSiegelPoly L q) =
      ∏ i : Fin r, Polynomial.aeval x (rankOneInertPoly (L.steps i) (q * (-q) ^ i.val)) := by
  rw [inertSiegelPoly_eq_prod_rankOneInertPoly, map_prod]

/-- Higher-rank forced central vanishing: in rank `r + 1`, if the minimal Jordan valuation step
`L.steps 0` is odd and `q ≠ 0`, then `inertSiegelPoly L q` vanishes at `x = q⁻¹`. -/
theorem eval_inertSiegelPoly_central_zero_of_odd_first {r : ℕ} (L : InertJordanLadder (r + 1))
    {q : ℤ} (hq : q ≠ 0) (hodd : Odd (L.steps 0)) :
    Polynomial.aeval ((q : ℚ)⁻¹) (inertSiegelPoly L q) = 0 := by
  rw [aeval_inertSiegelPoly, Fin.prod_univ_succ]
  rcases hodd with ⟨m, hm⟩
  simp only [Fin.val_zero, pow_zero, mul_one]
  rw [hm, eval_rankOneInertPoly_central_odd m hq, zero_mul]

/-- In rank two (`L = ![2 m + 1, b]`), odd minimal valuation forces central vanishing
`f_inert(![2 m + 1, b], q, q⁻¹) = 0` regardless of the parity of `b`. -/
theorem eval_inertSiegelPoly_rankTwo_central_odd (m b : ℕ) (hmb : 2 * m + 1 ≤ b) {q : ℤ}
    (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (inertSiegelPoly (rankTwoInertLadder (2 * m + 1) b hmb) q) =
      0 := by
  apply eval_inertSiegelPoly_central_zero_of_odd_first (rankTwoInertLadder (2 * m + 1) b hmb) hq
  rw [rankTwoInertLadder_steps_zero]
  exact ⟨m, rfl⟩

/-- In rank two (`L = ![2 m, b]`), even minimal valuation evaluates at `x = q⁻¹` (`q ≠ 0`) to the
classical geometric divisor sum `∑_{j = 0}^b q^j`. -/
theorem eval_inertSiegelPoly_rankTwo_central_even (m b : ℕ) (hmb : 2 * m ≤ b) {q : ℤ}
    (hq : q ≠ 0) :
    Polynomial.aeval ((q : ℚ)⁻¹) (inertSiegelPoly (rankTwoInertLadder (2 * m) b hmb) q) =
      ∑ j ∈ Finset.range (b + 1), (q : ℚ) ^ j := by
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [inertSiegelPoly_rankTwo, map_mul, eval_rankOneInertPoly_central_even m hq, one_mul,
    aeval_rankOneInertPoly]
  apply sum_congr rfl
  intro j _
  have hbase : -((-q ^ 2 : ℤ) : ℚ) * (q : ℚ)⁻¹ = (q : ℚ) := by
    push_cast
    rw [neg_neg, sq, mul_assoc, mul_inv_cancel₀ hqQ, mul_one]
  rw [hbase]

/-- Klingen boundary central vanishing at even Levi rank `r = 2 k`: for an odd cusp exponent
`2 m + 1` and `q ≠ 0`, `inertSiegelPoly (klingenInertBoundary (2 * k) (2 * m + 1)) q` vanishes at
`x = (q^{2k + 1})⁻¹`. -/
theorem eval_klingenInertBoundary_even_rank_odd_cusp (k m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval (((q : ℚ) ^ (2 * k + 1))⁻¹)
        (inertSiegelPoly (klingenInertBoundary (2 * k) (2 * m + 1)) q) =
      0 := by
  rw [inertSiegelPoly_klingenInertBoundary]
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hpow : q * (-q) ^ (2 * k) = q ^ (2 * k + 1) := by
    rw [hev.neg_pow, pow_succ']
  rw [hpow]
  have hqpow : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hq
  have hcast : (((q ^ (2 * k + 1) : ℤ) : ℚ))⁻¹ = ((q : ℚ) ^ (2 * k + 1))⁻¹ := by
    push_cast
    rfl
  rw [← hcast]
  exact eval_rankOneInertPoly_central_odd m hqpow

/-- Klingen boundary central normalization at even Levi rank `r = 2 k`: for an even cusp exponent
`2 m` and `q ≠ 0`, `inertSiegelPoly (klingenInertBoundary (2 * k) (2 * m)) q` evaluates to `1` at
`x = (q^{2k + 1})⁻¹`. -/
theorem eval_klingenInertBoundary_even_rank_even_cusp (k m : ℕ) {q : ℤ} (hq : q ≠ 0) :
    Polynomial.aeval (((q : ℚ) ^ (2 * k + 1))⁻¹)
        (inertSiegelPoly (klingenInertBoundary (2 * k) (2 * m)) q) =
      1 := by
  rw [inertSiegelPoly_klingenInertBoundary]
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hpow : q * (-q) ^ (2 * k) = q ^ (2 * k + 1) := by
    rw [hev.neg_pow, pow_succ']
  rw [hpow]
  have hqpow : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hq
  have hcast : (((q ^ (2 * k + 1) : ℤ) : ℚ))⁻¹ = ((q : ℚ) ^ (2 * k + 1))⁻¹ := by
    push_cast
    rfl
  rw [← hcast]
  exact eval_rankOneInertPoly_central_even m hqpow

/-! ### Section 7: Global Even Positivity, Odd Sign Trichotomy, and Positivity Failure -/

/-- Helper: every even-degree geometric sum `∑_{j = 0}^{2 m} u^j` is strictly positive on `ℚ`. -/
private lemma geom_sum_even_pos (m : ℕ) (u : ℚ) :
    0 < ∑ j ∈ Finset.range (2 * m + 1), u ^ j := by
  rcases lt_trichotomy u 1 with hu_lt | rfl | hu_gt
  · have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hpow_lt : u ^ (2 * m + 1) < 1 := by
      have hmono := hodd.strictMono_pow (R := ℚ) hu_lt
      simpa only [one_pow] using hmono
    have hrhs_pos : 0 < 1 - u ^ (2 * m + 1) := sub_pos.mpr hpow_lt
    have htel : (∑ j ∈ Finset.range (2 * m + 1), u ^ j) * (1 - u) = 1 - u ^ (2 * m + 1) :=
      geom_sum_mul_neg u (2 * m + 1)
    rw [← htel] at hrhs_pos
    exact pos_of_mul_pos_left hrhs_pos h1u.le
  · simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    positivity
  · have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt
    rw [sum_range_succ', pow_zero]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range (2 * m), u ^ (k + 1) := by
      apply sum_nonneg
      intro k _
      exact (pow_pos hu_pos (k + 1)).le
    linarith

/-- Even-valuation global rational positivity: for every `m : ℕ`, `q : ℤ`, and `x : ℚ`,
`f_inert^(1)(2 m, q, x) > 0`. -/
theorem eval_rankOneInertPoly_even_pos (m : ℕ) (q : ℤ) (x : ℚ) :
    0 < Polynomial.aeval x (rankOneInertPoly (2 * m) q) := by
  rw [aeval_rankOneInertPoly]
  exact geom_sum_even_pos m (-(q : ℚ) * x)

/-- Even-valuation inert Siegel polynomials have no rational zeros anywhere on `ℚ`. -/
theorem eval_rankOneInertPoly_even_ne_zero (m : ℕ) (q : ℤ) (x : ℚ) :
    Polynomial.aeval x (rankOneInertPoly (2 * m) q) ≠ 0 :=
  (eval_rankOneInertPoly_even_pos m q x).ne'

/-- Higher-rank global positivity for even Jordan ladders: if every step `L.steps i` of an inert
Jordan ladder `L` is even (for instance after ramified quadratic base change), then
`f_inert(L, q, x) > 0` for all `q : ℤ` and all `x : ℚ`. -/
theorem eval_inertSiegelPoly_pos_of_even_steps {r : ℕ} (L : InertJordanLadder r)
    (heven : ∀ i : Fin r, Even (L.steps i)) (q : ℤ) (x : ℚ) :
    0 < Polynomial.aeval x (inertSiegelPoly L q) := by
  rw [aeval_inertSiegelPoly]
  apply prod_pos
  intro i _
  rcases heven i with ⟨m, hm⟩
  have h2m : m + m = 2 * m := by
    ring
  rw [hm, h2m]
  exact eval_rankOneInertPoly_even_pos m (q * (-q) ^ i.val) x

/-- Odd-valuation strict positivity below the central point: for `0 < q` and `x < q⁻¹`,
`f_inert^(1)(2 m + 1, q, x) > 0`. -/
theorem eval_rankOneInertPoly_odd_pos_of_lt_inv (m : ℕ) {q : ℤ} {x : ℚ} (hq : 0 < q)
    (hx : x < (q : ℚ)⁻¹) :
    0 < Polynomial.aeval x (rankOneInertPoly (2 * m + 1) q) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Int.cast_pos.mpr hq
  have hqx_lt : (q : ℚ) * x < 1 := by
    have hmul := mul_lt_mul_of_pos_left hx hqQ
    rw [mul_inv_cancel₀ hqQ.ne'] at hmul
    exact hmul
  set u : ℚ := -(q : ℚ) * x
  have hu_gt_neg_one : -1 < u := by
    change -1 < -(q : ℚ) * x
    linarith
  rw [aeval_rankOneInertPoly]
  change 0 < ∑ j ∈ Finset.range (2 * m + 1 + 1), u ^ j
  rcases lt_trichotomy u 1 with hu_lt_one | hu_eq_one | hu_gt_one
  · have h1u : 0 < 1 - u := sub_pos.mpr hu_lt_one
    have habs : |u| < 1 := abs_lt.mpr ⟨hu_gt_neg_one, hu_lt_one⟩
    have hpow_lt : u ^ (2 * m + 2) < 1 := by
      have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
      have h1 : |u| ^ (2 * m + 2) < 1 ^ (2 * m + 2) :=
        pow_lt_pow_left₀ habs (abs_nonneg u) (by omega)
      rw [hev.pow_abs, one_pow] at h1
      exact h1
    have hrhs_pos : 0 < 1 - u ^ (2 * m + 2) := sub_pos.mpr hpow_lt
    have htel : (∑ j ∈ Finset.range (2 * m + 2), u ^ j) * (1 - u) = 1 - u ^ (2 * m + 2) :=
      geom_sum_mul_neg u (2 * m + 2)
    rw [← htel] at hrhs_pos
    exact pos_of_mul_pos_left hrhs_pos h1u.le
  · rw [hu_eq_one]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    positivity
  · have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt_one
    rw [sum_range_succ', pow_zero]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range (2 * m + 1), u ^ (k + 1) := by
      apply sum_nonneg
      intro k _
      exact (pow_pos hu_pos (k + 1)).le
    linarith

/-- Odd-valuation strict negativity above the central point: for `0 < q` and `q⁻¹ < x`,
`f_inert^(1)(2 m + 1, q, x) < 0`. -/
theorem eval_rankOneInertPoly_odd_neg_of_inv_lt (m : ℕ) {q : ℤ} {x : ℚ} (hq : 0 < q)
    (hx : (q : ℚ)⁻¹ < x) :
    Polynomial.aeval x (rankOneInertPoly (2 * m + 1) q) < 0 := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Int.cast_pos.mpr hq
  have hqx_gt : 1 < (q : ℚ) * x := by
    have hmul := mul_lt_mul_of_pos_left hx hqQ
    rw [mul_inv_cancel₀ hqQ.ne'] at hmul
    exact hmul
  have h1qx_pos : 0 < 1 + (q : ℚ) * x := by
    linarith
  have hpow_gt : 1 < (-(q : ℚ) * x) ^ (2 * m + 2) := by
    have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    have hneg : -(q : ℚ) * x = -((q : ℚ) * x) := by
      ring
    rw [hneg, hev.neg_pow]
    have h1 : (1 : ℚ) ^ (2 * m + 2) < ((q : ℚ) * x) ^ (2 * m + 2) :=
      pow_lt_pow_left₀ hqx_gt zero_le_one (by omega)
    simpa only [one_pow] using h1
  have hrhs_neg : 1 - (-(q : ℚ) * x) ^ (2 * m + 2) < 0 := sub_neg.mpr hpow_gt
  have htel := one_add_mul_aeval_rankOneInertPoly (2 * m + 1) q x
  rw [← htel] at hrhs_neg
  by_contra hnot_neg
  have hnonneg : 0 ≤ (1 + (q : ℚ) * x) * Polynomial.aeval x (rankOneInertPoly (2 * m + 1) q) :=
    mul_nonneg h1qx_pos.le (not_lt.mp hnot_neg)
  linarith

/-- Uniqueness of the rational zero of `rankOneInertPoly (2 * m + 1) q` for `0 < q`:
`f_inert^(1)(2 m + 1, q, x) = 0` holds if and only if `x = q⁻¹`. -/
theorem eval_rankOneInertPoly_odd_eq_zero_iff (m : ℕ) {q : ℤ} {x : ℚ} (hq : 0 < q) :
    Polynomial.aeval x (rankOneInertPoly (2 * m + 1) q) = 0 ↔ x = (q : ℚ)⁻¹ := by
  refine ⟨?_, ?_⟩
  · intro hzero
    rcases lt_trichotomy x ((q : ℚ)⁻¹) with hlt | rfl | hgt
    · exfalso
      exact (eval_rankOneInertPoly_odd_pos_of_lt_inv m hq hlt).ne' hzero
    · rfl
    · exfalso
      exact (eval_rankOneInertPoly_odd_neg_of_inv_lt m hq hgt).ne hzero
  · rintro rfl
    exact eval_rankOneInertPoly_central_odd m hq.ne'

/-- Explicit evaluation witness `f_inert^(1)(1, 3, 1) = -2`. -/
theorem eval_rankOneInertPoly_one_three_one :
    Polynomial.aeval (1 : ℚ) (rankOneInertPoly 1 3) = -2 := by
  rw [rankOneInertPoly_one_left]
  simp only [map_sub, map_one, map_mul, aeval_C_int, Int.cast_ofNat, aeval_X]
  norm_num

/-- Failure of naive positivity on positive rational arguments at inert primes: there exist an
integer `q ≥ 2` and a positive rational argument `x > 0` (explicitly `q = 3, x = 1`) such that
`f_inert^(1)(1, q, x) < 0`. -/
theorem exists_inert_negative_eval :
    ∃ (q : ℤ) (x : ℚ),
      2 ≤ q ∧ 0 < x ∧ Polynomial.aeval x (rankOneInertPoly 1 q) < 0 := by
  refine ⟨3, 1, ?_, ?_, ?_⟩
  · decide
  · exact zero_lt_one
  · rw [eval_rankOneInertPoly_one_three_one]
    norm_num

end UnitaryShimura.InertSiegelSeries
