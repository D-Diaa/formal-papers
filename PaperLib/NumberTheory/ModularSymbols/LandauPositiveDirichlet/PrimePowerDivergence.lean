module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.EReal.Inv
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Universal Newton Power-Sum Coercivity and Prime-Power Dirichlet Divergence

Establishes the universal quantitative lower bound for shifted cubic Newton power sums on
`ℂ × ℂ`, proves sharpness of degree three via primitive cube roots of unity on the unit
determinant-one Satake torus, and combines Euler prime-reciprocal divergence off arbitrary finite
sets with unique prime-power factorization to derive prime-first-power and prime-cube divergence
criteria and abscissa-of-convergence lower bounds for nonnegative Dirichlet series.

## Mathematical overview

1. **Shifted Newton power sums and weighted energies**: For any pair `(α, β) ∈ ℂ × ℂ` and
   exponent `m ∈ ℕ`, we study `shiftedPowerSum α β m = 1 + α ^ m + β ^ m` together with the
   quadratic and cubic weighted Newton energies
   `quadraticNewtonEnergy α β = ‖1 + α + β‖ ^ 2 + ‖1 + α ^ 2 + β ^ 2‖ ^ 2 / 2` and
   `cubicNewtonEnergy α β = ‖1 + α + β‖ ^ 2 + ‖1 + α ^ 2 + β ^ 2‖ ^ 2 / 2 +
   ‖1 + α ^ 3 + β ^ 3‖ ^ 2 / 3`.
2. **Exact cubic symmetric identity and universal coercivity**: Eliminating the elementary
   symmetric polynomials of `(1, α, β)` via the root-at-one relation `(1 - 1)(1 - α)(1 - β) = 0`
   yields the polynomial identity
   `2 * w + u ^ 3 - 3 * u ^ 2 - 3 * u * v + 6 * u + 3 * v = 6`
   for `u = 1 + α + β`, `v = 1 + α ^ 2 + β ^ 2`, `w = 1 + α ^ 3 + β ^ 3`. Consequently `u`, `v`,
   `w` never vanish simultaneously, and across all `(α, β) ∈ ℂ × ℂ` (with no restriction on
   `‖α‖`, `‖β‖`, or `α * β`) one has `(1 / 32 : ℝ) ≤ cubicNewtonEnergy α β`.
3. **Sharpness of degree three**: Evaluating at the conjugate primitive cube roots of unity
   `primitiveCubeRoot = (-1 + I * √3) / 2` and `conjPrimitiveCubeRoot = (-1 - I * √3) / 2` shows
   `‖primitiveCubeRoot‖ = ‖conjPrimitiveCubeRoot‖ = 1`,
   `primitiveCubeRoot * conjPrimitiveCubeRoot = 1`, and simultaneous vanishing of the first two
   shifted power sums (`shiftedPowerSum = 0` for `m = 1, 2`), whereas `m = 3` yields `3`. Thus
   degree `3` is the minimal universal degree even on the compact unit Satake locus.
4. **Euler prime-reciprocal divergence and abscissa lower bounds**: Removing any finite set
   `S : Finset ℕ` of primes preserves divergence of `∑_p p⁻¹`. Combined with injectivity of
   `(p, k) ↦ p ^ (k + 1)` across disjoint prime-power fibres, any nonnegative sequence
   `c : ℕ → ℂ` (`0 ≤ c`) satisfying `κ ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re` (`κ > 0`)
   for `p ∉ S` diverges at `s = 1 / 3` and satisfies `(1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv c`
   (sharply attained by `primeCubeIndicator`), while first-power lower bounds force divergence at
   `s = 1` and `(1 : EReal) ≤ LSeries.abscissaOfAbsConv c`.

## Main declarations

* Shifted power sums & Newton energies:
  `ModularSymbols.LandauDirichlet.PrimeDivergence.shiftedPowerSum`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.quadraticNewtonEnergy`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.cubicNewtonEnergy`.
* Cubic Newton identity & universal coercivity:
  `ModularSymbols.LandauDirichlet.PrimeDivergence.shiftedPowerSum_cubic_identity`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_shiftedPowerSum_simultaneous_zero`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.six_le_norm_shiftedPowerSum_cubic`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.three_halves_lt_norm_shiftedPowerSum_three`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.one_div_thirty_two_le_cubicNewtonEnergy`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.one_div_sixteen_le_sum_norm_shiftedPowerSum_sq`.
* Primitive cube roots & minimal degree sharpness:
  `ModularSymbols.LandauDirichlet.PrimeDivergence.primitiveCubeRoot`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.conjPrimitiveCubeRoot`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.mul_eq_one_and_shiftedPowerSum_one_eq_zero_iff`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_exists_pos_lower_bound_quadraticNewtonEnergy`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_exists_pos_lower_bound_unit_quadratic`.
* Cofinite prime-reciprocal divergence & disjoint prime-power fibres:
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_summable_prime_inv_off_finset`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_summable_prime_const_mul_inv_off_finset`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.summable_prime_rpow_off_finset_iff`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_summable_prime_inv_not_dvd`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.prime_pow_eq_prime_pow_iff`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.primePowerFibreMap`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.injective_primePowerFibreMap`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.tsum_prime_cubic_fibre_le`.
* Dirichlet divergence criteria & abscissa lower bounds:
  `ModularSymbols.LandauDirichlet.PrimeDivergence.le_abscissaOfAbsConv_of_not_LSeriesSummable`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_LSeriesSummable_one_of_prime_re_le`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.one_le_abscissaOfAbsConv_of_prime_re_le`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.not_LSeriesSummable_one_third_of_prime_cube`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.one_third_le_abscissaOfAbsConv_of_prime_cube`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.one_third_le_abscissaOfAbsConv_of_newton_energy`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.primeCubeIndicator`,
  `ModularSymbols.LandauDirichlet.PrimeDivergence.abscissaOfAbsConv_primeCubeIndicator`.

## References

* E. Landau (1909), *Handbuch der Lehre von der Verteilung der Primzahlen*, B. G. Teubner,
  Leipzig, Vol. 1, Book 1.
* H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics,
  Vol. 17, American Mathematical Society, Chapters 5 and 13.
* G. Tenenbaum (1995), *Introduction to Analytic and Probabilistic Number Theory*, Cambridge
  Studies in Advanced Mathematics, Vol. 46, Cambridge University Press, Chapter I.
-/

@[expose] public section

open Complex Filter Finset Set
open scoped ComplexOrder Topology

namespace ModularSymbols.LandauDirichlet.PrimeDivergence

/-!
### 1. Shifted Newton power sums and weighted Newton energies
-/

/-- The `m`-th shifted Newton power sum `1 + α ^ m + β ^ m` associated to a pair `(α, β) ∈ ℂ × ℂ`,
representing the trace of the `m`-th power of `diag(1, α, β)`. -/
def shiftedPowerSum (α β : ℂ) (m : ℕ) : ℂ :=
  1 + α ^ m + β ^ m

lemma shiftedPowerSum_def (α β : ℂ) (m : ℕ) :
    shiftedPowerSum α β m = 1 + α ^ m + β ^ m :=
  rfl

@[simp]
lemma shiftedPowerSum_zero (α β : ℂ) :
    shiftedPowerSum α β 0 = 3 := by
  rw [shiftedPowerSum_def, pow_zero, pow_zero]
  norm_num

@[simp]
lemma shiftedPowerSum_one (α β : ℂ) :
    shiftedPowerSum α β 1 = 1 + α + β := by
  rw [shiftedPowerSum_def, pow_one, pow_one]

lemma shiftedPowerSum_two (α β : ℂ) :
    shiftedPowerSum α β 2 = 1 + α ^ 2 + β ^ 2 :=
  rfl

lemma shiftedPowerSum_three (α β : ℂ) :
    shiftedPowerSum α β 3 = 1 + α ^ 3 + β ^ 3 :=
  rfl

/-- Symmetry of `shiftedPowerSum` under exchanging the two parameters `α` and `β`. -/
lemma shiftedPowerSum_comm (α β : ℂ) (m : ℕ) :
    shiftedPowerSum α β m = shiftedPowerSum β α m := by
  simp only [shiftedPowerSum_def]
  ring

/-- Compatibility of `shiftedPowerSum` with complex conjugation. -/
lemma shiftedPowerSum_conj (α β : ℂ) (m : ℕ) :
    starRingEnd ℂ (shiftedPowerSum α β m) =
      shiftedPowerSum (starRingEnd ℂ α) (starRingEnd ℂ β) m := by
  simp only [shiftedPowerSum_def, map_add, map_one, map_pow]

@[simp]
lemma shiftedPowerSum_zero_zero_succ (m : ℕ) :
    shiftedPowerSum 0 0 (m + 1) = 1 := by
  simp only [shiftedPowerSum_def, zero_pow (Nat.succ_ne_zero m), add_zero]

@[simp]
lemma shiftedPowerSum_one_one (m : ℕ) :
    shiftedPowerSum 1 1 m = 3 := by
  rw [shiftedPowerSum_def, one_pow]
  norm_num

lemma shiftedPowerSum_zero_neg_one_one :
    shiftedPowerSum 0 (-1) 1 = 0 := by
  rw [shiftedPowerSum_one]
  ring

@[simp]
lemma shiftedPowerSum_zero_neg_one_two :
    shiftedPowerSum 0 (-1) 2 = 2 := by
  rw [shiftedPowerSum_two]
  ring

@[simp]
lemma shiftedPowerSum_zero_neg_one_three :
    shiftedPowerSum 0 (-1) 3 = 0 := by
  rw [shiftedPowerSum_three]
  ring

/-- Triangle-inequality upper bound on the `m`-th shifted power sum. -/
lemma norm_shiftedPowerSum_le (α β : ℂ) (m : ℕ) :
    ‖shiftedPowerSum α β m‖ ≤ 1 + ‖α‖ ^ m + ‖β‖ ^ m := by
  rw [shiftedPowerSum_def]
  calc
    ‖(1 : ℂ) + α ^ m + β ^ m‖ ≤ ‖(1 : ℂ) + α ^ m‖ + ‖β ^ m‖ := norm_add_le _ _
    _ ≤ ‖(1 : ℂ)‖ + ‖α ^ m‖ + ‖β ^ m‖ := by
      gcongr
      exact norm_add_le _ _
    _ = 1 + ‖α‖ ^ m + ‖β‖ ^ m := by rw [norm_one, norm_pow, norm_pow]

/-- The degree-two weighted logarithmic Newton energy
`‖1 + α + β‖ ^ 2 + ‖1 + α ^ 2 + β ^ 2‖ ^ 2 / 2` on `ℂ × ℂ`. -/
noncomputable def quadraticNewtonEnergy (α β : ℂ) : ℝ :=
  ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 / 2

lemma quadraticNewtonEnergy_def (α β : ℂ) :
    quadraticNewtonEnergy α β =
      ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 / 2 :=
  rfl

/-- Symmetry of `quadraticNewtonEnergy` in `(α, β)`. -/
lemma quadraticNewtonEnergy_comm (α β : ℂ) :
    quadraticNewtonEnergy α β = quadraticNewtonEnergy β α := by
  rw [quadraticNewtonEnergy_def, quadraticNewtonEnergy_def, shiftedPowerSum_comm α β 1,
    shiftedPowerSum_comm α β 2]

/-- Invariance of `quadraticNewtonEnergy` under simultaneous complex conjugation. -/
lemma quadraticNewtonEnergy_conj (α β : ℂ) :
    quadraticNewtonEnergy (starRingEnd ℂ α) (starRingEnd ℂ β) = quadraticNewtonEnergy α β := by
  rw [quadraticNewtonEnergy_def, quadraticNewtonEnergy_def, ← shiftedPowerSum_conj,
    ← shiftedPowerSum_conj, Complex.norm_conj, Complex.norm_conj]

/-- Nonnegativity of `quadraticNewtonEnergy` on `ℂ × ℂ`. -/
lemma quadraticNewtonEnergy_nonneg (α β : ℂ) :
    0 ≤ quadraticNewtonEnergy α β := by
  rw [quadraticNewtonEnergy_def]
  positivity

@[simp]
lemma quadraticNewtonEnergy_zero_zero :
    quadraticNewtonEnergy 0 0 = 3 / 2 := by
  rw [quadraticNewtonEnergy_def, shiftedPowerSum_zero_zero_succ 0,
    shiftedPowerSum_zero_zero_succ 1, norm_one]
  norm_num

@[simp]
lemma quadraticNewtonEnergy_one_one :
    quadraticNewtonEnergy 1 1 = 27 / 2 := by
  rw [quadraticNewtonEnergy_def, shiftedPowerSum_one_one 1, shiftedPowerSum_one_one 2]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3]
  norm_num

/-- The degree-three weighted logarithmic Newton energy
`‖1 + α + β‖ ^ 2 + ‖1 + α ^ 2 + β ^ 2‖ ^ 2 / 2 + ‖1 + α ^ 3 + β ^ 3‖ ^ 2 / 3` on `ℂ × ℂ`,
measuring the first three prime-power logarithmic Euler coefficients of `1 ⊕ Sym²` / `1 ⊕ α ⊕ β`. -/
noncomputable def cubicNewtonEnergy (α β : ℂ) : ℝ :=
  ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 / 2 +
    ‖shiftedPowerSum α β 3‖ ^ 2 / 3

lemma cubicNewtonEnergy_def (α β : ℂ) :
    cubicNewtonEnergy α β =
      ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 / 2 +
        ‖shiftedPowerSum α β 3‖ ^ 2 / 3 :=
  rfl

/-- Decomposition of `cubicNewtonEnergy` into `quadraticNewtonEnergy` plus the cubic term. -/
lemma cubicNewtonEnergy_eq_quadratic_add (α β : ℂ) :
    cubicNewtonEnergy α β = quadraticNewtonEnergy α β + ‖shiftedPowerSum α β 3‖ ^ 2 / 3 :=
  rfl

/-- Symmetry of `cubicNewtonEnergy` under exchanging `α` and `β`. -/
lemma cubicNewtonEnergy_comm (α β : ℂ) :
    cubicNewtonEnergy α β = cubicNewtonEnergy β α := by
  rw [cubicNewtonEnergy_def, cubicNewtonEnergy_def, shiftedPowerSum_comm α β 1,
    shiftedPowerSum_comm α β 2, shiftedPowerSum_comm α β 3]

/-- Invariance of `cubicNewtonEnergy` under simultaneous complex conjugation. -/
lemma cubicNewtonEnergy_conj (α β : ℂ) :
    cubicNewtonEnergy (starRingEnd ℂ α) (starRingEnd ℂ β) = cubicNewtonEnergy α β := by
  rw [cubicNewtonEnergy_def, cubicNewtonEnergy_def, ← shiftedPowerSum_conj,
    ← shiftedPowerSum_conj, ← shiftedPowerSum_conj, Complex.norm_conj, Complex.norm_conj,
    Complex.norm_conj]

/-- Nonnegativity of `cubicNewtonEnergy` on `ℂ × ℂ`. -/
lemma cubicNewtonEnergy_nonneg (α β : ℂ) :
    0 ≤ cubicNewtonEnergy α β := by
  rw [cubicNewtonEnergy_def]
  positivity

/-- Monotonicity from degree-two to degree-three Newton energy. -/
lemma quadraticNewtonEnergy_le_cubicNewtonEnergy (α β : ℂ) :
    quadraticNewtonEnergy α β ≤ cubicNewtonEnergy α β := by
  rw [cubicNewtonEnergy_eq_quadratic_add]
  have h3 : 0 ≤ ‖shiftedPowerSum α β 3‖ ^ 2 / 3 := by positivity
  linarith

/-- Lower bound on `cubicNewtonEnergy` by its degree-one summand `‖1 + α + β‖ ^ 2`. -/
lemma norm_shiftedPowerSum_one_sq_le_cubicNewtonEnergy (α β : ℂ) :
    ‖shiftedPowerSum α β 1‖ ^ 2 ≤ cubicNewtonEnergy α β := by
  rw [cubicNewtonEnergy_def]
  have h2 : 0 ≤ ‖shiftedPowerSum α β 2‖ ^ 2 / 2 := by positivity
  have h3 : 0 ≤ ‖shiftedPowerSum α β 3‖ ^ 2 / 3 := by positivity
  linarith

/-- Lower bound on `cubicNewtonEnergy` by its degree-two summand `‖1 + α ^ 2 + β ^ 2‖ ^ 2 / 2`. -/
lemma norm_shiftedPowerSum_two_sq_div_two_le_cubicNewtonEnergy (α β : ℂ) :
    ‖shiftedPowerSum α β 2‖ ^ 2 / 2 ≤ cubicNewtonEnergy α β := by
  rw [cubicNewtonEnergy_def]
  have h1 : 0 ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖shiftedPowerSum α β 3‖ ^ 2 / 3 := by positivity
  linarith

/-- Lower bound on `cubicNewtonEnergy` by its degree-three summand `‖1 + α ^ 3 + β ^ 3‖ ^ 2 / 3`. -/
lemma norm_shiftedPowerSum_three_sq_div_three_le_cubicNewtonEnergy (α β : ℂ) :
    ‖shiftedPowerSum α β 3‖ ^ 2 / 3 ≤ cubicNewtonEnergy α β := by
  rw [cubicNewtonEnergy_def]
  have h1 : 0 ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖shiftedPowerSum α β 2‖ ^ 2 / 2 := by positivity
  linarith

/-- Comparison between the harmonically weighted `cubicNewtonEnergy` and the unweighted sum of
squares of the first three shifted power sums. -/
lemma cubicNewtonEnergy_le_sum_norm_sq (α β : ℂ) :
    cubicNewtonEnergy α β ≤
      ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 +
        ‖shiftedPowerSum α β 3‖ ^ 2 := by
  rw [cubicNewtonEnergy_def]
  have h2 : 0 ≤ ‖shiftedPowerSum α β 2‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖shiftedPowerSum α β 3‖ ^ 2 := by positivity
  linarith

@[simp]
lemma cubicNewtonEnergy_zero_zero :
    cubicNewtonEnergy 0 0 = 11 / 6 := by
  rw [cubicNewtonEnergy_def, shiftedPowerSum_zero_zero_succ 0, shiftedPowerSum_zero_zero_succ 1,
    shiftedPowerSum_zero_zero_succ 2, norm_one]
  norm_num

@[simp]
lemma cubicNewtonEnergy_one_one :
    cubicNewtonEnergy 1 1 = 33 / 2 := by
  rw [cubicNewtonEnergy_def, shiftedPowerSum_one_one 1, shiftedPowerSum_one_one 2,
    shiftedPowerSum_one_one 3]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3]
  norm_num

@[simp]
lemma cubicNewtonEnergy_zero_neg_one :
    cubicNewtonEnergy 0 (-1) = 2 := by
  rw [cubicNewtonEnergy_def, shiftedPowerSum_zero_neg_one_one, shiftedPowerSum_zero_neg_one_two,
    shiftedPowerSum_zero_neg_one_three, norm_zero]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  norm_num

/-!
### 2. Newton–Vieta symmetric identities and the no-simultaneous-zero theorem
-/

/-- Second Newton–Girard relation for the triple `(1, α, β)`: `u ^ 2 - v` equals twice the second
elementary symmetric polynomial `α + β + α * β`. -/
lemma shiftedPowerSum_sq_sub_two (α β : ℂ) :
    (shiftedPowerSum α β 1) ^ 2 - shiftedPowerSum α β 2 = 2 * (α + β + α * β) := by
  simp only [shiftedPowerSum_def]
  ring

/-- Expression of `2 * (α * β)` solely in terms of the first two shifted power sums `u` and `v`. -/
lemma two_mul_mul_eq_shiftedPowerSum (α β : ℂ) :
    2 * (α * β) =
      (shiftedPowerSum α β 1) ^ 2 - shiftedPowerSum α β 2 - 2 * shiftedPowerSum α β 1 + 2 := by
  simp only [shiftedPowerSum_def]
  ring

/-- Third Newton–Girard relation for the triple `(1, α, β)` expressing `6 * (α * β)` in terms of
`u = shiftedPowerSum α β 1`, `v = shiftedPowerSum α β 2`, and `w = shiftedPowerSum α β 3`. -/
lemma six_mul_mul_eq_shiftedPowerSum (α β : ℂ) :
    6 * (α * β) =
      2 * shiftedPowerSum α β 3 + (shiftedPowerSum α β 1) ^ 3 -
        3 * shiftedPowerSum α β 1 * shiftedPowerSum α β 2 := by
  simp only [shiftedPowerSum_def]
  ring

/-- **Exact Cubic Shifted Power-Sum Identity**: eliminating `α` and `β` between the second and
third Newton–Girard identities for `(1, α, β)` (equivalently evaluating `(X - 1)(X - α)(X - β)`
at `X = 1`) yields a universal polynomial relation of constant value `6` among
`u = 1 + α + β`, `v = 1 + α ^ 2 + β ^ 2`, and `w = 1 + α ^ 3 + β ^ 3`. -/
theorem shiftedPowerSum_cubic_identity (α β : ℂ) :
    2 * shiftedPowerSum α β 3 + (shiftedPowerSum α β 1) ^ 3 -
      3 * (shiftedPowerSum α β 1) ^ 2 -
      3 * shiftedPowerSum α β 1 * shiftedPowerSum α β 2 +
      6 * shiftedPowerSum α β 1 + 3 * shiftedPowerSum α β 2 = 6 := by
  simp only [shiftedPowerSum_def]
  ring

/-- **No-Simultaneous-Zero Theorem**: for every `(α, β) ∈ ℂ × ℂ`, the first three shifted Newton
power sums `1 + α + β`, `1 + α ^ 2 + β ^ 2`, and `1 + α ^ 3 + β ^ 3` cannot vanish
simultaneously. -/
theorem not_shiftedPowerSum_simultaneous_zero (α β : ℂ) :
    ¬ (shiftedPowerSum α β 1 = 0 ∧ shiftedPowerSum α β 2 = 0 ∧
      shiftedPowerSum α β 3 = 0) := by
  rintro ⟨h1, h2, h3⟩
  have hid := shiftedPowerSum_cubic_identity α β
  rw [h1, h2, h3] at hid
  norm_num at hid

/-- Vanishing characterization for `quadraticNewtonEnergy`: the degree-two energy vanishes if and
only if both the first and second shifted power sums vanish. -/
lemma quadraticNewtonEnergy_eq_zero_iff (α β : ℂ) :
    quadraticNewtonEnergy α β = 0 ↔
      shiftedPowerSum α β 1 = 0 ∧ shiftedPowerSum α β 2 = 0 := by
  rw [quadraticNewtonEnergy_def]
  constructor
  · intro h
    have h1_nonneg : 0 ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := sq_nonneg _
    have h2_nonneg : 0 ≤ ‖shiftedPowerSum α β 2‖ ^ 2 / 2 := by positivity
    have h1_sq : ‖shiftedPowerSum α β 1‖ ^ 2 = 0 := by linarith
    have h2_sq : ‖shiftedPowerSum α β 2‖ ^ 2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1_sq),
      norm_eq_zero.mp (sq_eq_zero_iff.mp h2_sq)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, norm_zero]
    norm_num

/-- Strict positivity of `cubicNewtonEnergy` everywhere on `ℂ × ℂ`. -/
theorem cubicNewtonEnergy_pos (α β : ℂ) :
    0 < cubicNewtonEnergy α β := by
  refine lt_of_le_of_ne (cubicNewtonEnergy_nonneg α β) ?_
  intro hzero
  have hsym := hzero.symm
  rw [cubicNewtonEnergy_def] at hsym
  have h1_nonneg : 0 ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := sq_nonneg _
  have h2_nonneg : 0 ≤ ‖shiftedPowerSum α β 2‖ ^ 2 / 2 := by positivity
  have h3_nonneg : 0 ≤ ‖shiftedPowerSum α β 3‖ ^ 2 / 3 := by positivity
  have h1_sq : ‖shiftedPowerSum α β 1‖ ^ 2 = 0 := by linarith
  have h2_sq : ‖shiftedPowerSum α β 2‖ ^ 2 = 0 := by linarith
  have h3_sq : ‖shiftedPowerSum α β 3‖ ^ 2 = 0 := by linarith
  exact not_shiftedPowerSum_simultaneous_zero α β
    ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1_sq),
      norm_eq_zero.mp (sq_eq_zero_iff.mp h2_sq),
      norm_eq_zero.mp (sq_eq_zero_iff.mp h3_sq)⟩

/-!
### 3. Universal quantitative coercivity on `ℂ × ℂ`
-/

/-- Norm triangle inequality deduced from `shiftedPowerSum_cubic_identity`: for every
`(α, β) ∈ ℂ × ℂ`, `6` is bounded above by the corresponding positive polynomial in `‖u‖`, `‖v‖`,
and `‖w‖`. -/
theorem six_le_norm_shiftedPowerSum_cubic (α β : ℂ) :
    (6 : ℝ) ≤
      2 * ‖shiftedPowerSum α β 3‖ + ‖shiftedPowerSum α β 1‖ ^ 3 +
        3 * ‖shiftedPowerSum α β 1‖ ^ 2 +
        3 * ‖shiftedPowerSum α β 1‖ * ‖shiftedPowerSum α β 2‖ +
        6 * ‖shiftedPowerSum α β 1‖ + 3 * ‖shiftedPowerSum α β 2‖ := by
  set u := shiftedPowerSum α β 1
  set v := shiftedPowerSum α β 2
  set w := shiftedPowerSum α β 3
  have hid := shiftedPowerSum_cubic_identity α β
  have hnorm6 : (6 : ℝ) = ‖(6 : ℂ)‖ := by norm_num
  have hrew : (6 : ℂ) =
      ((2 * w + u ^ 3) + (-3 * u ^ 2 + -3 * (u * v))) + (6 * u + 3 * v) := by
    linear_combination -hid
  calc
    (6 : ℝ) = ‖(6 : ℂ)‖ := hnorm6
    _ = ‖((2 * w + u ^ 3) + (-3 * u ^ 2 + -3 * (u * v))) + (6 * u + 3 * v)‖ :=
      congr_arg norm hrew
    _ ≤ ‖(2 * w + u ^ 3) + (-3 * u ^ 2 + -3 * (u * v))‖ + ‖6 * u + 3 * v‖ := norm_add_le _ _
    _ ≤ (‖2 * w + u ^ 3‖ + ‖-3 * u ^ 2 + -3 * (u * v)‖) + (‖6 * u‖ + ‖3 * v‖) := by
      gcongr
      · exact norm_add_le _ _
      · exact norm_add_le _ _
    _ ≤ ((‖2 * w‖ + ‖u ^ 3‖) + (‖-3 * u ^ 2‖ + ‖-3 * (u * v)‖)) +
          (‖6 * u‖ + ‖3 * v‖) := by
      gcongr
      · exact norm_add_le _ _
      · exact norm_add_le _ _
    _ = 2 * ‖w‖ + ‖u‖ ^ 3 + 3 * ‖u‖ ^ 2 + 3 * ‖u‖ * ‖v‖ + 6 * ‖u‖ + 3 * ‖v‖ := by
      have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      have hn6 : ‖(6 : ℂ)‖ = 6 := by norm_num
      have hnm3 : ‖(-3 : ℂ)‖ = 3 := by norm_num
      simp only [norm_mul, norm_pow, hn2, hn3, hn6, hnm3]
      ring

/-- Quantitative cubic repulsion when both `‖1 + α + β‖ < 1 / 4` and
`‖1 + α ^ 2 + β ^ 2‖ < 1 / 4`: the third shifted power sum satisfies
`3 / 2 < ‖1 + α ^ 3 + β ^ 3‖` (in fact `215 / 128 < ‖1 + α ^ 3 + β ^ 3‖`). -/
theorem three_halves_lt_norm_shiftedPowerSum_three {α β : ℂ}
    (hu : ‖shiftedPowerSum α β 1‖ < 1 / 4) (hv : ‖shiftedPowerSum α β 2‖ < 1 / 4) :
    (3 / 2 : ℝ) < ‖shiftedPowerSum α β 3‖ := by
  have hu0 : 0 ≤ ‖shiftedPowerSum α β 1‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖shiftedPowerSum α β 2‖ := norm_nonneg _
  have hmain := six_le_norm_shiftedPowerSum_cubic α β
  set x := ‖shiftedPowerSum α β 1‖
  set y := ‖shiftedPowerSum α β 2‖
  have hx2 : x ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
  have hx3 : x ^ 3 ≤ (1 / 4) ^ 3 := by nlinarith
  have hxy : x * y ≤ (1 / 4) * (1 / 4) := by nlinarith
  linarith

/-- Whenever `‖1 + α + β‖ < 1 / 4` and `‖1 + α ^ 2 + β ^ 2‖ < 1 / 4`, the cubic Newton energy
exceeds `3 / 4`. -/
lemma three_fourths_lt_cubicNewtonEnergy_of_norm_lt {α β : ℂ}
    (hu : ‖shiftedPowerSum α β 1‖ < 1 / 4) (hv : ‖shiftedPowerSum α β 2‖ < 1 / 4) :
    (3 / 4 : ℝ) < cubicNewtonEnergy α β := by
  have hw := three_halves_lt_norm_shiftedPowerSum_three hu hv
  have hw_sq : (9 / 4 : ℝ) < ‖shiftedPowerSum α β 3‖ ^ 2 := by nlinarith
  have hle := norm_shiftedPowerSum_three_sq_div_three_le_cubicNewtonEnergy α β
  linarith

/-- Uniform `ℓ^∞` dichotomy across the first three shifted power sums on all of `ℂ × ℂ`. -/
theorem exists_norm_shiftedPowerSum_lower_bound (α β : ℂ) :
    (1 / 4 : ℝ) ≤ ‖shiftedPowerSum α β 1‖ ∨
      (1 / 4 : ℝ) ≤ ‖shiftedPowerSum α β 2‖ ∨
      (3 / 2 : ℝ) < ‖shiftedPowerSum α β 3‖ := by
  by_cases hu : (1 / 4 : ℝ) ≤ ‖shiftedPowerSum α β 1‖
  · exact Or.inl hu
  · by_cases hv : (1 / 4 : ℝ) ≤ ‖shiftedPowerSum α β 2‖
    · exact Or.inr (Or.inl hv)
    · push Not at hu hv
      exact Or.inr (Or.inr (three_halves_lt_norm_shiftedPowerSum_three hu hv))

/-- **Universal Quantitative Cubic Newton Lower Bound on `ℂ × ℂ`**: for every `(α, β) ∈ ℂ × ℂ`,
with zero hypotheses on `‖α‖`, `‖β‖`, or `α * β`, the weighted cubic Newton energy satisfies
`1 / 32 ≤ cubicNewtonEnergy α β`. -/
theorem one_div_thirty_two_le_cubicNewtonEnergy (α β : ℂ) :
    (1 / 32 : ℝ) ≤ cubicNewtonEnergy α β := by
  rcases exists_norm_shiftedPowerSum_lower_bound α β with hu | hv | hw
  · have hu_sq : (1 / 16 : ℝ) ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := by nlinarith
    have hle := norm_shiftedPowerSum_one_sq_le_cubicNewtonEnergy α β
    linarith
  · have hv_sq : (1 / 16 : ℝ) ≤ ‖shiftedPowerSum α β 2‖ ^ 2 := by nlinarith
    have hle := norm_shiftedPowerSum_two_sq_div_two_le_cubicNewtonEnergy α β
    linarith
  · have hw_sq : (9 / 4 : ℝ) < ‖shiftedPowerSum α β 3‖ ^ 2 := by nlinarith
    have hle := norm_shiftedPowerSum_three_sq_div_three_le_cubicNewtonEnergy α β
    linarith

/-- Unweighted sum-of-squares corollary on all of `ℂ × ℂ`:
`1 / 16 ≤ ‖1 + α + β‖ ^ 2 + ‖1 + α ^ 2 + β ^ 2‖ ^ 2 + ‖1 + α ^ 3 + β ^ 3‖ ^ 2`. -/
theorem one_div_sixteen_le_sum_norm_shiftedPowerSum_sq (α β : ℂ) :
    (1 / 16 : ℝ) ≤
      ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 +
        ‖shiftedPowerSum α β 3‖ ^ 2 := by
  have h1 : 0 ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖shiftedPowerSum α β 2‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖shiftedPowerSum α β 3‖ ^ 2 := sq_nonneg _
  rcases exists_norm_shiftedPowerSum_lower_bound α β with hu | hv | hw
  · have hu_sq : (1 / 16 : ℝ) ≤ ‖shiftedPowerSum α β 1‖ ^ 2 := by nlinarith
    linarith
  · have hv_sq : (1 / 16 : ℝ) ≤ ‖shiftedPowerSum α β 2‖ ^ 2 := by nlinarith
    linarith
  · have hw_sq : (9 / 4 : ℝ) < ‖shiftedPowerSum α β 3‖ ^ 2 := by nlinarith
    linarith

/-!
### 4. Primitive cube roots of unity and sharpness of degree three
-/

/-- The upper-half-plane primitive cube root of unity `ω₃ = (-1 + I * √3) / 2 ∈ ℂ`. -/
noncomputable def primitiveCubeRoot : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

/-- The lower-half-plane primitive cube root of unity `ω̄₃ = (-1 - I * √3) / 2 ∈ ℂ`. -/
noncomputable def conjPrimitiveCubeRoot : ℂ :=
  (-1 - Complex.I * Real.sqrt 3) / 2

lemma primitiveCubeRoot_def :
    primitiveCubeRoot = (-1 + Complex.I * Real.sqrt 3) / 2 :=
  rfl

lemma conjPrimitiveCubeRoot_def :
    conjPrimitiveCubeRoot = (-1 - Complex.I * Real.sqrt 3) / 2 :=
  rfl

@[simp]
lemma primitiveCubeRoot_re :
    primitiveCubeRoot.re = -1 / 2 := by
  simp only [primitiveCubeRoot_def, div_ofNat_re, add_re, neg_re, one_re, mul_re, I_re, zero_mul,
    I_im, ofReal_im, mul_zero, sub_zero, add_zero]

@[simp]
lemma primitiveCubeRoot_im :
    primitiveCubeRoot.im = Real.sqrt 3 / 2 := by
  simp only [primitiveCubeRoot_def, div_ofNat_im, add_im, neg_im, one_im, neg_zero, mul_im, I_re,
    zero_mul, I_im, one_mul, ofReal_re, zero_add]

@[simp]
lemma conjPrimitiveCubeRoot_re :
    conjPrimitiveCubeRoot.re = -1 / 2 := by
  simp only [conjPrimitiveCubeRoot_def, div_ofNat_re, sub_re, neg_re, one_re, mul_re, I_re,
    zero_mul, I_im, ofReal_im, mul_zero, sub_zero]

@[simp]
lemma conjPrimitiveCubeRoot_im :
    conjPrimitiveCubeRoot.im = -Real.sqrt 3 / 2 := by
  simp only [conjPrimitiveCubeRoot_def, div_ofNat_im, sub_im, neg_im, one_im, neg_zero, mul_im,
    I_re, zero_mul, I_im, one_mul, ofReal_re, zero_add, zero_sub]

/-- Complex conjugation swaps `primitiveCubeRoot` and `conjPrimitiveCubeRoot`. -/
@[simp]
lemma star_primitiveCubeRoot :
    starRingEnd ℂ primitiveCubeRoot = conjPrimitiveCubeRoot := by
  apply Complex.ext
  · simp only [conj_re, primitiveCubeRoot_re, conjPrimitiveCubeRoot_re]
  · simp only [conj_im, primitiveCubeRoot_im, conjPrimitiveCubeRoot_im]
    ring

/-- Complex conjugation maps `conjPrimitiveCubeRoot` back to `primitiveCubeRoot`. -/
@[simp]
lemma star_conjPrimitiveCubeRoot :
    starRingEnd ℂ conjPrimitiveCubeRoot = primitiveCubeRoot := by
  rw [← star_primitiveCubeRoot, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Trace relation `ω₃ + ω̄₃ = -1` for the conjugate primitive cube roots of unity. -/
@[simp]
lemma primitiveCubeRoot_add_conj :
    primitiveCubeRoot + conjPrimitiveCubeRoot = -1 := by
  rw [primitiveCubeRoot_def, conjPrimitiveCubeRoot_def]
  ring

private lemma sq_sqrt_three_complex : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

/-- Determinant relation `ω₃ * ω̄₃ = 1` for the conjugate primitive cube roots of unity. -/
@[simp]
theorem primitiveCubeRoot_mul_conj :
    primitiveCubeRoot * conjPrimitiveCubeRoot = 1 := by
  rw [primitiveCubeRoot_def, conjPrimitiveCubeRoot_def]
  calc
    (-1 + Complex.I * ↑(Real.sqrt 3)) / 2 * ((-1 - Complex.I * ↑(Real.sqrt 3)) / 2) =
        (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = 1 := by
      rw [Complex.I_sq, sq_sqrt_three_complex]
      norm_num

/-- Unit modulus `‖ω₃‖ = 1`. -/
@[simp]
theorem norm_primitiveCubeRoot :
    ‖primitiveCubeRoot‖ = 1 := by
  have hprod : ‖primitiveCubeRoot * starRingEnd ℂ primitiveCubeRoot‖ = 1 := by
    rw [star_primitiveCubeRoot, primitiveCubeRoot_mul_conj, norm_one]
  rw [norm_mul, Complex.norm_conj] at hprod
  nlinarith [norm_nonneg primitiveCubeRoot]

/-- Unit modulus `‖ω̄₃‖ = 1`. -/
@[simp]
theorem norm_conjPrimitiveCubeRoot :
    ‖conjPrimitiveCubeRoot‖ = 1 := by
  rw [← star_primitiveCubeRoot, Complex.norm_conj, norm_primitiveCubeRoot]

/-- Squaring `ω₃` produces `ω̄₃`. -/
lemma primitiveCubeRoot_sq :
    primitiveCubeRoot ^ 2 = conjPrimitiveCubeRoot := by
  rw [primitiveCubeRoot_def, conjPrimitiveCubeRoot_def]
  calc
    ((-1 + Complex.I * ↑(Real.sqrt 3)) / 2) ^ 2 =
        (1 - 2 * Complex.I * ↑(Real.sqrt 3) + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (-1 - Complex.I * ↑(Real.sqrt 3)) / 2 := by
      rw [Complex.I_sq, sq_sqrt_three_complex]
      ring

/-- Squaring `ω̄₃` produces `ω₃`. -/
lemma conjPrimitiveCubeRoot_sq :
    conjPrimitiveCubeRoot ^ 2 = primitiveCubeRoot := by
  rw [← star_primitiveCubeRoot, ← map_pow, primitiveCubeRoot_sq, star_conjPrimitiveCubeRoot]

/-- `ω₃ ^ 3 = 1`. -/
@[simp]
lemma primitiveCubeRoot_cube :
    primitiveCubeRoot ^ 3 = 1 := by
  rw [pow_succ', primitiveCubeRoot_sq, primitiveCubeRoot_mul_conj]

/-- `ω̄₃ ^ 3 = 1`. -/
@[simp]
lemma conjPrimitiveCubeRoot_cube :
    conjPrimitiveCubeRoot ^ 3 = 1 := by
  rw [pow_succ', conjPrimitiveCubeRoot_sq, mul_comm, primitiveCubeRoot_mul_conj]

/-- `ω₃ ≠ 1`, confirming `ω₃` is a nontrivial cube root of unity. -/
lemma primitiveCubeRoot_ne_one :
    primitiveCubeRoot ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  rw [primitiveCubeRoot_re, Complex.one_re] at hre
  norm_num at hre

/-- `ω̄₃ ≠ 1`, confirming `ω̄₃` is a nontrivial cube root of unity. -/
lemma conjPrimitiveCubeRoot_ne_one :
    conjPrimitiveCubeRoot ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  rw [conjPrimitiveCubeRoot_re, Complex.one_re] at hre
  norm_num at hre

/-- Vanishing of the first shifted power sum at `(ω₃, ω̄₃)`: `1 + ω₃ + ω̄₃ = 0`. -/
theorem shiftedPowerSum_primitiveCubeRoot_one :
    shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot 1 = 0 := by
  rw [shiftedPowerSum_one, add_assoc, primitiveCubeRoot_add_conj]
  ring

/-- Vanishing of the second shifted power sum at `(ω₃, ω̄₃)`: `1 + ω₃ ^ 2 + ω̄₃ ^ 2 = 0`. -/
@[simp]
theorem shiftedPowerSum_primitiveCubeRoot_two :
    shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot 2 = 0 := by
  rw [shiftedPowerSum_two, primitiveCubeRoot_sq, conjPrimitiveCubeRoot_sq, add_assoc,
    add_comm conjPrimitiveCubeRoot primitiveCubeRoot, primitiveCubeRoot_add_conj]
  ring

/-- Constructive reinforcement of the third shifted power sum at `(ω₃, ω̄₃)`:
`1 + ω₃ ^ 3 + ω̄₃ ^ 3 = 3`. -/
@[simp]
theorem shiftedPowerSum_primitiveCubeRoot_three :
    shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot 3 = 3 := by
  rw [shiftedPowerSum_three, primitiveCubeRoot_cube, conjPrimitiveCubeRoot_cube]
  norm_num

/-- Complete vanishing of the degree-two Newton energy at `(ω₃, ω̄₃)`. -/
@[simp]
theorem quadraticNewtonEnergy_primitiveCubeRoot :
    quadraticNewtonEnergy primitiveCubeRoot conjPrimitiveCubeRoot = 0 := by
  rw [quadraticNewtonEnergy_def, shiftedPowerSum_primitiveCubeRoot_one,
    shiftedPowerSum_primitiveCubeRoot_two, norm_zero]
  norm_num

/-- Explicit expansion of the degree-two energy vanishing identity
`‖1 + ω₃ + ω̄₃‖ ^ 2 + ‖1 + ω₃ ^ 2 + ω̄₃ ^ 2‖ ^ 2 / 2 = 0`. -/
theorem norm_shiftedPowerSum_primitiveCubeRoot_one_two_eq_zero :
    ‖shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot 1‖ ^ 2 +
      ‖shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot 2‖ ^ 2 / 2 = 0 :=
  quadraticNewtonEnergy_primitiveCubeRoot

/-- Exact value of the cubic Newton energy at `(ω₃, ω̄₃)`: `cubicNewtonEnergy ω₃ ω̄₃ = 3`. -/
@[simp]
theorem cubicNewtonEnergy_primitiveCubeRoot :
    cubicNewtonEnergy primitiveCubeRoot conjPrimitiveCubeRoot = 3 := by
  rw [cubicNewtonEnergy_eq_quadratic_add, quadraticNewtonEnergy_primitiveCubeRoot,
    shiftedPowerSum_primitiveCubeRoot_three, zero_add]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3]
  norm_num

/-- Three-periodicity of `shiftedPowerSum ω₃ ω̄₃`: at multiples `3 * k`, the shifted power sum
equals `3`. -/
lemma shiftedPowerSum_primitiveCubeRoot_three_mul (k : ℕ) :
    shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot (3 * k) = 3 := by
  rw [shiftedPowerSum_def, pow_mul, pow_mul, primitiveCubeRoot_cube, conjPrimitiveCubeRoot_cube,
    one_pow]
  norm_num

/-- Three-periodicity of `shiftedPowerSum ω₃ ω̄₃`: at `3 * k + 1`, the shifted power sum
vanishes. -/
lemma shiftedPowerSum_primitiveCubeRoot_three_mul_add_one (k : ℕ) :
    shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot (3 * k + 1) = 0 := by
  rw [shiftedPowerSum_def, pow_add, pow_add, pow_mul, pow_mul, primitiveCubeRoot_cube,
    conjPrimitiveCubeRoot_cube, one_pow, one_mul, one_mul, pow_one, pow_one,
    ← shiftedPowerSum_one, shiftedPowerSum_primitiveCubeRoot_one]

/-- Three-periodicity of `shiftedPowerSum ω₃ ω̄₃`: at `3 * k + 2`, the shifted power sum
vanishes. -/
lemma shiftedPowerSum_primitiveCubeRoot_three_mul_add_two (k : ℕ) :
    shiftedPowerSum primitiveCubeRoot conjPrimitiveCubeRoot (3 * k + 2) = 0 := by
  rw [shiftedPowerSum_def, pow_add, pow_add, pow_mul, pow_mul, primitiveCubeRoot_cube,
    conjPrimitiveCubeRoot_cube, one_pow, one_mul, one_mul, ← shiftedPowerSum_two,
    shiftedPowerSum_primitiveCubeRoot_two]

/-- **Classification of Determinant-One Zeros of `shiftedPowerSum · · 1`**: on the locus
`α * β = 1` in `ℂ × ℂ`, the first shifted power sum `1 + α + β` vanishes if and only if `(α, β)`
is `(ω₃, ω̄₃)` or `(ω̄₃, ω₃)` — and in both cases `1 + α ^ 2 + β ^ 2 = 0` automatically as well. -/
theorem mul_eq_one_and_shiftedPowerSum_one_eq_zero_iff (α β : ℂ) :
    (α * β = 1 ∧ shiftedPowerSum α β 1 = 0) ↔
      (α = primitiveCubeRoot ∧ β = conjPrimitiveCubeRoot) ∨
        (α = conjPrimitiveCubeRoot ∧ β = primitiveCubeRoot) := by
  constructor
  · rintro ⟨hmul, hsum⟩
    rw [shiftedPowerSum_one] at hsum
    have hquad : (α - primitiveCubeRoot) * (α - conjPrimitiveCubeRoot) = 0 := by
      have hprod := primitiveCubeRoot_mul_conj
      have hadd := primitiveCubeRoot_add_conj
      calc
        (α - primitiveCubeRoot) * (α - conjPrimitiveCubeRoot) =
            α ^ 2 - (primitiveCubeRoot + conjPrimitiveCubeRoot) * α +
              primitiveCubeRoot * conjPrimitiveCubeRoot := by ring
        _ = α ^ 2 - (-1) * α + 1 := by rw [hadd, hprod]
        _ = α ^ 2 + α + α * β := by
          rw [hmul]
          ring
        _ = α * (1 + α + β) := by ring
        _ = 0 := by rw [hsum, mul_zero]
    rcases mul_eq_zero.mp hquad with hα | hα
    · have hα_eq : α = primitiveCubeRoot := sub_eq_zero.mp hα
      refine Or.inl ⟨hα_eq, ?_⟩
      rw [hα_eq] at hsum
      have hadd := primitiveCubeRoot_add_conj
      linear_combination hsum - hadd
    · have hα_eq : α = conjPrimitiveCubeRoot := sub_eq_zero.mp hα
      refine Or.inr ⟨hα_eq, ?_⟩
      rw [hα_eq] at hsum
      have hadd := primitiveCubeRoot_add_conj
      linear_combination hsum - hadd
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨primitiveCubeRoot_mul_conj, shiftedPowerSum_primitiveCubeRoot_one⟩
    · refine ⟨?_, ?_⟩
      · rw [mul_comm, primitiveCubeRoot_mul_conj]
      · rw [shiftedPowerSum_comm, shiftedPowerSum_primitiveCubeRoot_one]

/-- **Minimal Universal Degree Theorem on `ℂ × ℂ`**: no positive constant `κ > 0` can lower-bound
the degree-two energy `‖1 + α + β‖ ^ 2 + ‖1 + α ^ 2 + β ^ 2‖ ^ 2 / 2` across `ℂ × ℂ`. -/
theorem not_exists_pos_lower_bound_quadraticNewtonEnergy :
    ¬ ∃ κ : ℝ, 0 < κ ∧
      ∀ α β : ℂ, κ ≤ ‖shiftedPowerSum α β 1‖ ^ 2 + ‖shiftedPowerSum α β 2‖ ^ 2 / 2 := by
  rintro ⟨κ, hκ, hbound⟩
  have h0 := hbound primitiveCubeRoot conjPrimitiveCubeRoot
  rw [norm_shiftedPowerSum_primitiveCubeRoot_one_two_eq_zero] at h0
  linarith

/-- **Sharpness on the Unit Ramanujan–Satake Torus**: even when restricted to unit-modulus
determinant-one pairs `(α, β)` satisfying `‖α‖ = 1`, `‖β‖ = 1`, and `α * β = 1`, no positive
constant `κ > 0` lower-bounds `quadraticNewtonEnergy α β`. Thus degree `3` is minimal already on
tempered `GL₂` Satake parameters. -/
theorem not_exists_pos_lower_bound_unit_quadratic :
    ¬ ∃ κ : ℝ, 0 < κ ∧
      ∀ α β : ℂ, ‖α‖ = 1 → ‖β‖ = 1 → α * β = 1 → κ ≤ quadraticNewtonEnergy α β := by
  rintro ⟨κ, hκ, hbound⟩
  have h0 := hbound primitiveCubeRoot conjPrimitiveCubeRoot
    norm_primitiveCubeRoot norm_conjPrimitiveCubeRoot primitiveCubeRoot_mul_conj
  rw [quadraticNewtonEnergy_primitiveCubeRoot] at h0
  linarith

/-!
### 5. Euler prime-reciprocal divergence off finite exceptional sets
-/

/-- The subset `{p : Nat.Primes | p.val ∈ S}` cut out by any `S : Finset ℕ` is finite. -/
private lemma finite_primes_mem_finset (S : Finset ℕ) :
    ({p : Nat.Primes | p.val ∈ S} : Set Nat.Primes).Finite :=
  S.finite_toSet.preimage Subtype.val_injective.injOn

/-- **Euler Prime-Reciprocal Divergence Off Any Finite Set**: for every finite exceptional set
`S : Finset ℕ` (for instance the primes dividing a conductor or level `N`), the series of prime
reciprocals `p⁻¹` over primes `p ∉ S` is not summable. -/
theorem not_summable_prime_inv_off_finset (S : Finset ℕ) :
    ¬ Summable (fun p : Nat.Primes ↦ if p.val ∈ S then (0 : ℝ) else (p.val : ℝ)⁻¹) := by
  intro hsum
  apply Nat.Primes.not_summable_one_div
  refine hsum.congr_cofinite ?_
  filter_upwards [(finite_primes_mem_finset S).compl_mem_cofinite] with p hp
  have hpS : p.val ∉ S := hp
  rw [ite_eq_right hpS, one_div]

/-- Scaled cofinite prime-reciprocal divergence: for any `κ > 0` and finite `S : Finset ℕ`,
`∑_{p ∉ S} κ * p⁻¹` diverges. -/
theorem not_summable_prime_const_mul_inv_off_finset {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ) :
    ¬ Summable (fun p : Nat.Primes ↦ if p.val ∈ S then (0 : ℝ) else κ * (p.val : ℝ)⁻¹) := by
  intro hsum
  apply not_summable_prime_inv_off_finset S
  have hmul := hsum.mul_left κ⁻¹
  refine hmul.congr fun p ↦ ?_
  by_cases hp : p.val ∈ S
  · simp only [hp, ↓reduceIte, mul_zero]
  · simp only [hp, ↓reduceIte]
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]

/-- Characterization of summability of `(p : ℝ) ^ r` over primes outside a finite set `S`: the
cofinite prime series converges if and only if `r < -1`. -/
theorem summable_prime_rpow_off_finset_iff {r : ℝ} (S : Finset ℕ) :
    Summable (fun p : Nat.Primes ↦ if p.val ∈ S then (0 : ℝ) else (p.val : ℝ) ^ r) ↔ r < -1 := by
  rw [← Nat.Primes.summable_rpow]
  refine summable_congr_cofinite ?_
  filter_upwards [(finite_primes_mem_finset S).compl_mem_cofinite] with p hp
  have hpS : p.val ∉ S := hp
  rw [ite_eq_right hpS]

/-- Level-divisibility specialization: for any nonzero level `N : ℕ` (`N ≠ 0`), the sum of `p⁻¹`
over unramified primes `p ∤ N` diverges. -/
theorem not_summable_prime_inv_not_dvd {N : ℕ} (hN : N ≠ 0) :
    ¬ Summable (fun p : Nat.Primes ↦ if p.val ∣ N then (0 : ℝ) else (p.val : ℝ)⁻¹) := by
  have heq : (fun p : Nat.Primes ↦ if p.val ∣ N then (0 : ℝ) else (p.val : ℝ)⁻¹) =
      (fun p : Nat.Primes ↦ if p.val ∈ N.primeFactors then (0 : ℝ) else (p.val : ℝ)⁻¹) := by
    ext p
    have hdvd : p.val ∣ N ↔ p.val ∈ N.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨fun h ↦ ⟨p.prop, h, hN⟩, fun h ↦ h.2.1⟩
    simp only [hdvd]
  rw [heq]
  exact not_summable_prime_inv_off_finset N.primeFactors

/-!
### 6. Unique prime-power factorization and disjoint prime-power fibres
-/

/-- **Unique Prime-Power Factorization**: for primes `p, q` and positive exponents `k, m ≠ 0`,
`p ^ k = q ^ m` holds if and only if `p = q` and `k = m`. -/
theorem prime_pow_eq_prime_pow_iff {p q k m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : k ≠ 0) (hm : m ≠ 0) :
    p ^ k = q ^ m ↔ p = q ∧ k = m := by
  constructor
  · intro heq
    have hpq : p = q := by
      calc
        p = (p ^ k).minFac := (hp.pow_minFac hk).symm
        _ = (q ^ m).minFac := by rw [heq]
        _ = q := hq.pow_minFac hm
    subst hpq
    exact ⟨rfl, Nat.pow_right_injective hp.two_le heq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every positive power `p ^ k` (`k ≠ 0`) of a prime `p` satisfies `IsPrimePow (p ^ k)`. -/
private lemma isPrimePow_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    IsPrimePow (p ^ k) :=
  hp.isPrimePow.pow hk

/-- The canonical cubic prime-power fibre map `(p, j) ↦ p ^ (j + 1)` indexing `(p, p ^ 2, p ^ 3)`
across all primes `p : Nat.Primes` and `j : Fin 3`. -/
def primePowerFibreMap (q : Nat.Primes × Fin 3) : ℕ :=
  q.1.val ^ (q.2.val + 1)

@[simp]
lemma primePowerFibreMap_apply (p : Nat.Primes) (j : Fin 3) :
    primePowerFibreMap (p, j) = p.val ^ (j.val + 1) :=
  rfl

/-- Every value in the image of `primePowerFibreMap` is a prime power (`IsPrimePow`). -/
lemma isPrimePow_primePowerFibreMap (q : Nat.Primes × Fin 3) :
    IsPrimePow (primePowerFibreMap q) :=
  isPrimePow_prime_pow q.1.prop (Nat.succ_ne_zero q.2.val)

/-- Every value of `primePowerFibreMap` is strictly positive (`primePowerFibreMap q ≠ 0`). -/
lemma primePowerFibreMap_ne_zero (q : Nat.Primes × Fin 3) :
    primePowerFibreMap q ≠ 0 :=
  (isPrimePow_primePowerFibreMap q).ne_zero

/-- **Injectivity of the Cubic Prime-Power Fibre Map**: distinct pairs `(p, j)` in
`Nat.Primes × Fin 3` map to distinct positive integers `p ^ (j + 1)`, so the prime-power triples
`{p, p ^ 2, p ^ 3}` are pairwise disjoint across all primes `p` and degrees `1, 2, 3`. -/
theorem injective_primePowerFibreMap :
    Function.Injective primePowerFibreMap := by
  rintro ⟨p, i⟩ ⟨q, j⟩ heq
  simp only [primePowerFibreMap_apply] at heq
  obtain ⟨hpq, hij⟩ := (prime_pow_eq_prime_pow_iff p.prop q.prop
    (Nat.succ_ne_zero i.val) (Nat.succ_ne_zero j.val)).mp heq
  exact Prod.ext (Subtype.ext hpq) (Fin.ext (Nat.succ.inj hij))

/-- Expansion of the three-element fibre sum `∑ j : Fin 3, g (p ^ (j + 1))` into
`g p + g (p ^ 2) + g (p ^ 3)`. -/
private lemma sum_fin_three_primePowerFibreMap (g : ℕ → ℝ) (p : Nat.Primes) :
    (∑ j : Fin 3, g (primePowerFibreMap (p, j))) =
      g p.val + g (p.val ^ 2) + g (p.val ^ 3) := by
  rw [Fin.sum_univ_three]
  simp only [primePowerFibreMap_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
    pow_one, add_assoc]

/-- If `g : ℕ → ℝ` is summable over `ℕ`, then the cubic prime-power fibre sums
`p ↦ g p + g (p ^ 2) + g (p ^ 3)` are summable over `Nat.Primes`. -/
theorem summable_prime_cubic_fibre_of_summable {g : ℕ → ℝ} (hg : Summable g) :
    Summable (fun p : Nat.Primes ↦ g p.val + g (p.val ^ 2) + g (p.val ^ 3)) := by
  have h1 : Summable (fun p : Nat.Primes ↦ g p.val) :=
    hg.comp_injective Subtype.val_injective
  have h2 : Summable (fun p : Nat.Primes ↦ g (p.val ^ 2)) :=
    hg.comp_injective fun p q hpq ↦ Subtype.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) hpq)
  have h3 : Summable (fun p : Nat.Primes ↦ g (p.val ^ 3)) :=
    hg.comp_injective fun p q hpq ↦ Subtype.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) hpq)
  exact (h1.add h2).add h3

/-- **Disjoint Prime-Power Fibre Domination**: for any nonnegative summable sequence `g : ℕ → ℝ`,
the total sum over primes of `g p + g (p ^ 2) + g (p ^ 3)` does not exceed `∑' n : ℕ, g n`. -/
theorem tsum_prime_cubic_fibre_le {g : ℕ → ℝ} (hg₀ : ∀ n, 0 ≤ g n) (hg : Summable g) :
    (∑' p : Nat.Primes, (g p.val + g (p.val ^ 2) + g (p.val ^ 3))) ≤ ∑' n : ℕ, g n := by
  have hcomp : Summable (fun q : Nat.Primes × Fin 3 ↦ g (primePowerFibreMap q)) :=
    hg.comp_injective injective_primePowerFibreMap
  have hinj : (∑' q : Nat.Primes × Fin 3, g (primePowerFibreMap q)) ≤ ∑' n : ℕ, g n :=
    Summable.tsum_le_tsum_of_inj primePowerFibreMap injective_primePowerFibreMap
      (fun n _ ↦ hg₀ n) (fun _ ↦ le_rfl) hcomp hg
  have hprod_eq : (∑' q : Nat.Primes × Fin 3, g (primePowerFibreMap q)) =
      ∑' p : Nat.Primes, (g p.val + g (p.val ^ 2) + g (p.val ^ 3)) :=
    (hcomp.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)).trans
      (tsum_congr (fun p ↦ (tsum_fintype _).trans (sum_fin_three_primePowerFibreMap g p)))
  linarith

/-!
### 7. Dirichlet divergence criteria and abscissa lower bounds
-/

/-- General bridge from non-summability of an `LSeries` at a real point `σ : ℝ` to the lower bound
`(σ : EReal) ≤ LSeries.abscissaOfAbsConv c`. -/
theorem le_abscissaOfAbsConv_of_not_LSeriesSummable {c : ℕ → ℂ} {σ : ℝ}
    (h : ¬ LSeriesSummable c σ) :
    (σ : EReal) ≤ LSeries.abscissaOfAbsConv c := by
  by_contra hlt
  push Not at hlt
  apply h
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa only [Complex.ofReal_re] using hlt)

/-- For a nonnegative sequence `c : ℕ → ℂ` (`0 ≤ c` in `ComplexOrder`), every `c n` has
nonnegative real part `0 ≤ (c n).re`. -/
private lemma coeff_re_nonneg_of_nonneg {c : ℕ → ℂ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ (c n).re :=
  (Complex.nonneg_iff.mp (hc n)).1

/-- For `0 ≤ c` (`open scoped ComplexOrder`), `‖c n‖ = (c n).re` for all `n : ℕ`. -/
private lemma norm_coeff_eq_re_of_nonneg {c : ℕ → ℂ} (hc : 0 ≤ c) (n : ℕ) :
    ‖c n‖ = (c n).re :=
  (Complex.re_eq_norm.mpr (hc n)).symm

/-- Explicit norm of `LSeries.term c σ n` for a nonnegative sequence `0 ≤ c` at real `σ : ℝ` and
`n ≠ 0`. -/
private lemma norm_term_eq_re_div_rpow_of_nonneg {c : ℕ → ℂ} (hc : 0 ≤ c) (σ : ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    ‖LSeries.term c σ n‖ = (c n).re / (n : ℝ) ^ σ := by
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, norm_coeff_eq_re_of_nonneg hc n]

/-- For `0 ≤ c` and real `σ : ℝ`, the real part of `LSeries.term c σ n` equals its norm. -/
private lemma re_term_eq_norm_term_of_nonneg {c : ℕ → ℂ} (hc : 0 ≤ c) (σ : ℝ) (n : ℕ) :
    (LSeries.term c σ n).re = ‖LSeries.term c σ n‖ :=
  Complex.re_eq_norm.mpr (LSeries.term_nonneg (hc n) σ)

/-- Prime-first-power weight comparison at `s = 1 / 3`: for every prime `p`,
`(p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-1 / 3 : ℝ)`. -/
lemma inv_le_prime_rpow_neg_one_third {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [← Real.rpow_neg_one (p : ℝ)]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := mod_cast hp.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)

/-- Prime-square weight comparison at `s = 1 / 3`: for every prime `p`,
`(p : ℝ)⁻¹ ≤ ((p ^ 2 : ℕ) : ℝ) ^ (-1 / 3 : ℝ)`. -/
lemma inv_le_prime_sq_rpow_neg_one_third {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ ≤ ((p ^ 2 : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := mod_cast hp.one_lt.le
  have hcast : ((p ^ 2 : ℕ) : ℝ) ^ (-1 / 3 : ℝ) = (p : ℝ) ^ (-2 / 3 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp0]
    norm_num
  rw [hcast, ← Real.rpow_neg_one (p : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)

/-- Prime-cube exact weight identity at `s = 1 / 3`: for every prime `p`,
`((p ^ 3 : ℕ) : ℝ) ^ (-1 / 3 : ℝ) = (p : ℝ)⁻¹`. -/
lemma prime_cube_rpow_neg_one_third_eq_inv {p : ℕ} (hp : p.Prime) :
    ((p ^ 3 : ℕ) : ℝ) ^ (-1 / 3 : ℝ) = (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := (Nat.cast_pos.mpr hp.pos).le
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp0]
  rw [show ((3 : ℕ) : ℝ) * (-1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- Helper rewriting `a / x ^ (1 / 3 : ℝ)` as `a * x ^ (-1 / 3 : ℝ)` for `0 ≤ x`. -/
private lemma div_rpow_one_third_eq_mul_neg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    a / x ^ (1 / 3 : ℝ) = a * x ^ (-1 / 3 : ℝ) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hx, neg_div]

/-- Fibrewise lower bound at `s = 1 / 3` on a prime-power triple `(p, p ^ 2, p ^ 3)` for a
nonnegative Dirichlet series `0 ≤ c`. -/
theorem mul_inv_le_re_term_prime_cube_sum {c : ℕ → ℂ} (hc : 0 ≤ c) {p : ℕ} (hp : p.Prime) :
    ((c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re) * (p : ℝ)⁻¹ ≤
      (LSeries.term c (1 / 3 : ℂ) p + LSeries.term c (1 / 3 : ℂ) (p ^ 2) +
        LSeries.term c (1 / 3 : ℂ) (p ^ 3)).re := by
  have hs : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hs, Complex.add_re, Complex.add_re, re_term_eq_norm_term_of_nonneg hc,
    re_term_eq_norm_term_of_nonneg hc, re_term_eq_norm_term_of_nonneg hc,
    norm_term_eq_re_div_rpow_of_nonneg hc _ hp.ne_zero,
    norm_term_eq_re_div_rpow_of_nonneg hc _ (pow_ne_zero 2 hp.ne_zero),
    norm_term_eq_re_div_rpow_of_nonneg hc _ (pow_ne_zero 3 hp.ne_zero),
    div_rpow_one_third_eq_mul_neg _ (Nat.cast_nonneg p),
    div_rpow_one_third_eq_mul_neg _ (Nat.cast_nonneg (p ^ 2)),
    div_rpow_one_third_eq_mul_neg _ (Nat.cast_nonneg (p ^ 3))]
  have h1 : (c p).re * (p : ℝ)⁻¹ ≤ (c p).re * (p : ℝ) ^ (-1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (inv_le_prime_rpow_neg_one_third hp)
      (coeff_re_nonneg_of_nonneg hc p)
  have h2 : (c (p ^ 2)).re * (p : ℝ)⁻¹ ≤ (c (p ^ 2)).re * ((p ^ 2 : ℕ) : ℝ) ^ (-1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (inv_le_prime_sq_rpow_neg_one_third hp)
      (coeff_re_nonneg_of_nonneg hc (p ^ 2))
  have h3 : (c (p ^ 3)).re * (p : ℝ)⁻¹ = (c (p ^ 3)).re * ((p ^ 3 : ℕ) : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [prime_cube_rpow_neg_one_third_eq_inv hp]
  linarith

/-- Norm-sum version of the prime-cube fibre lower bound at `s = 1 / 3`. -/
lemma mul_inv_le_norm_term_prime_cube_sum {c : ℕ → ℂ} (hc : 0 ≤ c) {p : ℕ} (hp : p.Prime) :
    ((c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re) * (p : ℝ)⁻¹ ≤
      ‖LSeries.term c (1 / 3 : ℂ) p‖ + ‖LSeries.term c (1 / 3 : ℂ) (p ^ 2)‖ +
        ‖LSeries.term c (1 / 3 : ℂ) (p ^ 3)‖ := by
  have hre := mul_inv_le_re_term_prime_cube_sum hc hp
  have hs : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hs, Complex.add_re, Complex.add_re, re_term_eq_norm_term_of_nonneg hc,
    re_term_eq_norm_term_of_nonneg hc, re_term_eq_norm_term_of_nonneg hc] at hre
  rw [hs]
  exact hre

/-- **Prime-First-Power Dirichlet Divergence Criterion (`s = 1`)**: if `0 ≤ c` (`c : ℕ → ℂ`) and
there exist `κ > 0` and a finite exceptional set `S : Finset ℕ` such that `κ ≤ (c p).re` for every
prime `p ∉ S`, then `LSeries c` is not summable at `s = 1`. -/
theorem not_LSeriesSummable_one_of_prime_re_le {c : ℕ → ℂ} (hc : 0 ≤ c) {κ : ℝ} (hκ : 0 < κ)
    (S : Finset ℕ) (hprime : ∀ p ∉ S, p.Prime → κ ≤ (c p).re) :
    ¬ LSeriesSummable c 1 := by
  intro hsum
  apply not_summable_prime_const_mul_inv_off_finset hκ S
  have hnorm : Summable (fun p : Nat.Primes ↦ ‖LSeries.term c 1 p.val‖) :=
    hsum.norm.comp_injective Subtype.val_injective
  refine hnorm.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases hpS : p.val ∈ S
    · simp only [hpS, ↓reduceIte, le_rfl]
    · simp only [hpS, ↓reduceIte]
      positivity
  · by_cases hpS : p.val ∈ S
    · simp only [hpS, ↓reduceIte, norm_nonneg]
    · simp only [hpS, ↓reduceIte]
      have hterm : ‖LSeries.term c 1 p.val‖ = (c p.val).re * (p.val : ℝ)⁻¹ := by
        have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [h1, norm_term_eq_re_div_rpow_of_nonneg hc 1 p.prop.ne_zero, Real.rpow_one,
          div_eq_mul_inv]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hprime p.val hpS p.prop)
        (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Prime-First-Power Abscissa Lower Bound (`1 ≤ σ_a`)**: if `0 ≤ c` (`c : ℕ → ℂ`) and
`κ ≤ (c p).re` (`κ > 0`) for every prime `p ∉ S`, then
`(1 : EReal) ≤ LSeries.abscissaOfAbsConv c`. -/
theorem one_le_abscissaOfAbsConv_of_prime_re_le {c : ℕ → ℂ} (hc : 0 ≤ c) {κ : ℝ} (hκ : 0 < κ)
    (S : Finset ℕ) (hprime : ∀ p ∉ S, p.Prime → κ ≤ (c p).re) :
    (1 : EReal) ≤ LSeries.abscissaOfAbsConv c := by
  have hnot := not_LSeriesSummable_one_of_prime_re_le hc hκ S hprime
  have h1 : ((1 : ℝ) : ℂ) = (1 : ℂ) := Complex.ofReal_one
  have hnot_real : ¬ LSeriesSummable c ((1 : ℝ) : ℂ) := by
    rwa [h1]
  simpa only [EReal.coe_one] using le_abscissaOfAbsConv_of_not_LSeriesSummable hnot_real

/-- **Prime-Cube Dirichlet Divergence Criterion (`s = 1 / 3`)**: if `0 ≤ c` (`c : ℕ → ℂ`) and
there exist `κ > 0` and a finite exceptional set `S : Finset ℕ` such that
`κ ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re` for every prime `p ∉ S`, then `LSeries c` is not
summable at `s = 1 / 3`. -/
theorem not_LSeriesSummable_one_third_of_prime_cube {c : ℕ → ℂ} (hc : 0 ≤ c)
    {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ)
    (hcube : ∀ p ∉ S, p.Prime → κ ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re) :
    ¬ LSeriesSummable c (1 / 3 : ℂ) := by
  intro hsum
  apply not_summable_prime_const_mul_inv_off_finset hκ S
  have hfibre : Summable (fun p : Nat.Primes ↦
      ‖LSeries.term c (1 / 3 : ℂ) p.val‖ + ‖LSeries.term c (1 / 3 : ℂ) (p.val ^ 2)‖ +
        ‖LSeries.term c (1 / 3 : ℂ) (p.val ^ 3)‖) :=
    summable_prime_cubic_fibre_of_summable hsum.norm
  refine hfibre.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases hpS : p.val ∈ S
    · simp only [hpS, ↓reduceIte, le_rfl]
    · simp only [hpS, ↓reduceIte]
      positivity
  · by_cases hpS : p.val ∈ S
    · simp only [hpS, ↓reduceIte]
      positivity
    · simp only [hpS, ↓reduceIte]
      calc
        κ * (p.val : ℝ)⁻¹ ≤
            ((c p.val).re + (c (p.val ^ 2)).re + (c (p.val ^ 3)).re) * (p.val : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hcube p.val hpS p.prop) (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ ‖LSeries.term c (1 / 3 : ℂ) p.val‖ + ‖LSeries.term c (1 / 3 : ℂ) (p.val ^ 2)‖ +
              ‖LSeries.term c (1 / 3 : ℂ) (p.val ^ 3)‖ :=
          mul_inv_le_norm_term_prime_cube_sum hc p.prop

/-- **Prime-Cube Abscissa Lower Bound (`1 / 3 ≤ σ_a`)**: if `0 ≤ c` (`c : ℕ → ℂ`) and there exist
`κ > 0` and `S : Finset ℕ` such that `κ ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re` for every
prime `p ∉ S`, then `(1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv c`. -/
theorem one_third_le_abscissaOfAbsConv_of_prime_cube {c : ℕ → ℂ} (hc : 0 ≤ c)
    {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ)
    (hcube : ∀ p ∉ S, p.Prime → κ ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re) :
    (1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv c := by
  have hnot := not_LSeriesSummable_one_third_of_prime_cube hc hκ S hcube
  have hs : (((1 / 3 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by
    push_cast
    rfl
  have hnot_real : ¬ LSeriesSummable c (((1 / 3 : ℝ) : ℂ)) := by
    rwa [hs]
  have hle := le_abscissaOfAbsConv_of_not_LSeriesSummable hnot_real
  have hereal : (((1 / 3 : ℝ) : EReal)) = (1 / 3 : EReal) := by
    rw [EReal.coe_div, EReal.coe_one]
    rfl
  rwa [hereal] at hle

/-- **Universal Newton–Dirichlet Divergence Synthesis (`s = 1 / 3`)**: if `0 ≤ c` (`c : ℕ → ℂ`)
and at every prime `p ∉ S` there exist local complex parameters `(α p, β p) ∈ ℂ × ℂ` (with NO
hypotheses on `‖α p‖`, `‖β p‖`, or `α p * β p`) such that
`w₀ * cubicNewtonEnergy (α p) (β p) ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re` for a fixed
weight `w₀ > 0`, then `¬ LSeriesSummable c (1 / 3 : ℂ)`. -/
theorem not_LSeriesSummable_one_third_of_newton_energy {c : ℕ → ℂ} (hc : 0 ≤ c)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime →
      w₀ * cubicNewtonEnergy (α p) (β p) ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re) :
    ¬ LSeriesSummable c (1 / 3 : ℂ) := by
  refine not_LSeriesSummable_one_third_of_prime_cube hc (by positivity : 0 < w₀ / 32) S ?_
  intro p hpS hp
  have huniv := one_div_thirty_two_le_cubicNewtonEnergy (α p) (β p)
  have hmul : w₀ / 32 ≤ w₀ * cubicNewtonEnergy (α p) (β p) := by
    calc
      w₀ / 32 = w₀ * (1 / 32) := by ring
      _ ≤ w₀ * cubicNewtonEnergy (α p) (β p) := mul_le_mul_of_nonneg_left huniv hw₀.le
  exact hmul.trans (hloc p hpS hp)

/-- **Universal Newton–Dirichlet Abscissa Lower Bound (`1 / 3 ≤ σ_a`)**: under the local cubic
Newton lower bound `w₀ * cubicNewtonEnergy (α p) (β p) ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re`
(`w₀ > 0`) at primes `p ∉ S` with `0 ≤ c`, the abscissa of absolute convergence satisfies
`(1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv c` (in particular `abscissaOfAbsConv c ≠ ⊥`). -/
theorem one_third_le_abscissaOfAbsConv_of_newton_energy {c : ℕ → ℂ} (hc : 0 ≤ c)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime →
      w₀ * cubicNewtonEnergy (α p) (β p) ≤ (c p).re + (c (p ^ 2)).re + (c (p ^ 3)).re) :
    (1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv c := by
  have hnot := not_LSeriesSummable_one_third_of_newton_energy hc hw₀ S α β hloc
  have hs : (((1 / 3 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by
    push_cast
    rfl
  have hnot_real : ¬ LSeriesSummable c (((1 / 3 : ℝ) : ℂ)) := by
    rwa [hs]
  have hle := le_abscissaOfAbsConv_of_not_LSeriesSummable hnot_real
  have hereal : (((1 / 3 : ℝ) : EReal)) = (1 / 3 : EReal) := by
    rw [EReal.coe_div, EReal.coe_one]
    rfl
  rwa [hereal] at hle

/-!
### 8. Sharpness of the `1 / 3` and `1` abscissa bounds on concrete Dirichlet series
-/

/-- Indicator arithmetic sequence of prime cubes `p ^ 3`, equal to `1` when `n = p ^ 3` for a
prime `p` and `0` otherwise. Models the extremal Satake specialization `(α_p, β_p) = (ω₃, ω̄₃)` at
every prime. -/
noncomputable def primeCubeIndicator (n : ℕ) : ℂ :=
  if n.minFac.Prime ∧ n.minFac ^ 3 = n then 1 else 0

lemma primeCubeIndicator_def (n : ℕ) :
    primeCubeIndicator n = if n.minFac.Prime ∧ n.minFac ^ 3 = n then 1 else 0 :=
  rfl

/-- Characterization of `primeCubeIndicator n = 1` as `∃ p, p.Prime ∧ p ^ 3 = n`. -/
lemma primeCubeIndicator_eq_one_iff (n : ℕ) :
    primeCubeIndicator n = 1 ↔ ∃ p : ℕ, p.Prime ∧ p ^ 3 = n := by
  rw [primeCubeIndicator_def]
  constructor
  · intro h
    by_cases hcond : n.minFac.Prime ∧ n.minFac ^ 3 = n
    · exact ⟨n.minFac, hcond.1, hcond.2⟩
    · rw [ite_eq_right hcond] at h
      exact absurd h zero_ne_one
  · rintro ⟨p, hp, rfl⟩
    have hmin : (p ^ 3).minFac = p := hp.pow_minFac (by decide : 3 ≠ 0)
    rw [ite_eq_left ⟨hmin.symm ▸ hp, by rw [hmin]⟩]

/-- Nonnegativity `0 ≤ primeCubeIndicator` in `ComplexOrder`. -/
lemma primeCubeIndicator_nonneg :
    0 ≤ primeCubeIndicator := by
  intro n
  change (0 : ℂ) ≤ primeCubeIndicator n
  rw [primeCubeIndicator_def]
  by_cases hcond : n.minFac.Prime ∧ n.minFac ^ 3 = n
  · rw [ite_eq_left hcond]
    exact zero_le_one
  · rw [ite_eq_right hcond]

@[simp]
lemma primeCubeIndicator_zero :
    primeCubeIndicator 0 = 0 := by
  rw [primeCubeIndicator_def, ite_eq_right]
  rintro ⟨_, h⟩
  simp only [Nat.minFac_zero] at h
  omega

@[simp]
lemma primeCubeIndicator_one :
    primeCubeIndicator 1 = 0 := by
  rw [primeCubeIndicator_def, ite_eq_right]
  rintro ⟨hp, _⟩
  rw [Nat.minFac_one] at hp
  exact Nat.not_prime_one hp

@[simp]
lemma primeCubeIndicator_prime {p : ℕ} (hp : p.Prime) :
    primeCubeIndicator p = 0 := by
  rw [primeCubeIndicator_def, ite_eq_right]
  rintro ⟨_, heq⟩
  rw [hp.minFac_eq] at heq
  have hlt : p ^ 1 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  rw [pow_one, heq] at hlt
  exact lt_irrefl p hlt

@[simp]
lemma primeCubeIndicator_prime_sq {p : ℕ} (hp : p.Prime) :
    primeCubeIndicator (p ^ 2) = 0 := by
  rw [primeCubeIndicator_def, ite_eq_right]
  rintro ⟨_, heq⟩
  rw [hp.pow_minFac (by decide : 2 ≠ 0)] at heq
  have hinj := Nat.pow_right_injective hp.two_le heq
  omega

@[simp]
lemma primeCubeIndicator_prime_cube {p : ℕ} (hp : p.Prime) :
    primeCubeIndicator (p ^ 3) = 1 :=
  (primeCubeIndicator_eq_one_iff (p ^ 3)).mpr ⟨p, hp, rfl⟩

/-- Non-summability of `LSeries primeCubeIndicator` at `s = 1 / 3`, derived from the Prime-Cube
Dirichlet Divergence Criterion. -/
theorem not_LSeriesSummable_primeCubeIndicator_one_third :
    ¬ LSeriesSummable primeCubeIndicator (1 / 3 : ℂ) := by
  refine not_LSeriesSummable_one_third_of_prime_cube primeCubeIndicator_nonneg zero_lt_one
    ∅ ?_
  intro p _ hp
  rw [primeCubeIndicator_prime hp, primeCubeIndicator_prime_sq hp, primeCubeIndicator_prime_cube hp]
  norm_num

/-- Summability of `LSeries primeCubeIndicator` at every real `y > 1 / 3`. -/
theorem LSeriesSummable_primeCubeIndicator_of_one_third_lt {y : ℝ} (hy : 1 / 3 < y) :
    LSeriesSummable primeCubeIndicator y := by
  rw [LSeriesSummable, ← summable_norm_iff]
  let cubeMap : Nat.Primes → ℕ := fun p ↦ p.val ^ 3
  have hinj : Function.Injective cubeMap := by
    intro p q hpq
    exact Subtype.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) hpq)
  rw [← hinj.summable_iff]
  · have hrpow : Summable (fun p : Nat.Primes ↦ (p.val : ℝ) ^ (-3 * y)) :=
      Nat.Primes.summable_rpow.mpr (by linarith)
    refine hrpow.congr fun p ↦ ?_
    change (p.val : ℝ) ^ (-3 * y) = ‖LSeries.term primeCubeIndicator y (p.val ^ 3)‖
    rw [norm_term_eq_re_div_rpow_of_nonneg primeCubeIndicator_nonneg y
      (pow_ne_zero 3 p.prop.ne_zero), primeCubeIndicator_prime_cube p.prop, Complex.one_re,
      one_div, Nat.cast_pow, ← Real.rpow_natCast (p.val : ℝ) 3,
      ← Real.rpow_mul (Nat.cast_nonneg p.val), ← Real.rpow_neg (Nat.cast_nonneg p.val)]
    congr 1
    ring
  · intro n hn
    by_cases hcond : n.minFac.Prime ∧ n.minFac ^ 3 = n
    · exfalso
      exact hn ⟨⟨n.minFac, hcond.1⟩, hcond.2⟩
    · have hzero : primeCubeIndicator n = 0 := by rw [primeCubeIndicator_def, ite_eq_right hcond]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [LSeries.term_zero, norm_zero]
      · rw [LSeries.term_of_ne_zero hn0, hzero, zero_div, norm_zero]

/-- **Exact Sharpness of the `1 / 3` Abscissa Lower Bound**: the prime-cube indicator series
satisfies `0 ≤ primeCubeIndicator` and `(primeCubeIndicator (p ^ 3)).re = 1` for every prime `p`,
and its abscissa of absolute convergence is **equal** to `1 / 3`. -/
theorem abscissaOfAbsConv_primeCubeIndicator :
    LSeries.abscissaOfAbsConv primeCubeIndicator = (1 / 3 : EReal) := by
  apply le_antisymm
  · have hle : LSeries.abscissaOfAbsConv primeCubeIndicator ≤ ((1 / 3 : ℝ) : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
        LSeriesSummable_primeCubeIndicator_of_one_third_lt hy
    have hereal : (((1 / 3 : ℝ) : EReal)) = (1 / 3 : EReal) := by
      rw [EReal.coe_div, EReal.coe_one]
      rfl
    rwa [hereal] at hle
  · refine one_third_le_abscissaOfAbsConv_of_prime_cube primeCubeIndicator_nonneg zero_lt_one
      ∅ ?_
    intro p _ hp
    rw [primeCubeIndicator_prime hp, primeCubeIndicator_prime_sq hp,
      primeCubeIndicator_prime_cube hp]
    norm_num

/-- **Exact Sharpness of the `1` Abscissa Lower Bound on Constant `1`**: applying our
Prime-First-Power Abscissa Lower Bound alongside the bounded-coefficient upper bound yields
`LSeries.abscissaOfAbsConv 1 = 1` and non-summability of `LSeries 1` at `s = 1`. -/
theorem abscissaOfAbsConv_const_one :
    ¬ LSeriesSummable 1 1 ∧ LSeries.abscissaOfAbsConv 1 = (1 : EReal) := by
  have hc0 : 0 ≤ (1 : ℕ → ℂ) := fun _ ↦ zero_le_one
  have hprime : ∀ p ∉ (∅ : Finset ℕ), p.Prime → (1 : ℝ) ≤ ((1 : ℕ → ℂ) p).re := by
    intro p _ _
    simp only [Pi.one_apply, Complex.one_re, le_rfl]
  refine ⟨not_LSeriesSummable_one_of_prime_re_le hc0 zero_lt_one ∅ hprime, le_antisymm ?_ ?_⟩
  · exact LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by simp only [Pi.one_apply,
      norm_one, le_rfl]⟩
  · exact one_le_abscissaOfAbsConv_of_prime_re_le hc0 zero_lt_one ∅ hprime

end ModularSymbols.LandauDirichlet.PrimeDivergence
