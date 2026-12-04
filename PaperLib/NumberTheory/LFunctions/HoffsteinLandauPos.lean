module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Hoffstein–Ramakrishnan Rankin–Selberg Positivity and Landau Zero Exclusion

This module develops local Satake positivity, real positive Dirichlet-series monotonicity on
$\sigma > 1$, and Landau's partial-fraction optimization underlying Hoffstein and Ramakrishnan's
exclusion of real zeros near $s = 1$ for self-dual cuspidal automorphic $L$-functions:

1. **Unramified Satake parameters and auxiliary local coefficients**: `conjSatake`,
   `satakePowerSum`, `rankinSelfPowerSum`, `hoffsteinLocalCoeff` factoring as
   `Complex.normSq (1 + satakePowerSum α m) ≥ 0`, vanishing iff `satakePowerSum α m = -1`,
   `hoffsteinRealCoeff`, Ramanujan bound `(n + 1) ^ 2`, and `trigPositivityKernel` /
   `sq_one_add_two_cos`.
2. **Summable positive Dirichlet series on $\sigma > 1$**: `posDirichletSeries`,
   `IsSummablePosDirichlet`, truncation and unit bounds, antitone monotonicity, $p$-series
   comparison, and `logDerivDirichlet` with interior summability `IsSummableLogDirichlet` on
   $\sigma_1 < \sigma_2$.
3. **Landau positivity and self-dual cuspidal zero exclusion**: `LandauPoleZeroTriple`,
   `RealZeroPair`, `landauOptimalStep`, Landau's width `(√M - √μ) ^ 2 / B ≤ 1 - β`,
   Hoffstein–Ramakrishnan Theorem A (`μ = 2, M = 4 * r`, `6 - 4 * √2 > 1 / 3`,
   `hoffsteinConductorWidth`), and two-zero repulsion.
4. **Ground realizations ($n = 2, 3$)**: closed rank-$2$/$3$ Satake tuples, finite/infinite
   Dirichlet series, and explicit triples and zero pairs.
5. **Sharpness and obstructions**: $M = \mu = 2$, signed $a_0 = 1, a_1 = -4$, Eisenstein pole
   inflation $\mu = 13 > 4$, local vanishing at $p_m(\alpha) = -1$, and strict optimality of $t_*$.

## Main declarations

- `conjSatake`, `satakePowerSum`, `rankinSelfPowerSum`, `hoffsteinLocalCoeff`,
  `hoffsteinRealCoeff`, `trigPositivityKernel`, `hoffsteinLocalCoeff_eq_normSq`,
  `hoffsteinLocalCoeff_eq_zero_iff`, `hoffsteinLocalCoeff_le_ramanujan`, `sq_one_add_two_cos`.
- `posDirichletSeries`, `IsSummablePosDirichlet`, `logDerivDirichlet`, `IsSummableLogDirichlet`,
  `posDirichletSeries_nonneg`, `le_posDirichletSeries_zero`, `posDirichletSeries_antitone`,
  `isSummablePosDirichlet_of_bounded`, `isSummableLogDirichlet_of_lt`.
- `LandauPoleZeroTriple`, `RealZeroPair`, `IsSupercriticalTriple`, `landauExcess`,
  `landauOptimalStep`, `landauOptimalAbscissa`, `landauZeroFreeWidth`, `selfDualCuspTriple`,
  `hoffsteinConductorWidth`, `twoZeroCombinedTriple`, `landau_zero_free_interval`,
  `one_third_lt_six_sub_four_sqrt_two`, `hoffstein_selfDual_zero_free`,
  `hoffstein_conductor_zero_free`, `landau_two_zero_repulsion`.
- `rankTwoTrivialSatake`, `rankTwoImagSatake`, `rankTwoCubicSatake`, `rankTwoDegenerateSatake`,
  `rankThreeSelfDualSatake`, `rankThreeTrivialSatake`, `twoTermPosSeq`, `harmonicRpowSeq`,
  `groundSelfDualTriple`, `groundRepulsionPair`.
- `criticalSiegelTriple`, `signedCounterexampleSeq`, `eisensteinFourfoldPole`,
  `landau_critical_siegel_obstruction`, `posDirichletSeries_signed_neg`,
  `eisenstein_pole_inflation_obstruction`, `not_exists_pos_lower_hoffsteinLocal`.

## Mathematical references

- J. Hoffstein and D. Ramakrishnan, *Siegel zeros and cusp forms*, Duke Math. J. **77** (1995),
  no. 2, 271–304, Sections 2–3 and Theorem A.
- E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. **2** (1918), 52–154.
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.LFunctions.HoffsteinLandauPos

/-! ### Section 1: Unramified Satake Parameters and Rankin–Selberg Local Positivity -/

section LocalSatake

/-- Contragredient (complex-conjugate) unramified local Satake family `i ↦ conj (α i)` in rank
`n`. -/
def conjSatake {n : ℕ} (α : Fin n → ℂ) (i : Fin n) : ℂ := starRingEnd ℂ (α i)

/-- Pointwise evaluation of `conjSatake`. -/
@[scoped simp] theorem conjSatake_apply {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    conjSatake α i = starRingEnd ℂ (α i) :=
  rfl

/-- Contragredient conjugation on local Satake parameters is an involution. -/
@[scoped simp] theorem conjSatake_conjSatake {n : ℕ} (α : Fin n → ℂ) :
    conjSatake (conjSatake α) = α := by
  funext i
  simp only [conjSatake, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The `m`-th power sum `p_m(α) = ∑ i : Fin n, (α i) ^ m` determining the prime-power local
logarithmic-derivative coefficient of a degree-`n` Euler factor. -/
def satakePowerSum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ℂ := ∑ i : Fin n, (α i) ^ m

/-- At exponent `m = 0`, `satakePowerSum α 0` equals the rank `n`. -/
@[scoped simp] theorem satakePowerSum_zero {n : ℕ} (α : Fin n → ℂ) :
    satakePowerSum α 0 = (n : ℂ) := by
  simp only [satakePowerSum, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Power sum of the contragredient Satake family equals the conjugate of `satakePowerSum`. -/
theorem satakePowerSum_conjSatake {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    satakePowerSum (conjSatake α) m = starRingEnd ℂ (satakePowerSum α m) := by
  simp only [satakePowerSum, conjSatake, map_sum, map_pow]

/-- The real parts of `satakePowerSum` for `α` and `conjSatake α` coincide. -/
theorem re_satakePowerSum_conjSatake {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    (satakePowerSum (conjSatake α) m).re = (satakePowerSum α m).re := by
  rw [satakePowerSum_conjSatake, Complex.conj_re]

/-- Rankin–Selberg self-convolution `m`-th power sum `|p_m(α)|^2 = Complex.normSq (p_m(α))` for
`L(s, π × π̃)`. -/
def rankinSelfPowerSum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ℝ := Complex.normSq (satakePowerSum α m)

/-- Every local Rankin–Selberg self-convolution coefficient `rankinSelfPowerSum α m` is
nonnegative. -/
theorem rankinSelfPowerSum_nonneg {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : 0 ≤ rankinSelfPowerSum α m :=
  Complex.normSq_nonneg (satakePowerSum α m)

/-- At exponent `m = 0`, `rankinSelfPowerSum α 0` equals `n ^ 2`. -/
@[scoped simp] theorem rankinSelfPowerSum_zero {n : ℕ} (α : Fin n → ℂ) :
    rankinSelfPowerSum α 0 = (n : ℝ) ^ 2 := by
  rw [rankinSelfPowerSum, satakePowerSum_zero, Complex.normSq_eq_norm_sq, Complex.norm_natCast]

/-- Contragredient invariance of `rankinSelfPowerSum`. -/
@[scoped simp] theorem rankinSelfPowerSum_conjSatake {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    rankinSelfPowerSum (conjSatake α) m = rankinSelfPowerSum α m := by
  rw [rankinSelfPowerSum, satakePowerSum_conjSatake, Complex.normSq_conj, rankinSelfPowerSum]

/-- Complex-cast factorization of `rankinSelfPowerSum` as `p_m(α) * p_m(conjSatake α)`. -/
theorem ofReal_rankinSelfPowerSum {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    (rankinSelfPowerSum α m : ℂ) = satakePowerSum α m * satakePowerSum (conjSatake α) m := by
  rw [satakePowerSum_conjSatake, Complex.mul_conj, rankinSelfPowerSum]

/-- Tensor-product expansion: summing `(α i * conjSatake α j) ^ m` over all `n ^ 2` pairwise
products recovers `rankinSelfPowerSum α m`. -/
theorem doubleSum_mul_conjSatake_pow {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, (α i * conjSatake α j) ^ m) =
      (rankinSelfPowerSum α m : ℂ) := by
  rw [ofReal_rankinSelfPowerSum, satakePowerSum, satakePowerSum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  exact mul_pow (α i) (conjSatake α j) m

/-- Hoffstein–Ramakrishnan's local logarithmic-derivative coefficient
`1 + |p_m(α)|^2 + Re(p_m(α)) + Re(conj(p_m(α)))` for the auxiliary Rankin–Selberg product
`ζ_F(s) L(s, π × π̃) L(s, π) L(s, π̃)`. -/
def hoffsteinLocalCoeff {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ℝ :=
  1 + Complex.normSq (satakePowerSum α m) + (satakePowerSum α m).re +
    (starRingEnd ℂ (satakePowerSum α m)).re

/-- Simplified real-part formula `1 + Complex.normSq (satakePowerSum α m) + 2 * Re(p_m(α))` for
`hoffsteinLocalCoeff`. -/
theorem hoffsteinLocalCoeff_eq_two_re {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : hoffsteinLocalCoeff α m =
      1 + Complex.normSq (satakePowerSum α m) + 2 * (satakePowerSum α m).re := by
  simp only [hoffsteinLocalCoeff, Complex.conj_re]
  ring

/-- Exact norm-square identity `hoffsteinLocalCoeff α m = Complex.normSq (1 + p_m(α))`. -/
theorem hoffsteinLocalCoeff_eq_normSq {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    hoffsteinLocalCoeff α m = Complex.normSq (1 + satakePowerSum α m) := by
  rw [hoffsteinLocalCoeff_eq_two_re, Complex.normSq_add, Complex.normSq_one, one_mul,
    Complex.conj_re]

/-- Contragredient symmetry of `hoffsteinLocalCoeff`. -/
@[scoped simp] theorem hoffsteinLocalCoeff_conjSatake {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    hoffsteinLocalCoeff (conjSatake α) m = hoffsteinLocalCoeff α m := by
  rw [hoffsteinLocalCoeff_eq_normSq, hoffsteinLocalCoeff_eq_normSq, satakePowerSum_conjSatake]
  have hmap : (1 : ℂ) + starRingEnd ℂ (satakePowerSum α m) =
      starRingEnd ℂ (1 + satakePowerSum α m) := by
    simp only [map_add, map_one]
  rw [hmap, Complex.normSq_conj]

/-- At `m = 0`, `hoffsteinLocalCoeff α 0` equals `(n + 1) ^ 2`. -/
@[scoped simp] theorem hoffsteinLocalCoeff_zero {n : ℕ} (α : Fin n → ℂ) :
    hoffsteinLocalCoeff α 0 = ((n : ℝ) + 1) ^ 2 := by
  rw [hoffsteinLocalCoeff_eq_normSq, satakePowerSum_zero]
  have hcast : (1 : ℂ) + (n : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.normSq_ofReal]
  ring

/-- Every local auxiliary coefficient `hoffsteinLocalCoeff α m` is nonnegative. -/
theorem hoffsteinLocalCoeff_nonneg {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    0 ≤ hoffsteinLocalCoeff α m := by
  rw [hoffsteinLocalCoeff_eq_normSq]
  exact Complex.normSq_nonneg (1 + satakePowerSum α m)

/-- Exact vanishing characterization: `hoffsteinLocalCoeff α m = 0` if and only if the local power
sum `satakePowerSum α m` equals `-1`. -/
theorem hoffsteinLocalCoeff_eq_zero_iff {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    hoffsteinLocalCoeff α m = 0 ↔ satakePowerSum α m = -1 := by
  rw [hoffsteinLocalCoeff_eq_normSq, Complex.normSq_eq_zero]
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_right h
  · intro h
    rw [h, add_neg_cancel]

/-- Strict positivity characterization: `0 < hoffsteinLocalCoeff α m` if and only if
`satakePowerSum α m ≠ -1`. -/
theorem hoffsteinLocalCoeff_pos_iff {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    0 < hoffsteinLocalCoeff α m ↔ satakePowerSum α m ≠ -1 := by
  constructor
  · intro hpos hneg
    have hz : hoffsteinLocalCoeff α m = 0 :=
      (hoffsteinLocalCoeff_eq_zero_iff α m).mpr hneg
    linarith
  · intro hne
    have hnonneg : 0 ≤ hoffsteinLocalCoeff α m := hoffsteinLocalCoeff_nonneg α m
    have hnz : hoffsteinLocalCoeff α m ≠ 0 :=
      mt (hoffsteinLocalCoeff_eq_zero_iff α m).mp hne
    exact lt_of_le_of_ne hnonneg hnz.symm

/-- Self-dual real-trace local auxiliary polynomial `1 + u ^ 2 + 2 * u`. -/
def hoffsteinRealCoeff (u : ℝ) : ℝ := 1 + u ^ 2 + 2 * u

/-- Exact square identity `hoffsteinRealCoeff u = (1 + u) ^ 2` for real local traces. -/
theorem hoffsteinRealCoeff_eq_sq (u : ℝ) : hoffsteinRealCoeff u = (1 + u) ^ 2 := by
  rw [hoffsteinRealCoeff]
  ring

/-- Nonnegativity of `hoffsteinRealCoeff u` for all `u : ℝ`. -/
theorem hoffsteinRealCoeff_nonneg (u : ℝ) : 0 ≤ hoffsteinRealCoeff u := by
  rw [hoffsteinRealCoeff_eq_sq]
  exact sq_nonneg (1 + u)

/-- Vanishing criterion `hoffsteinRealCoeff u = 0 ↔ u = -1` for real local traces. -/
theorem hoffsteinRealCoeff_eq_zero_iff (u : ℝ) : hoffsteinRealCoeff u = 0 ↔ u = -1 := by
  rw [hoffsteinRealCoeff_eq_sq, sq_eq_zero_iff]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Self-dual specialization: whenever `satakePowerSum α m` has vanishing imaginary part,
`hoffsteinLocalCoeff α m` reduces to `hoffsteinRealCoeff (satakePowerSum α m).re`. -/
theorem hoffsteinLocalCoeff_eq_realCoeff_of_im_eq_zero {n : ℕ} (α : Fin n → ℂ) (m : ℕ)
    (him : (satakePowerSum α m).im = 0) :
    hoffsteinLocalCoeff α m = hoffsteinRealCoeff (satakePowerSum α m).re := by
  rw [hoffsteinLocalCoeff_eq_two_re, Complex.normSq_apply, him, hoffsteinRealCoeff]
  ring

/-- Norm bound `‖satakePowerSum α m‖ ≤ n * R ^ m` for any local Satake bound `‖α i‖ ≤ R`. -/
theorem norm_satakePowerSum_le_of_norm_le {n : ℕ} (α : Fin n → ℂ) (m : ℕ) {R : ℝ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ R) :
    ‖satakePowerSum α m‖ ≤ (n : ℝ) * R ^ m := by
  calc
    ‖satakePowerSum α m‖ ≤ ∑ i : Fin n, ‖(α i) ^ m‖ := norm_sum_le Finset.univ _
    _ = ∑ i : Fin n, ‖α i‖ ^ m := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      exact norm_pow (α i) m
    _ ≤ Finset.univ.card • (R ^ m) := by
      refine Finset.sum_le_card_nsmul Finset.univ (fun i ↦ ‖α i‖ ^ m) (R ^ m) (fun i _ ↦ ?_)
      exact pow_le_pow_left₀ (norm_nonneg (α i)) (hα i) m
    _ = (n : ℝ) * R ^ m := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Tempered Ramanujan norm bound `‖satakePowerSum α m‖ ≤ n` when `∀ i, ‖α i‖ ≤ 1`. -/
theorem norm_satakePowerSum_le_card_of_tempered {n : ℕ} (α : Fin n → ℂ) (m : ℕ)
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) :
    ‖satakePowerSum α m‖ ≤ (n : ℝ) := by
  have h1 : ‖satakePowerSum α m‖ ≤ (n : ℝ) * (1 : ℝ) ^ m :=
    norm_satakePowerSum_le_of_norm_le α m hα
  simpa only [one_pow, mul_one] using h1

/-- Tempered Ramanujan bound `rankinSelfPowerSum α m ≤ n ^ 2` when `∀ i, ‖α i‖ ≤ 1`. -/
theorem rankinSelfPowerSum_le_sq_of_tempered {n : ℕ} (α : Fin n → ℂ) (m : ℕ)
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) :
    rankinSelfPowerSum α m ≤ (n : ℝ) ^ 2 := by
  rw [rankinSelfPowerSum, Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_satakePowerSum_le_card_of_tempered α m hα) 2

/-- General local upper bound `hoffsteinLocalCoeff α m ≤ (1 + n * R ^ m) ^ 2` when `‖α i‖ ≤ R`. -/
theorem hoffsteinLocalCoeff_le_of_norm_le {n : ℕ} (α : Fin n → ℂ) (m : ℕ) {R : ℝ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ R) :
    hoffsteinLocalCoeff α m ≤ (1 + (n : ℝ) * R ^ m) ^ 2 := by
  rw [hoffsteinLocalCoeff_eq_normSq, Complex.normSq_eq_norm_sq]
  have htri : ‖(1 : ℂ) + satakePowerSum α m‖ ≤ 1 + (n : ℝ) * R ^ m := by
    calc
      ‖(1 : ℂ) + satakePowerSum α m‖ ≤ ‖(1 : ℂ)‖ + ‖satakePowerSum α m‖ :=
        norm_add_le 1 (satakePowerSum α m)
      _ = 1 + ‖satakePowerSum α m‖ := by rw [norm_one]
      _ ≤ 1 + (n : ℝ) * R ^ m :=
        add_le_add_right (norm_satakePowerSum_le_of_norm_le α m hα) 1
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Tempered Ramanujan upper bound: if `‖α i‖ ≤ 1` for every `i : Fin n`, then
`hoffsteinLocalCoeff α m ≤ (n + 1) ^ 2`. -/
theorem hoffsteinLocalCoeff_le_ramanujan {n : ℕ} (α : Fin n → ℂ) (m : ℕ)
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) :
    hoffsteinLocalCoeff α m ≤ ((n : ℝ) + 1) ^ 2 := by
  have h := hoffsteinLocalCoeff_le_of_norm_le α m hα
  have heq : (1 + (n : ℝ) * (1 : ℝ) ^ m) ^ 2 = ((n : ℝ) + 1) ^ 2 := by ring
  linarith

/-- Vertical-line trigonometric positivity kernel `3 + 4 * cos θ + 2 * cos (2 * θ)`. -/
noncomputable def trigPositivityKernel (θ : ℝ) : ℝ := 3 + 4 * Real.cos θ + 2 * Real.cos (2 * θ)

/-- Exact trigonometric square identity
`(1 + 2 * Real.cos θ) ^ 2 = 3 + 4 * Real.cos θ + 2 * Real.cos (2 * θ)`. -/
theorem sq_one_add_two_cos (θ : ℝ) :
    (1 + 2 * Real.cos θ) ^ 2 = 3 + 4 * Real.cos θ + 2 * Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  ring

/-- Equivalence between `trigPositivityKernel θ` and the square `(1 + 2 * Real.cos θ) ^ 2`. -/
theorem trigPositivityKernel_eq_sq (θ : ℝ) :
    trigPositivityKernel θ = (1 + 2 * Real.cos θ) ^ 2 := by
  rw [trigPositivityKernel, ← sq_one_add_two_cos]

/-- Nonnegativity `0 ≤ trigPositivityKernel θ` for all real angles `θ`. -/
theorem trigPositivityKernel_nonneg (θ : ℝ) : 0 ≤ trigPositivityKernel θ := by
  rw [trigPositivityKernel_eq_sq]
  exact sq_nonneg (1 + 2 * Real.cos θ)

/-- Sharp upper bound `trigPositivityKernel θ ≤ 9` for all real angles `θ`. -/
theorem trigPositivityKernel_le_nine (θ : ℝ) : trigPositivityKernel θ ≤ 9 := by
  rw [trigPositivityKernel_eq_sq]
  have hc1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hc2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- Exact vanishing characterization `trigPositivityKernel θ = 0 ↔ Real.cos θ = -1 / 2`. -/
theorem trigPositivityKernel_eq_zero_iff (θ : ℝ) :
    trigPositivityKernel θ = 0 ↔ Real.cos θ = -1 / 2 := by
  rw [trigPositivityKernel_eq_sq, sq_eq_zero_iff]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Unitary `SU(2)` Satake specialization: when `satakePowerSum α m = 2 * cos θ`, the local
auxiliary coefficient `hoffsteinLocalCoeff α m` coincides with `trigPositivityKernel θ`. -/
theorem hoffsteinLocalCoeff_eq_trigKernel {n : ℕ} (α : Fin n → ℂ) (m : ℕ) (θ : ℝ)
    (hsum : satakePowerSum α m = (2 * Real.cos θ : ℝ)) :
    hoffsteinLocalCoeff α m = trigPositivityKernel θ := by
  rw [hoffsteinLocalCoeff_eq_normSq, hsum]
  have hcast : (1 : ℂ) + ((2 * Real.cos θ : ℝ) : ℂ) = ((1 + 2 * Real.cos θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.normSq_ofReal, trigPositivityKernel_eq_sq]
  ring

end LocalSatake

/-! ### Section 2: Genuine Summable Positive Dirichlet Series and Maclaurin Monotonicity -/

section PositiveDirichletSeries

/-- Real Dirichlet series `∑' k : ℕ, a k * (k + 1) ^ (-σ)` indexed by `m = k + 1 ≥ 1` so every
base `(k + 1 : ℝ) ≥ 1` is strictly positive. -/
noncomputable def posDirichletSeries (a : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ∑' k : ℕ, a k * ((k + 1 : ℕ) : ℝ) ^ (-σ)

/-- Explicit coefficientwise nonnegativity and convergence predicate for `posDirichletSeries a`
at real abscissa `σ`. -/
def IsSummablePosDirichlet (a : ℕ → ℝ) (σ : ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ a k) ∧ Summable (fun k : ℕ ↦ a k * ((k + 1 : ℕ) : ℝ) ^ (-σ))

/-- Higher logarithmic-derivative real Dirichlet series
`∑' k : ℕ, a k * (log (k + 1)) ^ r * (k + 1) ^ (-σ)` representing `(-1)^r F^{(r)}(σ)`. -/
noncomputable def logDerivDirichlet (r : ℕ) (a : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ∑' k : ℕ, a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ)

/-- Explicit coefficientwise nonnegativity and convergence predicate for the `r`-th logarithmic
derivative series `logDerivDirichlet r a` at real abscissa `σ`. -/
def IsSummableLogDirichlet (r : ℕ) (a : ℕ → ℝ) (σ : ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ a k) ∧
    Summable (fun k : ℕ ↦ a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ))

/-- At order `r = 0`, `logDerivDirichlet 0 a σ` coincides with `posDirichletSeries a σ`. -/
@[scoped simp] theorem logDerivDirichlet_zero (a : ℕ → ℝ) (σ : ℝ) :
    logDerivDirichlet 0 a σ = posDirichletSeries a σ := by
  simp only [logDerivDirichlet, pow_zero, mul_one, posDirichletSeries]

private theorem nat_succ_cast_ge_one (k : ℕ) : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)

private theorem nat_succ_cast_pos (k : ℕ) : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
  lt_of_lt_of_le zero_lt_one (nat_succ_cast_ge_one k)

private theorem rpow_neg_antitone_succ (k : ℕ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ((k + 1 : ℕ) : ℝ) ^ (-σ₂) ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ₁) :=
  Real.rpow_le_rpow_of_exponent_le (nat_succ_cast_ge_one k) (neg_le_neg hσ)

/-- Nonnegativity `0 ≤ posDirichletSeries a σ` whenever `IsSummablePosDirichlet a σ` holds. -/
theorem posDirichletSeries_nonneg {a : ℕ → ℝ} {σ : ℝ} (h : IsSummablePosDirichlet a σ) :
    0 ≤ posDirichletSeries a σ := by
  refine tsum_nonneg (fun k ↦ ?_)
  exact mul_nonneg (h.1 k) (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ))

/-- Finite partial-sum lower bound for `posDirichletSeries a σ` under `IsSummablePosDirichlet`. -/
theorem partialSum_le_posDirichletSeries {a : ℕ → ℝ} {σ : ℝ}
    (h : IsSummablePosDirichlet a σ) (N : ℕ) :
    (∑ k ∈ Finset.range N, a k * ((k + 1 : ℕ) : ℝ) ^ (-σ)) ≤ posDirichletSeries a σ := by
  rw [posDirichletSeries]
  refine h.2.sum_le_tsum (Finset.range N) (fun k _ ↦ ?_)
  exact mul_nonneg (h.1 k) (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ))

/-- Individual term lower bound `a k * (k + 1) ^ (-σ) ≤ posDirichletSeries a σ`. -/
theorem term_le_posDirichletSeries {a : ℕ → ℝ} {σ : ℝ} (h : IsSummablePosDirichlet a σ) (k : ℕ) :
    a k * ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ posDirichletSeries a σ := by
  rw [posDirichletSeries]
  refine h.2.le_tsum k (fun j _ ↦ ?_)
  exact mul_nonneg (h.1 j) (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos j)) (-σ))

/-- Unit-index (`m = 1`, `k = 0`) lower bound `a 0 ≤ posDirichletSeries a σ`. -/
theorem le_posDirichletSeries_zero {a : ℕ → ℝ} {σ : ℝ} (h : IsSummablePosDirichlet a σ) :
    a 0 ≤ posDirichletSeries a σ := by
  have h0 := term_le_posDirichletSeries h 0
  have hone : (((0 + 1 : ℕ) : ℝ) ^ (-σ)) = 1 := by norm_num
  rw [hone, mul_one] at h0
  exact h0

/-- Two-term lower bound `a 0 + a 1 * 2 ^ (-σ) ≤ posDirichletSeries a σ`. -/
theorem twoTerm_le_posDirichletSeries {a : ℕ → ℝ} {σ : ℝ} (h : IsSummablePosDirichlet a σ) :
    a 0 + a 1 * (2 : ℝ) ^ (-σ) ≤ posDirichletSeries a σ := by
  have h2 := partialSum_le_posDirichletSeries h 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  have hcast0 : (((0 + 1 : ℕ) : ℝ) ^ (-σ)) = 1 := by norm_num
  have hcast1 : (((1 + 1 : ℕ) : ℝ) ^ (-σ)) = (2 : ℝ) ^ (-σ) := by norm_num
  rw [hcast0, mul_one, hcast1] at h2
  exact h2

/-- Strict positivity criterion: under `IsSummablePosDirichlet a σ`, `0 < posDirichletSeries a σ`
if and only if at least one coefficient `a k` is strictly positive. -/
theorem posDirichletSeries_pos_iff {a : ℕ → ℝ} {σ : ℝ} (h : IsSummablePosDirichlet a σ) :
    0 < posDirichletSeries a σ ↔ ∃ k : ℕ, 0 < a k := by
  constructor
  · intro hpos
    by_contra h_all
    push Not at h_all
    have hzero : ∀ k : ℕ, a k = 0 := fun k ↦ le_antisymm (h_all k) (h.1 k)
    have hsum_zero : posDirichletSeries a σ = 0 := by
      simp only [posDirichletSeries, hzero, zero_mul, tsum_zero]
    linarith
  · rintro ⟨k, hk⟩
    have hpow : 0 < ((k + 1 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_pos_of_pos (nat_succ_cast_pos k) (-σ)
    exact lt_of_lt_of_le (mul_pos hk hpow) (term_le_posDirichletSeries h k)

/-- Rightward abscissa propagation: if `IsSummablePosDirichlet a σ₁` holds and `σ₁ ≤ σ₂`, then
`IsSummablePosDirichlet a σ₂` also holds. -/
theorem isSummablePosDirichlet_of_le {a : ℕ → ℝ} {σ₁ σ₂ : ℝ}
    (h₁ : IsSummablePosDirichlet a σ₁) (hσ : σ₁ ≤ σ₂) :
    IsSummablePosDirichlet a σ₂ := by
  refine ⟨h₁.1, ?_⟩
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) h₁.2
  · exact mul_nonneg (h₁.1 k) (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ₂))
  · exact mul_le_mul_of_nonneg_left (rpow_neg_antitone_succ k hσ) (h₁.1 k)

/-- Antitone monotonicity of positive Dirichlet series: for `σ₁ ≤ σ₂` (in particular on
`1 < σ₁ ≤ σ₂`), `posDirichletSeries a σ₂ ≤ posDirichletSeries a σ₁`. -/
theorem posDirichletSeries_antitone {a : ℕ → ℝ} {σ₁ σ₂ : ℝ}
    (h₁ : IsSummablePosDirichlet a σ₁) (hσ : σ₁ ≤ σ₂) :
    posDirichletSeries a σ₂ ≤ posDirichletSeries a σ₁ := by
  have h₂ : IsSummablePosDirichlet a σ₂ := isSummablePosDirichlet_of_le h₁ hσ
  rw [posDirichletSeries, posDirichletSeries]
  refine h₂.2.tsum_le_tsum (fun k ↦ ?_) h₁.2
  exact mul_le_mul_of_nonneg_left (rpow_neg_antitone_succ k hσ) (h₁.1 k)

/-- Finitely supported nonnegative sequences satisfy `IsSummablePosDirichlet` at every real
abscissa `σ : ℝ`. -/
theorem isSummablePosDirichlet_of_support_subset {a : ℕ → ℝ} (σ : ℝ) (N : ℕ)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (ha_zero : ∀ k : ℕ, N ≤ k → a k = 0) :
    IsSummablePosDirichlet a σ := by
  refine ⟨ha_nonneg, summable_of_ne_finset_zero (s := Finset.range N) (fun k hk ↦ ?_)⟩
  rw [Finset.mem_range, not_lt] at hk
  rw [ha_zero k hk, zero_mul]

/-- Exact finite-sum evaluation of `posDirichletSeries` for sequences supported in `range N`. -/
theorem posDirichletSeries_eq_sum_of_support {a : ℕ → ℝ} (σ : ℝ) (N : ℕ)
    (ha_zero : ∀ k : ℕ, N ≤ k → a k = 0) :
    posDirichletSeries a σ = ∑ k ∈ Finset.range N, a k * ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
  rw [posDirichletSeries]
  refine tsum_eq_sum (s := Finset.range N) (fun k hk ↦ ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [ha_zero k hk, zero_mul]

/-- Shifted Riemann `p`-series convergence: `∑' k : ℕ, (k + 1) ^ (-σ)` is summable for `σ > 1`. -/
theorem summable_nat_succ_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h1 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  have h2 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) := (summable_nat_add_iff 1).mpr h1
  exact h2.congr (fun k ↦ (Real.rpow_neg (Nat.cast_nonneg (k + 1)) σ).symm)

/-- Any nonnegative bounded sequence `0 ≤ a k ≤ C` satisfies `IsSummablePosDirichlet a σ` on
`σ > 1`. -/
theorem isSummablePosDirichlet_of_bounded {a : ℕ → ℝ} {C σ : ℝ} (hσ : 1 < σ)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (ha_le : ∀ k : ℕ, a k ≤ C) :
    IsSummablePosDirichlet a σ := by
  refine ⟨ha_nonneg, Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_nat_succ_rpow_neg hσ).mul_left C)⟩
  · exact mul_nonneg (ha_nonneg k) (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ))
  · exact mul_le_mul_of_nonneg_right (ha_le k)
      (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ))

/-- Tempered Satake Dirichlet-series summability: for any sequence of tempered rank-`n` Satake
families `α : ℕ → Fin n → ℂ` and exponents `m : ℕ → ℕ`, the auxiliary sequence
`k ↦ hoffsteinLocalCoeff (α k) (m k)` satisfies `IsSummablePosDirichlet` for every `σ > 1`. -/
theorem isSummablePosDirichlet_hoffsteinSeq {n : ℕ} (α : ℕ → Fin n → ℂ) (m : ℕ → ℕ)
    (hα : ∀ k : ℕ, ∀ i : Fin n, ‖α k i‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    IsSummablePosDirichlet (fun k ↦ hoffsteinLocalCoeff (α k) (m k)) σ :=
  isSummablePosDirichlet_of_bounded hσ
    (fun k ↦ hoffsteinLocalCoeff_nonneg (α k) (m k))
    (fun k ↦ hoffsteinLocalCoeff_le_ramanujan (α k) (m k) (hα k))

/-- Nonnegativity `0 ≤ logDerivDirichlet r a σ` for every derivative order `r : ℕ` under
`IsSummableLogDirichlet r a σ`. -/
theorem logDerivDirichlet_nonneg {r : ℕ} {a : ℕ → ℝ} {σ : ℝ}
    (h : IsSummableLogDirichlet r a σ) : 0 ≤ logDerivDirichlet r a σ := by
  refine tsum_nonneg (fun k ↦ mul_nonneg (mul_nonneg (h.1 k)
    (pow_nonneg (Real.log_nonneg (nat_succ_cast_ge_one k)) r))
    (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ)))

/-- Rightward abscissa monotonicity of `IsSummableLogDirichlet r a` and `logDerivDirichlet r a`
on `σ₁ ≤ σ₂`. -/
theorem logDerivDirichlet_antitone {r : ℕ} {a : ℕ → ℝ} {σ₁ σ₂ : ℝ}
    (h₁ : IsSummableLogDirichlet r a σ₁) (hσ : σ₁ ≤ σ₂) :
    IsSummableLogDirichlet r a σ₂ ∧ logDerivDirichlet r a σ₂ ≤ logDerivDirichlet r a σ₁ := by
  have hle : ∀ k : ℕ,
      a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ₂) ≤
        a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ₁) := by
    intro k
    refine mul_le_mul_of_nonneg_left (rpow_neg_antitone_succ k hσ) ?_
    exact mul_nonneg (h₁.1 k) (pow_nonneg (Real.log_nonneg (nat_succ_cast_ge_one k)) r)
  have hnn : ∀ k : ℕ,
      0 ≤ a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ₂) := by
    intro k
    exact mul_nonneg
      (mul_nonneg (h₁.1 k) (pow_nonneg (Real.log_nonneg (nat_succ_cast_ge_one k)) r))
      (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ₂))
  have hs₂ : Summable
      (fun k : ℕ ↦ a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ₂)) :=
    Summable.of_nonneg_of_le hnn hle h₁.2
  exact ⟨⟨h₁.1, hs₂⟩, hs₂.tsum_le_tsum hle h₁.2⟩

private theorem log_pow_le_rpow_succ {δ : ℝ} (hδ : 0 < δ) (r : ℕ) (k : ℕ) :
    (Real.log ((k + 1 : ℕ) : ℝ)) ^ r ≤ (1 / δ) ^ r * ((k + 1 : ℕ) : ℝ) ^ ((r : ℝ) * δ) := by
  have hx1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := nat_succ_cast_ge_one k
  have hxpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := nat_succ_cast_pos k
  have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg hx1
  have hypos : 0 < ((k + 1 : ℕ) : ℝ) ^ δ := Real.rpow_pos_of_pos hxpos δ
  have hlog_le : Real.log (((k + 1 : ℕ) : ℝ) ^ δ) ≤ ((k + 1 : ℕ) : ℝ) ^ δ := by
    have hsub := Real.log_le_sub_one_of_pos hypos
    linarith
  rw [Real.log_rpow hxpos δ] at hlog_le
  have hsingle : Real.log ((k + 1 : ℕ) : ℝ) ≤ (1 / δ) * ((k + 1 : ℕ) : ℝ) ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hδ]
    exact hlog_le
  calc
    (Real.log ((k + 1 : ℕ) : ℝ)) ^ r
        ≤ ((1 / δ) * ((k + 1 : ℕ) : ℝ) ^ δ) ^ r := pow_le_pow_left₀ hlog_nn hsingle r
    _ = (1 / δ) ^ r * (((k + 1 : ℕ) : ℝ) ^ δ) ^ r := mul_pow (1 / δ) _ r
    _ = (1 / δ) ^ r * ((k + 1 : ℕ) : ℝ) ^ ((r : ℝ) * δ) := by
      rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ δ) r,
        ← Real.rpow_mul (le_of_lt hxpos) δ (r : ℝ), mul_comm δ (r : ℝ)]

/-- Automatic interior summability of all higher logarithmic derivatives: if
`IsSummablePosDirichlet a σ₁` holds and `σ₁ < σ₂`, then `IsSummableLogDirichlet r a σ₂` holds for
every derivative order `r : ℕ`. -/
theorem isSummableLogDirichlet_of_lt {a : ℕ → ℝ} {σ₁ σ₂ : ℝ}
    (h₁ : IsSummablePosDirichlet a σ₁) (hσ : σ₁ < σ₂) (r : ℕ) :
    IsSummableLogDirichlet r a σ₂ := by
  refine ⟨h₁.1, ?_⟩
  let δ : ℝ := (σ₂ - σ₁) / ((r : ℝ) + 1)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hσ) hr1
  have hmaj : Summable (fun k : ℕ ↦ (1 / δ) ^ r * (a k * ((k + 1 : ℕ) : ℝ) ^ (-σ₁))) :=
    h₁.2.mul_left ((1 / δ) ^ r)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hmaj
  · exact mul_nonneg
      (mul_nonneg (h₁.1 k) (pow_nonneg (Real.log_nonneg (nat_succ_cast_ge_one k)) r))
      (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ₂))
  · have hlog := log_pow_le_rpow_succ hδ r k
    have hexp_le : (r : ℝ) * δ - σ₂ ≤ -σ₁ := by
      have hmul : (r : ℝ) * δ ≤ σ₂ - σ₁ := by
        dsimp only [δ]
        rw [← mul_div_assoc, div_le_iff₀ hr1]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      linarith
    have hrpow_le : ((k + 1 : ℕ) : ℝ) ^ ((r : ℝ) * δ) * ((k + 1 : ℕ) : ℝ) ^ (-σ₂) ≤
        ((k + 1 : ℕ) : ℝ) ^ (-σ₁) := by
      rw [← Real.rpow_add (nat_succ_cast_pos k) ((r : ℝ) * δ) (-σ₂)]
      have hsub : (r : ℝ) * δ + -σ₂ = (r : ℝ) * δ - σ₂ := by ring
      rw [hsub]
      exact Real.rpow_le_rpow_of_exponent_le (nat_succ_cast_ge_one k) hexp_le
    calc
      a k * (Real.log ((k + 1 : ℕ) : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-σ₂)
          ≤ a k * ((1 / δ) ^ r * ((k + 1 : ℕ) : ℝ) ^ ((r : ℝ) * δ)) *
            ((k + 1 : ℕ) : ℝ) ^ (-σ₂) := by
        refine mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (le_of_lt (nat_succ_cast_pos k)) (-σ₂))
        exact mul_le_mul_of_nonneg_left hlog (h₁.1 k)
      _ = (1 / δ) ^ r * a k *
          (((k + 1 : ℕ) : ℝ) ^ ((r : ℝ) * δ) * ((k + 1 : ℕ) : ℝ) ^ (-σ₂)) := by ring
      _ ≤ (1 / δ) ^ r * a k * ((k + 1 : ℕ) : ℝ) ^ (-σ₁) := by
        refine mul_le_mul_of_nonneg_left hrpow_le ?_
        exact mul_nonneg (pow_nonneg (by positivity) r) (h₁.1 k)
      _ = (1 / δ) ^ r * (a k * ((k + 1 : ℕ) : ℝ) ^ (-σ₁)) := by ring

end PositiveDirichletSeries

/-! ### Section 3: Landau Positivity Inequality and Self-Dual Cuspidal Zero Exclusion -/

section LandauPositivity

/-- Numerical parameters `(poleOrder, zeroMult, backgroundBound)` governing Landau's partial
fraction inequality `0 ≤ μ / (σ - 1) - M / (σ - β) + B` on `σ > 1`. -/
structure LandauPoleZeroTriple where
  /-- Total pole order `μ` of the auxiliary `L`-function at `s = 1`. -/
  poleOrder : ℝ
  /-- Weighted multiplicity `M` with which a real zero `β < 1` enters the auxiliary product. -/
  zeroMult : ℝ
  /-- Upper bound `B` on the archimedean, conductor, and remaining logarithmic-derivative terms. -/
  backgroundBound : ℝ

/-- Extensionality for `LandauPoleZeroTriple`. -/
@[scoped ext] theorem landauPoleZeroTriple_ext {P Q : LandauPoleZeroTriple}
    (hμ : P.poleOrder = Q.poleOrder) (hM : P.zeroMult = Q.zeroMult)
    (hB : P.backgroundBound = Q.backgroundBound) :
    P = Q := by
  cases P
  cases Q
  simp only [LandauPoleZeroTriple.mk.injEq]
  exact ⟨hμ, hM, hB⟩

/-- Canonical non-constant `Inhabited` basepoint `(2, 4, 3)` for `LandauPoleZeroTriple`,
representing pole order `μ = 2`, fourfold zero multiplicity `M = 4`, and bound `B = 3`. -/
scoped instance instInhabitedLandauPoleZeroTriple : Inhabited LandauPoleZeroTriple := ⟨⟨2, 4, 3⟩⟩

/-- Supercritical Landau regime `0 < μ < M` and `0 < B`, under which zero repulsion beats the
pole at `s = 1`. -/
def IsSupercriticalTriple (P : LandauPoleZeroTriple) : Prop :=
  0 < P.poleOrder ∧ P.poleOrder < P.zeroMult ∧ 0 < P.backgroundBound

/-- Landau's partial-fraction upper-bound expression `μ / (σ - 1) - M / (σ - β) + B` at real
abscissa `σ` and real zero `β`. -/
noncomputable def landauExcess (P : LandauPoleZeroTriple) (β σ : ℝ) : ℝ :=
  P.poleOrder / (σ - 1) - P.zeroMult / (σ - β) + P.backgroundBound

/-- Optimal step size `t_* = (√μ / (√M - √μ)) * (1 - β)` above `s = 1` maximizing `M / (t + h) -
μ / t` for `h = 1 - β`. -/
noncomputable def landauOptimalStep (P : LandauPoleZeroTriple) (β : ℝ) : ℝ :=
  (Real.sqrt P.poleOrder / (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder)) * (1 - β)

/-- Optimal evaluation abscissa `σ_* = 1 + landauOptimalStep P β` in the region `σ > 1`. -/
noncomputable def landauOptimalAbscissa (P : LandauPoleZeroTriple) (β : ℝ) : ℝ :=
  1 + landauOptimalStep P β

/-- Exact Landau zero-free interval width `(√M - √μ) ^ 2 / B` attached to `P`. -/
noncomputable def landauZeroFreeWidth (P : LandauPoleZeroTriple) : ℝ :=
  (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) ^ 2 / P.backgroundBound

/-- Strict positivity `0 < landauZeroFreeWidth P` in the supercritical regime `0 < μ < M`,
`0 < B`. -/
theorem landauZeroFreeWidth_pos {P : LandauPoleZeroTriple} (hP : IsSupercriticalTriple P) :
    0 < landauZeroFreeWidth P := by
  obtain ⟨hμ, hμM, hB⟩ := hP
  have hsqrt : Real.sqrt P.poleOrder < Real.sqrt P.zeroMult :=
    Real.sqrt_lt_sqrt (le_of_lt hμ) hμM
  have hdiff : 0 < Real.sqrt P.zeroMult - Real.sqrt P.poleOrder := sub_pos.mpr hsqrt
  exact div_pos (sq_pos_of_pos hdiff) hB

/-- Strict positivity `0 < landauOptimalStep P β` when `IsSupercriticalTriple P` and `β < 1`. -/
theorem landauOptimalStep_pos {P : LandauPoleZeroTriple} {β : ℝ}
    (hP : IsSupercriticalTriple P) (hβ : β < 1) :
    0 < landauOptimalStep P β := by
  obtain ⟨hμ, hμM, _⟩ := hP
  have hsqrt_pos : 0 < Real.sqrt P.poleOrder := Real.sqrt_pos.mpr hμ
  have hdiff : 0 < Real.sqrt P.zeroMult - Real.sqrt P.poleOrder :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (le_of_lt hμ) hμM)
  exact mul_pos (div_pos hsqrt_pos hdiff) (sub_pos.mpr hβ)

/-- The optimal abscissa `landauOptimalAbscissa P β` lies strictly to the right of `1`. -/
theorem one_lt_landauOptimalAbscissa {P : LandauPoleZeroTriple} {β : ℝ}
    (hP : IsSupercriticalTriple P) (hβ : β < 1) :
    1 < landauOptimalAbscissa P β := by
  have hstep := landauOptimalStep_pos hP hβ
  rw [landauOptimalAbscissa]
  linarith

/-- Shifted partial-fraction reformulation: if `0 ≤ μ / (σ - 1) - M / (σ - β) + B` holds for all
`σ > 1`, then for every `t > 0` one has `M / (t + (1 - β)) - μ / t ≤ B`. -/
theorem landau_shifted_fraction_le {P : LandauPoleZeroTriple} {β : ℝ}
    (hpos : ∀ σ : ℝ, 1 < σ → 0 ≤ landauExcess P β σ) {t : ℝ} (ht : 0 < t) :
    P.zeroMult / (t + (1 - β)) - P.poleOrder / t ≤ P.backgroundBound := by
  have hσ : 1 < 1 + t := by linarith
  have hex := hpos (1 + t) hσ
  rw [landauExcess] at hex
  have hsub1 : (1 + t) - 1 = t := by ring
  have hsub2 : (1 + t) - β = t + (1 - β) := by ring
  rw [hsub1, hsub2] at hex
  linarith

/-- Exact rational square-completion identity for Landau's difference of reciprocals:
`((√M - √μ) ^ 2) / h - (M / (t + h) - μ / t) = ((√M - √μ) * t - √μ * h) ^ 2 / (h * t * (t + h))`. -/
theorem landau_square_completion (μ M t h : ℝ) (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (ht : 0 < t) (hh : 0 < h) :
    (Real.sqrt M - Real.sqrt μ) ^ 2 / h - (M / (t + h) - μ / t) =
      ((Real.sqrt M - Real.sqrt μ) * t - Real.sqrt μ * h) ^ 2 / (h * t * (t + h)) := by
  have hth : 0 < t + h := add_pos ht hh
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hth_ne : t + h ≠ 0 := ne_of_gt hth
  have hsqM : M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM).symm
  have hsqμ : μ = Real.sqrt μ ^ 2 := (Real.sq_sqrt hμ).symm
  nth_rw 2 [hsqM]
  nth_rw 2 [hsqμ]
  field_simp
  ring

/-- Global upper bound `M / (t + h) - μ / t ≤ (√M - √μ) ^ 2 / h` for all `t > 0` and `h > 0`. -/
theorem landau_fraction_le_max (μ M t h : ℝ) (hμ : 0 ≤ μ) (hM : 0 ≤ M) (ht : 0 < t) (hh : 0 < h) :
    M / (t + h) - μ / t ≤ (Real.sqrt M - Real.sqrt μ) ^ 2 / h := by
  have hid := landau_square_completion μ M t h hμ hM ht hh
  have hden : 0 < h * t * (t + h) := mul_pos (mul_pos hh ht) (add_pos ht hh)
  have hnonneg : 0 ≤ ((Real.sqrt M - Real.sqrt μ) * t - Real.sqrt μ * h) ^ 2 /
      (h * t * (t + h)) :=
    div_nonneg (sq_nonneg _) (le_of_lt hden)
  linarith

/-- Evaluating `M / (t + (1 - β)) - μ / t` at `t = landauOptimalStep P β` achieves the exact
maximum `(√M - √μ) ^ 2 / (1 - β)`. -/
theorem landau_optimal_eval {P : LandauPoleZeroTriple} {β : ℝ}
    (hP : IsSupercriticalTriple P) (hβ : β < 1) :
    P.zeroMult / (landauOptimalStep P β + (1 - β)) - P.poleOrder / landauOptimalStep P β =
      (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) ^ 2 / (1 - β) := by
  have ht : 0 < landauOptimalStep P β := landauOptimalStep_pos hP hβ
  obtain ⟨hμ, hμM, _⟩ := hP
  have hM : 0 ≤ P.zeroMult := le_of_lt (lt_trans hμ hμM)
  have hh : 0 < 1 - β := sub_pos.mpr hβ
  have hid := landau_square_completion P.poleOrder P.zeroMult (landauOptimalStep P β) (1 - β)
    (le_of_lt hμ) hM ht hh
  have hdiff_ne : Real.sqrt P.zeroMult - Real.sqrt P.poleOrder ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.sqrt_lt_sqrt (le_of_lt hμ) hμM))
  have hnum_zero : (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) * landauOptimalStep P β -
      Real.sqrt P.poleOrder * (1 - β) = 0 := by
    rw [landauOptimalStep]
    field_simp
    ring
  rw [hnum_zero, zero_pow two_ne_zero, zero_div] at hid
  linarith

/-- **Landau's Exact Zero-Free Interval Theorem**: if `0 < μ < M`, `β < 1`, `0 < B`, and
`0 ≤ μ / (σ - 1) - M / (σ - β) + B` holds for every `σ > 1`, then
`(√M - √μ) ^ 2 / B ≤ 1 - β` and `(√M - √μ) ^ 2 / B > 0`. -/
theorem landau_zero_free_interval (μ M β B : ℝ) (hμ : 0 < μ) (hμM : μ < M)
    (hβ : β < 1) (hB : 0 < B)
    (hpos : ∀ σ : ℝ, 1 < σ → β < σ → 0 ≤ μ / (σ - 1) - M / (σ - β) + B) :
    (Real.sqrt M - Real.sqrt μ) ^ 2 / B ≤ 1 - β ∧
      0 < (Real.sqrt M - Real.sqrt μ) ^ 2 / B := by
  let P : LandauPoleZeroTriple := ⟨μ, M, B⟩
  have hP : IsSupercriticalTriple P := ⟨hμ, hμM, hB⟩
  have hex : ∀ σ : ℝ, 1 < σ → 0 ≤ landauExcess P β σ := by
    intro σ hσ
    exact hpos σ hσ (lt_trans hβ hσ)
  have ht : 0 < landauOptimalStep P β := landauOptimalStep_pos hP hβ
  have hle : P.zeroMult / (landauOptimalStep P β + (1 - β)) -
      P.poleOrder / landauOptimalStep P β ≤ B :=
    landau_shifted_fraction_le hex ht
  rw [landau_optimal_eval hP hβ] at hle
  have hh : 0 < 1 - β := sub_pos.mpr hβ
  have hmul : (Real.sqrt M - Real.sqrt μ) ^ 2 ≤ B * (1 - β) :=
    (div_le_iff₀ hh).mp hle
  have hwidth : (Real.sqrt M - Real.sqrt μ) ^ 2 / B ≤ 1 - β := by
    rw [div_le_iff₀ hB]
    linarith
  exact ⟨hwidth, landauZeroFreeWidth_pos hP⟩

/-- Triple-form zero-free interval theorem: if `IsSupercriticalTriple P`, `β < 1`, and
`0 ≤ landauExcess P β σ` for all `σ > 1`, then `landauZeroFreeWidth P ≤ 1 - β`. -/
theorem landau_zero_free_of_triple {P : LandauPoleZeroTriple} {β : ℝ}
    (hP : IsSupercriticalTriple P) (hβ : β < 1)
    (hpos : ∀ σ : ℝ, 1 < σ → 0 ≤ landauExcess P β σ) :
    landauZeroFreeWidth P ≤ 1 - β := by
  obtain ⟨hμ, hμM, hB⟩ := hP
  exact (landau_zero_free_interval P.poleOrder P.zeroMult β P.backgroundBound
    hμ hμM hβ hB (fun σ hσ _ ↦ hpos σ hσ)).1

/-- Dirichlet-series Landau bridge: if a positive Dirichlet series `posDirichletSeries a σ` is
bounded above by `landauExcess P β σ` on `σ > 1` for a supercritical triple `P`, then
`landauZeroFreeWidth P ≤ 1 - β`. -/
theorem landau_zero_free_of_posDirichlet {a : ℕ → ℝ} {P : LandauPoleZeroTriple} {β : ℝ}
    (hP : IsSupercriticalTriple P) (hβ : β < 1)
    (hsum : ∀ σ : ℝ, 1 < σ → IsSummablePosDirichlet a σ)
    (hle : ∀ σ : ℝ, 1 < σ → posDirichletSeries a σ ≤ landauExcess P β σ) :
    landauZeroFreeWidth P ≤ 1 - β := by
  refine landau_zero_free_of_triple hP hβ (fun σ hσ ↦ ?_)
  exact le_trans (posDirichletSeries_nonneg (hsum σ hσ)) (hle σ hσ)

/-- Hoffstein–Ramakrishnan pole-zero triple `(2, 4 * r, B)` for an entire self-dual cuspidal
automorphic `L`-function whose real zero `β < 1` of order `r ≥ 1` enters `L(s, π) ^ 4` with
multiplicity `4 * r` against a total pole order `μ = 2` at `s = 1`. -/
def selfDualCuspTriple (r : ℕ) (B : ℝ) : LandauPoleZeroTriple := ⟨2, 4 * (r : ℝ), B⟩

/-- Supercriticality of `selfDualCuspTriple r B` for every zero order `r ≥ 1` and `B > 0`. -/
theorem isSupercriticalTriple_selfDualCusp {r : ℕ} {B : ℝ} (hr : 1 ≤ r) (hB : 0 < B) :
    IsSupercriticalTriple (selfDualCuspTriple r B) := by
  have hr_cast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine ⟨by norm_num [selfDualCuspTriple], ?_, hB⟩
  simp only [selfDualCuspTriple]
  linarith

/-- Exact algebraic evaluation `(2 - √2) ^ 2 = 6 - 4 * √2`. -/
theorem sq_two_sub_sqrt_two : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

/-- Rational lower bound `1 / 3 < 6 - 4 * √2` on Hoffstein–Ramakrishnan's self-dual constant. -/
theorem one_third_lt_six_sub_four_sqrt_two : (1 : ℝ) / 3 < 6 - 4 * Real.sqrt 2 := by
  have hsq : (4 * Real.sqrt 2) ^ 2 < (17 / 3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlt : 4 * Real.sqrt 2 < 17 / 3 := by
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Multiplicity monotonicity `6 - 4 * √2 ≤ (2 * √r - √2) ^ 2` for every integer order `r ≥ 1`. -/
theorem six_sub_four_sqrt_two_le_mult {r : ℕ} (hr : 1 ≤ r) :
    6 - 4 * Real.sqrt 2 ≤ (2 * Real.sqrt (r : ℝ) - Real.sqrt 2) ^ 2 := by
  rw [← sq_two_sub_sqrt_two]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqrt_r : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hr1
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hbase_nn : 0 ≤ 2 - Real.sqrt 2 := by linarith
  have hbase_le : 2 - Real.sqrt 2 ≤ 2 * Real.sqrt (r : ℝ) - Real.sqrt 2 := by linarith
  exact pow_le_pow_left₀ hbase_nn hbase_le 2

/-- Explicit formula for `landauZeroFreeWidth (selfDualCuspTriple r B)`. -/
theorem landauZeroFreeWidth_selfDualCusp (r : ℕ) (B : ℝ) :
    landauZeroFreeWidth (selfDualCuspTriple r B) =
      (2 * Real.sqrt (r : ℝ) - Real.sqrt 2) ^ 2 / B := by
  rw [landauZeroFreeWidth, selfDualCuspTriple]
  have h4 : Real.sqrt (4 * (r : ℝ)) = 2 * Real.sqrt (r : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [h4]

/-- **Hoffstein–Ramakrishnan Self-Dual Zero-Free Interval (Theorem A)**: for any zero multiplicity
`r ≥ 1`, any `β < 1`, and any `B > 0` satisfying `0 ≤ 2 / (σ - 1) - (4 * r) / (σ - β) + B` on
`σ > 1`, one has `(2 * √r - √2) ^ 2 / B ≤ 1 - β`, `(6 - 4 * √2) / B ≤ 1 - β`, and
`1 / (3 * B) < 1 - β`. -/
theorem hoffstein_selfDual_zero_free {r : ℕ} (hr : 1 ≤ r) (β B : ℝ) (hβ : β < 1) (hB : 0 < B)
    (hpos : ∀ σ : ℝ, 1 < σ → β < σ → 0 ≤ 2 / (σ - 1) - (4 * (r : ℝ)) / (σ - β) + B) :
    (2 * Real.sqrt (r : ℝ) - Real.sqrt 2) ^ 2 / B ≤ 1 - β ∧
      (6 - 4 * Real.sqrt 2) / B ≤ 1 - β ∧
      1 / (3 * B) < 1 - β := by
  have hP : IsSupercriticalTriple (selfDualCuspTriple r B) :=
    isSupercriticalTriple_selfDualCusp hr hB
  have hmain : landauZeroFreeWidth (selfDualCuspTriple r B) ≤ 1 - β := by
    refine landau_zero_free_of_triple hP hβ (fun σ hσ ↦ ?_)
    exact hpos σ hσ (lt_trans hβ hσ)
  rw [landauZeroFreeWidth_selfDualCusp] at hmain
  have hsecond : (6 - 4 * Real.sqrt 2) / B ≤ 1 - β :=
    le_trans (div_le_div_of_nonneg_right (six_sub_four_sqrt_two_le_mult hr) (le_of_lt hB)) hmain
  have hthird : 1 / (3 * B) < (6 - 4 * Real.sqrt 2) / B := by
    have hdiv : (1 / 3 : ℝ) / B < (6 - 4 * Real.sqrt 2) / B :=
      div_lt_div_of_pos_right one_third_lt_six_sub_four_sqrt_two hB
    have heq : (1 / 3 : ℝ) / B = 1 / (3 * B) := by ring
    linarith
  exact ⟨hmain, hsecond, lt_of_lt_of_le hthird hsecond⟩

/-- Log-power-`1` zero-free width `(6 - 4 * √2) / (c₀ * log C)` in terms of the analytic conductor
`C`. -/
noncomputable def hoffsteinConductorWidth (c₀ C : ℝ) : ℝ :=
  (6 - 4 * Real.sqrt 2) / (c₀ * Real.log C)

/-- Strict positivity `0 < hoffsteinConductorWidth c₀ C` for `c₀ > 0` and conductor `C ≥ 3`. -/
theorem hoffsteinConductorWidth_pos {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC : 3 ≤ C) :
    0 < hoffsteinConductorWidth c₀ C := by
  have hC1 : 1 < C := by linarith
  have hlog : 0 < Real.log C := Real.log_pos hC1
  have hnum : 0 < 6 - 4 * Real.sqrt 2 := lt_trans (by norm_num) one_third_lt_six_sub_four_sqrt_two
  exact div_pos hnum (mul_pos hc₀ hlog)

/-- **Hoffstein–Ramakrishnan Log-Power-`1` Conductor Zero-Free Region**: if a positive Dirichlet
series `posDirichletSeries a σ` is bounded above on `σ > 1` by
`2 / (σ - 1) - (4 * r) / (σ - β) + c₀ * log C` with `r ≥ 1`, `c₀ > 0`, `C ≥ 3`, and `β < 1`, then
`hoffsteinConductorWidth c₀ C ≤ 1 - β` with zero Siegel-zero exception. -/
theorem hoffstein_conductor_zero_free {a : ℕ → ℝ} {r : ℕ} {c₀ C β : ℝ}
    (hr : 1 ≤ r) (hc₀ : 0 < c₀) (hC : 3 ≤ C) (hβ : β < 1)
    (hsum : ∀ σ : ℝ, 1 < σ → IsSummablePosDirichlet a σ)
    (hle : ∀ σ : ℝ, 1 < σ → β < σ →
      posDirichletSeries a σ ≤ 2 / (σ - 1) - (4 * (r : ℝ)) / (σ - β) + c₀ * Real.log C) :
    hoffsteinConductorWidth c₀ C ≤ 1 - β := by
  have hC1 : 1 < C := by linarith
  have hB : 0 < c₀ * Real.log C := mul_pos hc₀ (Real.log_pos hC1)
  have hres := hoffstein_selfDual_zero_free hr β (c₀ * Real.log C) hβ hB (fun σ hσ hβσ ↦
    le_trans (posDirichletSeries_nonneg (hsum σ hσ)) (hle σ hσ hβσ))
  exact hres.2.1

/-- Pair of real zeros `(firstZero, secondZero)` together with their nonnegative multiplicities
`(firstMult, secondMult)` for two-zero Landau–Deuring–Heilbronn repulsion. -/
structure RealZeroPair where
  /-- First real zero `β₁`. -/
  firstZero : ℝ
  /-- Second real zero `β₂`. -/
  secondZero : ℝ
  /-- Multiplicity weight `m₁` of `firstZero`. -/
  firstMult : ℝ
  /-- Multiplicity weight `m₂` of `secondZero`. -/
  secondMult : ℝ

/-- Extensionality for `RealZeroPair`. -/
@[scoped ext] theorem realZeroPair_ext {Z W : RealZeroPair}
    (h1 : Z.firstZero = W.firstZero) (h2 : Z.secondZero = W.secondZero)
    (hm1 : Z.firstMult = W.firstMult) (hm2 : Z.secondMult = W.secondMult) :
    Z = W := by
  cases Z
  cases W
  simp only [RealZeroPair.mk.injEq]
  exact ⟨h1, h2, hm1, hm2⟩

/-- Canonical non-constant `Inhabited` basepoint `(3 / 4, 4 / 5, 2, 2)` for `RealZeroPair`. -/
noncomputable scoped instance instInhabitedRealZeroPair : Inhabited RealZeroPair :=
  ⟨⟨3 / 4, 4 / 5, 2, 2⟩⟩

/-- Combined pole-zero triple `(μ, m₁ + m₂, B)` coalescing both real zeros of `Z : RealZeroPair`
at `min β₁ β₂`. -/
def twoZeroCombinedTriple (μ : ℝ) (Z : RealZeroPair) (B : ℝ) : LandauPoleZeroTriple :=
  ⟨μ, Z.firstMult + Z.secondMult, B⟩

/-- **Two-Zero Deuring–Heilbronn / Landau Repulsion**: if `β₁, β₂ < 1` carry nonnegative weights
`m₁, m₂` with `m₁ + m₂ > μ > 0` and `B > 0` such that
`0 ≤ μ / (σ - 1) - m₁ / (σ - β₁) - m₂ / (σ - β₂) + B` holds for all `σ > 1`, then
`((√(m₁ + m₂) - √μ) ^ 2) / B ≤ max (1 - β₁) (1 - β₂)`. -/
theorem landau_two_zero_repulsion (μ B : ℝ) (Z : RealZeroPair)
    (hβ₁ : Z.firstZero < 1) (hβ₂ : Z.secondZero < 1)
    (hm₁ : 0 ≤ Z.firstMult) (hm₂ : 0 ≤ Z.secondMult)
    (hμ : 0 < μ) (hsum : μ < Z.firstMult + Z.secondMult) (hB : 0 < B)
    (hpos : ∀ σ : ℝ, 1 < σ → Z.firstZero < σ → Z.secondZero < σ →
      0 ≤ μ / (σ - 1) - Z.firstMult / (σ - Z.firstZero) -
        Z.secondMult / (σ - Z.secondZero) + B) :
    (Real.sqrt (Z.firstMult + Z.secondMult) - Real.sqrt μ) ^ 2 / B ≤
      max (1 - Z.firstZero) (1 - Z.secondZero) := by
  let βmin : ℝ := min Z.firstZero Z.secondZero
  have hβmin : βmin < 1 := min_lt_iff.mpr (Or.inl hβ₁)
  have hcoal : ∀ σ : ℝ, 1 < σ → βmin < σ →
      0 ≤ μ / (σ - 1) - (Z.firstMult + Z.secondMult) / (σ - βmin) + B := by
    intro σ hσ _
    have hd1_pos : 0 < σ - Z.firstZero := sub_pos.mpr (lt_trans hβ₁ hσ)
    have hd2_pos : 0 < σ - Z.secondZero := sub_pos.mpr (lt_trans hβ₂ hσ)
    have hd1_le : σ - Z.firstZero ≤ σ - βmin := sub_le_sub_left (min_le_left _ _) σ
    have hd2_le : σ - Z.secondZero ≤ σ - βmin := sub_le_sub_left (min_le_right _ _) σ
    have hfrac1 : Z.firstMult / (σ - βmin) ≤ Z.firstMult / (σ - Z.firstZero) :=
      div_le_div_of_nonneg_left hm₁ hd1_pos hd1_le
    have hfrac2 : Z.secondMult / (σ - βmin) ≤ Z.secondMult / (σ - Z.secondZero) :=
      div_le_div_of_nonneg_left hm₂ hd2_pos hd2_le
    have hbase := hpos σ hσ (lt_trans hβ₁ hσ) (lt_trans hβ₂ hσ)
    rw [add_div]
    linarith
  have hres := (landau_zero_free_interval μ (Z.firstMult + Z.secondMult) βmin B
    hμ hsum hβmin hB hcoal).1
  have hmax_eq : 1 - βmin = max (1 - Z.firstZero) (1 - Z.secondZero) := by
    dsimp only [βmin]
    rcases le_total Z.firstZero Z.secondZero with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_le_sub_left hle 1)]
    · rw [min_eq_right hle, max_eq_right (sub_le_sub_left hle 1)]
  linarith

end LandauPositivity

/-! ### Section 4: Concrete Ground Realizations in Ranks `n = 2` and `n = 3` -/

section GroundRealizations

/-- Trivial tempered Satake family `![1, 1]` in rank `n = 2`. -/
def rankTwoTrivialSatake : Fin 2 → ℂ := ![1, 1]

/-- Closed ground evaluation of `satakePowerSum`, `rankinSelfPowerSum`, and `hoffsteinLocalCoeff`
on `rankTwoTrivialSatake` (`9 = (2 + 1) ^ 2`). -/
theorem hoffsteinLocalCoeff_rankTwoTrivial : satakePowerSum rankTwoTrivialSatake 1 = 2 ∧
      rankinSelfPowerSum rankTwoTrivialSatake 1 = 4 ∧
      hoffsteinLocalCoeff rankTwoTrivialSatake 1 = 9 := by
  have hsum : satakePowerSum rankTwoTrivialSatake 1 = 2 := by
    simp only [satakePowerSum, Fin.sum_univ_two, rankTwoTrivialSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one]
    norm_num
  have hrank : rankinSelfPowerSum rankTwoTrivialSatake 1 = 4 := by
    rw [rankinSelfPowerSum, hsum]
    norm_num [Complex.normSq_apply]
  have hloc : hoffsteinLocalCoeff rankTwoTrivialSatake 1 = 9 := by
    rw [hoffsteinLocalCoeff_eq_normSq, hsum]
    norm_num [Complex.normSq_apply]
  exact ⟨hsum, hrank, hloc⟩

/-- Imaginary self-dual dihedral Satake family `![I, -I]` in rank `n = 2`. -/
def rankTwoImagSatake : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Closed ground evaluations on `rankTwoImagSatake` across exponents `m = 1` and `m = 2`,
together with `hoffsteinRealCoeff (-2) = 1`. -/
theorem hoffsteinLocalCoeff_rankTwoImag : conjSatake rankTwoImagSatake 0 = -Complex.I ∧
      hoffsteinLocalCoeff rankTwoImagSatake 1 = 1 ∧
      hoffsteinLocalCoeff rankTwoImagSatake 2 = 1 ∧
      hoffsteinRealCoeff (-2) = 1 := by
  have hconj : conjSatake rankTwoImagSatake 0 = -Complex.I := by
    simp only [conjSatake, rankTwoImagSatake, Matrix.cons_val_zero, Complex.conj_I]
  have hs1 : satakePowerSum rankTwoImagSatake 1 = 0 := by
    simp only [satakePowerSum, Fin.sum_univ_two, rankTwoImagSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one, add_neg_cancel]
  have hs2 : satakePowerSum rankTwoImagSatake 2 = -2 := by
    simp only [satakePowerSum, Fin.sum_univ_two, rankTwoImagSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq, Complex.I_sq]
    ring
  have hl1 : hoffsteinLocalCoeff rankTwoImagSatake 1 = 1 := by
    rw [hoffsteinLocalCoeff_eq_normSq, hs1, add_zero, Complex.normSq_one]
  have hl2 : hoffsteinLocalCoeff rankTwoImagSatake 2 = 1 := by
    rw [hoffsteinLocalCoeff_eq_normSq, hs2]
    norm_num [Complex.normSq_apply]
  have hreal : hoffsteinRealCoeff (-2) = 1 := by
    norm_num [hoffsteinRealCoeff]
  exact ⟨hconj, hl1, hl2, hreal⟩

/-- Primitive cube-root tempered Satake family `![(-1 + i √3)/2, (-1 - i √3)/2]` in rank `n = 2`. -/
noncomputable def rankTwoCubicSatake : Fin 2 → ℂ :=
  ![(-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2, (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2]

/-- Every coordinate of `rankTwoCubicSatake` lies on the unit circle `‖α i‖ = 1`. -/
theorem norm_rankTwoCubicSatake (i : Fin 2) : ‖rankTwoCubicSatake i‖ = 1 := by
  fin_cases i
  · change ‖rankTwoCubicSatake 0‖ = 1
    have hnsq : Complex.normSq (rankTwoCubicSatake 0) = 1 := by
      simp only [rankTwoCubicSatake, Matrix.cons_val_zero, Complex.normSq_apply,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [Complex.normSq_eq_norm_sq] at hnsq
    nlinarith [norm_nonneg (rankTwoCubicSatake 0)]
  · change ‖rankTwoCubicSatake 1‖ = 1
    have hnsq : Complex.normSq (rankTwoCubicSatake 1) = 1 := by
      simp only [rankTwoCubicSatake, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [Complex.normSq_eq_norm_sq] at hnsq
    nlinarith [norm_nonneg (rankTwoCubicSatake 1)]

/-- At `m = 1`, `rankTwoCubicSatake` has trace `-1`. -/
theorem satakePowerSum_rankTwoCubic : satakePowerSum rankTwoCubicSatake 1 = -1 := by
  simp only [satakePowerSum, Fin.sum_univ_two, rankTwoCubicSatake, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one]
  ring

/-- `rankTwoCubicSatake` achieves `hoffsteinLocalCoeff = 0` on the tempered unit circle, matching
`trigPositivityKernel (2 * π / 3) = 0`. -/
theorem hoffsteinLocalCoeff_rankTwoCubic : hoffsteinLocalCoeff rankTwoCubicSatake 1 = 0 ∧
      trigPositivityKernel (2 * Real.pi / 3) = 0 := by
  have hloc : hoffsteinLocalCoeff rankTwoCubicSatake 1 = 0 :=
    (hoffsteinLocalCoeff_eq_zero_iff rankTwoCubicSatake 1).mpr satakePowerSum_rankTwoCubic
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have hsplit : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have htrig : trigPositivityKernel (2 * Real.pi / 3) = 0 :=
    (trigPositivityKernel_eq_zero_iff (2 * Real.pi / 3)).mpr hcos
  exact ⟨hloc, htrig⟩

/-- Boundary degenerate rank-`2` Satake family `![-1, 0]` modeling a ramified local factor. -/
def rankTwoDegenerateSatake : Fin 2 → ℂ := ![-1, 0]

/-- Exact vanishing `hoffsteinLocalCoeff rankTwoDegenerateSatake 1 = 0`. -/
theorem hoffsteinLocalCoeff_rankTwoDegenerate : satakePowerSum rankTwoDegenerateSatake 1 = -1 ∧
      hoffsteinLocalCoeff rankTwoDegenerateSatake 1 = 0 := by
  have hs : satakePowerSum rankTwoDegenerateSatake 1 = -1 := by
    simp only [satakePowerSum, Fin.sum_univ_two, rankTwoDegenerateSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one, add_zero]
  exact ⟨hs, (hoffsteinLocalCoeff_eq_zero_iff rankTwoDegenerateSatake 1).mpr hs⟩

/-- Tempered self-dual rank-`3` Satake family `![I, 1, -I]` arising as the adjoint square lift of
`![exp(i π / 4), exp(-i π / 4)]`. -/
def rankThreeSelfDualSatake : Fin 3 → ℂ := ![Complex.I, 1, -Complex.I]

/-- Every coordinate of `rankThreeSelfDualSatake` has norm `1`. -/
theorem norm_rankThreeSelfDualSatake (i : Fin 3) : ‖rankThreeSelfDualSatake i‖ = 1 := by
  fin_cases i
  · change ‖rankThreeSelfDualSatake 0‖ = 1
    simp only [rankThreeSelfDualSatake, Matrix.cons_val_zero, Complex.norm_I]
  · change ‖rankThreeSelfDualSatake 1‖ = 1
    simp only [rankThreeSelfDualSatake, Matrix.cons_val_one, Matrix.cons_val_zero, norm_one]
  · change ‖rankThreeSelfDualSatake 2‖ = 1
    simp only [rankThreeSelfDualSatake, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      norm_neg, Complex.norm_I]

/-- Closed evaluations on `rankThreeSelfDualSatake` at `m = 1` (`4`) and `m = 2` (`0`). -/
theorem hoffsteinLocalCoeff_rankThreeSelfDual :
    satakePowerSum rankThreeSelfDualSatake 1 = 1 ∧
      hoffsteinLocalCoeff rankThreeSelfDualSatake 1 = 4 ∧
      satakePowerSum rankThreeSelfDualSatake 2 = -1 ∧
      hoffsteinLocalCoeff rankThreeSelfDualSatake 2 = 0 := by
  have hs1 : satakePowerSum rankThreeSelfDualSatake 1 = 1 := by
    simp only [satakePowerSum, Fin.sum_univ_three, rankThreeSelfDualSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pow_one]
    ring
  have hl1 : hoffsteinLocalCoeff rankThreeSelfDualSatake 1 = 4 := by
    rw [hoffsteinLocalCoeff_eq_normSq, hs1]
    norm_num [Complex.normSq_apply]
  have hs2 : satakePowerSum rankThreeSelfDualSatake 2 = -1 := by
    simp only [satakePowerSum, Fin.sum_univ_three, rankThreeSelfDualSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq,
      Complex.I_sq, one_pow]
    ring
  exact ⟨hs1, hl1, hs2, (hoffsteinLocalCoeff_eq_zero_iff rankThreeSelfDualSatake 2).mpr hs2⟩

/-- Trivial rank-`3` Satake family `![1, 1, 1]` saturating the rank-`3` Ramanujan bound `16`. -/
def rankThreeTrivialSatake : Fin 3 → ℂ := ![1, 1, 1]

/-- Closed ground evaluation `hoffsteinLocalCoeff rankThreeTrivialSatake 1 = 16`. -/
theorem hoffsteinLocalCoeff_rankThreeTrivial :
    hoffsteinLocalCoeff rankThreeTrivialSatake 1 = 16 := by
  have hs : satakePowerSum rankThreeTrivialSatake 1 = 3 := by
    simp only [satakePowerSum, Fin.sum_univ_three, rankThreeTrivialSatake, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pow_one]
    norm_num
  rw [hoffsteinLocalCoeff_eq_normSq, hs]
  norm_num [Complex.normSq_apply]

/-- Two-term nonnegative Dirichlet sequence `a 0 = 1, a 1 = 4, a k = 0` for `k ≥ 2`. -/
def twoTermPosSeq (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 4 else 0

private theorem twoTermPosSeq_nonneg (k : ℕ) : 0 ≤ twoTermPosSeq k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [twoTermPosSeq, ite_true, zero_le_one]
  · rcases eq_or_ne k 1 with rfl | hk1
    · norm_num [twoTermPosSeq]
    · simp only [twoTermPosSeq, hk0, hk1, ite_false, le_refl]

private theorem twoTermPosSeq_eq_zero {k : ℕ} (hk : 2 ≤ k) : twoTermPosSeq k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp only [twoTermPosSeq, hk0, hk1, ite_false]

/-- Ground summability `IsSummablePosDirichlet twoTermPosSeq 2`. -/
theorem isSummablePosDirichlet_twoTerm : IsSummablePosDirichlet twoTermPosSeq 2 :=
  isSummablePosDirichlet_of_support_subset 2 2 twoTermPosSeq_nonneg (fun _ hk ↦
    twoTermPosSeq_eq_zero hk)

/-- Closed evaluations `posDirichletSeries twoTermPosSeq 2 = 2` and
`posDirichletSeries twoTermPosSeq 3 = 3 / 2`. -/
theorem posDirichletSeries_twoTerm_eval :
    posDirichletSeries twoTermPosSeq 2 = 2 ∧ posDirichletSeries twoTermPosSeq 3 = 3 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [posDirichletSeries_eq_sum_of_support 2 2 (fun _ hk ↦ twoTermPosSeq_eq_zero hk),
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [twoTermPosSeq]
  · rw [posDirichletSeries_eq_sum_of_support 3 2 (fun _ hk ↦ twoTermPosSeq_eq_zero hk),
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [twoTermPosSeq]

/-- Ground logarithmic-derivative summability `IsSummableLogDirichlet 1 twoTermPosSeq 2`. -/
theorem isSummableLogDirichlet_twoTerm : IsSummableLogDirichlet 1 twoTermPosSeq 2 :=
  isSummableLogDirichlet_of_lt
    (isSummablePosDirichlet_of_support_subset 1 2 twoTermPosSeq_nonneg (fun _ hk ↦
      twoTermPosSeq_eq_zero hk))
    one_lt_two 1

/-- Closed ground evaluation `logDerivDirichlet 1 twoTermPosSeq 2 = Real.log 2`. -/
theorem logDerivDirichlet_twoTerm_two : logDerivDirichlet 1 twoTermPosSeq 2 = Real.log 2 := by
  rw [logDerivDirichlet, tsum_eq_sum (s := Finset.range 2) (fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [twoTermPosSeq_eq_zero hk, zero_mul, zero_mul])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [twoTermPosSeq]
  ring

/-- Infinite-support harmonic sequence `harmonicRpowSeq k = (k + 1) ^ (-1 : ℝ)`. -/
noncomputable def harmonicRpowSeq (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ)

/-- Ground summability `IsSummablePosDirichlet harmonicRpowSeq 1`. -/
theorem isSummablePosDirichlet_harmonicRpow : IsSummablePosDirichlet harmonicRpowSeq 1 := by
  refine ⟨fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-1), ?_⟩
  refine (summable_nat_succ_rpow_neg one_lt_two).congr (fun k ↦ ?_)
  rw [harmonicRpowSeq, ← Real.rpow_add (nat_succ_cast_pos k) (-1) (-1)]
  norm_num

/-- Strict lower bound `1 < posDirichletSeries harmonicRpowSeq 1` (`ζ(2) > 5 / 4 > 1`). -/
theorem one_lt_posDirichletSeries_harmonicRpow : 1 < posDirichletSeries harmonicRpowSeq 1 := by
  have htwo := twoTerm_le_posDirichletSeries isSummablePosDirichlet_harmonicRpow
  have ha0 : harmonicRpowSeq 0 = 1 := by norm_num [harmonicRpowSeq]
  have ha1 : harmonicRpowSeq 1 = 1 / 2 := by norm_num [harmonicRpowSeq]
  have hpow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  rw [ha0, ha1, hpow] at htwo
  linarith

/-- Ground second-order logarithmic-derivative summability on the infinite-support sequence
`harmonicRpowSeq`. -/
theorem isSummableLogDirichlet_harmonicRpow : IsSummableLogDirichlet 2 harmonicRpowSeq 2 :=
  isSummableLogDirichlet_of_lt isSummablePosDirichlet_harmonicRpow one_lt_two 2

/-- Concrete self-dual ground triple `selfDualCuspTriple 1 3 = ⟨2, 4, 3⟩`. -/
def groundSelfDualTriple : LandauPoleZeroTriple := selfDualCuspTriple 1 3

/-- Ground verification of `groundSelfDualTriple` fields and supercriticality. -/
theorem groundSelfDualTriple_invariants :
    groundSelfDualTriple.poleOrder = 2 ∧ groundSelfDualTriple.zeroMult = 4 ∧
      groundSelfDualTriple.backgroundBound = 3 ∧ IsSupercriticalTriple groundSelfDualTriple := by
  refine ⟨rfl, ?_, rfl, isSupercriticalTriple_selfDualCusp le_rfl (by norm_num)⟩
  norm_num [groundSelfDualTriple, selfDualCuspTriple]

/-- Closed numerical bounds on `groundSelfDualTriple`, `landauOptimalAbscissa`, `landauExcess`, and
`hoffsteinConductorWidth`. -/
theorem groundSelfDualTriple_bounds :
    1 / 9 < landauZeroFreeWidth groundSelfDualTriple ∧
      1 < landauOptimalAbscissa groundSelfDualTriple (3 / 4) ∧
      landauExcess groundSelfDualTriple (3 / 4) 2 = 9 / 5 ∧
      0 < hoffsteinConductorWidth 1 3 := by
  have hwidth : 1 / 9 < landauZeroFreeWidth groundSelfDualTriple := by
    rw [groundSelfDualTriple, landauZeroFreeWidth_selfDualCusp]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, sq_two_sub_sqrt_two]
    linarith [one_third_lt_six_sub_four_sqrt_two]
  have habs : 1 < landauOptimalAbscissa groundSelfDualTriple (3 / 4) :=
    one_lt_landauOptimalAbscissa groundSelfDualTriple_invariants.2.2.2 (by norm_num)
  have hex : landauExcess groundSelfDualTriple (3 / 4) 2 = 9 / 5 := by
    norm_num [landauExcess, groundSelfDualTriple, selfDualCuspTriple]
  exact ⟨hwidth, habs, hex, hoffsteinConductorWidth_pos zero_lt_one le_rfl⟩

/-- Concrete ground zero-pair `(3 / 4, 4 / 5, 2, 2)`. -/
noncomputable def groundRepulsionPair : RealZeroPair := ⟨3 / 4, 4 / 5, 2, 2⟩

/-- Ground verification of `groundRepulsionPair` fields and `twoZeroCombinedTriple`. -/
theorem groundRepulsionPair_invariants :
    groundRepulsionPair.firstZero = 3 / 4 ∧ groundRepulsionPair.secondZero = 4 / 5 ∧
      groundRepulsionPair.firstMult + groundRepulsionPair.secondMult = 4 ∧
      IsSupercriticalTriple (twoZeroCombinedTriple 2 groundRepulsionPair 3) := by
  refine ⟨rfl, rfl, by norm_num [groundRepulsionPair], by norm_num [twoZeroCombinedTriple], ?_,
    by norm_num [twoZeroCombinedTriple]⟩
  norm_num [twoZeroCombinedTriple, groundRepulsionPair]

end GroundRealizations

/-! ### Section 5: Sharpness and Obstruction Theorems -/

section SharpnessAndObstructions

/-- Critical quadratic Siegel-zero triple `(2, 2, B)` modeling `ζ(s) ^ 2 L(s, χ) ^ 2` for a
quadratic Dirichlet character `χ`, where `M = μ = 2`. -/
def criticalSiegelTriple (B : ℝ) : LandauPoleZeroTriple := ⟨2, 2, B⟩

/-- At `M = μ = 2`, `criticalSiegelTriple B` fails `IsSupercriticalTriple`. -/
theorem not_isSupercritical_criticalSiegel (B : ℝ) :
    ¬ IsSupercriticalTriple (criticalSiegelTriple B) := by
  intro h
  have hlt := h.2.1
  simp only [criticalSiegelTriple, lt_self_iff_false] at hlt

/-- Negative cancellation `2 / (t + h) - 2 / t = -(2 * h) / (t * (t + h)) < 0` at `M = μ = 2`. -/
theorem critical_siegel_fraction_neg {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    2 / (t + h) - 2 / t = -(2 * h) / (t * (t + h)) ∧ 2 / (t + h) - 2 / t < 0 := by
  have hth : 0 < t + h := add_pos ht hh
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hth_ne : t + h ≠ 0 := ne_of_gt hth
  have heq : 2 / (t + h) - 2 / t = -(2 * h) / (t * (t + h)) := by
    field_simp
    ring
  rw [heq]
  refine ⟨rfl, ?_⟩
  rw [neg_div]
  exact neg_lt_zero.mpr (div_pos (by linarith) (mul_pos ht hth))

/-- **Sharpness of `M > μ` (Quadratic Siegel-Zero Obstruction)**: when `M = μ = 2`, for every
`B ≥ 0` (even `B = 0`) and every arbitrarily small width `ε > 0`, there exists `β < 1` with
`1 - β < ε` satisfying `0 ≤ landauExcess (criticalSiegelTriple B) β σ` for ALL `σ > 1`. -/
theorem landau_critical_siegel_obstruction {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ β : ℝ, β < 1 ∧ 1 - β < ε ∧
      ∀ σ : ℝ, 1 < σ → 0 ≤ landauExcess (criticalSiegelTriple B) β σ := by
  refine ⟨1 - ε / 2, by linarith, by linarith, fun σ hσ ↦ ?_⟩
  have ht : 0 < σ - 1 := sub_pos.mpr hσ
  have hh : 0 < 1 - (1 - ε / 2) := by linarith
  have hrewrite : σ - (1 - ε / 2) = (σ - 1) + (1 - (1 - ε / 2)) := by ring
  rw [landauExcess, criticalSiegelTriple, hrewrite]
  have hneg := (critical_siegel_fraction_neg ht hh).2
  linarith

/-- Signed two-term sequence `a 0 = 1, a 1 = -4, a k = 0` (`k ≥ 2`) demonstrating sharpness of
coefficient nonnegativity. -/
def signedCounterexampleSeq (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then -4 else 0

/-- Exact evaluation `posDirichletSeries signedCounterexampleSeq σ = 1 - 4 * 2 ^ (-σ)` for all
`σ : ℝ`. -/
theorem posDirichletSeries_signed_eq (σ : ℝ) :
    posDirichletSeries signedCounterexampleSeq σ = 1 - 4 * (2 : ℝ) ^ (-σ) := by
  rw [posDirichletSeries_eq_sum_of_support σ 2 (fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp only [signedCounterexampleSeq, hk0, hk1, ite_false])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [signedCounterexampleSeq]
  ring

/-- **Sharpness of Coefficient Nonnegativity**: `signedCounterexampleSeq` takes negative series
values for all `σ < 2` and violates antitone monotonicity between `σ = 3 / 2` and `σ = 2`. -/
theorem posDirichletSeries_signed_neg :
    (∀ σ : ℝ, σ < 2 → posDirichletSeries signedCounterexampleSeq σ < 0) ∧
      posDirichletSeries signedCounterexampleSeq (3 / 2) <
        posDirichletSeries signedCounterexampleSeq 2 := by
  have hneg : ∀ σ : ℝ, σ < 2 → posDirichletSeries signedCounterexampleSeq σ < 0 := by
    intro σ hσ2
    rw [posDirichletSeries_signed_eq]
    have hpow_gt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hσ2)
    have hquarter : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    rw [hquarter] at hpow_gt
    linarith
  have h_two : posDirichletSeries signedCounterexampleSeq 2 = 0 := by
    rw [posDirichletSeries_signed_eq]
    norm_num
  exact ⟨hneg, by linarith [hneg (3 / 2) (by norm_num)]⟩

/-- Total pole order `1 + n ^ 2 + 4 * n` at `s = 1` for the rank-`n` Eisenstein representation. -/
def eisensteinFourfoldPole (n : ℕ) : ℕ := 1 + n ^ 2 + 4 * n

/-- Rank-`2` Eisenstein pole-zero triple `(13, 4, B)` at a simple real zero (`M = 4`). -/
def eisensteinRankTwoTriple (B : ℝ) : LandauPoleZeroTriple := ⟨(eisensteinFourfoldPole 2 : ℝ), 4, B⟩

/-- Rank-`2` value `eisensteinFourfoldPole 2 = 13` and `2 < eisensteinFourfoldPole n` (`n ≥ 1`). -/
theorem eisensteinFourfoldPole_two_and_gt (n : ℕ) (hn : 1 ≤ n) :
    eisensteinFourfoldPole 2 = 13 ∧ 2 < eisensteinFourfoldPole n := by
  refine ⟨by norm_num [eisensteinFourfoldPole], ?_⟩
  rw [eisensteinFourfoldPole]
  nlinarith

/-- **Sharpness of Cuspidality (Eisenstein Pole-Inflation Obstruction)**: at `μ = 13 > 4 = M`,
`0 ≤ landauExcess (eisensteinRankTwoTriple B) β σ` holds on `σ > 1` while `IsSupercriticalTriple`
fails. -/
theorem eisenstein_pole_inflation_obstruction (B β σ : ℝ) (hB : 0 ≤ B) (hβ : β < 1) (hσ : 1 < σ) :
    0 ≤ landauExcess (eisensteinRankTwoTriple B) β σ ∧
      ¬ IsSupercriticalTriple (eisensteinRankTwoTriple B) := by
  refine ⟨?_, ?_⟩
  · rw [landauExcess, eisensteinRankTwoTriple, (eisensteinFourfoldPole_two_and_gt 1 le_rfl).1]
    have hd1 : 0 < σ - 1 := sub_pos.mpr hσ
    have hd2 : σ - 1 < σ - β := sub_lt_sub_left hβ σ
    have hfrac1 : 4 / (σ - β) ≤ 4 / (σ - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hd1 (le_of_lt hd2)
    have hfrac2 : 4 / (σ - 1) ≤ (13 : ℝ) / (σ - 1) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hd1)
    push_cast
    linarith
  · intro hsup
    have hlt := hsup.2.1
    norm_num [eisensteinRankTwoTriple, eisensteinFourfoldPole] at hlt

/-- **Sharpness of Local Nonnegativity in Rank `2`**: there exists no uniform positive lower bound
`ε > 0` for `hoffsteinLocalCoeff α 1` across tempered unit-circle Satake parameters
`‖α i‖ = 1` in rank `n = 2`. -/
theorem not_exists_pos_lower_hoffsteinLocal :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ α : Fin 2 → ℂ, (∀ i : Fin 2, ‖α i‖ = 1) →
      ε ≤ hoffsteinLocalCoeff α 1 := by
  rintro ⟨ε, hε, hbound⟩
  have h0 : ε ≤ hoffsteinLocalCoeff rankTwoCubicSatake 1 :=
    hbound rankTwoCubicSatake norm_rankTwoCubicSatake
  rw [hoffsteinLocalCoeff_rankTwoCubic.1] at h0
  linarith

/-- **Strict Optimality of Landau's Test Step `t_*`**: for every supercritical triple `P`, every
`β < 1`, and every `t > 0` with `t ≠ landauOptimalStep P β`, the partial-fraction difference
`M / (t + (1 - β)) - μ / t` is strictly smaller than `(√M - √μ) ^ 2 / (1 - β)`. -/
theorem landau_fraction_lt_of_ne_optimal {P : LandauPoleZeroTriple} {β t : ℝ}
    (hP : IsSupercriticalTriple P) (hβ : β < 1) (ht : 0 < t)
    (hne : t ≠ landauOptimalStep P β) :
    P.zeroMult / (t + (1 - β)) - P.poleOrder / t <
      (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) ^ 2 / (1 - β) := by
  obtain ⟨hμ, hμM, _⟩ := hP
  have hM : 0 ≤ P.zeroMult := le_of_lt (lt_trans hμ hμM)
  have hh : 0 < 1 - β := sub_pos.mpr hβ
  have hid := landau_square_completion P.poleOrder P.zeroMult t (1 - β) (le_of_lt hμ) hM ht hh
  have hdiff_pos : 0 < Real.sqrt P.zeroMult - Real.sqrt P.poleOrder :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (le_of_lt hμ) hμM)
  have hnum_ne : (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) * t -
      Real.sqrt P.poleOrder * (1 - β) ≠ 0 := by
    intro hzero
    apply hne
    rw [landauOptimalStep]
    have hdiff_ne : Real.sqrt P.zeroMult - Real.sqrt P.poleOrder ≠ 0 := ne_of_gt hdiff_pos
    apply mul_left_cancel₀ hdiff_ne
    have hcancel : (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) *
        (Real.sqrt P.poleOrder / (Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) * (1 - β)) =
        Real.sqrt P.poleOrder * (1 - β) := by
      field_simp
    linarith
  have hpos_rhs : 0 < ((Real.sqrt P.zeroMult - Real.sqrt P.poleOrder) * t -
      Real.sqrt P.poleOrder * (1 - β)) ^ 2 / ((1 - β) * t * (t + (1 - β))) :=
    div_pos (sq_pos_of_ne_zero hnum_ne) (mul_pos (mul_pos hh ht) (add_pos ht hh))
  linarith

end SharpnessAndObstructions

end NumberTheory.LFunctions.HoffsteinLandauPos
