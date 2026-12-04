module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ExponentialSum.AProcess

/-!
# Bourgain's Exponent Pair

This module records Bourgain's decoupling exponent pair `(13 / 84 + ε, 55 / 84 + ε)` for
`0 < ε ≤ 29 / 84`, establishes unconditional base-range coverage and sharpness counterexamples
under standard Lean axioms, and derives the all-order exponent-pair corollary:

- **Bourgain's exponent pair** (`CircleMethod.isGKExponentPair_bourgain`, `megatheorem`):
  for every `0 < ε ≤ 29 / 84`, `(13 / 84 + ε, 55 / 84 + ε)` is a finite-order Graham--Kolesnik
  exponent pair (J. Bourgain, *Decoupling, exponential sums and the Riemann zeta function*,
  J. Amer. Math. Soc. 30 (2017), no. 1, 205–224, Theorem 6).
- **Unconditional base case and sharpness counterexamples** (standard Lean axioms):
  - `CircleMethod.isGKExponentPair_bourgain_of_one_div_eightyfour_le`: for `1 / 84 ≤ ε ≤ 29 / 84`,
    `(13 / 84 + ε, 55 / 84 + ε)` follows unconditionally by monotonicity from `(1 / 6, 2 / 3)`.
  - `CircleMethod.not_isGKExponentPair_bourgain_of_gt`: `ε > 29 / 84` violates the exponent-pair
    box bound `κ ≤ 1 / 2` (and `λ ≤ 1`).
  - `CircleMethod.not_isGKExponentPair_bourgain_of_le_neg`: `ε ≤ -(13 / 84)` violates
    `IsGKExponentPair.pos_or_eq_one` (either `κ < 0` or `(0, 1 / 2)`).
- **All-order corollary** (`@[megatheorem_corollary]`):
  - `CircleMethod.isExponentPair_bourgain`: all-order exponent-pair form of Bourgain's theorem.

## Main declarations

- `CircleMethod.isGKExponentPair_bourgain`: `megatheorem` for Bourgain's `(13/84 + ε, 55/84 + ε)`.
- `CircleMethod.isGKExponentPair_bourgain_of_one_div_eightyfour_le`: unconditional base range.
- `CircleMethod.not_isGKExponentPair_bourgain_of_gt`: upper sharpness `ε > 29 / 84`.
- `CircleMethod.not_isGKExponentPair_bourgain_of_le_neg`: lower sharpness `ε ≤ -(13 / 84)`.
- `CircleMethod.isExponentPair_bourgain`: all-order form of Bourgain's exponent pair.

## Formalization Notes

None.
-/

public section

namespace CircleMethod

/-! ### Bourgain's decoupling exponent pair -/

/-- **Bourgain's exponent pair** (J. Bourgain, *Decoupling, exponential sums and the Riemann zeta
function*, J. Amer. Math. Soc. 30 (2017), no. 1, 205–224, Theorem 6): for every
$0 < \varepsilon \le 29 / 84$, $(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ is a
finite-order Graham--Kolesnik exponent pair. -/
megatheorem isGKExponentPair_bourgain {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 29 / 84) :
    IsGKExponentPair (13 / 84 + ε) (55 / 84 + ε)

/-! ### Unconditional base range and sharpness counterexamples -/

section BaseAndSharpness

/-- Unconditional base range for Bourgain's exponent pair under standard Lean axioms: for every
$1 / 84 \le \varepsilon \le 29 / 84$, $(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ is a
finite-order Graham--Kolesnik exponent pair by monotonicity from $(1 / 6, 2 / 3)$. -/
theorem isGKExponentPair_bourgain_of_one_div_eightyfour_le
    {ε : ℝ} (hε0 : 1 / 84 ≤ ε) (hε1 : ε ≤ 29 / 84) :
    IsGKExponentPair (13 / 84 + ε) (55 / 84 + ε) := by
  rcases isGKExponentPair_iff.mp isGKExponentPair_one_sixth_two_thirds with ⟨_, _, _, _, hbd⟩
  have hκ0 : (0 : ℝ) ≤ 13 / 84 + ε := by linarith
  have hκ1 : (13 : ℝ) / 84 + ε ≤ 1 / 2 := by linarith
  have hlam0 : (1 : ℝ) / 2 ≤ 55 / 84 + ε := by linarith
  have hlam1 : (55 : ℝ) / 84 + ε ≤ 1 := by linarith
  refine isGKExponentPair_iff.mpr ⟨hκ0, hκ1, hlam0, hlam1, fun s hs ↦ ?_⟩
  obtain ⟨P, hP, δ, hδ0, hδ1, C₀, hC₀, hsum⟩ := hbd s hs
  set C_half : ℝ :=
    (18 * ((1 + δ) * s) + 112 * (1 + δ)) /
        Real.sqrt ((1 - δ) * (2 : ℝ) ^ (-(s + 1)) * s) +
      1 / ((1 - δ) * (2 : ℝ) ^ (-s)) + 3
  set C : ℝ := max C₀ C_half
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left C₀ C_half)
  refine ⟨P, hP, δ, hδ0, hδ1, C, hC_pos, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hB_nn : 0 ≤ B := zero_le_one.trans hB
  by_cases hA_le : A ≤ 1
  · have hvdc := norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder hP hB hh1 hhB hA
      hδ0.le (by linarith : δ < 1) hg
    have hA_pow : A ^ (1 / 2 : ℝ) ≤ A ^ (13 / 84 + ε) :=
      Real.rpow_le_rpow_of_exponent_ge hA hA_le hκ1
    have hB_pow : B ^ (1 / 2 : ℝ) ≤ B ^ (55 / 84 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hB hlam0
    have hmul : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤
        A ^ (13 / 84 + ε) * B ^ (55 / 84 + ε) :=
      mul_le_mul hA_pow hB_pow (Real.rpow_nonneg hB_nn _) (Real.rpow_nonneg hA.le _)
    have hbrack : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ ≤
        A ^ (13 / 84 + ε) * B ^ (55 / 84 + ε) + A⁻¹ := by
      gcongr
    have hbrack_nn : 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB_nn _))
        (inv_nonneg.mpr hA.le)
    exact hvdc.trans (mul_le_mul (le_max_right C₀ C_half) hbrack hbrack_nn hC_pos.le)
  · have hA_ge : 1 ≤ A := (lt_of_not_ge hA_le).le
    have hA_pow : A ^ (1 / 6 : ℝ) ≤ A ^ (13 / 84 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hA_ge (by linarith)
    have hB_pow : B ^ (2 / 3 : ℝ) ≤ B ^ (55 / 84 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hB (by linarith)
    have hmul : A ^ (1 / 6 : ℝ) * B ^ (2 / 3 : ℝ) ≤
        A ^ (13 / 84 + ε) * B ^ (55 / 84 + ε) :=
      mul_le_mul hA_pow hB_pow (Real.rpow_nonneg hB_nn _) (Real.rpow_nonneg hA.le _)
    have hbrack : A ^ (1 / 6 : ℝ) * B ^ (2 / 3 : ℝ) + A⁻¹ ≤
        A ^ (13 / 84 + ε) * B ^ (55 / 84 + ε) + A⁻¹ := by
      gcongr
    have hbrack_nn : 0 ≤ A ^ (1 / 6 : ℝ) * B ^ (2 / 3 : ℝ) + A⁻¹ :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB_nn _))
        (inv_nonneg.mpr hA.le)
    exact (hsum B h A g hB hh1 hhB hA hg).trans
      (mul_le_mul (le_max_left C₀ C_half) hbrack hbrack_nn hC_pos.le)

/-- Upper-bound sharpness for Bourgain's exponent pair: if $29 / 84 < \varepsilon$, then
$(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ is not a finite-order Graham--Kolesnik
exponent pair because $13 / 84 + \varepsilon > 1 / 2$. -/
theorem not_isGKExponentPair_bourgain_of_gt {ε : ℝ} (hε : 29 / 84 < ε) :
    ¬ IsGKExponentPair (13 / 84 + ε) (55 / 84 + ε) := by
  intro h
  have hbox := (isGKExponentPair_iff.mp h).2.1
  linarith

/-- Lower-bound sharpness for Bourgain's exponent pair: if $\varepsilon \le -(13 / 84)$, then
$(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ is not a finite-order Graham--Kolesnik
exponent pair, violating `CircleMethod.IsGKExponentPair.pos_or_eq_one` at $\varepsilon = -13/84$
and $\kappa \ge 0$ for $\varepsilon < -13/84$. -/
theorem not_isGKExponentPair_bourgain_of_le_neg {ε : ℝ} (hε : ε ≤ -(13 / 84)) :
    ¬ IsGKExponentPair (13 / 84 + ε) (55 / 84 + ε) := by
  intro h
  rcases h.pos_or_eq_one with hκ | hlam <;> linarith

end BaseAndSharpness

/-! ### All-order exponent-pair corollary -/

section Corollaries

/-- All-order exponent-pair form of Bourgain's theorem: for every $0 < \varepsilon \le 29 / 84$,
$(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ satisfies `CircleMethod.IsExponentPair`. -/
@[megatheorem_corollary]
theorem isExponentPair_bourgain {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 29 / 84) :
    IsExponentPair (13 / 84 + ε) (55 / 84 + ε) :=
  (isGKExponentPair_bourgain hε0 hε1).isExponentPair

end Corollaries

end CircleMethod
