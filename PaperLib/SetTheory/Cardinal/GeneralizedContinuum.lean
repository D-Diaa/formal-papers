/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.WeakPower
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cardinal Logarithm and the Generalized Continuum Hypothesis

This module defines the cardinal logarithm $\ln \tau := \inf \{\mu \mid \tau \le 2^\mu\}$
(`Cardinal.cardLog`) and the Generalized Continuum Hypothesis
(`Cardinal.GeneralizedContinuumHypothesis`), developing their unconditional properties under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with consequences of
$\mathrm{GCH}$ for weak cardinal powers, cardinal logarithms, continuum evaluations, and the
Singular Cardinals Hypothesis:

1. **Cardinal logarithm (`Cardinal.cardLog`)**: well-definedness via `Cardinal.bddBelow_cardLog_set`
   and `Cardinal.nonempty_cardLog_set`, attainment $\tau \le 2^{\ln \tau}$
   (`Cardinal.le_two_power_cardLog`), threshold characterizations (`Cardinal.cardLog_le_iff`,
   `Cardinal.lt_cardLog_iff`), monotonicity, values on $0, 1, 2, \aleph_0, \mathfrak{c}$, and
   successor identities (`Cardinal.cardLog_succ_le_self`,
   `Cardinal.cardLog_succ_eq_of_two_powerlt_eq`).
2. **Generalized Continuum Hypothesis (`Cardinal.GeneralizedContinuumHypothesis`)**: universe-level
   formulation $\forall \kappa \ge \aleph_0,\; 2^\kappa = \kappa^+$, continuum specialization
   $\mathfrak{c} = \aleph_1$ (`Cardinal.GeneralizedContinuumHypothesis.continuum_eq_aleph_one`),
   weak-power evaluations $2^{<\kappa} = \kappa$ and $2^{<\mathfrak{c}} = \mathfrak{c}$, global
   $\mathrm{SCH}$ (`Cardinal.GeneralizedContinuumHypothesis.singularCardinalsHypothesis`), full
   infinite cardinal exponentiation (`Cardinal.GeneralizedContinuumHypothesis.power_eq`), and exact
   cardinal-logarithm evaluations (`Cardinal.GeneralizedContinuumHypothesis.cardLog_succ_eq`,
   `Cardinal.GeneralizedContinuumHypothesis.cardLog_two_power_eq`).

## Main definitions

* `Cardinal.cardLog`: the least cardinal $\mu$ such that $\tau \le 2^\mu$.
* `Cardinal.GeneralizedContinuumHypothesis`: the universe-level assertion
  $\forall \kappa \ge \aleph_0,\; 2^\kappa = \kappa^+$.

## Main results

* `Cardinal.bddBelow_cardLog_set`, `Cardinal.nonempty_cardLog_set`, `Cardinal.cardLog_def`:
  well-definedness and definitional formula for `Cardinal.cardLog`.
* `Cardinal.le_two_power_cardLog`, `Cardinal.cardLog_le_iff`, `Cardinal.lt_cardLog_iff`,
  `Cardinal.cardLog_mono`, `Cardinal.cardLog_two_power_le`: attainment, Galois-type threshold
  equivalences, and monotonicity.
* `Cardinal.cardLog_zero`, `Cardinal.cardLog_one`, `Cardinal.cardLog_two`,
  `Cardinal.cardLog_aleph0`, `Cardinal.aleph0_le_cardLog_of_aleph0_le`,
  `Cardinal.aleph0_le_cardLog_of_aleph0_lt`, `Cardinal.cardLog_continuum`: small, countable,
  uncountable, and continuum evaluations.
* `Cardinal.cardLog_succ_le_self`, `Cardinal.cardLog_succ_eq_of_two_powerlt_eq`: successor
  bounds and weak-power criterion.
* `Cardinal.generalizedContinuumHypothesis_def`, `Cardinal.generalizedContinuumHypothesis_iff`,
  `Cardinal.GeneralizedContinuumHypothesis.two_power_eq`,
  `Cardinal.GeneralizedContinuumHypothesis.continuum_eq_aleph_one`,
  `Cardinal.GeneralizedContinuumHypothesis.two_powerlt_eq`,
  `Cardinal.GeneralizedContinuumHypothesis.two_powerlt_continuum`,
  `Cardinal.GeneralizedContinuumHypothesis.singularCardinalsHypothesis`,
  `Cardinal.GeneralizedContinuumHypothesis.power_eq`,
  `Cardinal.GeneralizedContinuumHypothesis.cardLog_succ_eq`,
  `Cardinal.GeneralizedContinuumHypothesis.cardLog_two_power_eq`: characterization of
  $\mathrm{GCH}$ and its consequences for $\mathfrak{c}$, weak powers, $\mathrm{SCH}$, infinite
  cardinal exponentiation, and cardinal logarithms.

## References

* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974, §1,
  `doi:10.1007/978-3-642-65780-1`, `ISBN 3-540-06604-7`.
* F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. **65** (1908),
  435–505, `doi:10.1007/bf01451165`.
* T. Jech, *Set Theory*, 3rd Millennium ed., Springer, 2003, Chapter 5,
  `doi:10.1007/3-540-44761-x`, `ISBN 978-3-540-44085-7`.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, 1980,
  `ISBN 978-0-444-85401-8`.
* W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, Warsaw, 1958.

## Tags

cardinal logarithm, generalized continuum hypothesis, GCH, singular cardinals hypothesis,
cardinal exponentiation
-/

public section

universe u

namespace Cardinal

/-! ### 1. Cardinal Logarithm -/

/-- The exponent set `{ μ | τ ≤ 2 ^ μ }` defining `Cardinal.cardLog τ` is bounded below in
`Cardinal.{u}`. -/
theorem bddBelow_cardLog_set (τ : Cardinal.{u}) :
    BddBelow { μ : Cardinal.{u} | τ ≤ (2 : Cardinal.{u}) ^ μ } :=
  OrderBot.bddBelow _

/-- The exponent set `{ μ | τ ≤ 2 ^ μ }` defining `Cardinal.cardLog τ` is nonempty by Cantor's
theorem `τ < 2 ^ τ`. -/
theorem nonempty_cardLog_set (τ : Cardinal.{u}) :
    { μ : Cardinal.{u} | τ ≤ (2 : Cardinal.{u}) ^ μ }.Nonempty :=
  ⟨τ, (cantor τ).le⟩

/-- The *cardinal logarithm* $\ln \tau$, defined as the least cardinal $\mu$ satisfying
$\tau \le 2^\mu$ (cf. Comfort–Negrepontis 1974; Sierpiński 1958). -/
noncomputable def cardLog (τ : Cardinal.{u}) : Cardinal.{u} :=
  sInf { μ : Cardinal.{u} | τ ≤ (2 : Cardinal.{u}) ^ μ }

/-- Definitional formula for `Cardinal.cardLog`. -/
theorem cardLog_def (τ : Cardinal.{u}) :
    cardLog τ = sInf { μ : Cardinal.{u} | τ ≤ (2 : Cardinal.{u}) ^ μ } := by
  rfl

/-- Every cardinal $\tau$ satisfies $\tau \le 2^{\ln \tau}$, since any nonempty set of cardinals
attains its infimum. -/
theorem le_two_power_cardLog (τ : Cardinal.{u}) :
    τ ≤ (2 : Cardinal.{u}) ^ cardLog τ :=
  csInf_mem (nonempty_cardLog_set τ)

/-- Threshold characterization of `Cardinal.cardLog`: $\ln \tau \le \mu \iff \tau \le 2^\mu$. -/
@[simp, grind =]
theorem cardLog_le_iff {τ μ : Cardinal.{u}} :
    cardLog τ ≤ μ ↔ τ ≤ (2 : Cardinal.{u}) ^ μ :=
  ⟨fun h ↦ (le_two_power_cardLog τ).trans (power_le_power_left two_ne_zero h),
    csInf_le (bddBelow_cardLog_set τ)⟩

/-- Strict lower-bound characterization of `Cardinal.cardLog`:
$\mu < \ln \tau \iff 2^\mu < \tau$. -/
@[simp, grind =]
theorem lt_cardLog_iff {μ τ : Cardinal.{u}} :
    μ < cardLog τ ↔ (2 : Cardinal.{u}) ^ μ < τ := by
  rw [← not_le, cardLog_le_iff, not_le]

/-- `Cardinal.cardLog` is monotone with respect to `≤`. -/
theorem cardLog_mono : Monotone cardLog.{u} :=
  fun _ τ₂ h ↦ cardLog_le_iff.mpr (h.trans (le_two_power_cardLog τ₂))

/-- `Cardinal.cardLog 0 = 0`. -/
@[simp]
theorem cardLog_zero : cardLog (0 : Cardinal.{u}) = 0 := by
  rw [← nonpos_iff_eq_zero, cardLog_le_iff]
  exact _root_.zero_le

/-- `Cardinal.cardLog 1 = 0`. -/
@[simp]
theorem cardLog_one : cardLog (1 : Cardinal.{u}) = 0 := by
  rw [← nonpos_iff_eq_zero, cardLog_le_iff, power_zero]

/-- `Cardinal.cardLog 2 = 1`. -/
@[simp]
theorem cardLog_two : cardLog (2 : Cardinal.{u}) = 1 := by
  refine le_antisymm (by rw [cardLog_le_iff, power_one]) ?_
  have hpos : (0 : Cardinal.{u}) < cardLog (2 : Cardinal.{u}) := by
    rw [lt_cardLog_iff, power_zero]
    exact one_lt_two
  have hsucc : Order.succ (0 : Cardinal.{u}) ≤ cardLog (2 : Cardinal.{u}) :=
    Order.succ_le_of_lt hpos
  rwa [succ_zero] at hsucc

/-- For every cardinal $\mu$, $\ln(2^\mu) \le \mu$. -/
theorem cardLog_two_power_le (μ : Cardinal.{u}) :
    cardLog ((2 : Cardinal.{u}) ^ μ) ≤ μ :=
  cardLog_le_iff.mpr le_rfl

/-- If $\aleph_0 \le \tau$, then $\aleph_0 \le \ln \tau$, because $2^n < \aleph_0$ for every
finite cardinal $n$. -/
theorem aleph0_le_cardLog_of_aleph0_le {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) :
    ℵ₀ ≤ cardLog τ := by
  by_contra! hlt
  exact (hτ.trans (le_two_power_cardLog τ)).not_gt
    (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) hlt)

/-- If $\aleph_0 < \tau$, then $\aleph_0 \le \ln \tau$, because $2^n < \aleph_0$ for every finite
cardinal $n$. -/
theorem aleph0_le_cardLog_of_aleph0_lt {τ : Cardinal.{u}} (hτ : ℵ₀ < τ) :
    ℵ₀ ≤ cardLog τ :=
  aleph0_le_cardLog_of_aleph0_le hτ.le

/-- The cardinal logarithm of $\aleph_0$ is $\aleph_0$, since $2^n < \aleph_0$ for every
$n \in \mathbb{N}$ while $\aleph_0 \le 2^{\aleph_0}$. -/
@[simp]
theorem cardLog_aleph0 : cardLog (ℵ₀ : Cardinal.{u}) = ℵ₀ :=
  le_antisymm (cardLog_le_iff.mpr (cantor ℵ₀).le) (aleph0_le_cardLog_of_aleph0_le le_rfl)

/-- The cardinal logarithm of the continuum $\mathfrak{c} = 2^{\aleph_0}$ is $\aleph_0$. -/
@[simp]
theorem cardLog_continuum : cardLog continuum.{u} = ℵ₀ :=
  le_antisymm (by rw [cardLog_le_iff, two_power_aleph0])
    (aleph0_le_cardLog_of_aleph0_lt aleph0_lt_continuum)

/-- For every cardinal $\kappa$, $\ln(\kappa^+) \le \kappa$ by Cantor's theorem
$\kappa^+ \le 2^\kappa$. -/
theorem cardLog_succ_le_self (κ : Cardinal.{u}) :
    cardLog (Order.succ κ) ≤ κ :=
  cardLog_le_iff.mpr (Order.succ_le_of_lt (cantor κ))

/-- Whenever $2^{<\kappa} = \kappa$, the cardinal logarithm of $\kappa^+$ equals $\kappa$. -/
theorem cardLog_succ_eq_of_two_powerlt_eq {κ : Cardinal.{u}}
    (h : (2 : Cardinal.{u}) ^< κ = κ) :
    cardLog (Order.succ κ) = κ := by
  refine le_antisymm (cardLog_succ_le_self κ) ?_
  by_contra! hlt
  exact (Order.lt_succ κ).not_ge
    ((le_two_power_cardLog (Order.succ κ)).trans ((le_powerlt 2 hlt).trans_eq h))

/-! ### 2. The Generalized Continuum Hypothesis (`GCH`) -/

/-- The *Generalized Continuum Hypothesis* ($\mathrm{GCH}$, Hausdorff 1908; Jech 2003, *Set Theory*,
p. 55) in universe `u` asserts that $2^\kappa = \kappa^+$ (`Order.succ κ`) for every infinite
cardinal $\kappa \ge \aleph_0$ in universe `u`. -/
def GeneralizedContinuumHypothesis : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ

/-- Definitional equality unfolding `Cardinal.GeneralizedContinuumHypothesis`. -/
theorem generalizedContinuumHypothesis_def :
    GeneralizedContinuumHypothesis.{u} =
      (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ) := by
  rfl

/-- Unfolding equivalence for `Cardinal.GeneralizedContinuumHypothesis`. -/
theorem generalizedContinuumHypothesis_iff :
    GeneralizedContinuumHypothesis.{u} ↔
      ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ := by
  rfl

/-- Under `Cardinal.GeneralizedContinuumHypothesis`, $2^\kappa = \kappa^+$ holds for every infinite
cardinal $\kappa \ge \aleph_0$. -/
theorem GeneralizedContinuumHypothesis.two_power_eq (hgch : GeneralizedContinuumHypothesis.{u})
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : (2 : Cardinal.{u}) ^ κ = Order.succ κ :=
  hgch κ hκ

/-- Under `Cardinal.GeneralizedContinuumHypothesis`, $\mathfrak{c} = 2^{\aleph_0} = \aleph_1$. -/
theorem GeneralizedContinuumHypothesis.continuum_eq_aleph_one
    (hgch : GeneralizedContinuumHypothesis.{u}) :
    Cardinal.continuum.{u} = Cardinal.aleph 1 := by
  rw [← two_power_aleph0, hgch.two_power_eq le_rfl, succ_aleph0]

/-- Under `Cardinal.GeneralizedContinuumHypothesis`, every infinite cardinal $\kappa \ge \aleph_0$
satisfies $2^{<\kappa} = \kappa$. -/
theorem GeneralizedContinuumHypothesis.two_powerlt_eq
    (hgch : GeneralizedContinuumHypothesis.{u}) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    (2 : Cardinal.{u}) ^< κ = κ := by
  refine le_antisymm (powerlt_le.2 fun ν hν ↦ ?_) (self_le_two_powerlt κ)
  rcases lt_or_ge ν ℵ₀ with hfin | hinf
  · exact (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) hfin).le.trans hκ
  · exact (hgch.two_power_eq hinf).trans_le (Order.succ_le_of_lt hν)

/-- Under `Cardinal.GeneralizedContinuumHypothesis`, $2^{<\mathfrak{c}} = \mathfrak{c}$. -/
theorem GeneralizedContinuumHypothesis.two_powerlt_continuum
    (hgch : GeneralizedContinuumHypothesis.{u}) :
    (2 : Cardinal.{u}) ^< Cardinal.continuum.{u} = Cardinal.continuum.{u} :=
  hgch.two_powerlt_eq aleph0_le_continuum

/-- `Cardinal.GeneralizedContinuumHypothesis` implies `Cardinal.SingularCardinalsHypothesis`. -/
theorem GeneralizedContinuumHypothesis.singularCardinalsHypothesis
    (hgch : GeneralizedContinuumHypothesis.{u}) : SingularCardinalsHypothesis.{u} :=
  singularCardinalsHypothesis_of_gch hgch

/-- Complete infinite cardinal exponentiation formula under
`Cardinal.GeneralizedContinuumHypothesis` (Jech 2003, Theorem 5.15): for infinite cardinals
$\kappa, \lambda \ge \aleph_0$, $\kappa^\lambda = \lambda^+$ when $\kappa \le \lambda^+$,
$\kappa^\lambda = \kappa$ when $\lambda^+ < \kappa$ and $\lambda < \mathrm{cf}(\kappa)$, and
$\kappa^\lambda = \kappa^+$ when $\lambda^+ < \kappa$ and $\mathrm{cf}(\kappa) \le \lambda$. -/
theorem GeneralizedContinuumHypothesis.power_eq
    (hgch : GeneralizedContinuumHypothesis.{u}) {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hlam : ℵ₀ ≤ lam) :
    κ ^ lam =
      if κ ≤ Order.succ lam then Order.succ lam
      else if lam < κ.ord.cof then κ
      else Order.succ κ := by
  have hpow := hgch.singularCardinalsHypothesis.power_eq hκ hlam
  rwa [hgch.two_power_eq hlam] at hpow

/-- Under `Cardinal.GeneralizedContinuumHypothesis`, $\ln(\kappa^+) = \kappa$ for every infinite
cardinal $\kappa \ge \aleph_0$. -/
theorem GeneralizedContinuumHypothesis.cardLog_succ_eq
    (hgch : GeneralizedContinuumHypothesis.{u}) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    cardLog (Order.succ κ) = κ :=
  cardLog_succ_eq_of_two_powerlt_eq (hgch.two_powerlt_eq hκ)

/-- Under `Cardinal.GeneralizedContinuumHypothesis`, $\ln(2^\kappa) = \kappa$ for every infinite
cardinal $\kappa \ge \aleph_0$, showing that $2^\kappa$ cannot collide with $2^\mu$ for
$\mu < \kappa$. -/
theorem GeneralizedContinuumHypothesis.cardLog_two_power_eq
    (hgch : GeneralizedContinuumHypothesis.{u}) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    cardLog ((2 : Cardinal.{u}) ^ κ) = κ := by
  rw [hgch.two_power_eq hκ]
  exact hgch.cardLog_succ_eq hκ

end Cardinal

end
