module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Two-Ray Game, Relative Nefness Criteria, and Well-Founded Factoring Chains

Under standard Lean axioms, algebraic and combinatorial infrastructure for the two-ray game of a
sequence of two
divisorial contractions $Z \xrightarrow{g} Y \xrightarrow{f} X$, together with well-founded
induction for chains of elementary birational transformations:

- **Two-ray test quantities** (`twoRayTestD0`, `twoRayTest`): exact rational test quantities
  governing the intersection number of the canonical class $K_Z$ with the strict transform
  $l_{0,Z}$ of an irreducible curve $l_0 = D_0 \cdot E$, with cleared-denominator sign equivalences
  and monotonicity laws.
- **Bilinear-pairing derivation of two-ray intersection formulas and relative nefness**: working
  directly over $\mathbb{Q}$-vector spaces of divisor and curve classes equipped with bilinear
  pairings and linear pullback/pushforward maps satisfying the projection formula, we derive the
  intersection numbers on $l_0$, $l_F$, $l_{0,Z}$, and strict transforms $l_Z \subset E_Z$,
  the relative nefness criterion for $-K_{Z/X}$ (`neg_K_nef_on_twoRayGame` and its discrepancy-one
  and general-elephant specializations), composite canonical pullback discrepancies, and the
  ampleness sign transfer on the surviving exceptional divisor $F_{Y^\sharp}$.
- **Well-founded elementary factoring chains** (`ElementaryStepKind`, `FactorChain`): typed chains
  of divisorial contractions, flips, and flops with length, step-list, concatenation, and
  functoriality APIs, plus strong-induction termination theorems for arbitrary well-founded
  relations, $\mathbb{N}$-valued measures, and lexicographic $\mathbb{N} \times \mathbb{N}$
  measures.
- **Non-vacuity and sharpness witnesses**: concrete realizations on $\mathbb{Q}^3$ with an explicit
  projection-formula pair exhibiting both relative nefness of $-K_{Z/X}$ and strict failure when
  the test quantity is positive, together with a concrete `FactorChain` witness on $\mathbb{N}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.twoRayTestD0`, `TauCeti.AlgebraicGeometry.twoRayTest`: two-ray test
  quantities with `twoRayTestD0_le_zero_iff`, `twoRayTestD0_le_zero_iff_mul`,
  `twoRayTest_le_zero_iff`, and `twoRayTest_le_zero_iff_mul`.
- `TauCeti.AlgebraicGeometry.pairY_K_l₀`, `TauCeti.AlgebraicGeometry.pairY_K_l₀_neg`,
  `TauCeti.AlgebraicGeometry.pairY_D₀_l₀`, `TauCeti.AlgebraicGeometry.pairZ_E_l₀`,
  `TauCeti.AlgebraicGeometry.pairZ_K_l₀`, `TauCeti.AlgebraicGeometry.pairZ_K_l`,
  `TauCeti.AlgebraicGeometry.pairZ_D₀_l`, `TauCeti.AlgebraicGeometry.pairZ_K_D₀_linear_comb`, and
  `TauCeti.AlgebraicGeometry.pairZ_K_l_bound_of_D₀_nonneg`: bilinear-pairing derivation of the
  two-ray intersection identities and inequalities.
- `TauCeti.AlgebraicGeometry.neg_K_nef_on_twoRayGame`,
  `TauCeti.AlgebraicGeometry.neg_K_nef_on_twoRayGame_discrepancy_one`,
  `TauCeti.AlgebraicGeometry.neg_K_nef_on_twoRayGame_elephant`, and
  `TauCeti.AlgebraicGeometry.neg_K_nef_on_twoRayGame_elephant_iff`: relative nefness criteria for
  $-K_{Z/X}$.
- `TauCeti.AlgebraicGeometry.comp_canonical_pullback`,
  `TauCeti.AlgebraicGeometry.pair_K_neg_iff_pair_F_neg`,
  `TauCeti.AlgebraicGeometry.pair_neg_F_pos_iff_pair_K_neg`,
  `TauCeti.AlgebraicGeometry.pair_F_neg_of_pullback_ample`, and
  `TauCeti.AlgebraicGeometry.pair_K_neg_of_pullback_ample`: composite discrepancy formula and
  ampleness sign transfer on the surviving exceptional divisor.
- `TauCeti.AlgebraicGeometry.ElementaryStepKind`, `TauCeti.AlgebraicGeometry.FactorChain`,
  `TauCeti.AlgebraicGeometry.exists_factorChain_of_wellFounded`,
  `TauCeti.AlgebraicGeometry.exists_factorChain_of_natMeasure`,
  `TauCeti.AlgebraicGeometry.exists_factorChain_of_lexMeasure`, and
  `TauCeti.AlgebraicGeometry.exists_factorChain_of_pairMeasure`: well-founded factorization
  framework for elementary birational steps.
- `TauCeti.AlgebraicGeometry.exists_twoRayGame_nef_witness`,
  `TauCeti.AlgebraicGeometry.exists_twoRayGame_non_nef_witness`, and
  `TauCeti.AlgebraicGeometry.exists_nat_factorChain_witness`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace TauCeti.AlgebraicGeometry

/-! ### Part 1: Two-Ray Test Quantities -/

section TestQuantities

/-- The two-ray test quantity attached to a divisor `D₀` on `Y` for a sequence of two divisorial
contractions `Z → Y → X` with discrepancies `a / n` and `q / p`, pullback multiplicities `c₀ / n`
of `D₀` over `X`, `𝔮 / p` of `E` over `Y`, and `q₀ / p` of `D₀` over `Y`, and self-intersection
numbers `E_cube = E³` and `F_cube = F³`. -/
def twoRayTestD0 (a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ) : ℚ :=
  -(a * c₀) / n ^ 2 * E_cube + q * 𝔮 * q₀ / p ^ 3 * F_cube

/-- Definitional unfolding of `twoRayTestD0`. -/
theorem twoRayTestD0_def (a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube =
      -(a * c₀) / n ^ 2 * E_cube + q * 𝔮 * q₀ / p ^ 3 * F_cube := rfl

/-- The general-elephant two-ray test quantity, obtained from `twoRayTestD0` by specializing to
`c₀ = a` and `q₀ = 1`. -/
def twoRayTest (a n p q 𝔮 E_cube F_cube : ℚ) : ℚ :=
  twoRayTestD0 a n p q 𝔮 a 1 E_cube F_cube

/-- Definitional unfolding of `twoRayTest` in terms of `twoRayTestD0`. -/
theorem twoRayTest_def (a n p q 𝔮 E_cube F_cube : ℚ) :
    twoRayTest a n p q 𝔮 E_cube F_cube = twoRayTestD0 a n p q 𝔮 a 1 E_cube F_cube := rfl

/-- Expanded rational formula for the general-elephant two-ray test quantity `twoRayTest`. -/
theorem twoRayTest_eq (a n p q 𝔮 E_cube F_cube : ℚ) :
    twoRayTest a n p q 𝔮 E_cube F_cube =
      -(a ^ 2) / n ^ 2 * E_cube + q * 𝔮 / p ^ 3 * F_cube := by
  rw [twoRayTest_def, twoRayTestD0_def]; ring

/-- When `F_cube = 0`, `twoRayTestD0` reduces to the first term `-(a * c₀) / n ^ 2 * E_cube`. -/
@[simp] theorem twoRayTestD0_zero_F_cube (a n p q 𝔮 c₀ q₀ E_cube : ℚ) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube 0 = -(a * c₀) / n ^ 2 * E_cube := by
  rw [twoRayTestD0_def]; ring

/-- When `q = 0`, `twoRayTestD0` reduces to the first term `-(a * c₀) / n ^ 2 * E_cube`. -/
@[simp] theorem twoRayTestD0_zero_q (a n p 𝔮 c₀ q₀ E_cube F_cube : ℚ) :
    twoRayTestD0 a n p 0 𝔮 c₀ q₀ E_cube F_cube = -(a * c₀) / n ^ 2 * E_cube := by
  rw [twoRayTestD0_def]; ring

/-- When `F_cube = 0`, `twoRayTest` reduces to `-(a ^ 2) / n ^ 2 * E_cube`. -/
@[simp] theorem twoRayTest_zero_F_cube (a n p q 𝔮 E_cube : ℚ) :
    twoRayTest a n p q 𝔮 E_cube 0 = -(a ^ 2) / n ^ 2 * E_cube := by
  rw [twoRayTest_eq]; ring

/-- When `q = 0`, `twoRayTest` reduces to `-(a ^ 2) / n ^ 2 * E_cube`. -/
@[simp] theorem twoRayTest_zero_q (a n p 𝔮 E_cube F_cube : ℚ) :
    twoRayTest a n p 0 𝔮 E_cube F_cube = -(a ^ 2) / n ^ 2 * E_cube := by
  rw [twoRayTest_eq]; ring

/-- Nonpositivity of `twoRayTestD0` expressed as a direct comparison of its two summands. -/
theorem twoRayTestD0_le_zero_iff (a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ≤ 0 ↔
      q * 𝔮 * q₀ / p ^ 3 * F_cube ≤ a * c₀ / n ^ 2 * E_cube := by
  rw [twoRayTestD0_def, neg_div, neg_mul]; constructor <;> intro h <;> linarith

/-- Cleared-denominator characterization of `twoRayTestD0 ≤ 0` for `n ≠ 0` and `0 < p`. -/
theorem twoRayTestD0_le_zero_iff_mul {n p : ℚ} (hn : n ≠ 0) (hp : 0 < p)
    (a q 𝔮 c₀ q₀ E_cube F_cube : ℚ) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ≤ 0 ↔
      q * 𝔮 * q₀ * n ^ 2 * F_cube ≤ a * c₀ * p ^ 3 * E_cube := by
  have hden : 0 < n ^ 2 * p ^ 3 := by positivity
  rw [twoRayTestD0_le_zero_iff]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h hden.le
    have hl : q * 𝔮 * q₀ / p ^ 3 * F_cube * (n ^ 2 * p ^ 3) =
        q * 𝔮 * q₀ * n ^ 2 * F_cube := by field_simp
    have hr : a * c₀ / n ^ 2 * E_cube * (n ^ 2 * p ^ 3) = a * c₀ * p ^ 3 * E_cube := by field_simp
    linarith
  · intro h
    have hdiv := div_le_div_of_nonneg_right h hden.le
    have hl : q * 𝔮 * q₀ * n ^ 2 * F_cube / (n ^ 2 * p ^ 3) =
        q * 𝔮 * q₀ / p ^ 3 * F_cube := by field_simp
    have hr : a * c₀ * p ^ 3 * E_cube / (n ^ 2 * p ^ 3) = a * c₀ / n ^ 2 * E_cube := by field_simp
    linarith

/-- Nonpositivity of `twoRayTest` expressed as a direct comparison of its two summands. -/
theorem twoRayTest_le_zero_iff (a n p q 𝔮 E_cube F_cube : ℚ) :
    twoRayTest a n p q 𝔮 E_cube F_cube ≤ 0 ↔
      q * 𝔮 / p ^ 3 * F_cube ≤ a ^ 2 / n ^ 2 * E_cube := by
  rw [twoRayTest_eq, neg_div, neg_mul]; constructor <;> intro h <;> linarith

/-- Cleared-denominator characterization of `twoRayTest ≤ 0` for `n ≠ 0` and `0 < p`. -/
theorem twoRayTest_le_zero_iff_mul {n p : ℚ} (hn : n ≠ 0) (hp : 0 < p)
    (a q 𝔮 E_cube F_cube : ℚ) :
    twoRayTest a n p q 𝔮 E_cube F_cube ≤ 0 ↔
      q * 𝔮 * n ^ 2 * F_cube ≤ a ^ 2 * p ^ 3 * E_cube := by
  rw [twoRayTest_def, twoRayTestD0_le_zero_iff_mul hn hp]; constructor <;> intro h <;> nlinarith

/-- Strict negativity characterization of `twoRayTestD0`. -/
theorem twoRayTestD0_lt_zero_iff (a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube < 0 ↔
      q * 𝔮 * q₀ / p ^ 3 * F_cube < a * c₀ / n ^ 2 * E_cube := by
  rw [twoRayTestD0_def, neg_div, neg_mul]; constructor <;> intro h <;> linarith

/-- Strict positivity characterization of `twoRayTestD0`. -/
theorem twoRayTestD0_pos_iff (a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ) :
    0 < twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ↔
      a * c₀ / n ^ 2 * E_cube < q * 𝔮 * q₀ / p ^ 3 * F_cube := by
  rw [twoRayTestD0_def, neg_div, neg_mul]; constructor <;> intro h <;> linarith

/-- Sufficient condition for strict negativity of `twoRayTestD0` when the second summand is
nonpositive and `a, c₀, E_cube > 0`, `n ≠ 0`. -/
theorem twoRayTestD0_neg_of_nonpos_second {a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ}
    (ha : 0 < a) (hc₀ : 0 < c₀) (hE : 0 < E_cube) (hn : n ≠ 0)
    (hF : q * 𝔮 * q₀ / p ^ 3 * F_cube ≤ 0) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube < 0 := by
  rw [twoRayTestD0_lt_zero_iff]
  have hpos : 0 < a * c₀ / n ^ 2 * E_cube := by positivity
  linarith

/-- `twoRayTestD0` is monotone in `F_cube` when `0 ≤ q * 𝔮 * q₀ / p ^ 3`. -/
theorem twoRayTestD0_mono_F_cube {a n p q 𝔮 c₀ q₀ E_cube F₁ F₂ : ℚ}
    (hcoeff : 0 ≤ q * 𝔮 * q₀ / p ^ 3) (hF : F₁ ≤ F₂) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F₁ ≤ twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F₂ := by
  rw [twoRayTestD0_def, twoRayTestD0_def]; linarith [mul_le_mul_of_nonneg_left hF hcoeff]

/-- `twoRayTestD0` is antitone in `E_cube` when `0 ≤ a * c₀ / n ^ 2`. -/
theorem twoRayTestD0_anti_E_cube {a n p q 𝔮 c₀ q₀ E₁ E₂ F_cube : ℚ}
    (hcoeff : 0 ≤ a * c₀ / n ^ 2) (hE : E₁ ≤ E₂) :
    twoRayTestD0 a n p q 𝔮 c₀ q₀ E₂ F_cube ≤ twoRayTestD0 a n p q 𝔮 c₀ q₀ E₁ F_cube := by
  rw [twoRayTestD0_def, twoRayTestD0_def, neg_div, neg_mul, neg_mul]
  linarith [mul_le_mul_of_nonneg_left hE hcoeff]

end TestQuantities

/-! ### Part 2: Bilinear-Pairing Derivation of Two-Ray Intersection Formulas and Nefness -/

section SinglePairingY

variable {D_Y C_Y : Type*} [AddCommGroup D_Y] [Module ℚ D_Y] [AddCommGroup C_Y] [Module ℚ C_Y]

/-- If `K_Y · l₀ = (a / n) (E_Y · l₀)` and `E_Y · l₀ = -(c₀ / n) E³`, then
`K_Y · l₀ = -(a * c₀) / n² * E³`. -/
theorem pairY_K_l₀ (pairY : D_Y →ₗ[ℚ] C_Y →ₗ[ℚ] ℚ)
    {K_Y E_Y : D_Y} {l₀ : C_Y} {a n c₀ E_cube : ℚ}
    (hK_Y : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube) :
    pairY K_Y l₀ = -(a * c₀) / n ^ 2 * E_cube := by
  rw [hK_Y, hE_l₀]; ring

/-- Strict negativity of `K_Y · l₀` when `a, c₀, E³ > 0` and `n ≠ 0`. -/
theorem pairY_K_l₀_neg (pairY : D_Y →ₗ[ℚ] C_Y →ₗ[ℚ] ℚ)
    {K_Y E_Y : D_Y} {l₀ : C_Y} {a n c₀ E_cube : ℚ}
    (hK_Y : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube)
    (ha : 0 < a) (hc₀ : 0 < c₀) (hE : 0 < E_cube) (hn : n ≠ 0) :
    pairY K_Y l₀ < 0 := by
  rw [pairY_K_l₀ pairY hK_Y hE_l₀, neg_div, neg_mul]
  have hpos : 0 < a * c₀ / n ^ 2 * E_cube := by positivity
  linarith

/-- If `D₀_Y · l₀ = -(c₀ / n) (E_Y · l₀)` and `E_Y · l₀ = -(c₀ / n) E³`, then
`D₀_Y · l₀ = c₀² / n² * E³`. -/
theorem pairY_D₀_l₀ (pairY : D_Y →ₗ[ℚ] C_Y →ₗ[ℚ] ℚ)
    {D₀_Y E_Y : D_Y} {l₀ : C_Y} {n c₀ E_cube : ℚ}
    (hD₀_Y : pairY D₀_Y l₀ = -(c₀ / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube) :
    pairY D₀_Y l₀ = c₀ ^ 2 / n ^ 2 * E_cube := by
  rw [hD₀_Y, hE_l₀]; ring

end SinglePairingY

section CurvePullback

/-- If a pullback 1-cycle decomposes as `l_pull = l_Z + (m / p) • l_F` with `g_* l_pull = l` and
`g_* l_F = 0`, then `g_* l_Z = l`. -/
theorem gPush_strictTransform_of_pullback {C_Y C_Z : Type*}
    [AddCommGroup C_Y] [Module ℚ C_Y] [AddCommGroup C_Z] [Module ℚ C_Z]
    (gPush : C_Z →ₗ[ℚ] C_Y) {l_pull l_Z l_F : C_Z} {l : C_Y} {m p : ℚ}
    (hpull : l_pull = l_Z + (m / p) • l_F)
    (hgPush_pull : gPush l_pull = l) (hgPush_F : gPush l_F = 0) : gPush l_Z = l := by
  have h := congrArg gPush hpull
  rw [hgPush_pull, map_add, map_smul, hgPush_F, smul_zero, add_zero] at h
  exact h.symm

/-- If a pullback 1-cycle decomposes as `l_pull = l_Z + (m / p) • l_F` with `F_Z · l_pull = 0`
and `F_Z · l_F = -(𝔮 / p) F³`, then `F_Z · l_Z = m * 𝔮 / p² * F³`. -/
theorem pairZ_F_strictTransform_of_pullback {D_Z C_Z : Type*}
    [AddCommGroup D_Z] [Module ℚ D_Z] [AddCommGroup C_Z] [Module ℚ C_Z]
    (pairZ : D_Z →ₗ[ℚ] C_Z →ₗ[ℚ] ℚ) {F_Z : D_Z} {l_pull l_Z l_F : C_Z} {m p 𝔮 F_cube : ℚ}
    (hpull : l_pull = l_Z + (m / p) • l_F)
    (hF_pull : pairZ F_Z l_pull = 0) (hF_lF : pairZ F_Z l_F = -(𝔮 / p) * F_cube) :
    pairZ F_Z l_Z = m * 𝔮 / p ^ 2 * F_cube := by
  have h := congrArg (pairZ F_Z) hpull
  rw [hF_pull, map_add, map_smul, smul_eq_mul, hF_lF] at h
  linarith [show (m / p) * (-(𝔮 / p) * F_cube) = -(m * 𝔮 / p ^ 2 * F_cube) by ring]

end CurvePullback

section ProjectionFormulaTwoRay

variable {D_Y C_Y D_Z C_Z : Type*}
  [AddCommGroup D_Y] [Module ℚ D_Y] [AddCommGroup C_Y] [Module ℚ C_Y]
  [AddCommGroup D_Z] [Module ℚ D_Z] [AddCommGroup C_Z] [Module ℚ C_Z]
  (pairY : D_Y →ₗ[ℚ] C_Y →ₗ[ℚ] ℚ) (pairZ : D_Z →ₗ[ℚ] C_Z →ₗ[ℚ] ℚ)
  (gStar : D_Y →ₗ[ℚ] D_Z) (gPush : C_Z →ₗ[ℚ] C_Y)
  (hproj : ∀ d c, pairZ (gStar d) c = pairY d (gPush c))

include pairY pairZ gStar gPush hproj

private lemma pairZ_pullback_eq_zero_of_gPush_eq_zero
    {l_F : C_Z} (hgPush_F : gPush l_F = 0) (d : D_Y) : pairZ (gStar d) l_F = 0 := by
  rw [hproj, hgPush_F, map_zero]

/-- On a `g`-exceptional fiber curve `l_F` with `g_* l_F = 0`, the canonical intersection is
`K_Z · l_F = (q / p) (F_Z · l_F)`. -/
theorem pairZ_K_lF {K_Y : D_Y} {K_Z F_Z : D_Z} {l_F : C_Z} {q p : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_F : gPush l_F = 0) :
    pairZ K_Z l_F = (q / p) * pairZ F_Z l_F := by
  rw [hK_Z, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pairZ_pullback_eq_zero_of_gPush_eq_zero pairY pairZ gStar gPush hproj hgPush_F, zero_add]

/-- On a `g`-exceptional fiber curve `l_F` with `g_* l_F = 0`, `F_Z · l_F < 0`, and `0 < q / p`,
we have `K_Z · l_F < 0`. -/
theorem pairZ_K_lF_neg {K_Y : D_Y} {K_Z F_Z : D_Z} {l_F : C_Z} {q p : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_F : gPush l_F = 0)
    (hqp : 0 < q / p) (hF_neg : pairZ F_Z l_F < 0) : pairZ K_Z l_F < 0 := by
  rw [pairZ_K_lF pairY pairZ gStar gPush hproj hK_Z hgPush_F]
  exact mul_neg_of_pos_of_neg hqp hF_neg

/-- Anticanonical positivity `0 < (-K_Z) · l_F` on a `g`-exceptional fiber curve `l_F`. -/
theorem pairZ_neg_K_lF_pos {K_Y : D_Y} {K_Z F_Z : D_Z} {l_F : C_Z} {q p : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_F : gPush l_F = 0)
    (hqp : 0 < q / p) (hF_neg : pairZ F_Z l_F < 0) : 0 < pairZ (-K_Z) l_F := by
  rw [map_neg, LinearMap.neg_apply]
  linarith [pairZ_K_lF_neg pairY pairZ gStar gPush hproj hK_Z hgPush_F hqp hF_neg]

/-- On a `g`-exceptional fiber curve `l_F`, `E_Z · l_F = -(𝔮 / p) (F_Z · l_F)`. -/
theorem pairZ_E_lF {E_Y : D_Y} {E_Z F_Z : D_Z} {l_F : C_Z} {𝔮 p : ℚ}
    (hE_Z : gStar E_Y = E_Z + (𝔮 / p) • F_Z) (hgPush_F : gPush l_F = 0) :
    pairZ E_Z l_F = -(𝔮 / p) * pairZ F_Z l_F := by
  have h : E_Z = gStar E_Y - (𝔮 / p) • F_Z := eq_sub_of_add_eq hE_Z.symm
  rw [h, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pairZ_pullback_eq_zero_of_gPush_eq_zero pairY pairZ gStar gPush hproj hgPush_F]; ring

/-- Intersection of the strict transform `E_Z` with `l₀_Z` via the projection formula:
`E_Z · l₀_Z = -(c₀ / n) E³ - 𝔮² q₀ / p³ * F³`. -/
theorem pairZ_E_l₀ {E_Y : D_Y} {E_Z F_Z : D_Z} {l₀ : C_Y} {l₀_Z : C_Z}
    {n p 𝔮 c₀ q₀ E_cube F_cube : ℚ}
    (hE_Z : gStar E_Y = E_Z + (𝔮 / p) • F_Z) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 * q₀ / p ^ 2 * F_cube) :
    pairZ E_Z l₀_Z = -(c₀ / n) * E_cube - 𝔮 ^ 2 * q₀ / p ^ 3 * F_cube := by
  have h : E_Z = gStar E_Y - (𝔮 / p) • F_Z := eq_sub_of_add_eq hE_Z.symm
  rw [h, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hproj, hgPush_l₀, hE_l₀, hF_l₀]
  ring

/-- Canonical intersection on the strict transform `l₀_Z`: `K_Z · l₀_Z` equals the two-ray test
quantity `twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube`. -/
theorem pairZ_K_l₀ {K_Y E_Y : D_Y} {K_Z F_Z : D_Z} {l₀ : C_Y} {l₀_Z : C_Z}
    {a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_Y : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 * q₀ / p ^ 2 * F_cube) :
    pairZ K_Z l₀_Z = twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube := by
  rw [hK_Z, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hproj, hgPush_l₀, pairY_K_l₀ pairY hK_Y hE_l₀, hF_l₀, twoRayTestD0_def]
  ring

/-- Exact equivalence for anticanonical nonnegativity on `l₀_Z`:
`0 ≤ (-K_Z) · l₀_Z ↔ twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ≤ 0`. -/
theorem pairZ_neg_K_l₀_nonneg_iff {K_Y E_Y : D_Y} {K_Z F_Z : D_Z} {l₀ : C_Y} {l₀_Z : C_Z}
    {a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_Y : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 * q₀ / p ^ 2 * F_cube) :
    0 ≤ pairZ (-K_Z) l₀_Z ↔ twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ≤ 0 := by
  rw [map_neg, LinearMap.neg_apply,
    pairZ_K_l₀ pairY pairZ gStar gPush hproj hK_Z hgPush_l₀ hK_Y hE_l₀ hF_l₀]
  constructor <;> intro h <;> linarith

/-- General-elephant specialization (`c₀ = a`, `q₀ = 1`) of `pairZ_K_l₀`: `K_Z · l₀_Z` equals
`twoRayTest a n p q 𝔮 E_cube F_cube`. -/
theorem pairZ_K_l₀_elephant {K_Y E_Y : D_Y} {K_Z F_Z : D_Z} {l₀ : C_Y} {l₀_Z : C_Z}
    {a n p q 𝔮 E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_Y : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(a / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 / p ^ 2 * F_cube) :
    pairZ K_Z l₀_Z = twoRayTest a n p q 𝔮 E_cube F_cube := by
  rw [twoRayTest_def]
  exact pairZ_K_l₀ pairY pairZ gStar gPush hproj hK_Z hgPush_l₀ hK_Y hE_l₀ (by simpa using hF_l₀)

/-- Canonical intersection on the strict transform `l_Z` of an arbitrary curve `l = g_* l_Z ⊂ E`
with `K_Y · l = -(a * c) / n² * E³` and `F_Z · l_Z = 𝔮 * m / p² * F³`. -/
theorem pairZ_K_l {K_Y : D_Y} {K_Z F_Z : D_Z} {l : C_Y} {l_Z : C_Z}
    {a n p q 𝔮 c m E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hgPush_l : gPush l_Z = l)
    (hK_l : pairY K_Y l = -(a * c) / n ^ 2 * E_cube)
    (hF_l : pairZ F_Z l_Z = 𝔮 * m / p ^ 2 * F_cube) :
    pairZ K_Z l_Z = -(a * c) / n ^ 2 * E_cube + q * 𝔮 * m / p ^ 3 * F_cube := by
  rw [hK_Z, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hproj, hgPush_l, hK_l, hF_l]
  ring

/-- Intersection of `D₀_Z` with the strict transform `l_Z` of an arbitrary curve `l = g_* l_Z ⊂ E`
with `D₀_Y · l = c * c₀ / n² * E³` and `F_Z · l_Z = 𝔮 * m / p² * F³`. -/
theorem pairZ_D₀_l {D₀_Y : D_Y} {D₀_Z F_Z : D_Z} {l : C_Y} {l_Z : C_Z}
    {n p 𝔮 c c₀ q₀ m E_cube F_cube : ℚ}
    (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z) (hgPush_l : gPush l_Z = l)
    (hD₀_l : pairY D₀_Y l = c * c₀ / n ^ 2 * E_cube)
    (hF_l : pairZ F_Z l_Z = 𝔮 * m / p ^ 2 * F_cube) :
    pairZ D₀_Z l_Z = c * c₀ / n ^ 2 * E_cube - q₀ * 𝔮 * m / p ^ 3 * F_cube := by
  have h : D₀_Z = gStar D₀_Y - (q₀ / p) • F_Z := eq_sub_of_add_eq hD₀_Z.symm
  rw [h, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hproj, hgPush_l, hD₀_l, hF_l]
  ring

/-- Elimination of `F_Z · l_Z` between `K_Z = g^* K_Y + (q / p) F_Z` and
`g^* D₀_Y = D₀_Z + (q₀ / p) F_Z`: for every curve class `l_Z`,
`q₀ (K_Z · l_Z) + q (D₀_Z · l_Z) = q₀ (K_Y · g_* l_Z) + q (D₀_Y · g_* l_Z)`. -/
theorem pairZ_K_D₀_linear_comb {K_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {p q q₀ : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z)
    (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z) (l_Z : C_Z) :
    q₀ * pairZ K_Z l_Z + q * pairZ D₀_Z l_Z =
      q₀ * pairY K_Y (gPush l_Z) + q * pairY D₀_Y (gPush l_Z) := by
  have hD : D₀_Z = gStar D₀_Y - (q₀ / p) • F_Z := eq_sub_of_add_eq hD₀_Z.symm
  rw [hK_Z, hD, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, hproj, hproj]
  ring

/-- Upper bound on `q₀ (K_Z · l_Z)` for a curve `l_Z` meeting `D₀_Z` nonnegatively, expressed in
terms of `c₀ * q - a * q₀`. -/
theorem pairZ_K_l_bound_of_D₀_nonneg {K_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l_Z : C_Z}
    {a n p q c c₀ q₀ E_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z)
    (hK_l : pairY K_Y (gPush l_Z) = -(a * c) / n ^ 2 * E_cube)
    (hD₀_l : pairY D₀_Y (gPush l_Z) = c * c₀ / n ^ 2 * E_cube)
    (hq : 0 ≤ q) (hD₀_nonneg : 0 ≤ pairZ D₀_Z l_Z) :
    q₀ * pairZ K_Z l_Z ≤ c * (c₀ * q - a * q₀) / n ^ 2 * E_cube := by
  have hcomb := pairZ_K_D₀_linear_comb pairY pairZ gStar gPush hproj hK_Z hD₀_Z l_Z
  rw [hK_l, hD₀_l] at hcomb
  have hqD : 0 ≤ q * pairZ D₀_Z l_Z := mul_nonneg hq hD₀_nonneg
  have hrhs :
      q₀ * (-(a * c) / n ^ 2 * E_cube) + q * (c * c₀ / n ^ 2 * E_cube) =
        c * (c₀ * q - a * q₀) / n ^ 2 * E_cube := by ring
  linarith

/-- Discrepancy-one (`q = 1`) specialization of `pairZ_K_l_bound_of_D₀_nonneg`:
`q₀ (K_Z · l_Z) ≤ c * (c₀ - a * q₀) / n² * E³`. -/
theorem pairZ_K_l_bound_of_D₀_nonneg_discrepancy_one
    {K_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l_Z : C_Z} {a n p c c₀ q₀ E_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (1 / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z)
    (hK_l : pairY K_Y (gPush l_Z) = -(a * c) / n ^ 2 * E_cube)
    (hD₀_l : pairY D₀_Y (gPush l_Z) = c * c₀ / n ^ 2 * E_cube)
    (hD₀_nonneg : 0 ≤ pairZ D₀_Z l_Z) :
    q₀ * pairZ K_Z l_Z ≤ c * (c₀ - a * q₀) / n ^ 2 * E_cube := by
  simpa using pairZ_K_l_bound_of_D₀_nonneg pairY pairZ gStar gPush hproj hK_Z hD₀_Z hK_l hD₀_l
    zero_le_one hD₀_nonneg

/-- Anticanonical nonnegativity `0 ≤ (-K_Z) · l_Z` for any curve `l_Z` meeting both `D₀_Z` and
`F_Z` nonnegatively, assuming `K_Y · g_* l_Z = -(a / c₀) (D₀_Y · g_* l_Z)` and
`c₀ * q - a * q₀ ≤ 0`. -/
theorem pairZ_neg_K_l_nonneg_of_D₀_F_nonneg
    {K_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l_Z : C_Z} {a p q c₀ q₀ : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z)
    (hK_D₀ : pairY K_Y (gPush l_Z) = -(a / c₀) * pairY D₀_Y (gPush l_Z))
    (hp : 0 < p) (hq : 0 ≤ q) (hc₀ : 0 < c₀) (hq₀ : 0 < q₀) (hcq : c₀ * q - a * q₀ ≤ 0)
    (hD₀_nonneg : 0 ≤ pairZ D₀_Z l_Z) (hF_nonneg : 0 ≤ pairZ F_Z l_Z) :
    0 ≤ pairZ (-K_Z) l_Z := by
  have hD₀_Y_nonneg : 0 ≤ pairY D₀_Y (gPush l_Z) := by
    rw [← hproj, hD₀_Z, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linarith [mul_nonneg (div_nonneg hq₀.le hp.le) hF_nonneg]
  have hcomb := pairZ_K_D₀_linear_comb pairY pairZ gStar gPush hproj hK_Z hD₀_Z l_Z
  rw [hK_D₀] at hcomb
  have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
  have hrhs :
      q₀ * (-(a / c₀) * pairY D₀_Y (gPush l_Z)) + q * pairY D₀_Y (gPush l_Z) =
        (c₀ * q - a * q₀) / c₀ * pairY D₀_Y (gPush l_Z) := by
    field_simp; ring
  have hterm₁ : (c₀ * q - a * q₀) / c₀ * pairY D₀_Y (gPush l_Z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hcq hc₀.le) hD₀_Y_nonneg
  have hterm₂ : 0 ≤ q * pairZ D₀_Z l_Z := mul_nonneg hq hD₀_nonneg
  have hq₀K : q₀ * pairZ K_Z l_Z ≤ 0 := by linarith
  have hK : pairZ K_Z l_Z ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_pos hq₀ hpos]
  rw [map_neg, LinearMap.neg_apply]; linarith

/-- Unified two-ray nefness criterion for `-K_Z`: if
`twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ≤ 0` and `c₀ * q - a * q₀ ≤ 0`, then
`0 ≤ (-K_Z) · l` for every fiber curve `l` that is either `l_F`, `l₀_Z`, or a curve meeting `D₀_Z`
and `F_Z` nonnegatively with `K_Y · g_* l = -(a / c₀) (D₀_Y · g_* l)`. -/
theorem neg_K_nef_on_twoRayGame
    {K_Y E_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l₀ : C_Y} {l_F l₀_Z : C_Z}
    {a n p q 𝔮 c₀ q₀ E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z)
    (hgPush_F : gPush l_F = 0) (hF_lF : pairZ F_Z l_F < 0) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_l₀ : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 * q₀ / p ^ 2 * F_cube)
    (hp : 0 < p) (hq : 0 < q) (hc₀ : 0 < c₀) (hq₀ : 0 < q₀)
    (htest : twoRayTestD0 a n p q 𝔮 c₀ q₀ E_cube F_cube ≤ 0) (hcq : c₀ * q - a * q₀ ≤ 0)
    {l : C_Z}
    (hl : l = l_F ∨ l = l₀_Z ∨
      (pairY K_Y (gPush l) = -(a / c₀) * pairY D₀_Y (gPush l) ∧
        0 ≤ pairZ D₀_Z l ∧ 0 ≤ pairZ F_Z l)) :
    0 ≤ pairZ (-K_Z) l := by
  rcases hl with rfl | rfl | ⟨hK_D₀, hD₀_nonneg, hF_nonneg⟩
  · exact (pairZ_neg_K_lF_pos pairY pairZ gStar gPush hproj hK_Z hgPush_F
      (div_pos hq hp) hF_lF).le
  · exact (pairZ_neg_K_l₀_nonneg_iff pairY pairZ gStar gPush hproj hK_Z hgPush_l₀
      hK_l₀ hE_l₀ hF_l₀).mpr htest
  · exact pairZ_neg_K_l_nonneg_of_D₀_F_nonneg pairY pairZ gStar gPush hproj hK_Z hD₀_Z
      hK_D₀ hp hq.le hc₀ hq₀ hcq hD₀_nonneg hF_nonneg

/-- Discrepancy-one (`q = 1`) specialization of `neg_K_nef_on_twoRayGame`, requiring
`twoRayTestD0 a n p 1 𝔮 c₀ q₀ E_cube F_cube ≤ 0` and `c₀ - a * q₀ ≤ 0`. -/
theorem neg_K_nef_on_twoRayGame_discrepancy_one
    {K_Y E_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l₀ : C_Y} {l_F l₀_Z : C_Z}
    {a n p 𝔮 c₀ q₀ E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (1 / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (q₀ / p) • F_Z)
    (hgPush_F : gPush l_F = 0) (hF_lF : pairZ F_Z l_F < 0) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_l₀ : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(c₀ / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 * q₀ / p ^ 2 * F_cube)
    (hp : 0 < p) (hc₀ : 0 < c₀) (hq₀ : 0 < q₀)
    (htest : twoRayTestD0 a n p 1 𝔮 c₀ q₀ E_cube F_cube ≤ 0) (hcq : c₀ - a * q₀ ≤ 0)
    {l : C_Z}
    (hl : l = l_F ∨ l = l₀_Z ∨
      (pairY K_Y (gPush l) = -(a / c₀) * pairY D₀_Y (gPush l) ∧
        0 ≤ pairZ D₀_Z l ∧ 0 ≤ pairZ F_Z l)) :
    0 ≤ pairZ (-K_Z) l :=
  neg_K_nef_on_twoRayGame pairY pairZ gStar gPush hproj hK_Z hD₀_Z hgPush_F hF_lF
    hgPush_l₀ hK_l₀ hE_l₀ hF_l₀ hp zero_lt_one hc₀ hq₀ htest (by linarith) hl

/-- General-elephant (`q = 1`, `c₀ = a`, `q₀ = 1`) specialization of `neg_K_nef_on_twoRayGame`:
the auxiliary condition `a - a = 0 ≤ 0` holds automatically, leaving only
`twoRayTest a n p 1 𝔮 E_cube F_cube ≤ 0`. -/
theorem neg_K_nef_on_twoRayGame_elephant
    {K_Y E_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l₀ : C_Y} {l_F l₀_Z : C_Z}
    {a n p 𝔮 E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (1 / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (1 / p) • F_Z)
    (hgPush_F : gPush l_F = 0) (hF_lF : pairZ F_Z l_F < 0) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_l₀ : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(a / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 / p ^ 2 * F_cube)
    (hp : 0 < p) (ha : 0 < a) (htest : twoRayTest a n p 1 𝔮 E_cube F_cube ≤ 0)
    {l : C_Z}
    (hl : l = l_F ∨ l = l₀_Z ∨
      (pairY K_Y (gPush l) = -pairY D₀_Y (gPush l) ∧
        0 ≤ pairZ D₀_Z l ∧ 0 ≤ pairZ F_Z l)) :
    0 ≤ pairZ (-K_Z) l := by
  have ha_ne : a ≠ 0 := ha.ne'
  refine neg_K_nef_on_twoRayGame_discrepancy_one pairY pairZ gStar gPush hproj hK_Z hD₀_Z
    hgPush_F hF_lF hgPush_l₀ hK_l₀ hE_l₀ (by simpa using hF_l₀) hp ha zero_lt_one
    (by rwa [← twoRayTest_def]) (by linarith) ?_
  rcases hl with h1 | h2 | ⟨hK_D₀, hD₀, hF⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr ⟨?_, hD₀, hF⟩); rw [div_self ha_ne]; linarith

/-- Necessary and sufficient nefness criterion in the general-elephant setting: `-K_Z` pairs
nonnegatively with all fiber curves if and only if `twoRayTest a n p 1 𝔮 E_cube F_cube ≤ 0`. -/
theorem neg_K_nef_on_twoRayGame_elephant_iff
    {K_Y E_Y D₀_Y : D_Y} {K_Z D₀_Z F_Z : D_Z} {l₀ : C_Y} {l_F l₀_Z : C_Z}
    {a n p 𝔮 E_cube F_cube : ℚ}
    (hK_Z : K_Z = gStar K_Y + (1 / p) • F_Z) (hD₀_Z : gStar D₀_Y = D₀_Z + (1 / p) • F_Z)
    (hgPush_F : gPush l_F = 0) (hF_lF : pairZ F_Z l_F < 0) (hgPush_l₀ : gPush l₀_Z = l₀)
    (hK_l₀ : pairY K_Y l₀ = (a / n) * pairY E_Y l₀) (hE_l₀ : pairY E_Y l₀ = -(a / n) * E_cube)
    (hF_l₀ : pairZ F_Z l₀_Z = 𝔮 / p ^ 2 * F_cube) (hp : 0 < p) (ha : 0 < a) :
    (∀ l : C_Z,
      (l = l_F ∨ l = l₀_Z ∨
        (pairY K_Y (gPush l) = -pairY D₀_Y (gPush l) ∧
          0 ≤ pairZ D₀_Z l ∧ 0 ≤ pairZ F_Z l)) →
      0 ≤ pairZ (-K_Z) l) ↔
      twoRayTest a n p 1 𝔮 E_cube F_cube ≤ 0 := by
  constructor
  · intro h
    have hl₀ : 0 ≤ pairZ (-K_Z) l₀_Z := h l₀_Z (Or.inr (Or.inl rfl))
    rw [twoRayTest_def]
    exact (pairZ_neg_K_l₀_nonneg_iff pairY pairZ gStar gPush hproj hK_Z hgPush_l₀ hK_l₀ hE_l₀
      (by simpa using hF_l₀)).mp hl₀
  · intro htest l hl
    exact neg_K_nef_on_twoRayGame_elephant pairY pairZ gStar gPush hproj hK_Z hD₀_Z hgPush_F
      hF_lF hgPush_l₀ hK_l₀ hE_l₀ hF_l₀ hp ha htest hl

end ProjectionFormulaTwoRay

section CompositePullback

/-- Composite canonical pullback formula across two divisorial contractions `Z → Y → X`:
if `K_Y = f^* K_X + (a / n) E_Y`, `K_Z = g^* K_Y + (q / p) F_Z`, and
`g^* E_Y = E_Z + (𝔮 / p) F_Z`, then the discrepancy of `F_Z` over `X` is
`(a * 𝔮 + n * q) / (n * p)`. -/
theorem comp_canonical_pullback {D_X D_Y D_Z : Type*}
    [AddCommGroup D_X] [Module ℚ D_X] [AddCommGroup D_Y] [Module ℚ D_Y]
    [AddCommGroup D_Z] [Module ℚ D_Z] (fStar : D_X →ₗ[ℚ] D_Y) (gStar : D_Y →ₗ[ℚ] D_Z)
    {K_X : D_X} {K_Y E_Y : D_Y} {K_Z E_Z F_Z : D_Z} {a n p q 𝔮 : ℚ}
    (hK_Y : K_Y = fStar K_X + (a / n) • E_Y) (hK_Z : K_Z = gStar K_Y + (q / p) • F_Z)
    (hE_Z : gStar E_Y = E_Z + (𝔮 / p) • F_Z) (hn : n ≠ 0) (hp : p ≠ 0) :
    K_Z = gStar (fStar K_X) + (a / n) • E_Z + ((a * 𝔮 + n * q) / (n * p)) • F_Z := by
  rw [hK_Z, hK_Y, map_add, map_smul, hE_Z, smul_add, smul_smul, add_assoc, add_assoc, ← add_smul]
  have hcoeff : a / n * (𝔮 / p) + q / p = (a * 𝔮 + n * q) / (n * p) := by field_simp
  rw [hcoeff, add_assoc]

end CompositePullback

section SurvivingContraction

variable {D C : Type*} [AddCommGroup D] [Module ℚ D] [AddCommGroup C] [Module ℚ C]

/-- On a fiber curve `γ` where `K · γ = (a' / n) (F · γ)` with positive discrepancy `0 < a' / n`,
canonical negativity `K · γ < 0` is equivalent to `F · γ < 0`. -/
theorem pair_K_neg_iff_pair_F_neg (pair : D →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    {K F : D} {γ : C} {a' n : ℚ} (hK : pair K γ = (a' / n) * pair F γ) (hpos : 0 < a' / n) :
    pair K γ < 0 ↔ pair F γ < 0 := by
  rw [hK]
  exact ⟨fun h ↦ by by_contra hge; push Not at hge; linarith [mul_nonneg hpos.le hge],
    mul_neg_of_pos_of_neg hpos⟩

/-- On a fiber curve `γ` where `K · γ = (a' / n) (F · γ)` with `0 < a' / n`, positivity of
`(-F) · γ` is equivalent to negativity of `K · γ`. -/
theorem pair_neg_F_pos_iff_pair_K_neg (pair : D →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    {K F : D} {γ : C} {a' n : ℚ} (hK : pair K γ = (a' / n) * pair F γ) (hpos : 0 < a' / n) :
    0 < pair (-F) γ ↔ pair K γ < 0 := by
  rw [map_neg, LinearMap.neg_apply, pair_K_neg_iff_pair_F_neg pair hK hpos]
  constructor <;> intro h <;> linarith

/-- If a pullback of a divisor satisfies `f^* H_X = H + μ • F` with `μ > 0`, `f_* γ = 0`, and
`0 < H · γ`, then `F · γ < 0`. -/
theorem pair_F_neg_of_pullback_ample {D_X C_X : Type*}
    [AddCommGroup D_X] [Module ℚ D_X] [AddCommGroup C_X] [Module ℚ C_X]
    (pairX : D_X →ₗ[ℚ] C_X →ₗ[ℚ] ℚ) (pairY : D →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (fStar : D_X →ₗ[ℚ] D) (fPush : C →ₗ[ℚ] C_X)
    (hproj : ∀ d c, pairY (fStar d) c = pairX d (fPush c))
    {H_X : D_X} {H F : D} {γ : C} {μ : ℚ}
    (hH : fStar H_X = H + μ • F) (hfPush : fPush γ = 0)
    (hH_pos : 0 < pairY H γ) (hμ : 0 < μ) : pairY F γ < 0 := by
  have hzero : pairY (fStar H_X) γ = 0 := by rw [hproj, hfPush, map_zero]
  rw [hH, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hzero
  by_contra hge; push Not at hge; linarith [mul_nonneg hμ.le hge]

/-- Combining ample hyperplane pullback negativity with positive discrepancy `0 < a' / n` gives
canonical negativity `K · γ < 0` on every fiber curve `γ` of the surviving contraction. -/
theorem pair_K_neg_of_pullback_ample {D_X C_X : Type*}
    [AddCommGroup D_X] [Module ℚ D_X] [AddCommGroup C_X] [Module ℚ C_X]
    (pairX : D_X →ₗ[ℚ] C_X →ₗ[ℚ] ℚ) (pairY : D →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (fStar : D_X →ₗ[ℚ] D) (fPush : C →ₗ[ℚ] C_X)
    (hproj : ∀ d c, pairY (fStar d) c = pairX d (fPush c))
    {H_X : D_X} {H K F : D} {γ : C} {μ a' n : ℚ}
    (hH : fStar H_X = H + μ • F) (hfPush : fPush γ = 0) (hH_pos : 0 < pairY H γ) (hμ : 0 < μ)
    (hK : pairY K γ = (a' / n) * pairY F γ) (hpos : 0 < a' / n) : pairY K γ < 0 :=
  (pair_K_neg_iff_pair_F_neg pairY hK hpos).mpr
    (pair_F_neg_of_pullback_ample pairX pairY fStar fPush hproj hH hfPush hH_pos hμ)

end SurvivingContraction

/-! ### Part 3: Well-Founded Elementary Factoring Chains -/

section FactoringChains

universe u

/-- Classification of elementary birational steps appearing in a minimal model program
factorization: divisorial contractions, flips, and flops. -/
inductive ElementaryStepKind : Type
  | divisorial
  | flip
  | flop
  deriving DecidableEq, Repr

/-- A finite directed chain of elementary birational steps governed by a labelled transition
relation `R : ElementaryStepKind → α → α → Prop`. -/
inductive FactorChain {α : Type u} (R : ElementaryStepKind → α → α → Prop) : α → α → Type u
  | nil (x : α) : FactorChain R x x
  | cons {x y z : α} (k : ElementaryStepKind) (h : R k x y) (rest : FactorChain R y z) :
      FactorChain R x z

namespace FactorChain

variable {α : Type u} {R : ElementaryStepKind → α → α → Prop}

/-- A single-step factoring chain consisting of one elementary step `h : R k x y`. -/
def single {x y : α} (k : ElementaryStepKind) (h : R k x y) : FactorChain R x y :=
  .cons k h (.nil y)

/-- Definitional unfolding of `FactorChain.single`. -/
theorem single_def {x y : α} (k : ElementaryStepKind) (h : R k x y) :
    FactorChain.single k h = .cons k h (.nil y) := rfl

/-- Number of elementary steps in a `FactorChain`. -/
def length : {x y : α} → FactorChain R x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.length + 1

/-- Definitional unfolding of `FactorChain.length` on `nil`. -/
@[simp] theorem length_nil (x : α) : (FactorChain.nil (R := R) x).length = 0 := rfl

/-- Definitional unfolding of `FactorChain.length` on `cons`. -/
@[simp] theorem length_cons {x y z : α} (k : ElementaryStepKind) (h : R k x y)
    (rest : FactorChain R y z) : (FactorChain.cons k h rest).length = rest.length + 1 := rfl

/-- A single-step chain has length `1`. -/
@[simp] theorem length_single {x y : α} (k : ElementaryStepKind) (h : R k x y) :
    (FactorChain.single k h).length = 1 := rfl

/-- Concatenation of two composable factoring chains `x → y` and `y → z`. -/
def append : {x y z : α} → FactorChain R x y → FactorChain R y z → FactorChain R x z
  | _, _, _, .nil _, c₂ => c₂
  | _, _, _, .cons k h rest, c₂ => .cons k h (rest.append c₂)

/-- Left identity for `FactorChain.append`. -/
@[simp] theorem nil_append {x y : α} (c : FactorChain R x y) :
    (FactorChain.nil (R := R) x).append c = c := rfl

/-- Recursive unfolding of `FactorChain.append` on `cons`. -/
@[simp] theorem cons_append {w x y z : α} (k : ElementaryStepKind) (h : R k w x)
    (rest : FactorChain R x y) (c : FactorChain R y z) :
    (FactorChain.cons k h rest).append c = .cons k h (rest.append c) := rfl

/-- Right identity for `FactorChain.append`. -/
@[simp] theorem append_nil {x y : α} (c : FactorChain R x y) : c.append (.nil y) = c := by
  induction c with
  | nil _ => rfl
  | cons k h rest ih => simp [ih]

/-- Associativity of `FactorChain.append`. -/
@[simp] theorem append_assoc {w x y z : α}
    (c₁ : FactorChain R w x) (c₂ : FactorChain R x y) (c₃ : FactorChain R y z) :
    (c₁.append c₂).append c₃ = c₁.append (c₂.append c₃) := by
  induction c₁ with
  | nil _ => rfl
  | cons k h rest ih => simp [ih]

/-- Length is additive under `FactorChain.append`. -/
@[simp] theorem length_append {x y z : α}
    (c₁ : FactorChain R x y) (c₂ : FactorChain R y z) :
    (c₁.append c₂).length = c₁.length + c₂.length := by
  induction c₁ with
  | nil _ => simp
  | cons k h rest ih => simp [ih]; omega

/-- The ordered list of `ElementaryStepKind` labels along a `FactorChain`. -/
def steps : {x y : α} → FactorChain R x y → List ElementaryStepKind
  | _, _, .nil _ => []
  | _, _, .cons k _ rest => k :: rest.steps

/-- The empty chain has the empty list of steps. -/
@[simp] theorem steps_nil (x : α) : (FactorChain.nil (R := R) x).steps = [] := rfl

/-- The step list of a `cons` chain prepends the leading step kind. -/
@[simp] theorem steps_cons {x y z : α} (k : ElementaryStepKind) (h : R k x y)
    (rest : FactorChain R y z) : (FactorChain.cons k h rest).steps = k :: rest.steps := rfl

/-- The step list of a single-step chain is the singleton list `[k]`. -/
@[simp] theorem steps_single {x y : α} (k : ElementaryStepKind) (h : R k x y) :
    (FactorChain.single k h).steps = [k] := rfl

/-- Step lists concatenate under `FactorChain.append`. -/
@[simp] theorem steps_append {x y z : α}
    (c₁ : FactorChain R x y) (c₂ : FactorChain R y z) :
    (c₁.append c₂).steps = c₁.steps ++ c₂.steps := by
  induction c₁ with
  | nil _ => rfl
  | cons k h rest ih => simp [ih]

/-- The length of the step list equals `FactorChain.length`. -/
@[simp] theorem length_steps {x y : α} (c : FactorChain R x y) : c.steps.length = c.length := by
  induction c with
  | nil _ => rfl
  | cons k h rest ih => simp [ih]

/-- Functorial pushforward of a `FactorChain` along an implication of step relations. -/
def map {R₂ : ElementaryStepKind → α → α → Prop} (hR : ∀ k a b, R k a b → R₂ k a b) :
    {x y : α} → FactorChain R x y → FactorChain R₂ x y
  | _, _, .nil x => .nil x
  | _, _, .cons k h rest => .cons k (hR k _ _ h) (rest.map hR)

/-- `FactorChain.map` preserves `nil`. -/
@[simp] theorem map_nil {R₂ : ElementaryStepKind → α → α → Prop}
    (hR : ∀ k a b, R k a b → R₂ k a b) (x : α) :
    (FactorChain.nil (R := R) x).map hR = .nil x := rfl

/-- `FactorChain.map` commutes with `cons`. -/
@[simp] theorem map_cons {R₂ : ElementaryStepKind → α → α → Prop}
    (hR : ∀ k a b, R k a b → R₂ k a b) {x y z : α}
    (k : ElementaryStepKind) (h : R k x y) (rest : FactorChain R y z) :
    (FactorChain.cons k h rest).map hR = .cons k (hR k _ _ h) (rest.map hR) := rfl

/-- `FactorChain.map` preserves `length`. -/
@[simp] theorem length_map {R₂ : ElementaryStepKind → α → α → Prop}
    (hR : ∀ k a b, R k a b → R₂ k a b) {x y : α} (c : FactorChain R x y) :
    (c.map hR).length = c.length := by
  induction c with
  | nil _ => rfl
  | cons k h rest ih => simp [ih]

/-- `FactorChain.map` preserves the list of `steps`. -/
@[simp] theorem steps_map {R₂ : ElementaryStepKind → α → α → Prop}
    (hR : ∀ k a b, R k a b → R₂ k a b) {x y : α} (c : FactorChain R x y) :
    (c.map hR).steps = c.steps := by
  induction c with
  | nil _ => rfl
  | cons k h rest ih => simp [ih]

end FactorChain

/-- **General well-founded factorization theorem**: given a well-founded relation `r` on `α`, a
target predicate `IsBase`, and a step rule taking every non-base `x` via a nonempty `FactorChain`
to some `y` that either satisfies `r y x` or already satisfies `IsBase y`, every `x : α` admits a
finite `FactorChain` reaching a base element `b`. -/
theorem exists_factorChain_of_wellFounded {α : Type u}
    {R : ElementaryStepKind → α → α → Prop} {r : α → α → Prop}
    (hr : WellFounded r) (IsBase : α → Prop)
    (hstep : ∀ x, ¬ IsBase x → ∃ y, (r y x ∨ IsBase y) ∧ Nonempty (FactorChain R x y))
    (x : α) : ∃ b, IsBase b ∧ Nonempty (FactorChain R x b) := by
  classical
  induction x using hr.induction with
  | h x ih =>
    by_cases hx : IsBase x
    · exact ⟨x, hx, ⟨.nil x⟩⟩
    · obtain ⟨y, hy, ⟨c₁⟩⟩ := hstep x hx
      rcases hy with hdrop | hbase
      · obtain ⟨b, hb, ⟨c₂⟩⟩ := ih y hdrop
        exact ⟨b, hb, ⟨c₁.append c₂⟩⟩
      · exact ⟨y, hbase, ⟨c₁⟩⟩

/-- Specialization of `exists_factorChain_of_wellFounded` when every non-base step strictly drops
the well-founded relation `r`. -/
theorem exists_factorChain_of_wellFounded_drop {α : Type u}
    {R : ElementaryStepKind → α → α → Prop} {r : α → α → Prop}
    (hr : WellFounded r) (IsBase : α → Prop)
    (hstep : ∀ x, ¬ IsBase x → ∃ y, r y x ∧ Nonempty (FactorChain R x y))
    (x : α) : ∃ b, IsBase b ∧ Nonempty (FactorChain R x b) :=
  exists_factorChain_of_wellFounded hr IsBase
    (fun z hz ↦ let ⟨y, hy, hc⟩ := hstep z hz; ⟨y, Or.inl hy, hc⟩) x

/-- Strong-induction factorization theorem for a `ℕ`-valued measure `μ : α → ℕ`. -/
theorem exists_factorChain_of_natMeasure {α : Type u}
    {R : ElementaryStepKind → α → α → Prop} (μ : α → ℕ) (IsBase : α → Prop)
    (hstep : ∀ x, ¬ IsBase x → ∃ y, (μ y < μ x ∨ IsBase y) ∧ Nonempty (FactorChain R x y))
    (x : α) : ∃ b, IsBase b ∧ Nonempty (FactorChain R x b) :=
  exists_factorChain_of_wellFounded (InvImage.wf μ wellFounded_lt) IsBase hstep x

/-- Strong-induction factorization theorem for a lexicographic `ℕ × ℕ` measure `μ : α → ℕ × ℕ`
ordered by `Prod.Lex (· < ·) (· < ·)`. -/
theorem exists_factorChain_of_lexMeasure {α : Type u}
    {R : ElementaryStepKind → α → α → Prop} (μ : α → ℕ × ℕ) (IsBase : α → Prop)
    (hstep : ∀ x, ¬ IsBase x →
      ∃ y, (Prod.Lex (· < ·) (· < ·) (μ y) (μ x) ∨ IsBase y) ∧ Nonempty (FactorChain R x y))
    (x : α) : ∃ b, IsBase b ∧ Nonempty (FactorChain R x b) :=
  exists_factorChain_of_wellFounded
    (InvImage.wf μ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)) IsBase hstep x

/-- Explicit component-inequality form of `exists_factorChain_of_lexMeasure` for a pair measure
`μ : α → ℕ × ℕ`. -/
theorem exists_factorChain_of_pairMeasure {α : Type u}
    {R : ElementaryStepKind → α → α → Prop} (μ : α → ℕ × ℕ) (IsBase : α → Prop)
    (hstep : ∀ x, ¬ IsBase x →
      ∃ y, ((μ y).1 < (μ x).1 ∨ ((μ y).1 = (μ x).1 ∧ (μ y).2 < (μ x).2) ∨ IsBase y) ∧
        Nonempty (FactorChain R x y))
    (x : α) : ∃ b, IsBase b ∧ Nonempty (FactorChain R x b) := by
  refine exists_factorChain_of_lexMeasure μ IsBase ?_ x
  intro z hz
  obtain ⟨y, hy, hc⟩ := hstep z hz
  refine ⟨y, ?_, hc⟩
  rcases hy with h1 | ⟨heq, h2⟩ | hbase
  · exact Or.inl (Prod.lex_def.mpr (Or.inl h1))
  · exact Or.inl (Prod.lex_def.mpr (Or.inr ⟨heq, h2⟩))
  · exact Or.inr hbase

end FactoringChains

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def stdDot3 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun d :=
    { toFun := fun c ↦ d 0 * c 0 + d 1 * c 1 + d 2 * c 2
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r c ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' d₁ d₂ := by
    ext c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    ring
  map_smul' r d := by
    ext c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

private def proj01 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![v 0, v 1, 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' r v := by
    ext i
    fin_cases i <;> simp

private theorem stdDot3_proj01_symm (d c : Fin 3 → ℚ) :
    stdDot3 (proj01 d) c = stdDot3 d (proj01 c) := by
  simp [stdDot3, proj01]

/-- Positive non-vacuity witness on `Fin 3 → ℚ`: explicit projection-formula realization of a
two-ray game with `twoRayTestD0 2 1 2 1 1 2 1 1 8 = -3 ≤ 0`, in which `-K_Z` pairs nonnegatively
with `l_F`, `l₀_Z`, and every other curve satisfying `0 ≤ D₀_Z · l` and `0 ≤ F_Z · l`. -/
theorem exists_twoRayGame_nef_witness :
    ∃ (pairY pairZ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
      (gStar gPush : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (K_Y E_Y D₀_Y K_Z E_Z D₀_Z F_Z l₀ l_F l₀_Z : Fin 3 → ℚ),
      (∀ d c, pairZ (gStar d) c = pairY d (gPush c)) ∧
      K_Z = gStar K_Y + ((1 : ℚ) / 2) • F_Z ∧
      gStar E_Y = E_Z + ((1 : ℚ) / 2) • F_Z ∧
      gStar D₀_Y = D₀_Z + ((1 : ℚ) / 2) • F_Z ∧
      gPush l_F = 0 ∧ pairZ F_Z l_F < 0 ∧
      gPush l₀_Z = l₀ ∧
      pairZ K_Z l₀_Z = twoRayTestD0 2 1 2 1 1 2 1 1 8 ∧
      twoRayTestD0 2 1 2 1 1 2 1 1 8 < 0 ∧
      (∀ l : Fin 3 → ℚ,
        (l = l_F ∨ l = l₀_Z ∨
          (pairY K_Y (gPush l) = -pairY D₀_Y (gPush l) ∧
            0 ≤ pairZ D₀_Z l ∧ 0 ≤ pairZ F_Z l)) →
        0 ≤ pairZ (-K_Z) l) := by
  let K_Y : Fin 3 → ℚ := ![2, 0, 0]
  let E_Y : Fin 3 → ℚ := ![1, 0, 0]
  let D₀_Y : Fin 3 → ℚ := ![-2, 0, 0]
  let K_Z : Fin 3 → ℚ := ![2, 0, 1 / 2]
  let E_Z : Fin 3 → ℚ := ![1, 0, -1 / 2]
  let D₀_Z : Fin 3 → ℚ := ![-2, 0, -1 / 2]
  let F_Z : Fin 3 → ℚ := ![0, 0, 1]
  let l₀ : Fin 3 → ℚ := ![-2, 0, 0]
  let l_F : Fin 3 → ℚ := ![0, 0, -4]
  let l₀_Z : Fin 3 → ℚ := ![-2, 0, 2]
  have hK_Z : K_Z = proj01 K_Y + ((1 : ℚ) / 2) • F_Z := by
    ext i; fin_cases i <;> norm_num [K_Y, K_Z, F_Z, proj01]
  have hE_Z : proj01 E_Y = E_Z + ((1 : ℚ) / 2) • F_Z := by
    ext i; fin_cases i <;> norm_num [E_Y, E_Z, F_Z, proj01]
  have hD₀_Z : proj01 D₀_Y = D₀_Z + ((1 : ℚ) / 2) • F_Z := by
    ext i; fin_cases i <;> norm_num [D₀_Y, D₀_Z, F_Z, proj01]
  have hgPush_F : proj01 l_F = 0 := by ext i; fin_cases i <;> simp [l_F, proj01]
  have hF_lF : stdDot3 F_Z l_F < 0 := by norm_num [stdDot3, F_Z, l_F]
  have hgPush_l₀ : proj01 l₀_Z = l₀ := by ext i; fin_cases i <;> simp [l₀_Z, l₀, proj01]
  have hK_l₀ : stdDot3 K_Y l₀ = (2 / 1) * stdDot3 E_Y l₀ := by norm_num [stdDot3, K_Y, E_Y, l₀]
  have hE_l₀ : stdDot3 E_Y l₀ = -(2 / 1) * 1 := by norm_num [stdDot3, E_Y, l₀]
  have hF_l₀ : stdDot3 F_Z l₀_Z = 1 * 1 / 2 ^ 2 * 8 := by norm_num [stdDot3, F_Z, l₀_Z]
  have hF_l₀' : stdDot3 F_Z l₀_Z = 1 / 2 ^ 2 * 8 := by norm_num [stdDot3, F_Z, l₀_Z]
  refine ⟨stdDot3, stdDot3, proj01, proj01, K_Y, E_Y, D₀_Y, K_Z, E_Z, D₀_Z, F_Z, l₀, l_F, l₀_Z,
    stdDot3_proj01_symm, hK_Z, hE_Z, hD₀_Z, hgPush_F, hF_lF, hgPush_l₀,
    pairZ_K_l₀ stdDot3 stdDot3 proj01 proj01 stdDot3_proj01_symm
      hK_Z hgPush_l₀ hK_l₀ hE_l₀ hF_l₀,
    by rw [twoRayTestD0_def]; norm_num, fun l hl ↦
    neg_K_nef_on_twoRayGame_elephant stdDot3 stdDot3 proj01 proj01 stdDot3_proj01_symm
      hK_Z hD₀_Z hgPush_F hF_lF hgPush_l₀ hK_l₀ hE_l₀ hF_l₀'
      (by norm_num) (by norm_num) (by rw [twoRayTest_eq]; norm_num) hl⟩

/-- Sharpness witness on `Fin 3 → ℚ`: keeping all pullback equations identical and raising
`F_cube` to `40` makes `twoRayTestD0 2 1 2 1 1 2 1 1 40 = 1 > 0`, which strictly violates nefness
of `-K_Z` on `l₀_Z` (`(-K_Z) · l₀_Z < 0`). -/
theorem exists_twoRayGame_non_nef_witness :
    ∃ (pairY pairZ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
      (gStar gPush : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (K_Y E_Y K_Z F_Z l₀ l₀_Z : Fin 3 → ℚ),
      (∀ d c, pairZ (gStar d) c = pairY d (gPush c)) ∧
      K_Z = gStar K_Y + ((1 : ℚ) / 2) • F_Z ∧
      gPush l₀_Z = l₀ ∧
      pairY K_Y l₀ = (2 / 1) * pairY E_Y l₀ ∧
      pairY E_Y l₀ = -(2 / 1) * 1 ∧
      0 < twoRayTestD0 2 1 2 1 1 2 1 1 40 ∧
      pairZ (-K_Z) l₀_Z < 0 := by
  let K_Y : Fin 3 → ℚ := ![2, 0, 0]
  let E_Y : Fin 3 → ℚ := ![1, 0, 0]
  let K_Z : Fin 3 → ℚ := ![2, 0, 1 / 2]
  let F_Z : Fin 3 → ℚ := ![0, 0, 1]
  let l₀ : Fin 3 → ℚ := ![-2, 0, 0]
  let l₀_Z : Fin 3 → ℚ := ![-2, 0, 10]
  have hK_Z : K_Z = proj01 K_Y + ((1 : ℚ) / 2) • F_Z := by
    ext i; fin_cases i <;> norm_num [K_Y, K_Z, F_Z, proj01]
  have hgPush_l₀ : proj01 l₀_Z = l₀ := by ext i; fin_cases i <;> simp [l₀_Z, l₀, proj01]
  have hK_l₀ : stdDot3 K_Y l₀ = (2 / 1) * stdDot3 E_Y l₀ := by norm_num [stdDot3, K_Y, E_Y, l₀]
  have hE_l₀ : stdDot3 E_Y l₀ = -(2 / 1) * 1 := by norm_num [stdDot3, E_Y, l₀]
  have hK : stdDot3 K_Z l₀_Z = twoRayTestD0 2 1 2 1 1 2 1 1 40 :=
    pairZ_K_l₀ stdDot3 stdDot3 proj01 proj01 stdDot3_proj01_symm hK_Z hgPush_l₀ hK_l₀ hE_l₀
      (by norm_num [stdDot3, F_Z, l₀_Z])
  refine ⟨stdDot3, stdDot3, proj01, proj01, K_Y, E_Y, K_Z, F_Z, l₀, l₀_Z,
    stdDot3_proj01_symm, hK_Z, hgPush_l₀, hK_l₀, hE_l₀, by rw [twoRayTestD0_def]; norm_num, ?_⟩
  rw [map_neg, LinearMap.neg_apply, hK, twoRayTestD0_def]
  norm_num

/-- Concrete non-vacuity witness for `FactorChain` and `exists_factorChain_of_natMeasure` on `ℕ`:
an explicit transition relation realizing flips for `n + 2 → n + 1` and a divisorial contraction
for `1 → 0` terminates from every `n : ℕ` with a length-`3` chain from `3` to `0`. -/
theorem exists_nat_factorChain_witness :
    ∃ (R : ElementaryStepKind → ℕ → ℕ → Prop),
      (∀ n : ℕ, ∃ b, b = 0 ∧ Nonempty (FactorChain R n b)) ∧
      (∃ c : FactorChain R 3 0,
        c.length = 3 ∧ c.steps = [.flip, .flip, .divisorial]) := by
  let R : ElementaryStepKind → ℕ → ℕ → Prop := fun k m n ↦
    (k = .flip ∧ 2 ≤ m ∧ n + 1 = m) ∨ (k = .divisorial ∧ m = 1 ∧ n = 0)
  refine ⟨R, ?_, ?_⟩
  · intro n
    refine exists_factorChain_of_natMeasure (fun k ↦ k) (· = 0) (fun m hm ↦ ?_) n
    rcases m with _ | m
    · exact absurd rfl hm
    · rcases m with _ | m
      · exact ⟨0, Or.inr rfl, ⟨.single .divisorial (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩
      · exact ⟨m + 1, Or.inl (Nat.lt_succ_self (m + 1)),
          ⟨.single .flip (Or.inl ⟨rfl, by omega, by omega⟩)⟩⟩
  · let c : FactorChain R 3 0 :=
      .cons .flip (Or.inl ⟨rfl, by omega, rfl⟩)
        (.cons .flip (Or.inl ⟨rfl, by omega, rfl⟩)
          (.single .divisorial (Or.inr ⟨rfl, rfl, rfl⟩)))
    exact ⟨c, rfl, rfl⟩

end Witnesses

end TauCeti.AlgebraicGeometry
