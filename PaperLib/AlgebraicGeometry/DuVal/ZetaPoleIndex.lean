module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases

/-!
# Local Zeta Pole Indices and Normal-Crossings Monomial Factorizations

This module develops the order-theoretic, analytic, and algebraic foundations for monomial local
zeta pole indices associated with normal-crossings resolutions of singularities:

* the monomial zeta pole index `zetaPoleIndex h k = (h + 1) / k` over division semirings and
  linearly ordered fields, together with its ordered-field inequalities, strict shift `1 / k` over
  the unshifted ratio `h / k`, monotonicity, and log-discrepancy equivalence;
* the exact analytic convergence-divergence threshold of the one-dimensional local zeta integral
  `∫ u in (0 : ℝ)..1, u ^ (h - k * s)` at `s = zetaPoleIndex h k`, its explicit closed form
  `1 / (h + 1 - k * s)` below the pole, and its evaluation to `1` at the unshifted ratio `h / k`;
* nonempty finite-set coordinate minima (`finsetZetaPoleMin`) and genuine two-level atlas minima
  (`twoLevelZetaPoleMin`) built on `Finset.inf'` without `sInf ∅` totalized defaults;
* the polynomial chartwise normal-crossings monomial factorization predicate
  `IsNormalCrossingsFactorization`, linking the strict-transform polynomial factor and the formal
  Jacobian determinant directly to the chart map `G`, together with subset monotonicity,
  uniqueness of pullback and Jacobian exponents on integral domains, and vanishing-coordinate
  extraction;
* private and `example` non-vacuity and multiplicity-sharpness checks.

## Main declarations

* `PaperLib.AlgebraicGeometry.zetaPoleIndex`, `PaperLib.AlgebraicGeometry.zetaPoleIndex_def`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_zero_left`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_pos`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_le_iff`,
  `PaperLib.AlgebraicGeometry.le_zetaPoleIndex_iff`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_lt_iff`,
  `PaperLib.AlgebraicGeometry.lt_zetaPoleIndex_iff`,
  `PaperLib.AlgebraicGeometry.div_lt_zetaPoleIndex`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_sub_div`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_ne_div`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_mono_left`,
  `PaperLib.AlgebraicGeometry.zetaPoleIndex_anti_right`,
  `PaperLib.AlgebraicGeometry.nonneg_sub_mul_iff_le_zetaPoleIndex`: monomial zeta pole index API.
* `PaperLib.AlgebraicGeometry.intervalIntegrable_rpow_zeta_of_lt`,
  `PaperLib.AlgebraicGeometry.integral_rpow_zeta_eq`,
  `PaperLib.AlgebraicGeometry.not_intervalIntegrable_rpow_zeta_of_ge`,
  `PaperLib.AlgebraicGeometry.intervalIntegrable_rpow_zeta_iff`,
  `PaperLib.AlgebraicGeometry.intervalIntegrable_rpow_zeta_at_unshifted_ratio`,
  `PaperLib.AlgebraicGeometry.integral_rpow_zeta_at_unshifted_ratio`: exact analytic convergence
  threshold and explicit evaluation of the one-dimensional local zeta integral over `ℝ`.
* `PaperLib.AlgebraicGeometry.finsetZetaPoleMin`, `PaperLib.AlgebraicGeometry.twoLevelZetaPoleMin`:
  nonempty finite coordinate and two-level atlas minima with attainment, order, positivity,
  singleton, and pair APIs.
* `PaperLib.AlgebraicGeometry.IsNormalCrossingsFactorization`,
  `PaperLib.AlgebraicGeometry.isNormalCrossingsFactorization_iff`,
  `PaperLib.AlgebraicGeometry.IsNormalCrossingsFactorization.mono`,
  `PaperLib.AlgebraicGeometry.IsNormalCrossingsFactorization.exists_coord_eq_zero_of_eval_eq_zero`,
  `PaperLib.AlgebraicGeometry.IsNormalCrossingsFactorization.eq_pullback_exp`,
  `PaperLib.AlgebraicGeometry.IsNormalCrossingsFactorization.eq_jac_exp`: normal-crossings
  monomial factorization predicate, vanishing extraction, and multiplicity uniqueness.

## References

* J.-i. Igusa, *An Introduction to the Theory of Local Zeta Functions*, AMS/IP Studies in
  Advanced Mathematics 14, 2007 (DOI `10.1090/amsip/014`).
* J. Denef, *On the Degree of Igusa's Local Zeta Function*, Amer. J. Math. 109 (1987), 991–1008
  (DOI `10.2307/2374583`).
* J. Denef, *Report on Igusa's local zeta function*, Astérisque 201–203 (1991), 359–386.
* W. Veys, *Poles of Igusa's local zeta function and monodromy*, Bull. Soc. Math. France 121
  (1993), 545–598 (DOI `10.24033/bsmf.2219`).
-/

public section

namespace PaperLib.AlgebraicGeometry

/-! ### Monomial Zeta Pole Index -/

section ZetaPoleIndex

/-- The monomial zeta pole index `(h + 1) / k` associated with Jacobian exponent `h` and pullback
multiplicity `k`. Order and nondegeneracy lemmas require an explicit positivity or nonzero guard on
`k` because division by `0` is totalized to `0`. -/
def zetaPoleIndex {K : Type*} [DivisionSemiring K] (h k : K) : K :=
  (h + 1) / k

/-- Definitional unfolding of `zetaPoleIndex`. -/
theorem zetaPoleIndex_def {K : Type*} [DivisionSemiring K] (h k : K) :
    zetaPoleIndex h k = (h + 1) / k := by
  rfl

/-- At Jacobian exponent `0`, the monomial zeta pole index equals `1 / k`. -/
@[simp, grind =]
theorem zetaPoleIndex_zero_left {K : Type*} [DivisionSemiring K] (k : K) :
    zetaPoleIndex 0 k = 1 / k := by
  simp [zetaPoleIndex]

/-- The monomial zeta pole index `(h + 1) / k` is strictly positive whenever `0 ≤ h` and `0 < k`. -/
theorem zetaPoleIndex_pos {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {h k : K} (hh : 0 ≤ h) (hk : 0 < k) : 0 < zetaPoleIndex h k := by
  rw [zetaPoleIndex_def]
  positivity

/-- For `0 < k`, `zetaPoleIndex h k ≤ t` is equivalent to `h + 1 ≤ t * k`. -/
theorem zetaPoleIndex_le_iff {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {h k t : K} (hk : 0 < k) :
    zetaPoleIndex h k ≤ t ↔ h + 1 ≤ t * k := by
  rw [zetaPoleIndex_def, div_le_iff₀ hk]

/-- For `0 < k`, `t ≤ zetaPoleIndex h k` is equivalent to `t * k ≤ h + 1`. -/
theorem le_zetaPoleIndex_iff {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {h k t : K} (hk : 0 < k) :
    t ≤ zetaPoleIndex h k ↔ t * k ≤ h + 1 := by
  rw [zetaPoleIndex_def, le_div_iff₀ hk]

/-- For `0 < k`, `zetaPoleIndex h k < t` is equivalent to `h + 1 < t * k`. -/
theorem zetaPoleIndex_lt_iff {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {h k t : K} (hk : 0 < k) :
    zetaPoleIndex h k < t ↔ h + 1 < t * k := by
  rw [zetaPoleIndex_def, div_lt_iff₀ hk]

/-- For `0 < k`, `t < zetaPoleIndex h k` is equivalent to `t * k < h + 1`. -/
theorem lt_zetaPoleIndex_iff {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {h k t : K} (hk : 0 < k) :
    t < zetaPoleIndex h k ↔ t * k < h + 1 := by
  rw [zetaPoleIndex_def, lt_div_iff₀ hk]

/-- For `0 < k`, the monomial zeta pole index `(h + 1) / k` strictly exceeds the unshifted ratio
`h / k`. -/
theorem div_lt_zetaPoleIndex {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddLeftStrictMono K] {h k : K} (hk : 0 < k) : h / k < zetaPoleIndex h k := by
  rw [zetaPoleIndex_def]
  exact div_lt_div_of_pos_right (lt_add_one h) hk

/-- For `k ≠ 0`, the monomial zeta pole index exceeds the unshifted ratio `h / k` by `1 / k`. -/
theorem zetaPoleIndex_sub_div {K : Type*} [Field K] {h k : K} (hk : k ≠ 0) :
    zetaPoleIndex h k - h / k = 1 / k := by
  rw [zetaPoleIndex_def, eq_div_iff hk, sub_mul, div_mul_cancel₀ _ hk, div_mul_cancel₀ _ hk,
    add_sub_cancel_left]

/-- For `k ≠ 0`, the monomial zeta pole index differs from the unshifted ratio `h / k`. -/
theorem zetaPoleIndex_ne_div {K : Type*} [Field K] {h k : K} (hk : k ≠ 0) :
    zetaPoleIndex h k ≠ h / k := by
  intro hEq
  have hsub := zetaPoleIndex_sub_div (h := h) hk
  rw [hEq, sub_self, one_div] at hsub
  exact inv_ne_zero hk hsub.symm

/-- For fixed `0 < k`, `zetaPoleIndex h k` is monotone in the Jacobian exponent `h`. -/
theorem zetaPoleIndex_mono_left {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {h₁ h₂ k : K} (hh : h₁ ≤ h₂) (hk : 0 < k) :
    zetaPoleIndex h₁ k ≤ zetaPoleIndex h₂ k := by
  rw [zetaPoleIndex_def, zetaPoleIndex_def]
  exact div_le_div_of_nonneg_right (add_le_add hh le_rfl) hk.le

/-- For fixed `-1 ≤ h` (in particular for `0 ≤ h`), `zetaPoleIndex h k` is antitone in positive
multiplicity `k`. -/
theorem zetaPoleIndex_anti_right {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {h k₁ k₂ : K} (hh : -1 ≤ h) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    zetaPoleIndex h k₂ ≤ zetaPoleIndex h k₁ := by
  rw [zetaPoleIndex_def, zetaPoleIndex_def]
  exact div_le_div_of_nonneg_left (by linarith) hk₁ hk

/-- Log-discrepancy bridge: for `0 < k`, nonnegativity of the discrepancy `(h + 1) - t * k` is
equivalent to `t ≤ zetaPoleIndex h k`. -/
theorem nonneg_sub_mul_iff_le_zetaPoleIndex {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {h k t : K} (hk : 0 < k) :
    0 ≤ (h + 1) - t * k ↔ t ≤ zetaPoleIndex h k := by
  rw [sub_nonneg, le_zetaPoleIndex_iff hk]

end ZetaPoleIndex

/-! ### Analytic Local Zeta Integral Threshold over `ℝ` -/

section AnalyticZetaIntegral

/-- Below the pole `s < zetaPoleIndex h k` (with `0 < k`), the one-dimensional local zeta integrand
`u ↦ u ^ (h - k * s)` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_rpow_zeta_of_lt {h k s : ℝ} (hk : 0 < k)
    (hs : s < zetaPoleIndex h k) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (h - k * s)) MeasureTheory.volume 0 1 := by
  have hks : s * k < h + 1 := (lt_zetaPoleIndex_iff hk).mp hs
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-- Below the pole `s < zetaPoleIndex h k` (with `0 < k`), the one-dimensional local zeta integral
over `[0, 1]` evaluates explicitly to `1 / (h + 1 - k * s)`. -/
theorem integral_rpow_zeta_eq {h k s : ℝ} (hk : 0 < k) (hs : s < zetaPoleIndex h k) :
    ∫ u in (0 : ℝ)..1, u ^ (h - k * s) = 1 / (h + 1 - k * s) := by
  have hks : s * k < h + 1 := (lt_zetaPoleIndex_iff hk).mp hs
  have hexp : -1 < h - k * s := by linarith
  have hpos : 0 < h - k * s + 1 := by linarith
  rw [integral_rpow (Or.inl hexp), Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
  congr 1
  ring

/-- At or above the pole `zetaPoleIndex h k ≤ s` (with `0 < k`), the one-dimensional local zeta
integrand `u ↦ u ^ (h - k * s)` fails to be interval integrable on `[0, 1]`. -/
theorem not_intervalIntegrable_rpow_zeta_of_ge {h k s : ℝ} (hk : 0 < k)
    (hs : zetaPoleIndex h k ≤ s) :
    ¬ IntervalIntegrable (fun u : ℝ ↦ u ^ (h - k * s)) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  have hks : h + 1 ≤ s * k := (zetaPoleIndex_le_iff hk).mp hs
  linarith

/-- Exact analytic integrability threshold for `0 < k`: the one-dimensional local zeta integrand
`u ↦ u ^ (h - k * s)` is interval integrable on `[0, 1]` if and only if
`s < zetaPoleIndex h k`. -/
theorem intervalIntegrable_rpow_zeta_iff {h k s : ℝ} (hk : 0 < k) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (h - k * s)) MeasureTheory.volume 0 1 ↔
      s < zetaPoleIndex h k := by
  refine ⟨fun hint ↦ ?_, intervalIntegrable_rpow_zeta_of_lt hk⟩
  by_contra hnot
  exact not_intervalIntegrable_rpow_zeta_of_ge hk (not_lt.mp hnot) hint

/-- For `0 < k`, the one-dimensional local zeta integrand converges at the unshifted ratio
`s = h / k`. -/
theorem intervalIntegrable_rpow_zeta_at_unshifted_ratio {h k : ℝ} (hk : 0 < k) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (h - k * (h / k))) MeasureTheory.volume 0 1 :=
  intervalIntegrable_rpow_zeta_of_lt hk (div_lt_zetaPoleIndex hk)

/-- For `0 < k`, the one-dimensional local zeta integral evaluates to `1` at the unshifted ratio
`s = h / k`. -/
theorem integral_rpow_zeta_at_unshifted_ratio {h k : ℝ} (hk : 0 < k) :
    ∫ u in (0 : ℝ)..1, u ^ (h - k * (h / k)) = 1 := by
  rw [integral_rpow_zeta_eq hk (div_lt_zetaPoleIndex hk),
    mul_div_cancel₀ h hk.ne', add_sub_cancel_left, div_one]

end AnalyticZetaIntegral

/-! ### Multi-Coordinate and Two-Level Chart Minima -/

section ChartMinima

/-- Minimum of `zetaPoleIndex (h j) (k j)` over a nonempty finite set `S` of active coordinates,
defined via `Finset.inf'` to avoid empty-set totalization defaults. -/
def finsetZetaPoleMin {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (S : Finset ι) (hS : S.Nonempty) (h k : ι → K) : K :=
  S.inf' hS fun j ↦ zetaPoleIndex (h j) (k j)

/-- Definitional unfolding of `finsetZetaPoleMin`. -/
theorem finsetZetaPoleMin_def {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (S : Finset ι) (hS : S.Nonempty) (h k : ι → K) :
    finsetZetaPoleMin S hS h k = S.inf' hS fun j ↦ zetaPoleIndex (h j) (k j) := by
  rfl

/-- The finite coordinate minimum is bounded above by the pole index at each member `j ∈ S`. -/
theorem finsetZetaPoleMin_le {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (S : Finset ι) (hS : S.Nonempty) (h k : ι → K) {j : ι} (hj : j ∈ S) :
    finsetZetaPoleMin S hS h k ≤ zetaPoleIndex (h j) (k j) :=
  Finset.inf'_le (fun i ↦ zetaPoleIndex (h i) (k i)) hj

/-- A threshold `t` lies below `finsetZetaPoleMin S hS h k` if and only if it lies below
`zetaPoleIndex (h j) (k j)` for every `j ∈ S`. -/
theorem le_finsetZetaPoleMin_iff {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (S : Finset ι) (hS : S.Nonempty) (h k : ι → K) {t : K} :
    t ≤ finsetZetaPoleMin S hS h k ↔ ∀ j ∈ S, t ≤ zetaPoleIndex (h j) (k j) :=
  Finset.le_inf'_iff hS fun i ↦ zetaPoleIndex (h i) (k i)

/-- The finite coordinate minimum is attained at some coordinate `j ∈ S`. -/
theorem exists_finsetZetaPoleMin_eq {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (S : Finset ι) (hS : S.Nonempty) (h k : ι → K) :
    ∃ j ∈ S, finsetZetaPoleMin S hS h k = zetaPoleIndex (h j) (k j) :=
  Finset.exists_mem_eq_inf' hS fun i ↦ zetaPoleIndex (h i) (k i)

/-- The finite coordinate minimum is strictly positive when every active coordinate `j ∈ S` has
`0 ≤ h j` and `0 < k j`. -/
theorem finsetZetaPoleMin_pos {ι K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    (S : Finset ι) (hS : S.Nonempty) (h k : ι → K)
    (hh : ∀ j ∈ S, 0 ≤ h j) (hk : ∀ j ∈ S, 0 < k j) :
    0 < finsetZetaPoleMin S hS h k := by
  obtain ⟨j, hj, hEq⟩ := exists_finsetZetaPoleMin_eq S hS h k
  rw [hEq]
  exact zetaPoleIndex_pos (hh j hj) (hk j hj)

/-- On a singleton coordinate set `{j}`, `finsetZetaPoleMin` reduces to
`zetaPoleIndex (h j) (k j)`. -/
@[simp, grind =]
theorem finsetZetaPoleMin_singleton {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (j : ι) (hS : ({j} : Finset ι).Nonempty) (h k : ι → K) :
    finsetZetaPoleMin {j} hS h k = zetaPoleIndex (h j) (k j) :=
  Finset.inf'_singleton (fun i ↦ zetaPoleIndex (h i) (k i))

/-- On a two-element coordinate set `{j₁, j₂}`, `finsetZetaPoleMin` equals the binary minimum of the
two pole indices. -/
@[simp, grind =]
theorem finsetZetaPoleMin_pair {ι K : Type*} [DivisionSemiring K] [LinearOrder K] [DecidableEq ι]
    (j₁ j₂ : ι) (hS : ({j₁, j₂} : Finset ι).Nonempty) (h k : ι → K) :
    finsetZetaPoleMin {j₁, j₂} hS h k =
      min (zetaPoleIndex (h j₁) (k j₁)) (zetaPoleIndex (h j₂) (k j₂)) := by
  rw [finsetZetaPoleMin_def, Finset.inf'_insert (Finset.singleton_nonempty j₂),
    Finset.inf'_singleton]

/-- Two-level atlas minimum `min_{a ∈ A} min_{j ∈ S a} zetaPoleIndex (h a j) (k a j)` over a
nonempty finite chart index set `A` and nonempty chartwise active coordinate sets `S a`. -/
def twoLevelZetaPoleMin {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (A : Finset α) (hA : A.Nonempty) (S : α → Finset ι)
    (hS : ∀ a ∈ A, (S a).Nonempty) (h k : α → ι → K) : K :=
  A.attach.inf' (Finset.attach_nonempty_iff.mpr hA) fun a ↦
    finsetZetaPoleMin (S a.1) (hS a.1 a.2) (h a.1) (k a.1)

/-- Definitional unfolding of `twoLevelZetaPoleMin`. -/
theorem twoLevelZetaPoleMin_def {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (A : Finset α) (hA : A.Nonempty) (S : α → Finset ι)
    (hS : ∀ a ∈ A, (S a).Nonempty) (h k : α → ι → K) :
    twoLevelZetaPoleMin A hA S hS h k =
      A.attach.inf' (Finset.attach_nonempty_iff.mpr hA) fun a ↦
        finsetZetaPoleMin (S a.1) (hS a.1 a.2) (h a.1) (k a.1) := by
  rfl

/-- The two-level atlas minimum is bounded above by the coordinate pole index at every chart
`a ∈ A` and active coordinate `j ∈ S a`. -/
theorem twoLevelZetaPoleMin_le {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (A : Finset α) (hA : A.Nonempty) (S : α → Finset ι)
    (hS : ∀ a ∈ A, (S a).Nonempty) (h k : α → ι → K)
    {a : α} (ha : a ∈ A) {j : ι} (hj : j ∈ S a) :
    twoLevelZetaPoleMin A hA S hS h k ≤ zetaPoleIndex (h a j) (k a j) :=
  (Finset.inf'_le (fun c : {x // x ∈ A} ↦ finsetZetaPoleMin (S c.1) (hS c.1 c.2) (h c.1) (k c.1))
    (Finset.mem_attach A ⟨a, ha⟩)).trans (finsetZetaPoleMin_le _ _ _ _ hj)

/-- A threshold `t` lies below `twoLevelZetaPoleMin A hA S hS h k` if and only if it lies below
`zetaPoleIndex (h a j) (k a j)` for every chart `a ∈ A` and active coordinate `j ∈ S a`. -/
theorem le_twoLevelZetaPoleMin_iff {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (A : Finset α) (hA : A.Nonempty) (S : α → Finset ι)
    (hS : ∀ a ∈ A, (S a).Nonempty) (h k : α → ι → K) {t : K} :
    t ≤ twoLevelZetaPoleMin A hA S hS h k ↔
      ∀ a ∈ A, ∀ j ∈ S a, t ≤ zetaPoleIndex (h a j) (k a j) := by
  rw [twoLevelZetaPoleMin_def, Finset.le_inf'_iff]
  constructor
  · intro ht a ha j hj
    exact (le_finsetZetaPoleMin_iff _ _ _ _).mp (ht ⟨a, ha⟩ (Finset.mem_attach A ⟨a, ha⟩)) j hj
  · intro ht ⟨a, ha⟩ _
    exact (le_finsetZetaPoleMin_iff _ _ _ _).mpr fun j hj ↦ ht a ha j hj

/-- The two-level atlas minimum is attained at some chart `a ∈ A` and active coordinate
`j ∈ S a`. -/
theorem exists_twoLevelZetaPoleMin_eq {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (A : Finset α) (hA : A.Nonempty) (S : α → Finset ι)
    (hS : ∀ a ∈ A, (S a).Nonempty) (h k : α → ι → K) :
    ∃ a ∈ A, ∃ j ∈ S a,
      twoLevelZetaPoleMin A hA S hS h k = zetaPoleIndex (h a j) (k a j) := by
  obtain ⟨⟨a, ha⟩, _, hEq⟩ := Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hA)
    fun c : {x // x ∈ A} ↦ finsetZetaPoleMin (S c.1) (hS c.1 c.2) (h c.1) (k c.1)
  obtain ⟨j, hj, hjEq⟩ := exists_finsetZetaPoleMin_eq (S a) (hS a ha) (h a) (k a)
  exact ⟨a, ha, j, hj, hEq.trans hjEq⟩

/-- The two-level atlas minimum is strictly positive whenever every active coordinate `(a, j)` with
`a ∈ A` and `j ∈ S a` has `0 ≤ h a j` and `0 < k a j`. -/
theorem twoLevelZetaPoleMin_pos {α ι K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Finset α) (hA : A.Nonempty) (S : α → Finset ι)
    (hS : ∀ a ∈ A, (S a).Nonempty) (h k : α → ι → K)
    (hh : ∀ a ∈ A, ∀ j ∈ S a, 0 ≤ h a j) (hk : ∀ a ∈ A, ∀ j ∈ S a, 0 < k a j) :
    0 < twoLevelZetaPoleMin A hA S hS h k := by
  obtain ⟨a, ha, j, hj, hEq⟩ := exists_twoLevelZetaPoleMin_eq A hA S hS h k
  rw [hEq]
  exact zetaPoleIndex_pos (hh a ha j hj) (hk a ha j hj)

/-- On a singleton atlas `{a}`, `twoLevelZetaPoleMin` reduces to the single-chart coordinate
minimum `finsetZetaPoleMin (S a) ...`. -/
@[simp, grind =]
theorem twoLevelZetaPoleMin_singleton {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    (a : α) (hA : ({a} : Finset α).Nonempty) (S : α → Finset ι)
    (hS : ∀ x ∈ ({a} : Finset α), (S x).Nonempty) (h k : α → ι → K) :
    twoLevelZetaPoleMin {a} hA S hS h k =
      finsetZetaPoleMin (S a) (hS a (Finset.mem_singleton_self a)) (h a) (k a) := by
  apply le_antisymm
  · rw [le_finsetZetaPoleMin_iff]
    intro j hj
    exact twoLevelZetaPoleMin_le {a} hA S hS h k (Finset.mem_singleton_self a) hj
  · rw [le_twoLevelZetaPoleMin_iff]
    intro x hx j hj
    obtain rfl : x = a := Finset.mem_singleton.mp hx
    exact finsetZetaPoleMin_le _ _ _ _ hj

/-- On a two-chart atlas `{a₁, a₂}`, `twoLevelZetaPoleMin` equals the binary minimum of the two
chartwise coordinate minima. -/
@[simp, grind =]
theorem twoLevelZetaPoleMin_pair {α ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    [DecidableEq α] (a₁ a₂ : α) (hA : ({a₁, a₂} : Finset α).Nonempty) (S : α → Finset ι)
    (hS : ∀ x ∈ ({a₁, a₂} : Finset α), (S x).Nonempty) (h k : α → ι → K) :
    twoLevelZetaPoleMin {a₁, a₂} hA S hS h k =
      min (finsetZetaPoleMin (S a₁) (hS a₁ (by simp)) (h a₁) (k a₁))
        (finsetZetaPoleMin (S a₂) (hS a₂ (by simp)) (h a₂) (k a₂)) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [le_finsetZetaPoleMin_iff]
      intro j hj
      exact twoLevelZetaPoleMin_le {a₁, a₂} hA S hS h k (by simp) hj
    · rw [le_finsetZetaPoleMin_iff]
      intro j hj
      exact twoLevelZetaPoleMin_le {a₁, a₂} hA S hS h k (by simp) hj
  · rw [le_twoLevelZetaPoleMin_iff]
    intro x hx j hj
    rcases Finset.mem_insert.mp hx with rfl | hx₂
    · exact min_le_of_left_le (finsetZetaPoleMin_le _ _ _ _ hj)
    · obtain rfl : x = a₂ := Finset.mem_singleton.mp hx₂
      exact min_le_of_right_le (finsetZetaPoleMin_le _ _ _ _ hj)

end ChartMinima

/-! ### Normal-Crossings Monomial Factorization Predicate -/

section NormalCrossings

/-- Predicate stating that a polynomial `K : MvPolynomial (Fin d) R` and a polynomial chart map
`G : Fin d → MvPolynomial (Fin d) R` admit a normal-crossings monomial factorization on
`U ⊆ R ^ d` with pullback exponents `k` and Jacobian exponents `h`: there exist polynomials
`S, b : MvPolynomial (Fin d) R` that are nowhere vanishing on `U` such that in
`MvPolynomial (Fin d) R`,
`MvPolynomial.aeval G K = S * ∏ i, MvPolynomial.X i ^ k i` and
`(Matrix.of fun r s ↦ MvPolynomial.pderiv s (G r)).det = b * ∏ i, MvPolynomial.X i ^ h i`. -/
def IsNormalCrossingsFactorization {R : Type*} [CommRing R] {d : ℕ}
    (U : Set (Fin d → R)) (K : MvPolynomial (Fin d) R)
    (G : Fin d → MvPolynomial (Fin d) R) (k h : Fin d → ℕ) : Prop :=
  ∃ S b : MvPolynomial (Fin d) R,
    (∀ u ∈ U, MvPolynomial.eval u S ≠ 0) ∧
    (∀ u ∈ U, MvPolynomial.eval u b ≠ 0) ∧
    MvPolynomial.aeval G K = S * ∏ i, MvPolynomial.X i ^ k i ∧
    (Matrix.of fun r s ↦ MvPolynomial.pderiv s (G r)).det =
      b * ∏ i, MvPolynomial.X i ^ h i

/-- Characterization of `IsNormalCrossingsFactorization` by its polynomial factorization and
nowhere-vanishing equations. -/
theorem isNormalCrossingsFactorization_iff {R : Type*} [CommRing R] {d : ℕ}
    (U : Set (Fin d → R)) (K : MvPolynomial (Fin d) R)
    (G : Fin d → MvPolynomial (Fin d) R) (k h : Fin d → ℕ) :
    IsNormalCrossingsFactorization U K G k h ↔
      ∃ S b : MvPolynomial (Fin d) R,
        (∀ u ∈ U, MvPolynomial.eval u S ≠ 0) ∧
        (∀ u ∈ U, MvPolynomial.eval u b ≠ 0) ∧
        MvPolynomial.aeval G K = S * ∏ i, MvPolynomial.X i ^ k i ∧
        (Matrix.of fun r s ↦ MvPolynomial.pderiv s (G r)).det =
          b * ∏ i, MvPolynomial.X i ^ h i := by
  rfl

/-- A normal-crossings monomial factorization on `U` restricts to any subset `V ⊆ U`. -/
theorem IsNormalCrossingsFactorization.mono {R : Type*} [CommRing R] {d : ℕ}
    {U V : Set (Fin d → R)} {K : MvPolynomial (Fin d) R}
    {G : Fin d → MvPolynomial (Fin d) R} {k h : Fin d → ℕ}
    (hfac : IsNormalCrossingsFactorization U K G k h) (hVU : V ⊆ U) :
    IsNormalCrossingsFactorization V K G k h := by
  obtain ⟨S, b, hS, hb, hK, hJ⟩ := hfac
  exact ⟨S, b, fun u hu ↦ hS u (hVU hu), fun u hu ↦ hb u (hVU hu), hK, hJ⟩

/-- Evaluating the polynomial Jacobian determinant at `u` recovers
`(TauCeti.jacobiMatrixAt G u).det`, so a normal-crossings factorization yields pointwise pullback
and Jacobian determinant factorizations at every `u ∈ U`. -/
theorem IsNormalCrossingsFactorization.eval_eq {R : Type*} [CommRing R] {d : ℕ}
    {U : Set (Fin d → R)} {K : MvPolynomial (Fin d) R}
    {G : Fin d → MvPolynomial (Fin d) R} {k h : Fin d → ℕ}
    (hfac : IsNormalCrossingsFactorization U K G k h) :
    ∃ S b : MvPolynomial (Fin d) R,
      (∀ u ∈ U, MvPolynomial.eval u S ≠ 0) ∧
      (∀ u ∈ U, MvPolynomial.eval u b ≠ 0) ∧
      (∀ u ∈ U, MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (G i)) K =
        MvPolynomial.eval u S * ∏ i, u i ^ k i) ∧
      (∀ u ∈ U, (TauCeti.jacobiMatrixAt G u).det =
        MvPolynomial.eval u b * ∏ i, u i ^ h i) := by
  obtain ⟨S, b, hS, hb, hK, hJ⟩ := hfac
  refine ⟨S, b, hS, hb, ?_, ?_⟩
  · intro u _
    have hev := congrArg (MvPolynomial.eval u) hK
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂] at hev
    have hcomp : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id R := by
      ext r
      simp
    have hcomp' : (MvPolynomial.eval u).comp (algebraMap R (MvPolynomial (Fin d) R)) =
        RingHom.id R := hcomp
    rw [hcomp'] at hev
    simpa [MvPolynomial.eval₂_id] using hev
  · intro u _
    have hev := congrArg (MvPolynomial.eval u) hJ
    have hmat : (MvPolynomial.eval u).mapMatrix
        (Matrix.of fun r s ↦ MvPolynomial.pderiv s (G r)) = TauCeti.jacobiMatrixAt G u := by
      ext r s
      simp [TauCeti.jacobiMatrixAt_apply]
    rw [RingHom.map_det, hmat] at hev
    simpa using hev

/-- Over an integral domain `R`, if `(K, G)` admits a normal-crossings monomial factorization on `U`
and `K(G(u)) = 0` at `u ∈ U`, then some coordinate `i` with nonzero pullback exponent `k i`
vanishes at `u`. -/
theorem IsNormalCrossingsFactorization.exists_coord_eq_zero_of_eval_eq_zero
    {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {U : Set (Fin d → R)} {K : MvPolynomial (Fin d) R}
    {G : Fin d → MvPolynomial (Fin d) R} {k h : Fin d → ℕ}
    (hfac : IsNormalCrossingsFactorization U K G k h)
    {u : Fin d → R} (hu : u ∈ U)
    (hKu : MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (G i)) K = 0) :
    ∃ i : Fin d, k i ≠ 0 ∧ u i = 0 := by
  obtain ⟨S, _, hS, _, hK, _⟩ := hfac.eval_eq
  have hmul : MvPolynomial.eval u S * ∏ i, u i ^ k i = 0 := (hK u hu).symm.trans hKu
  have hprod : ∏ i, u i ^ k i = 0 := (mul_eq_zero.mp hmul).resolve_left (hS u hu)
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨i, ?_, eq_zero_of_pow_eq_zero hi⟩
  intro hki
  rw [hki, pow_zero] at hi
  exact one_ne_zero hi

private lemma exp_eq_of_poly_mul_prod_X_pow_eq {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {U : Set (Fin d → R)} {S₁ S₂ : MvPolynomial (Fin d) R}
    (hS₁ : ∀ u ∈ U, MvPolynomial.eval u S₁ ≠ 0)
    (hS₂ : ∀ u ∈ U, MvPolynomial.eval u S₂ ≠ 0)
    {k₁ k₂ : Fin d → ℕ}
    (hEq : S₁ * ∏ j, MvPolynomial.X j ^ k₁ j = S₂ * ∏ j, MvPolynomial.X j ^ k₂ j)
    {i : Fin d} {u : Fin d → R} (hu : u ∈ U) (hui : u i = 0) (huj : ∀ j ≠ i, u j ≠ 0) :
    k₁ i = k₂ i := by
  have aux : ∀ {A B : MvPolynomial (Fin d) R} {a b : Fin d → ℕ},
      (∀ w ∈ U, MvPolynomial.eval w A ≠ 0) →
      (∀ w ∈ U, MvPolynomial.eval w B ≠ 0) →
      A * ∏ j, MvPolynomial.X j ^ a j = B * ∏ j, MvPolynomial.X j ^ b j →
      a i < b i → False := by
    intro A B a b hA hB hAB hlt
    have hsplitA : (∏ j : Fin d, MvPolynomial.X (R := R) j ^ a j) =
        MvPolynomial.X i ^ a i * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ a j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hsplitB : (∏ j : Fin d, MvPolynomial.X (R := R) j ^ b j) =
        MvPolynomial.X i ^ b i * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ b j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hpow : MvPolynomial.X (R := R) i ^ b i =
        MvPolynomial.X i ^ a i * MvPolynomial.X i ^ (b i - a i) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hsplitA, hsplitB, hpow] at hAB
    have hmul : MvPolynomial.X (R := R) i ^ a i *
        (A * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ a j) =
        MvPolynomial.X (R := R) i ^ a i *
          (B * MvPolynomial.X i ^ (b i - a i) *
            ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ b j) := by
      linear_combination hAB
    have hX : (MvPolynomial.X (R := R) i) ^ a i ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero i)
    have hcancel := mul_left_cancel₀ hX hmul
    have hev := congrArg (MvPolynomial.eval u) hcancel
    have hrhs : MvPolynomial.eval u (B * (MvPolynomial.X (R := R) i) ^ (b i - a i) *
        ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ b j) = 0 := by
      simp [hui, Nat.sub_ne_zero_of_lt hlt]
    have hlhs : MvPolynomial.eval u
        (A * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ a j) ≠ 0 := by
      rw [map_mul, map_prod]
      refine mul_ne_zero (hA u hu) (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
      simp only [map_pow, MvPolynomial.eval_X]
      exact pow_ne_zero _ (huj j (Finset.ne_of_mem_erase hj))
    exact hlhs (hev.trans hrhs)
  rcases lt_trichotomy (k₁ i) (k₂ i) with hlt | heq | hgt
  · exact False.elim (aux hS₁ hS₂ hEq hlt)
  · exact heq
  · exact False.elim (aux hS₂ hS₁ hEq.symm hgt)

/-- Over an integral domain `R`, pullback exponents `k i` in `IsNormalCrossingsFactorization` are
uniquely determined whenever `U` meets the open coordinate hyperplane
`{u | u i = 0 ∧ ∀ j ≠ i, u j ≠ 0}`. -/
theorem IsNormalCrossingsFactorization.eq_pullback_exp {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {U : Set (Fin d → R)} {K : MvPolynomial (Fin d) R}
    {G : Fin d → MvPolynomial (Fin d) R} {k₁ h₁ k₂ h₂ : Fin d → ℕ}
    (hfac₁ : IsNormalCrossingsFactorization U K G k₁ h₁)
    (hfac₂ : IsNormalCrossingsFactorization U K G k₂ h₂)
    {i : Fin d} {u : Fin d → R} (hu : u ∈ U) (hui : u i = 0) (huj : ∀ j ≠ i, u j ≠ 0) :
    k₁ i = k₂ i := by
  obtain ⟨S₁, _, hS₁, _, hK₁, _⟩ := hfac₁
  obtain ⟨S₂, _, hS₂, _, hK₂, _⟩ := hfac₂
  exact exp_eq_of_poly_mul_prod_X_pow_eq hS₁ hS₂ (hK₁.symm.trans hK₂) hu hui huj

/-- Over an integral domain `R`, Jacobian exponents `h i` in `IsNormalCrossingsFactorization` are
uniquely determined whenever `U` meets the open coordinate hyperplane
`{u | u i = 0 ∧ ∀ j ≠ i, u j ≠ 0}`. -/
theorem IsNormalCrossingsFactorization.eq_jac_exp {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {U : Set (Fin d → R)} {K : MvPolynomial (Fin d) R}
    {G : Fin d → MvPolynomial (Fin d) R} {k₁ h₁ k₂ h₂ : Fin d → ℕ}
    (hfac₁ : IsNormalCrossingsFactorization U K G k₁ h₁)
    (hfac₂ : IsNormalCrossingsFactorization U K G k₂ h₂)
    {i : Fin d} {u : Fin d → R} (hu : u ∈ U) (hui : u i = 0) (huj : ∀ j ≠ i, u j ≠ 0) :
    h₁ i = h₂ i := by
  obtain ⟨_, b₁, _, hb₁, _, hJ₁⟩ := hfac₁
  obtain ⟨_, b₂, _, hb₂, _, hJ₂⟩ := hfac₂
  exact exp_eq_of_poly_mul_prod_X_pow_eq hb₁ hb₂ (hJ₁.symm.trans hJ₂) hu hui huj

end NormalCrossings

/-! ### Non-Vacuity and Multiplicity-Sharpness Checks -/

section Examples

private noncomputable def a1TestPoly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

private noncomputable def a1BlowupChart : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 2]

example :
    zetaPoleIndex (2 : ℚ) 2 = 3 / 2 ∧
    IntervalIntegrable (fun u : ℝ ↦ u ^ ((2 : ℝ) - 2 * 1)) MeasureTheory.volume 0 1 ∧
    ¬ IntervalIntegrable (fun u : ℝ ↦ u ^ ((2 : ℝ) - 2 * zetaPoleIndex (2 : ℝ) 2))
      MeasureTheory.volume 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zetaPoleIndex_def]
    norm_num
  · refine intervalIntegrable_rpow_zeta_of_lt (h := 2) (k := 2) (s := 1) (by norm_num) ?_
    rw [zetaPoleIndex_def]
    norm_num
  · exact not_intervalIntegrable_rpow_zeta_of_ge (h := 2) (k := 2)
      (s := zetaPoleIndex (2 : ℝ) 2) (by norm_num) le_rfl

example :
    let U : Set (Fin 3 → ℚ) := {u | u 0 ^ 2 + u 1 ^ 2 + 1 ≠ 0}
    let k : Fin 3 → ℕ := ![0, 0, 2]
    let h : Fin 3 → ℕ := ![0, 0, 2]
    IsNormalCrossingsFactorization U a1TestPoly a1BlowupChart k h ∧
    ¬ IsNormalCrossingsFactorization U a1TestPoly a1BlowupChart ![0, 0, 1] h ∧
    ¬ IsNormalCrossingsFactorization U a1TestPoly a1BlowupChart k ![0, 0, 1] ∧
    ¬ IsNormalCrossingsFactorization U 0 a1BlowupChart k h := by
  intro U k h
  have hfac : IsNormalCrossingsFactorization U a1TestPoly a1BlowupChart k h := by
    refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1, 1,
      fun u hu ↦ by simpa [U] using hu, fun _ _ ↦ by simp, ?_, ?_⟩
    · simp only [a1TestPoly, a1BlowupChart, k, map_add, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.vecHead, Fin.prod_univ_three, Fin.isValue, pow_zero, one_mul]
      ring
    · rw [Matrix.det_fin_three]
      simp only [a1BlowupChart, h, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead,
        Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
        mul_one, Fin.prod_univ_three, pow_zero, one_mul]
      ring
  have hu : (![1, 1, 0] : Fin 3 → ℚ) ∈ U := by
    simp [U]
    norm_num
  have hui : (![1, 1, 0] : Fin 3 → ℚ) 2 = 0 := rfl
  have huj : ∀ j ≠ (2 : Fin 3), (![1, 1, 0] : Fin 3 → ℚ) j ≠ 0 := by
    intro j hj
    fin_cases j <;> simp_all
  refine ⟨hfac, ?_, ?_, ?_⟩
  · intro hfake
    have heq := hfac.eq_pullback_exp hfake hu hui huj
    simp [k] at heq
  · intro hfake
    have heq := hfac.eq_jac_exp hfake hu hui huj
    simp [h] at heq
  · intro hzero
    have hu1 : (fun _ : Fin 3 ↦ (1 : ℚ)) ∈ U := by
      simp [U]
      norm_num
    obtain ⟨i, _, hi⟩ := hzero.exists_coord_eq_zero_of_eval_eq_zero hu1 (by simp)
    exact one_ne_zero hi

end Examples

end PaperLib.AlgebraicGeometry
