module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.BezierProj

/-!
# Iterated Dyadic B-Spline Refinement and Multilevel Overlap Bounds

Constructs the iterated dyadic midpoint-bisection knot tower `(dyadicKnot, dyadicLastIndex)` over
simple open `(p + 1)`-clamped knot sequences, establishes exact span/basis count scaling and nested
dyadic span containment, develops univariate and multivariate multilevel two-scale refinement
matrices (`iterRefineCoeff`, `levelRefineCoeff`, `tensorLevelRefineCoeff`) with nonnegativity,
column-stochasticity, uniqueness, Chapman–Kolmogorov composition, support-containment vanishing,
strictly interior exact positivity characterization, and a quadratic clamped-boundary sharpness
counterexample, and proves open-support disjointness vanishing together with sharp multilevel
univariate overlap cardinality bounds (`interacting1DFinset`).

## Main declarations
- `PaperLib.BSpline.dyadicLastIndex`, `PaperLib.BSpline.two_mul_le_dyadicLastIndex`,
  `PaperLib.BSpline.numSpans_dyadicLastIndex`, `PaperLib.BSpline.numBasis_dyadicLastIndex`
- `PaperLib.BSpline.dyadicKnot'`, `PaperLib.BSpline.isSimpleOpenKnot_dyadicKnot'`,
  `PaperLib.BSpline.dyadicKnot_mul_two_pow`, `PaperLib.BSpline.dyadicKnot_span_subset_div_two`
- `PaperLib.BSpline.iterRefineCoeff`, `PaperLib.BSpline.levelRefineCoeff`,
  `PaperLib.BSpline.levelRefineCoeff_self`, `PaperLib.BSpline.basis_eq_sum_levelRefineCoeff`,
  `PaperLib.BSpline.levelRefineCoeff_nonneg`, `PaperLib.BSpline.sum_levelRefineCoeff_eq_one`,
  `PaperLib.BSpline.levelRefineCoeff_unique`, `PaperLib.BSpline.levelRefineCoeff_comp`,
  `PaperLib.BSpline.levelRefineCoeff_support_of_pos`,
  `PaperLib.BSpline.levelRefineCoeff_eq_zero_of_not_subset`,
  `PaperLib.BSpline.levelRefineCoeff_pos_iff_interior`,
  `PaperLib.BSpline.exists_clamped_boundary_levelRefineCoeff_zero`
- `PaperLib.BSpline.tensorLevelRefineCoeff`,
  `PaperLib.BSpline.tensorBasisOn_eq_sum_tensorLevelRefineCoeff`,
  `PaperLib.BSpline.tensorLevelRefineCoeff_nonneg`,
  `PaperLib.BSpline.tensorLevelRefineCoeff_support_of_pos`,
  `PaperLib.BSpline.tensorLevelRefineCoeff_eq_zero_of_not_subset`,
  `PaperLib.BSpline.tensorLevelRefineCoeff_pos_iff_interior`
- `PaperLib.BSpline.openSupp1D`, `PaperLib.BSpline.basis_eq_zero_on_Icc_of_disjoint_openSupp1D`,
  `PaperLib.BSpline.interacting1DFinset`, `PaperLib.BSpline.card_interacting1DFinset_le_of_le`,
  `PaperLib.BSpline.card_interacting1DFinset_le_of_gt`,
  `PaperLib.BSpline.card_interacting1DFinset_le_two_pow`
-/

public section

open Finset MeasureTheory BSpline
open scoped BigOperators

namespace PaperLib.BSpline

/-! ### 1. Iterated Dyadic Last-Index and Knot Sequence Tower -/

/-- Last knot index at dyadic refinement level `ℓ` starting from degree `p` and initial last knot
  index `m`. -/
@[expose] def dyadicLastIndex (p m : ℕ) : ℕ → ℕ
  | 0 => m
  | ℓ + 1 => dyadicLastIndex p m ℓ + numSpans p (dyadicLastIndex p m ℓ)

theorem dyadicLastIndex_def (p m ℓ : ℕ) :
    dyadicLastIndex p m ℓ = match ℓ with
      | 0 => m
      | ℓ + 1 => dyadicLastIndex p m ℓ + numSpans p (dyadicLastIndex p m ℓ) := by cases ℓ <;> rfl

@[simp, grind =] theorem dyadicLastIndex_zero (p m : ℕ) : dyadicLastIndex p m 0 = m := rfl

@[simp, grind =] theorem dyadicLastIndex_succ (p m ℓ : ℕ) :
    dyadicLastIndex p m (ℓ + 1) =
      dyadicLastIndex p m ℓ + numSpans p (dyadicLastIndex p m ℓ) := rfl

/-- Level-addition law `dyadicLastIndex p (dyadicLastIndex p m ℓ) s = dyadicLastIndex p m (ℓ +
  s)`. -/
theorem dyadicLastIndex_add (p m ℓ s : ℕ) :
    dyadicLastIndex p (dyadicLastIndex p m ℓ) s = dyadicLastIndex p m (ℓ + s) := by
  induction s with | zero => simp | succ _ ih => rw [← Nat.add_assoc]; simp [ih]

/-- Preservation of the clamped knot length bound `2 * (p + 1) ≤ dyadicLastIndex p m ℓ` across all
  refinement levels `ℓ`. -/
theorem two_mul_le_dyadicLastIndex {p m : ℕ} (hm : 2 * (p + 1) ≤ m) (ℓ : ℕ) :
    2 * (p + 1) ≤ dyadicLastIndex p m ℓ := by
  induction ℓ with | zero => exact hm | succ ℓ ih => rw [dyadicLastIndex_succ]; omega

/-- Exact doubling formula `numSpans p (dyadicLastIndex p m ℓ) = 2 ^ ℓ * numSpans p m` for the
  number of active knot spans at dyadic level `ℓ`. -/
theorem numSpans_dyadicLastIndex {p m : ℕ} (hm : 2 * (p + 1) ≤ m) (ℓ : ℕ) :
    numSpans p (dyadicLastIndex p m ℓ) = 2 ^ ℓ * numSpans p m := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hℓ := two_mul_le_dyadicLastIndex hm ℓ
    rw [dyadicLastIndex_succ, numSpans_def p (_ + _), numSpans_def p (dyadicLastIndex p m ℓ)]
    rw [numSpans_def] at ih
    rw [show dyadicLastIndex p m ℓ + (dyadicLastIndex p m ℓ - 2 * p - 1) - 2 * p - 1 =
      2 * (dyadicLastIndex p m ℓ - 2 * p - 1) by omega, ih, pow_succ', Nat.mul_assoc]

/-- Exact basis-count formula `numBasis p (dyadicLastIndex p m ℓ) = 2 ^ ℓ * numSpans p m + p` at
  dyadic level `ℓ`. -/
theorem numBasis_dyadicLastIndex {p m : ℕ} (hm : 2 * (p + 1) ≤ m) (ℓ : ℕ) :
    numBasis p (dyadicLastIndex p m ℓ) = 2 ^ ℓ * numSpans p m + p := by
  have hℓ := two_mul_le_dyadicLastIndex hm ℓ
  rw [← numSpans_dyadicLastIndex hm ℓ, numBasis_def, numSpans_def]; omega

/-- Iterated dyadic midpoint-bisection knot sequence at refinement level `ℓ`. -/
@[expose] noncomputable def dyadicKnot' (k : ℕ → ℝ) (p m : ℕ) : ℕ → ℕ → ℝ
  | 0 => k
  | ℓ + 1 => bisectKnot (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ)

theorem dyadicKnot_def (k : ℕ → ℝ) (p m ℓ : ℕ) :
    dyadicKnot' k p m ℓ = match ℓ with
      | 0 => k
      | ℓ + 1 => bisectKnot (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ) := by cases ℓ <;> rfl

@[simp, grind =] theorem dyadicKnot_zero' (k : ℕ → ℝ) (p m : ℕ) : dyadicKnot' k p m 0 = k := rfl

@[simp, grind =] theorem dyadicKnot_succ' (k : ℕ → ℝ) (p m ℓ : ℕ) :
    dyadicKnot' k p m (ℓ + 1) = bisectKnot (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ) := rfl

/-- Level-addition law for iterated dyadic knot sequences. -/
theorem dyadicKnot_add (k : ℕ → ℝ) (p m ℓ s : ℕ) :
    dyadicKnot' (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ) s = dyadicKnot' k p m (ℓ + s) := by
  induction s with
  | zero => simp
  | succ _ ih => rw [← Nat.add_assoc]; simp [ih, dyadicLastIndex_add]

section UnivariateTower

variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}

/-- Preservation of `IsSimpleOpenKnot` at every dyadic refinement level `ℓ`. -/
theorem isSimpleOpenKnot_dyadicKnot' (hk : IsSimpleOpenKnot k p m a b) (ℓ : ℕ) :
    IsSimpleOpenKnot (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ) a b := by
  induction ℓ with
  | zero => exact hk
  | succ ℓ ih =>
    rw [dyadicKnot_succ', dyadicLastIndex_succ, numSpans_def]
    exact isSimpleOpenKnot_bisectKnot ih

/-- Exact coarse-knot preservation `dyadicKnot k p m ℓ (p + 2 ^ ℓ * c) = k (p + c)` across `ℓ`
  levels of dyadic bisection. -/
theorem dyadicKnot_mul_two_pow (hm : 2 * (p + 1) ≤ m) {c : ℕ} (hc : c ≤ numSpans p m) (ℓ : ℕ) :
    dyadicKnot' k p m ℓ (p + 2 ^ ℓ * c) = k (p + c) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hmℓ := two_mul_le_dyadicLastIndex hm ℓ
    have hcℓ : 2 ^ ℓ * c ≤ numSpans p (dyadicLastIndex p m ℓ) := by
      rw [numSpans_dyadicLastIndex hm ℓ]
      exact Nat.mul_le_mul_left (2 ^ ℓ) hc
    rw [dyadicKnot_succ', pow_succ', Nat.mul_assoc, bisectKnot_even hmℓ hcℓ, ih]

/-- Closed dyadic span containment: every level-`(ℓ + 1)` active closed span is contained in its
  parent level-`ℓ` closed span at index `c / 2`. -/
theorem dyadicKnot_span_subset_div_two (hm : 2 * (p + 1) ≤ m) {ℓ c : ℕ}
    (hc : c < numSpans p (dyadicLastIndex p m (ℓ + 1))) :
    Set.Icc (dyadicKnot' k p m (ℓ + 1) (p + c)) (dyadicKnot' k p m (ℓ + 1) (p + c + 1)) ⊆
      Set.Icc (dyadicKnot' k p m ℓ (p + c / 2)) (dyadicKnot' k p m ℓ (p + c / 2 + 1)) := by
  have hmℓ := two_mul_le_dyadicLastIndex hm ℓ
  have hS : numSpans p (dyadicLastIndex p m (ℓ + 1)) =
      2 * numSpans p (dyadicLastIndex p m ℓ) := by
    rw [numSpans_dyadicLastIndex hm (ℓ + 1), numSpans_dyadicLastIndex hm ℓ, pow_succ',
      Nat.mul_assoc]
  let q := c / 2
  have hq : q < numSpans p (dyadicLastIndex p m ℓ) := by omega
  intro x hx
  rw [Set.mem_Icc] at hx ⊢
  by_cases hev : c % 2 = 0
  · have hc_eq : p + c = p + 2 * q := by omega
    have hc_succ : p + c + 1 = p + 2 * q + 1 := by omega
    rw [dyadicKnot_succ', hc_succ, hc_eq, bisectKnot_even hmℓ hq.le, bisectKnot_odd hq] at hx
    exact ⟨hx.1, by linarith⟩
  · have hc_eq : p + c = p + 2 * q + 1 := by omega
    have hc_succ : p + c + 1 = p + 2 * q + 2 := by omega
    rw [dyadicKnot_succ', hc_succ, hc_eq, bisectKnot_odd hq, bisectKnot_even_succ hmℓ hq] at hx
    exact ⟨by linarith, hx.2⟩

/-! ### 2. Univariate Multilevel Two-Scale Refinement -/

/-- Iterated `s`-step dyadic two-scale refinement coefficient starting from knot sequence `k`,
  degree `p`, and initial last knot index `m`. -/
@[expose] noncomputable def iterRefineCoeff (k : ℕ → ℝ) (p m : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, j, q => if j = q then 1 else 0
  | s + 1, j, q =>
      ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
        iterRefineCoeff k p m s j u *
          refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q

theorem iterRefineCoeff_def (k : ℕ → ℝ) (p m s j q : ℕ) :
    iterRefineCoeff k p m s j q = match s with
      | 0 => if j = q then 1 else 0
      | s + 1 =>
          ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
            iterRefineCoeff k p m s j u *
              refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q := by cases s <;> rfl

@[simp, grind =] theorem iterRefineCoeff_zero (k : ℕ → ℝ) (p m j q : ℕ) :
    iterRefineCoeff k p m 0 j q = if j = q then 1 else 0 := rfl

@[simp, grind =] theorem iterRefineCoeff_succ (k : ℕ → ℝ) (p m s j q : ℕ) :
    iterRefineCoeff k p m (s + 1) j q =
      ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
        iterRefineCoeff k p m s j u *
          refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q := rfl

/-- Multilevel two-scale refinement coefficient between dyadic levels `ℓ` and `ν`, expressing
  level-`ℓ` B-spline `j` in terms of level-`ν` B-splines `q`. -/
@[expose] noncomputable def levelRefineCoeff (k : ℕ → ℝ) (p m ℓ ν j q : ℕ) : ℝ :=
  iterRefineCoeff (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ) (ν - ℓ) j q

theorem levelRefineCoeff_def (k : ℕ → ℝ) (p m ℓ ν j q : ℕ) :
    levelRefineCoeff k p m ℓ ν j q =
      iterRefineCoeff (dyadicKnot' k p m ℓ) p (dyadicLastIndex p m ℓ) (ν - ℓ) j q := rfl

/-- Diagonal identity `levelRefineCoeff k p m ℓ ℓ j q = if j = q then 1 else 0`. -/
@[simp, grind =] theorem levelRefineCoeff_self (k : ℕ → ℝ) (p m ℓ j q : ℕ) :
    levelRefineCoeff k p m ℓ ℓ j q = if j = q then 1 else 0 := by
  rw [levelRefineCoeff_def, Nat.sub_self, iterRefineCoeff_zero]

private lemma iterRefineCoeff_nonneg (hk : IsSimpleOpenKnot k p m a b) (s j q : ℕ) :
    0 ≤ iterRefineCoeff k p m s j q := by
  induction s generalizing q with
  | zero => rw [iterRefineCoeff_zero]; split_ifs <;> norm_num
  | succ s ih =>
    rw [iterRefineCoeff_succ]
    refine Finset.sum_nonneg fun u hu ↦ mul_nonneg (ih u) ?_
    rw [Finset.mem_range, numBasis_def] at hu
    exact refineCoeff_nonneg (isSimpleOpenKnot_dyadicKnot' hk s) hu q

/-- Nonnegativity of all multilevel two-scale B-spline refinement coefficients. -/
theorem levelRefineCoeff_nonneg (hk : IsSimpleOpenKnot k p m a b) (ℓ ν j q : ℕ) :
    0 ≤ levelRefineCoeff k p m ℓ ν j q :=
  iterRefineCoeff_nonneg (isSimpleOpenKnot_dyadicKnot' hk ℓ) (ν - ℓ) j q

private lemma basis_eq_sum_iterRefineCoeff (hk : IsSimpleOpenKnot k p m a b) (s : ℕ)
    {j : ℕ} (hj : j < numBasis p m) (x : ℝ) :
    basis k p j x = ∑ q ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
      iterRefineCoeff k p m s j q * basis (dyadicKnot' k p m s) p q x := by
  induction s with
  | zero =>
    simp only [dyadicLastIndex_zero, iterRefineCoeff_zero, dyadicKnot_zero']
    rw [Finset.sum_eq_single j (fun q _ hq ↦ by simp [hq.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]
    simp
  | succ s ih =>
    rw [ih]
    have hks := isSimpleOpenKnot_dyadicKnot' hk s
    have hstep : ∀ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
        iterRefineCoeff k p m s j u * basis (dyadicKnot' k p m s) p u x =
          ∑ q ∈ Finset.range (numBasis p (dyadicLastIndex p m (s + 1))),
            (iterRefineCoeff k p m s j u *
              refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q) *
              basis (dyadicKnot' k p m (s + 1)) p q x := fun u hu ↦ by
      have hu_lt : u < dyadicLastIndex p m s - p - 1 := by
        rwa [Finset.mem_range, numBasis_def] at hu
      rw [basis_eq_sum_refineCoeff hks hu_lt x, Finset.mul_sum, dyadicLastIndex_succ,
        dyadicKnot_succ', numBasis_def, numSpans_def]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [iterRefineCoeff_succ, Finset.sum_mul]

/-- Multilevel two-scale expansion expressing a level-`ℓ` B-spline in the level-`ν` basis (`ℓ ≤
  ν`). -/
theorem basis_eq_sum_levelRefineCoeff (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j : ℕ}
    (hℓν : ℓ ≤ ν) (hj : j < numBasis p (dyadicLastIndex p m ℓ)) (x : ℝ) :
    basis (dyadicKnot' k p m ℓ) p j x =
      ∑ q ∈ Finset.range (numBasis p (dyadicLastIndex p m ν)),
        levelRefineCoeff k p m ℓ ν j q * basis (dyadicKnot' k p m ν) p q x := by
  have h := basis_eq_sum_iterRefineCoeff (isSimpleOpenKnot_dyadicKnot' hk ℓ) (ν - ℓ) hj x
  rw [dyadicLastIndex_add, dyadicKnot_add, Nat.add_sub_of_le hℓν] at h
  simpa only [levelRefineCoeff_def] using h

private lemma sum_iterRefineCoeff_eq_one (hk : IsSimpleOpenKnot k p m a b) (s : ℕ) {q : ℕ}
    (hq : q < numBasis p (dyadicLastIndex p m s)) :
    ∑ j ∈ Finset.range (numBasis p m), iterRefineCoeff k p m s j q = 1 := by
  induction s generalizing q with
  | zero =>
    simp only [dyadicLastIndex_zero] at hq; simp only [iterRefineCoeff_zero]
    rw [Finset.sum_eq_single q (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_range.mpr hq) h)]; simp
  | succ s ih =>
    simp_rw [iterRefineCoeff_succ]
    rw [Finset.sum_comm]
    have hq_lt : q < dyadicLastIndex p m s + (dyadicLastIndex p m s - 2 * p - 1) - p - 1 := by
      rwa [dyadicLastIndex_succ, numBasis_def, numSpans_def] at hq
    calc ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
            ∑ j ∈ Finset.range (numBasis p m),
              iterRefineCoeff k p m s j u *
                refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q
        = ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
            refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [← Finset.sum_mul, ih (Finset.mem_range.mp hu), one_mul]
      _ = 1 := by
          rw [numBasis_def]
          exact sum_refineCoeff_eq_one (isSimpleOpenKnot_dyadicKnot' hk s) hq_lt

/-- Column-stochasticity `∑ j, levelRefineCoeff k p m ℓ ν j q = 1` across dyadic levels `ℓ ≤ ν`. -/
theorem sum_levelRefineCoeff_eq_one (hk : IsSimpleOpenKnot k p m a b) {ℓ ν q : ℕ}
    (hℓν : ℓ ≤ ν) (hq : q < numBasis p (dyadicLastIndex p m ν)) :
    ∑ j ∈ Finset.range (numBasis p (dyadicLastIndex p m ℓ)),
      levelRefineCoeff k p m ℓ ν j q = 1 := by
  rw [show ν = ℓ + (ν - ℓ) by omega, ← dyadicLastIndex_add] at hq
  exact sum_iterRefineCoeff_eq_one (isSimpleOpenKnot_dyadicKnot' hk ℓ) (ν - ℓ) hq

/-- Uniqueness of the multilevel refinement coefficients on `(a, b)`. -/
theorem levelRefineCoeff_unique (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j : ℕ}
    (hℓν : ℓ ≤ ν) (hj : j < numBasis p (dyadicLastIndex p m ℓ)) (c : ℕ → ℝ)
    (heq : ∀ x ∈ Set.Ioo a b, basis (dyadicKnot' k p m ℓ) p j x =
      ∑ q ∈ Finset.range (numBasis p (dyadicLastIndex p m ν)),
        c q * basis (dyadicKnot' k p m ν) p q x) :
    ∀ q < numBasis p (dyadicLastIndex p m ν), c q = levelRefineCoeff k p m ℓ ν j q := by
  intro q hq; rw [numBasis_def] at hq
  refine sub_eq_zero.mp (eq_zero_of_sum_basis_eq_zero_on_Ioo (isSimpleOpenKnot_dyadicKnot' hk ν)
    (c := fun r ↦ c r - levelRefineCoeff k p m ℓ ν j r) (fun x hx ↦ ?_) q hq)
  rw [← numBasis_def]; simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [← heq x hx, ← basis_eq_sum_levelRefineCoeff hk hℓν hj x, sub_self]

/-- Chapman–Kolmogorov composition identity for multilevel refinement coefficients across
  `ℓ ≤ μ ≤ ν`. -/
theorem levelRefineCoeff_comp (hk : IsSimpleOpenKnot k p m a b) {ℓ μ ν j q : ℕ}
    (hℓμ : ℓ ≤ μ) (hμν : μ ≤ ν) (hj : j < numBasis p (dyadicLastIndex p m ℓ))
    (hq : q < numBasis p (dyadicLastIndex p m ν)) :
    levelRefineCoeff k p m ℓ ν j q =
      ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m μ)),
        levelRefineCoeff k p m ℓ μ j u * levelRefineCoeff k p m μ ν u q := by
  symm
  refine levelRefineCoeff_unique hk (hℓμ.trans hμν) hj
    (fun r ↦ ∑ u ∈ Finset.range (numBasis p (dyadicLastIndex p m μ)),
      levelRefineCoeff k p m ℓ μ j u * levelRefineCoeff k p m μ ν u r)
    (fun x _ ↦ ?_) q hq
  rw [basis_eq_sum_levelRefineCoeff hk hℓμ hj x]
  have hsub : ∀ u ∈ Finset.range (numBasis p (dyadicLastIndex p m μ)),
      levelRefineCoeff k p m ℓ μ j u * basis (dyadicKnot' k p m μ) p u x =
        ∑ r ∈ Finset.range (numBasis p (dyadicLastIndex p m ν)),
          (levelRefineCoeff k p m ℓ μ j u * levelRefineCoeff k p m μ ν u r) *
            basis (dyadicKnot' k p m ν) p r x := fun u hu ↦ by
    rw [basis_eq_sum_levelRefineCoeff hk hμν (Finset.mem_range.mp hu) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm

private lemma iterRefineCoeff_support_of_pos (hk : IsSimpleOpenKnot k p m a b) (s : ℕ) {j q : ℕ}
    (hq : q < numBasis p (dyadicLastIndex p m s))
    (hpos : 0 < iterRefineCoeff k p m s j q) :
    k j ≤ dyadicKnot' k p m s q ∧ dyadicKnot' k p m s (q + p + 1) ≤ k (j + p + 1) := by
  induction s generalizing q with
  | zero =>
    rw [iterRefineCoeff_zero] at hpos
    split_ifs at hpos with h
    · subst h; exact ⟨le_rfl, le_rfl⟩
    · exact absurd hpos (lt_irrefl 0)
  | succ s ih =>
    have hks := isSimpleOpenKnot_dyadicKnot' hk s
    have hnn : ∀ u ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
        0 ≤ iterRefineCoeff k p m s j u *
          refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q := fun u hu ↦
      mul_nonneg (iterRefineCoeff_nonneg hk s j u) (refineCoeff_nonneg hks
        (by rwa [Finset.mem_range, numBasis_def] at hu) q)
    rw [iterRefineCoeff_succ, Finset.sum_pos_iff_of_nonneg hnn] at hpos
    obtain ⟨u, hu, hu_pos⟩ := hpos
    have hu_lt := Finset.mem_range.mp hu
    have hu_lt' : u < dyadicLastIndex p m s - p - 1 := by rwa [numBasis_def] at hu_lt
    have hq_lt' : q < dyadicLastIndex p m s + (dyadicLastIndex p m s - 2 * p - 1) - p - 1 := by
      rwa [dyadicLastIndex_succ, numBasis_def, numSpans_def] at hq
    have h1 : 0 < iterRefineCoeff k p m s j u :=
      (iterRefineCoeff_nonneg hk s j u).eq_or_lt.resolve_left fun h0 ↦ by
        rw [← h0, zero_mul] at hu_pos; exact lt_irrefl 0 hu_pos
    have h2 : 0 < refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q :=
      (refineCoeff_nonneg hks hu_lt' q).eq_or_lt.resolve_left fun h0 ↦ by
        rw [← h0, mul_zero] at hu_pos; exact lt_irrefl 0 hu_pos
    obtain ⟨hs1, hs2⟩ := ih hu_lt h1
    obtain ⟨ht1, ht2⟩ := refineCoeff_support_of_pos hks hu_lt' hq_lt' h2
    exact ⟨hs1.trans ht1, ht2.trans hs2⟩

/-- Coarse-to-fine knot support bounds whenever `0 < levelRefineCoeff k p m ℓ ν j q`. -/
theorem levelRefineCoeff_support_of_pos (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j q : ℕ}
    (hℓν : ℓ ≤ ν) (hq : q < numBasis p (dyadicLastIndex p m ν))
    (hpos : 0 < levelRefineCoeff k p m ℓ ν j q) :
    dyadicKnot' k p m ℓ j ≤ dyadicKnot' k p m ν q ∧
      dyadicKnot' k p m ν (q + p + 1) ≤ dyadicKnot' k p m ℓ (j + p + 1) := by
  have hq' : q < numBasis p (dyadicLastIndex p (dyadicLastIndex p m ℓ) (ν - ℓ)) := by
    rwa [dyadicLastIndex_add, Nat.add_sub_of_le hℓν]
  have h := iterRefineCoeff_support_of_pos (isSimpleOpenKnot_dyadicKnot' hk ℓ) (ν - ℓ) hq' hpos
  rwa [dyadicKnot_add, Nat.add_sub_of_le hℓν] at h

/-- Coarse-to-fine open support containment whenever `0 < levelRefineCoeff k p m ℓ ν j q`. -/
theorem levelRefineCoeff_Ioo_subset_of_pos (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j q : ℕ}
    (hℓν : ℓ ≤ ν) (hq : q < numBasis p (dyadicLastIndex p m ν))
    (hpos : 0 < levelRefineCoeff k p m ℓ ν j q) :
    Set.Ioo (dyadicKnot' k p m ν q) (dyadicKnot' k p m ν (q + p + 1)) ⊆
      Set.Ioo (dyadicKnot' k p m ℓ j) (dyadicKnot' k p m ℓ (j + p + 1)) :=
  let ⟨hL, hR⟩ := levelRefineCoeff_support_of_pos hk hℓν hq hpos
  fun _ hx ↦ ⟨hL.trans_lt hx.1, hx.2.trans_le hR⟩

/-- Coarse-to-fine closed support containment whenever `0 < levelRefineCoeff k p m ℓ ν j q`. -/
theorem levelRefineCoeff_Icc_subset_of_pos (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j q : ℕ}
    (hℓν : ℓ ≤ ν) (hq : q < numBasis p (dyadicLastIndex p m ν))
    (hpos : 0 < levelRefineCoeff k p m ℓ ν j q) :
    Set.Icc (dyadicKnot' k p m ν q) (dyadicKnot' k p m ν (q + p + 1)) ⊆
      Set.Icc (dyadicKnot' k p m ℓ j) (dyadicKnot' k p m ℓ (j + p + 1)) :=
  let ⟨hL, hR⟩ := levelRefineCoeff_support_of_pos hk hℓν hq hpos
  fun _ hx ↦ ⟨hL.trans hx.1, hx.2.trans hR⟩

/-- Vanishing `levelRefineCoeff k p m ℓ ν j q = 0` whenever the fine open support interval is not
  contained in the coarse open support interval. -/
theorem levelRefineCoeff_eq_zero_of_not_subset (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j q : ℕ}
    (hℓν : ℓ ≤ ν) (hq : q < numBasis p (dyadicLastIndex p m ν))
    (hnot : ¬ (Set.Ioo (dyadicKnot' k p m ν q) (dyadicKnot' k p m ν (q + p + 1)) ⊆
      Set.Ioo (dyadicKnot' k p m ℓ j) (dyadicKnot' k p m ℓ (j + p + 1)))) :
    levelRefineCoeff k p m ℓ ν j q = 0 :=
  (levelRefineCoeff_nonneg hk ℓ ν j q).eq_or_lt.elim Eq.symm fun hpos ↦
    absurd (levelRefineCoeff_Ioo_subset_of_pos hk hℓν hq hpos) hnot

private lemma iterRefineCoeff_pos_of_index_bounds (hk : IsSimpleOpenKnot k p m a b) (s : ℕ)
    {j q : ℕ} (hlo_j : p < j) (hhi_j : j + p + 1 < m - p - 1)
    (hq_lo : p + 2 ^ s * (j - p) ≤ q) (hq_hi : q + p + 1 ≤ p + 2 ^ s * (j + 1)) :
    0 < iterRefineCoeff k p m s j q := by
  have hm := hk.two_mul_le
  induction s generalizing q with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at hq_lo hq_hi
    rw [iterRefineCoeff_zero, ite_eq_left (by omega : j = q)]; exact zero_lt_one
  | succ s ih =>
    have hks := isSimpleOpenKnot_dyadicKnot' hk s
    have hS0 : j + 1 < numSpans p m := by rw [numSpans_def]; omega
    have hSs := numSpans_dyadicLastIndex hm s
    have hpow_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    let A := 2 ^ s * (j - p); let B := 2 ^ s * (j + 1)
    have hBA : A + (p + 1) ≤ B := by
      have hadd : A + 2 ^ s * (p + 1) = B := by
        dsimp only [A, B]; rw [← Nat.mul_add, show j - p + (p + 1) = j + 1 by omega]
      have := Nat.le_mul_of_pos_left (p + 1) hpow_pos; omega
    let e := q - p
    have he_lo : 2 * A ≤ e := by
      have : 2 ^ (s + 1) * (j - p) = 2 * A := by rw [pow_succ', Nat.mul_assoc]
      omega
    have he_hi : e + p + 1 ≤ 2 * B := by
      have : 2 ^ (s + 1) * (j + 1) = 2 * B := by rw [pow_succ', Nat.mul_assoc]
      omega
    let d := min (e / 2) (B - p - 1); let u := p + d
    have hd_lo : A ≤ d := le_min (by omega) (by omega)
    have hd_hi : d + p + 1 ≤ B := by omega
    have hB_lt : B < 2 ^ s * numSpans p m := Nat.mul_lt_mul_of_pos_left hS0 hpow_pos
    have hu_lt_spans : u + 1 < numSpans p (dyadicLastIndex p m s) := by rw [hSs]; omega
    have hu_nb : u < numBasis p (dyadicLastIndex p m s) := by
      rw [numSpans_def] at hu_lt_spans; rw [numBasis_def]; omega
    have hq_nb : q < dyadicLastIndex p m s + (dyadicLastIndex p m s - 2 * p - 1) - p - 1 := by
      rw [← hSs, numSpans_def] at hB_lt; omega
    have hstep_pos : 0 < refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) u q := by
      rw [refineCoeff_pos_iff_index hks (by rwa [numBasis_def] at hu_nb) hq_nb,
        show min (dyadicLastIndex p m s - 2 * p - 1) (u + 1) = u + 1 by
          rw [← numSpans_def]; omega]
      refine ⟨by omega, ?_⟩
      by_cases hmin_d : e / 2 ≤ B - p - 1
      · have : d = e / 2 := min_eq_left hmin_d; omega
      · have : d = B - p - 1 := min_eq_right (by omega); omega
    have hnn : ∀ v ∈ Finset.range (numBasis p (dyadicLastIndex p m s)),
        0 ≤ iterRefineCoeff k p m s j v *
          refineCoeff (dyadicKnot' k p m s) p (dyadicLastIndex p m s) v q := fun v hv ↦
      mul_nonneg (iterRefineCoeff_nonneg hk s j v)
        (refineCoeff_nonneg hks (by rwa [Finset.mem_range, numBasis_def] at hv) q)
    rw [iterRefineCoeff_succ, Finset.sum_pos_iff_of_nonneg hnn]
    exact ⟨u, Finset.mem_range.mpr hu_nb, mul_pos (ih (by omega) (by omega)) hstep_pos⟩

/-- Exact characterization of `0 < levelRefineCoeff k p m ℓ ν j q` by fine-in-coarse knot support
  containment for strictly interior level-`ℓ` indices (`p < j` and
  `j + p + 1 < dyadicLastIndex p m ℓ - p - 1`). -/
theorem levelRefineCoeff_pos_iff_interior (hk : IsSimpleOpenKnot k p m a b) {ℓ ν j q : ℕ}
    (hℓν : ℓ ≤ ν) (hlo_j : p < j) (hhi_j : j + p + 1 < dyadicLastIndex p m ℓ - p - 1)
    (hq : q < numBasis p (dyadicLastIndex p m ν)) :
    0 < levelRefineCoeff k p m ℓ ν j q ↔
      dyadicKnot' k p m ℓ j ≤ dyadicKnot' k p m ν q ∧
        dyadicKnot' k p m ν (q + p + 1) ≤ dyadicKnot' k p m ℓ (j + p + 1) := by
  refine ⟨levelRefineCoeff_support_of_pos hk hℓν hq, fun ⟨hL, hR⟩ ↦ ?_⟩
  let s := ν - ℓ
  have hkℓ := isSimpleOpenKnot_dyadicKnot' hk ℓ
  have hkν := isSimpleOpenKnot_dyadicKnot' hk ν
  have hmℓ := hkℓ.two_mul_le
  have hSℓ : j + 1 < numSpans p (dyadicLastIndex p m ℓ) := by rw [numSpans_def]; omega
  have hSν_eq : numSpans p (dyadicLastIndex p m ν) =
      2 ^ s * numSpans p (dyadicLastIndex p m ℓ) := by
    rw [show ν = ℓ + s by omega, ← dyadicLastIndex_add]
    exact numSpans_dyadicLastIndex hmℓ s
  have hpow_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hkj_L : dyadicKnot' k p m ℓ j = dyadicKnot' k p m ν (p + 2 ^ s * (j - p)) := by
    rw [show ν = ℓ + s by omega, ← dyadicKnot_add,
      dyadicKnot_mul_two_pow hmℓ (by omega : j - p ≤ numSpans p (dyadicLastIndex p m ℓ)) s,
      show p + (j - p) = j by omega]
  have hkj_R : dyadicKnot' k p m ℓ (j + p + 1) = dyadicKnot' k p m ν (p + 2 ^ s * (j + 1)) := by
    rw [show ν = ℓ + s by omega, ← dyadicKnot_add,
      dyadicKnot_mul_two_pow hmℓ hSℓ.le s, show p + (j + 1) = j + p + 1 by omega]
  have h_top_ν : p + 2 ^ s * (j + 1) < dyadicLastIndex p m ν - p - 1 := by
    have : 2 ^ s * (j + 1) < numSpans p (dyadicLastIndex p m ν) := by
      rw [hSν_eq]; exact Nat.mul_lt_mul_of_pos_left hSℓ hpow_pos
    rw [numSpans_def] at this; omega
  have h_le_LR : 2 ^ s * (j - p) ≤ 2 ^ s * (j + 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
  have h1_pos : 1 ≤ 2 ^ s * (j - p) := Nat.mul_pos hpow_pos (by omega)
  have hq_lo : p + 2 ^ s * (j - p) ≤ q := by
    by_contra hlt; push Not at hlt; rw [hkj_L] at hL
    rcases le_or_gt q p with hqp | hqp
    · linarith [hkν.left_clamped hqp, hkν.left_clamped le_rfl,
        hkν.strictMonoOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
          (by omega : p < p + 2 ^ s * (j - p))]
    · linarith [hkν.strictMonoOn ⟨hqp.le, by omega⟩ ⟨by omega, by omega⟩ hlt]
  have hq_hi : q + p + 1 ≤ p + 2 ^ s * (j + 1) := by
    by_contra hgt; push Not at hgt; rw [hkj_R] at hR
    rcases le_or_gt (q + p + 1) (dyadicLastIndex p m ν - p - 1) with hqb | hqb
    · linarith [hkν.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, hqb⟩ hgt]
    · linarith [hkν.right_clamped hqb.le, hkν.right_clamped le_rfl,
        hkν.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ h_top_ν]
  exact iterRefineCoeff_pos_of_index_bounds hkℓ s hlo_j hhi_j hq_lo hq_hi

end UnivariateTower

/-- Concrete quadratic (`p = 2`) clamped-boundary counterexample on `[0, 1]` (`k =
  clampedUniformKnot 3 2 0 1`, `m = 7`, `ℓ = 0`, `ν = 1`, `j = 2`, `q = 1`) where open, closed, and
  set-theoretic function supports all nest strictly inside the coarse support, yet
  `levelRefineCoeff k 2 7 0 1 2 1 = 0`. -/
theorem exists_clamped_boundary_levelRefineCoeff_zero :
    let k : ℕ → ℝ := clampedUniformKnot 3 2 0 1
    IsSimpleOpenKnot k 2 7 0 1 ∧
      Set.Ioo (dyadicKnot' k 2 7 1 1) (dyadicKnot' k 2 7 1 4) ⊆ Set.Ioo (k 2) (k 5) ∧
      Set.Icc (dyadicKnot' k 2 7 1 1) (dyadicKnot' k 2 7 1 4) ⊆ Set.Icc (k 2) (k 5) ∧
      Function.support (basis (dyadicKnot' k 2 7 1) 2 1) ⊆ Function.support (basis k 2 2) ∧
      levelRefineCoeff k 2 7 0 1 2 1 = 0 := by
  intro k
  have hk : IsSimpleOpenKnot k 2 7 0 1 := by
    rw [isSimpleOpenKnot_iff]
    refine ⟨by decide, zero_lt_one, monotone_clampedUniformKnot 3 2 zero_le_one,
      fun j hj ↦ clampedUniformKnot_of_le 3 2 0 1 hj, ?_,
      fun j hj ↦ clampedUniformKnot_of_ge (by decide) 0 1 hj⟩
    intro i hi j hj hij
    rw [Set.mem_Icc] at hi hj
    have hcases (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ 4) : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;>
      rcases hcases j hj.1 hj.2 with rfl | rfl | rfl <;>
      first | omega | (norm_num [k, clampedUniformKnot_def])
  have hk1 : IsSimpleOpenKnot (dyadicKnot' k 2 7 1) 2 (dyadicLastIndex 2 7 1) 0 1 :=
    isSimpleOpenKnot_dyadicKnot' hk 1
  have hk2 : k 2 = 0 := clampedUniformKnot_of_le 3 2 0 1 le_rfl
  have hk3 : k 3 = 1 / 2 := by norm_num [k, clampedUniformKnot_def]
  have hk5 : k 5 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk1_1 : dyadicKnot' k 2 7 1 1 = 0 := hk1.left_clamped (by decide)
  have hk1_2 : dyadicKnot' k 2 7 1 2 = 0 := hk1.left_clamped le_rfl
  have hk1_3 : dyadicKnot' k 2 7 1 3 = 1 / 4 := by
    have h := bisectKnot_odd (k := k) (p := 2) (m := 7) (c := 0) (by rw [numSpans_def]; decide)
    rw [dyadicKnot_succ', dyadicKnot_zero', dyadicLastIndex_zero]
    rw [hk2, hk3] at h
    linarith
  have hk1_4 : dyadicKnot' k 2 7 1 4 = 1 / 2 := by
    simpa [hk3] using dyadicKnot_mul_two_pow (k := k) (p := 2) (m := 7) (c := 1) (by decide)
      (by rw [numSpans_def]; decide) 1
  have hb0 : basis (dyadicKnot' k 2 7 1) 2 1 0 = 0 := by
    have hb12 : basis (dyadicKnot' k 2 7 1) 1 2 0 = 0 := by
      have hb03 : basis (dyadicKnot' k 2 7 1) 0 3 0 = 0 := by
        rw [basis_zero_apply, hk1_3]; norm_num
      rw [basis_succ_apply, hk1_2, sub_self, zero_div, zero_mul, ite_self, zero_add, hb03,
        mul_zero, ite_self]
    rw [basis_succ_apply, hk1_1, sub_self, zero_div, zero_mul, ite_self, zero_add, hb12,
      mul_zero, ite_self]
  have hIoo : Set.Ioo (dyadicKnot' k 2 7 1 1) (dyadicKnot' k 2 7 1 4) ⊆ Set.Ioo (k 2) (k 5) := by
    rw [hk1_1, hk1_4, hk2, hk5]
    exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hIcc : Set.Icc (dyadicKnot' k 2 7 1 1) (dyadicKnot' k 2 7 1 4) ⊆ Set.Icc (k 2) (k 5) := by
    rw [hk1_1, hk1_4, hk2, hk5]
    exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hsupp : Function.support (basis (dyadicKnot' k 2 7 1) 2 1) ⊆
      Function.support (basis k 2 2) := by
    intro x hx
    rw [Function.mem_support] at hx ⊢
    have hmem := mem_Ico_of_basis_ne_zero hk1.monotone hx
    have hx_ne : x ≠ 0 := fun h0 ↦ hx (h0 ▸ hb0)
    have hx_Ioo : x ∈ Set.Ioo (k 2) (k 5) :=
      hIoo ⟨lt_of_le_of_ne hmem.1 (by rw [hk1_1]; exact hx_ne.symm), hmem.2⟩
    exact (basis_pos_on_Ioo hk hx_Ioo).ne'
  have hzero : levelRefineCoeff k 2 7 0 1 2 1 = 0 := by
    simp only [levelRefineCoeff_def, Nat.sub_zero, iterRefineCoeff_succ, dyadicLastIndex_zero,
      dyadicKnot_zero', iterRefineCoeff_zero]
    have hN : numBasis 2 7 = 4 := by rw [numBasis_def]
    rw [hN, Finset.sum_eq_single 2 (fun u _ hu ↦ by simp [hu.symm]) (by decide), ite_eq_left rfl,
      one_mul]
    have hnn : 0 ≤ refineCoeff k 2 7 2 1 := refineCoeff_nonneg hk (by decide) 1
    have hnot_pos : ¬ (0 < refineCoeff k 2 7 2 1) := by
      rw [refineCoeff_pos_iff_index hk (by decide) (by decide)]
      decide
    linarith
  exact ⟨hk, hIoo, hIcc, hsupp, hzero⟩

/-! ### 3. Multivariate Multilevel Two-Scale Refinement -/

section MultivariateTower

variable {d : ℕ} {k : Fin d → ℕ → ℝ} {p : ℕ} {m : Fin d → ℕ} {a b : Fin d → ℝ}

/-- Multivariate multilevel two-scale refinement coefficient across dyadic levels `ℓ` and `ν`. -/
@[expose] noncomputable def tensorLevelRefineCoeff (k : Fin d → ℕ → ℝ) (p : ℕ) (m : Fin d → ℕ)
    (ℓ ν : ℕ) (j q : Fin d → ℕ) : ℝ :=
  ∏ c : Fin d, levelRefineCoeff (k c) p (m c) ℓ ν (j c) (q c)

theorem tensorLevelRefineCoeff_def (k : Fin d → ℕ → ℝ) (p : ℕ) (m : Fin d → ℕ) (ℓ ν : ℕ)
    (j q : Fin d → ℕ) :
    tensorLevelRefineCoeff k p m ℓ ν j q =
      ∏ c : Fin d, levelRefineCoeff (k c) p (m c) ℓ ν (j c) (q c) := rfl

@[simp, grind =]
theorem tensorLevelRefineCoeff_self (k : Fin d → ℕ → ℝ) (p : ℕ) (m : Fin d → ℕ) (ℓ : ℕ)
    (j q : Fin d → ℕ) :
    tensorLevelRefineCoeff k p m ℓ ℓ j q = if j = q then 1 else 0 := by
  rw [tensorLevelRefineCoeff_def]
  by_cases hjq : j = q
  · subst hjq; simp
  · rw [ite_eq_right hjq]
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hjq
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

/-- Nonnegativity of multivariate multilevel two-scale refinement coefficients. -/
theorem tensorLevelRefineCoeff_nonneg
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) (ℓ ν : ℕ) (j q : Fin d → ℕ) :
    0 ≤ tensorLevelRefineCoeff k p m ℓ ν j q :=
  Finset.prod_nonneg fun c _ ↦ levelRefineCoeff_nonneg (hk c) ℓ ν (j c) (q c)

/-- Coordinatewise positivity equivalence for `tensorLevelRefineCoeff`. -/
theorem tensorLevelRefineCoeff_pos_iff
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) (ℓ ν : ℕ) (j q : Fin d → ℕ) :
    0 < tensorLevelRefineCoeff k p m ℓ ν j q ↔
      ∀ c, 0 < levelRefineCoeff (k c) p (m c) ℓ ν (j c) (q c) := by
  refine ⟨fun hpos c ↦ (levelRefineCoeff_nonneg (hk c) ℓ ν (j c) (q c)).eq_or_lt.resolve_left
    fun h0 ↦ ?_, fun h ↦ Finset.prod_pos fun c _ ↦ h c⟩
  rw [tensorLevelRefineCoeff_def, Finset.prod_eq_zero (Finset.mem_univ c) h0.symm] at hpos
  exact lt_irrefl 0 hpos

/-- Multivariate multilevel two-scale expansion expressing a level-`ℓ` tensor-product B-spline in
  terms of the level-`ν` tensor-product B-spline basis (`ℓ ≤ ν`). -/
theorem tensorBasisOn_eq_sum_tensorLevelRefineCoeff
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) {ℓ ν : ℕ} (hℓν : ℓ ≤ ν)
    {j : Fin d → ℕ} (hj : ∀ c, j c < numBasis p (dyadicLastIndex p (m c) ℓ))
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorBasisOn (fun c ↦ dyadicKnot' (k c) p (m c) ℓ) (fun _ ↦ p) j x =
      ∑ q : TensorIndex (fun _ ↦ p) (fun c ↦ dyadicLastIndex p (m c) ν),
        tensorLevelRefineCoeff k p m ℓ ν j (fun c ↦ (q c).val) *
          tensorBasisOn (fun c ↦ dyadicKnot' (k c) p (m c) ν) (fun _ ↦ p)
            (fun c ↦ (q c).val) x := by
  calc tensorBasisOn (fun c ↦ dyadicKnot' (k c) p (m c) ℓ) (fun _ ↦ p) j x
      = ∏ c : Fin d, ∑ q : Fin (numBasis p (dyadicLastIndex p (m c) ν)),
          levelRefineCoeff (k c) p (m c) ℓ ν (j c) q.val *
            basis (dyadicKnot' (k c) p (m c) ν) p q.val (x c) := by
        rw [tensorBasisOn_apply]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [basis_eq_sum_levelRefineCoeff (hk c) hℓν (hj c) (x c),
          ← Fin.sum_univ_eq_sum_range (fun q ↦ levelRefineCoeff (k c) p (m c) ℓ ν (j c) q *
            basis (dyadicKnot' (k c) p (m c) ν) p q (x c))]
    _ = ∑ q : TensorIndex (fun _ ↦ p) (fun c ↦ dyadicLastIndex p (m c) ν),
          ∏ c : Fin d, (levelRefineCoeff (k c) p (m c) ℓ ν (j c) (q c).val *
            basis (dyadicKnot' (k c) p (m c) ν) p (q c).val (x c)) := Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.prod_mul_distrib, tensorLevelRefineCoeff_def, tensorBasisOn_apply]

/-- Coordinatewise coarse-to-fine knot bounds whenever `0 < tensorLevelRefineCoeff`. -/
theorem tensorLevelRefineCoeff_support_of_pos
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) {ℓ ν : ℕ} (hℓν : ℓ ≤ ν)
    {j q : Fin d → ℕ} (hq : ∀ c, q c < numBasis p (dyadicLastIndex p (m c) ν))
    (hpos : 0 < tensorLevelRefineCoeff k p m ℓ ν j q) :
    ∀ c, dyadicKnot' (k c) p (m c) ℓ (j c) ≤ dyadicKnot' (k c) p (m c) ν (q c) ∧
      dyadicKnot' (k c) p (m c) ν (q c + p + 1) ≤ dyadicKnot' (k c) p (m c) ℓ (j c + p + 1) :=
  fun c ↦ levelRefineCoeff_support_of_pos (hk c) hℓν (hq c)
    ((tensorLevelRefineCoeff_pos_iff hk ℓ ν j q).mp hpos c)

/-- Open-box support containment whenever `0 < tensorLevelRefineCoeff`. -/
theorem tensorLevelRefineCoeff_openBox_subset_of_pos
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) {ℓ ν : ℕ} (hℓν : ℓ ≤ ν)
    {j q : Fin d → ℕ} (hq : ∀ c, q c < numBasis p (dyadicLastIndex p (m c) ν))
    (hpos : 0 < tensorLevelRefineCoeff k p m ℓ ν j q) :
    openBox (fun c ↦ dyadicKnot' (k c) p (m c) ν (q c))
        (fun c ↦ dyadicKnot' (k c) p (m c) ν (q c + p + 1)) ⊆
      openBox (fun c ↦ dyadicKnot' (k c) p (m c) ℓ (j c))
        (fun c ↦ dyadicKnot' (k c) p (m c) ℓ (j c + p + 1)) :=
  let hsupp := tensorLevelRefineCoeff_support_of_pos hk hℓν hq hpos
  fun _ hx c ↦ ⟨(hsupp c).1.trans_lt (hx c).1, (hx c).2.trans_le (hsupp c).2⟩

/-- Vanishing `tensorLevelRefineCoeff k p m ℓ ν j q = 0` whenever the fine open support box is not
  contained in the coarse open support box. -/
theorem tensorLevelRefineCoeff_eq_zero_of_not_subset
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) {ℓ ν : ℕ} (hℓν : ℓ ≤ ν)
    {j q : Fin d → ℕ} (hq : ∀ c, q c < numBasis p (dyadicLastIndex p (m c) ν))
    (hnot : ¬ (openBox (fun c ↦ dyadicKnot' (k c) p (m c) ν (q c))
        (fun c ↦ dyadicKnot' (k c) p (m c) ν (q c + p + 1)) ⊆
      openBox (fun c ↦ dyadicKnot' (k c) p (m c) ℓ (j c))
        (fun c ↦ dyadicKnot' (k c) p (m c) ℓ (j c + p + 1)))) :
    tensorLevelRefineCoeff k p m ℓ ν j q = 0 :=
  (tensorLevelRefineCoeff_nonneg hk ℓ ν j q).eq_or_lt.elim Eq.symm fun hpos ↦
    absurd (tensorLevelRefineCoeff_openBox_subset_of_pos hk hℓν hq hpos) hnot

/-- Exact positivity characterization of `tensorLevelRefineCoeff` for strictly interior level-`ℓ`
  multi-indices (`∀ c, p < j c` and `∀ c, j c + p + 1 < dyadicLastIndex p (m c) ℓ - p - 1`). -/
theorem tensorLevelRefineCoeff_pos_iff_interior
    (hk : ∀ c, IsSimpleOpenKnot (k c) p (m c) (a c) (b c)) {ℓ ν : ℕ} (hℓν : ℓ ≤ ν)
    {j q : Fin d → ℕ} (hlo_j : ∀ c, p < j c)
    (hhi_j : ∀ c, j c + p + 1 < dyadicLastIndex p (m c) ℓ - p - 1)
    (hq : ∀ c, q c < numBasis p (dyadicLastIndex p (m c) ν)) :
    0 < tensorLevelRefineCoeff k p m ℓ ν j q ↔
      ∀ c, dyadicKnot' (k c) p (m c) ℓ (j c) ≤ dyadicKnot' (k c) p (m c) ν (q c) ∧
        dyadicKnot' (k c) p (m c) ν (q c + p + 1) ≤
          dyadicKnot' (k c) p (m c) ℓ (j c + p + 1) := by
  rw [tensorLevelRefineCoeff_pos_iff hk]
  exact forall_congr' fun c ↦
    levelRefineCoeff_pos_iff_interior (hk c) hℓν (hlo_j c) (hhi_j c) (hq c)

end MultivariateTower

/-! ### 4. Univariate Open-Support Disjointness and Dyadic Overlap Cardinality Bounds -/

/-- Open univariate support interval `(k j, k (j + p + 1))` of the degree-`p` B-spline at index
  `j`. -/
@[expose] def openSupp1D (k : ℕ → ℝ) (p j : ℕ) : Set ℝ := Set.Ioo (k j) (k (j + p + 1))

theorem openSupp1D_def (k : ℕ → ℝ) (p j : ℕ) :
    openSupp1D k p j = Set.Ioo (k j) (k (j + p + 1)) := rfl

@[simp, grind =] theorem mem_openSupp1D {k : ℕ → ℝ} {p j : ℕ} {x : ℝ} :
    x ∈ openSupp1D k p j ↔ k j < x ∧ x < k (j + p + 1) := Iff.rfl

private lemma basis_eq_zero_at_simple_interior_left {k : ℕ → ℝ} {p m j : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) (hp : 1 ≤ p) (hj : p < j) (hj_lt : j < m - p - 1) :
    basis k p j (k j) = 0 := by
  have hm := hk.two_mul_le
  have hlt : k j < k (j + 1) :=
    hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [basis_succ_apply, sub_self, zero_div, zero_mul, ite_self, zero_add,
    basis_eq_zero_of_lt hk.monotone hlt, mul_zero, ite_self]

/-- Disjoint open univariate supports imply pointwise vanishing of `basis k₂ p i₂` across the
  entire closed support `[k₁ i₁, k₁ (i₁ + p + 1)]` and vanishing of the `L^2` inner-product
  integral over `[a, b]` whenever `1 ≤ p`. -/
theorem basis_eq_zero_on_Icc_of_disjoint_openSupp1D {k₁ k₂ : ℕ → ℝ} {p m₁ m₂ i₁ i₂ : ℕ}
    {a b : ℝ} (hk₁ : IsSimpleOpenKnot k₁ p m₁ a b) (hk₂ : IsSimpleOpenKnot k₂ p m₂ a b)
    (hp : 1 ≤ p) (hi₁ : i₁ < numBasis p m₁) (hi₂ : i₂ < numBasis p m₂)
    (hdisj : Disjoint (openSupp1D k₁ p i₁) (openSupp1D k₂ p i₂)) :
    (∀ x ∈ Set.Icc (k₁ i₁) (k₁ (i₁ + p + 1)), basis k₂ p i₂ x = 0) ∧
      ∫ x in a..b, basis k₁ p i₁ x * basis k₂ p i₂ x = 0 := by
  have hi₁' : i₁ < m₁ - p - 1 := by rwa [numBasis_def] at hi₁
  have hi₂' : i₂ < m₂ - p - 1 := by rwa [numBasis_def] at hi₂
  have hu₁ : k₁ i₁ < k₁ (i₁ + p + 1) := hk₁.knot_lt_add_succ hi₁'
  have hu₂ : k₂ i₂ < k₂ (i₂ + p + 1) := hk₂.knot_lt_add_succ hi₂'
  have hsep : k₂ (i₂ + p + 1) ≤ k₁ i₁ ∨ k₁ (i₁ + p + 1) ≤ k₂ i₂ := by
    by_contra hnot; push Not at hnot
    let L := max (k₁ i₁) (k₂ i₂)
    let R := min (k₁ (i₁ + p + 1)) (k₂ (i₂ + p + 1))
    have hLR : L < R := max_lt (lt_min hu₁ hnot.1) (lt_min hnot.2 hu₂)
    have hL1 : k₁ i₁ ≤ L := le_max_left _ _
    have hL2 : k₂ i₂ ≤ L := le_max_right _ _
    have hR1 : R ≤ k₁ (i₁ + p + 1) := min_le_left _ _
    have hR2 : R ≤ k₂ (i₂ + p + 1) := min_le_right _ _
    have hz1 : (L + R) / 2 ∈ openSupp1D k₁ p i₁ := ⟨by linarith, by linarith⟩
    have hz2 : (L + R) / 2 ∈ openSupp1D k₂ p i₂ := ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hz1 hz2
  have hIcc : ∀ x ∈ Set.Icc (k₁ i₁) (k₁ (i₁ + p + 1)), basis k₂ p i₂ x = 0 := by
    intro x hx
    rcases hsep with hleft | hright
    · exact basis_eq_zero_of_le hk₂.monotone (hleft.trans hx.1)
    · rcases lt_or_eq_of_le (hx.2.trans hright) with hlt | rfl
      · exact basis_eq_zero_of_lt hk₂.monotone hlt
      · have ha_lt : a < k₂ i₂ :=
          ((hk₁.mem_Icc i₁).1.trans_lt hu₁).trans_le hright
        have hi₂_gt : p < i₂ := by
          by_contra hle; push Not at hle
          linarith [hk₂.left_clamped hle]
        exact basis_eq_zero_at_simple_interior_left hk₂ hp hi₂_gt hi₂'
  refine ⟨hIcc, ?_⟩
  have hprod : (fun x ↦ basis k₁ p i₁ x * basis k₂ p i₂ x) = fun _ ↦ 0 := by
    ext x
    by_cases h0 : basis k₁ p i₁ x = 0
    · rw [h0, zero_mul]
    · have hm1 := mem_Ico_of_basis_ne_zero hk₁.monotone h0
      rw [hIcc x ⟨hm1.1, hm1.2.le⟩, mul_zero]
  rw [hprod, intervalIntegral.integral_zero]

/-- Finset of active level-`m_lvl` B-spline indices whose open univariate support intersects the
  open univariate support of the level-`ℓ` B-spline `i`. -/
@[expose] noncomputable def interacting1DFinset (k : ℕ → ℝ) (p m ℓ m_lvl : ℕ) (i : ℕ) :
    Finset (Fin (numBasis p (dyadicLastIndex p m m_lvl))) := by
  classical exact Finset.univ.filter fun j ↦
    (openSupp1D (dyadicKnot' k p m ℓ) p i ∩
      openSupp1D (dyadicKnot' k p m m_lvl) p j.val).Nonempty

theorem interacting1DFinset_def (k : ℕ → ℝ) (p m ℓ m_lvl i : ℕ) :
    interacting1DFinset k p m ℓ m_lvl i = (by
      classical exact Finset.univ.filter fun j ↦
        (openSupp1D (dyadicKnot' k p m ℓ) p i ∩
          openSupp1D (dyadicKnot' k p m m_lvl) p j.val).Nonempty) := rfl

@[simp, grind =] theorem mem_interacting1DFinset {k : ℕ → ℝ} {p m ℓ m_lvl i : ℕ}
    {j : Fin (numBasis p (dyadicLastIndex p m m_lvl))} :
    j ∈ interacting1DFinset k p m ℓ m_lvl i ↔
      (openSupp1D (dyadicKnot' k p m ℓ) p i ∩
        openSupp1D (dyadicKnot' k p m m_lvl) p j.val).Nonempty := by
  rw [interacting1DFinset_def]; classical simp

section OverlapBounds

variable {k : ℕ → ℝ} {p m : ℕ} {a b : ℝ}

private lemma clamped_span_endpoints (hk : IsSimpleOpenKnot k p m a b) {i : ℕ}
    (hi : i < numBasis p m) :
    k i = k (p + (i - p)) ∧ k (i + p + 1) = k (p + min (numSpans p m) (i + 1)) ∧
      i - p ≤ numSpans p m ∧ min (numSpans p m) (i + 1) ≤ i - p + (p + 1) := by
  have hm := hk.two_mul_le
  rw [numBasis_def] at hi
  refine ⟨?_, ?_, by rw [numSpans_def]; omega, by omega⟩
  · rcases le_or_gt i p with hip | hip
    · rw [Nat.sub_eq_zero_of_le hip, Nat.add_zero, hk.left_clamped hip, hk.left_clamped le_rfl]
    · congr 1; omega
  · rcases le_or_gt (numSpans p m) (i + 1) with htop | htop
    · rw [min_eq_left htop, numSpans_def, show p + (m - 2 * p - 1) = m - p - 1 by omega,
        hk.right_clamped (by rw [numSpans_def] at htop; omega), hk.right_clamped le_rfl]
    · rw [min_eq_right htop.le]; congr 1; omega

private lemma card_interacting1DFinset_le_sub {ℓ m_lvl i L R : ℕ}
    (hbounds : ∀ j ∈ interacting1DFinset k p m ℓ m_lvl i, L ≤ j.val ∧ j.val < R) :
    (interacting1DFinset k p m ℓ m_lvl i).card ≤ R - L := by
  have hinj : Set.InjOn (fun j : Fin (numBasis p (dyadicLastIndex p m m_lvl)) ↦ j.val)
      ↑(interacting1DFinset k p m ℓ m_lvl i) := fun _ _ _ _ h ↦ Fin.ext h
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : (interacting1DFinset k p m ℓ m_lvl i).image Fin.val ⊆ Finset.Ico L R := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Ico.mpr (hbounds j hj)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Coarse-or-equal level univariate overlap bound (`m_lvl ≤ ℓ`): at most `2 * p + 1` level-`m_lvl`
  B-splines have open support intersecting the open support of a level-`ℓ` B-spline `i`. -/
theorem card_interacting1DFinset_le_of_le (hk : IsSimpleOpenKnot k p m a b) {ℓ m_lvl i : ℕ}
    (hle : m_lvl ≤ ℓ) (hi : i < numBasis p (dyadicLastIndex p m ℓ)) :
    (interacting1DFinset k p m ℓ m_lvl i).card ≤ 2 * p + 1 := by
  have hkℓ := isSimpleOpenKnot_dyadicKnot' hk ℓ
  have hkm := isSimpleOpenKnot_dyadicKnot' hk m_lvl
  obtain ⟨hki_L, hki_R, hcL_le, hc_diff⟩ := clamped_span_endpoints hkℓ hi
  let d := ℓ - m_lvl; let P := 2 ^ d
  have hP : 1 ≤ P := Nat.one_le_pow d 2 (by decide)
  let Sm := numSpans p (dyadicLastIndex p m m_lvl)
  have hS_rel : numSpans p (dyadicLastIndex p m ℓ) = P * Sm := by
    rw [show ℓ = m_lvl + d by omega, ← dyadicLastIndex_add]
    exact numSpans_dyadicLastIndex hkm.two_mul_le d
  let cL := i - p; let cR := min (numSpans p (dyadicLastIndex p m ℓ)) (i + 1)
  let qL := cL / P; let qR := (cR + P - 1) / P
  have hqL_mul : P * qL ≤ cL := Nat.mul_div_le cL P
  have hqL_le : qL ≤ Sm := Nat.le_of_mul_le_mul_left (hqL_mul.trans (hS_rel ▸ hcL_le)) hP
  have hqR_le : qR ≤ Sm := by
    have hcR_le : cR ≤ P * Sm := hS_rel ▸ min_le_left _ _
    have hlt : (cR + P - 1) / P < Sm + 1 := (Nat.div_lt_iff_lt_mul hP).mpr
      (by have : (Sm + 1) * P = P * Sm + P := (by ring); omega)
    omega
  have hcR_le_mul : cR ≤ P * qR := by
    have hdiv := Nat.div_add_mod (cR + P - 1) P; have hmod := Nat.mod_lt (cR + P - 1) hP
    change P * qR + (cR + P - 1) % P = cR + P - 1 at hdiv; omega
  have hqR_diff : qR ≤ qL + p + 1 := by
    have hdivL := Nat.div_add_mod cL P; have hmodL := Nat.mod_lt cL hP
    change P * qL + cL % P = cL at hdivL
    have hp_mul : p ≤ P * p := Nat.le_mul_of_pos_left p hP
    have hlt : (cR + P - 1) / P < qL + p + 2 := (Nat.div_lt_iff_lt_mul hP).mpr
      (by have : (qL + p + 2) * P = P * qL + P * p + P + P := (by ring); omega)
    omega
  have hk_left : dyadicKnot' k p m m_lvl (p + qL) ≤ dyadicKnot' k p m ℓ i := by
    rw [hki_L, show ℓ = m_lvl + d by omega, ← dyadicKnot_add,
      ← dyadicKnot_mul_two_pow (k := dyadicKnot' k p m m_lvl) hkm.two_mul_le hqL_le d,
      dyadicKnot_add, show m_lvl + d = ℓ by omega]
    exact hkℓ.monotone (Nat.add_le_add_left hqL_mul p)
  have hk_right : dyadicKnot' k p m ℓ (i + p + 1) ≤ dyadicKnot' k p m m_lvl (p + qR) := by
    rw [hki_R, show ℓ = m_lvl + d by omega, ← dyadicKnot_add,
      ← dyadicKnot_mul_two_pow (k := dyadicKnot' k p m m_lvl) hkm.two_mul_le hqR_le d,
      dyadicKnot_add, show m_lvl + d = ℓ by omega]
    exact hkℓ.monotone (Nat.add_le_add_left hcR_le_mul p)
  refine (card_interacting1DFinset_le_sub (L := qL) (R := p + qR) fun j hj ↦ ?_).trans (by omega)
  obtain ⟨x, hx1, hx2⟩ := mem_interacting1DFinset.mp hj
  rw [mem_openSupp1D] at hx1 hx2
  have hlt1 := (hk_left.trans_lt hx1.1).trans hx2.2
  have hlt2 := hx2.1.trans (hx1.2.trans_le hk_right)
  have hj_lo : p + qL < j.val + p + 1 := by
    by_contra hge; push Not at hge; linarith [hlt1, hkm.monotone hge]
  have hj_hi : j.val < p + qR := by
    by_contra hge; push Not at hge; linarith [hlt2, hkm.monotone hge]
  omega

/-- Strictly finer level univariate overlap bound (`ℓ < m_lvl`): at most
  `2 ^ (m_lvl - ℓ) * (p + 1) + p` level-`m_lvl` B-splines have open support intersecting the open
  support of a level-`ℓ` B-spline `i`. -/
theorem card_interacting1DFinset_le_of_gt (hk : IsSimpleOpenKnot k p m a b) {ℓ m_lvl i : ℕ}
    (hgt : ℓ < m_lvl) (hi : i < numBasis p (dyadicLastIndex p m ℓ)) :
    (interacting1DFinset k p m ℓ m_lvl i).card ≤ 2 ^ (m_lvl - ℓ) * (p + 1) + p := by
  have hkℓ := isSimpleOpenKnot_dyadicKnot' hk ℓ
  have hkm := isSimpleOpenKnot_dyadicKnot' hk m_lvl
  obtain ⟨hki_L, hki_R, hcL_le, hc_diff⟩ := clamped_span_endpoints hkℓ hi
  let d := m_lvl - ℓ; let P := 2 ^ d; let cL := i - p
  let cR := min (numSpans p (dyadicLastIndex p m ℓ)) (i + 1)
  have hk_left : dyadicKnot' k p m ℓ i = dyadicKnot' k p m m_lvl (p + P * cL) := by
    rw [hki_L, show m_lvl = ℓ + d by omega, ← dyadicKnot_add,
      dyadicKnot_mul_two_pow hkℓ.two_mul_le hcL_le d]
  have hk_right : dyadicKnot' k p m ℓ (i + p + 1) = dyadicKnot' k p m m_lvl (p + P * cR) := by
    rw [hki_R, show m_lvl = ℓ + d by omega, ← dyadicKnot_add,
      dyadicKnot_mul_two_pow hkℓ.two_mul_le (min_le_left _ _) d]
  have hsub_bound : p + P * cR - P * cL ≤ P * (p + 1) + p := by
    have : P * cR ≤ P * cL + P * (p + 1) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left P hc_diff
    omega
  refine (card_interacting1DFinset_le_sub (L := P * cL) (R := p + P * cR) fun j hj ↦ ?_).trans
    hsub_bound
  obtain ⟨x, hx1, hx2⟩ := mem_interacting1DFinset.mp hj
  rw [mem_openSupp1D] at hx1 hx2
  have hlt1 := (hk_left ▸ hx1.1).trans hx2.2
  have hlt2 := hx2.1.trans (hk_right ▸ hx1.2)
  have hj_lo : p + P * cL < j.val + p + 1 := by
    by_contra hge; push Not at hge; linarith [hlt1, hkm.monotone hge]
  have hj_hi : j.val < p + P * cR := by
    by_contra hge; push Not at hge; linarith [hlt2, hkm.monotone hge]
  omega

/-- Universal dyadic overlap bound across any levels `ℓ, m_lvl ≤ n`: at most
  `2 ^ (n - ℓ + 1) * (p + 1)` level-`m_lvl` B-splines have open support intersecting the open
  support of a level-`ℓ` B-spline `i`. -/
theorem card_interacting1DFinset_le_two_pow (hk : IsSimpleOpenKnot k p m a b) {ℓ m_lvl n i : ℕ}
    (hℓn : ℓ ≤ n) (hmn : m_lvl ≤ n) (hi : i < numBasis p (dyadicLastIndex p m ℓ)) :
    (interacting1DFinset k p m ℓ m_lvl i).card ≤ 2 ^ (n - ℓ + 1) * (p + 1) := by
  rcases le_or_gt m_lvl ℓ with hle | hgt
  · have hpow : 2 ≤ 2 ^ (n - ℓ + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n - ℓ + 1)
    have hmul := Nat.mul_le_mul_right (p + 1) hpow
    exact (card_interacting1DFinset_le_of_le hk hle hi).trans (by omega)
  · have h1 := Nat.mul_le_mul_right (p + 1)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m_lvl - ℓ ≤ n - ℓ))
    have h2 := Nat.le_mul_of_pos_left (p + 1) (Nat.one_le_pow (n - ℓ) 2 (by decide))
    have hdouble : 2 ^ (n - ℓ + 1) * (p + 1) = 2 ^ (n - ℓ) * (p + 1) + 2 ^ (n - ℓ) * (p + 1) := by
      rw [pow_succ']; ring
    exact (card_interacting1DFinset_le_of_gt hk hgt hi).trans (by omega)

end OverlapBounds

end PaperLib.BSpline
