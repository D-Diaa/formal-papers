module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Probability.Distributions.Multinomial.Aggregation
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Occupancy Counts and Exact Moments in Multinomial Allocation

For a finite cell type `ι` and a count vector `k : ι → ℕ`, `occupancyCount r k` counts cells with
load `r`, and `occupancyProportion r k` is `(occupancyCount r k : ℝ) / Fintype.card ι`. Under
`TauCeti.Probability.multinomialMeasure n p`, single-cell counts are binomial and distinct two-cell
pairs are trinomial, yielding the Kolchin–Sevast'yanov–Chistyakov occupancy moment, variance, and
covariance formulas, uniform-box randomization, and i.i.d. categorical ball-placement transfer.

## Main declarations
- `PaperLib.ProbabilityTheory.occupancyCount`,
  `PaperLib.ProbabilityTheory.occupancyProportion`,
  `PaperLib.ProbabilityTheory.trinomialCoeff`: cell occupancy counts, proportions, and trinomial
  coefficients, with indicator sums and deterministic conservation laws.
- `PaperLib.ProbabilityTheory.multinomialMeasure_real_eval_eq`,
  `PaperLib.ProbabilityTheory.multinomialMeasure_real_eval_pair_eq`: binomial and trinomial
  marginals.
- `PaperLib.ProbabilityTheory.integral_occupancyCount_multinomialMeasure`,
  `PaperLib.ProbabilityTheory.integral_occupancyCount_mul_sub_one_multinomialMeasure`,
  `PaperLib.ProbabilityTheory.integral_occupancyCount_mul_multinomialMeasure`,
  `PaperLib.ProbabilityTheory.variance_occupancyCount_multinomialMeasure`,
  `PaperLib.ProbabilityTheory.covariance_occupancyCount_multinomialMeasure`: exact moments and
  covariances.
- `PaperLib.ProbabilityTheory.integral_occupancyProportion_eq_uniformOn`,
  `PaperLib.ProbabilityTheory.variance_occupancyProportion_eq_uniformOn`,
  `PaperLib.ProbabilityTheory.covariance_occupancyProportion_eq_uniformOn`: uniform-box
  randomization.
- `PaperLib.ProbabilityTheory.HasLaw.integral_occupancyCount`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_occupancyCount_categoricalMeasure`: sampling
  transfer.
-/

public section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Cell Occupancy Counts and Empirical Proportions -/

section OccupancyCount
variable {ι : Type*} [Fintype ι]

/-- The number of cells in `ι` whose count under `k : ι → ℕ` equals `r`. -/
def occupancyCount (r : ℕ) (k : ι → ℕ) : ℕ := (Finset.univ.filter fun i ↦ k i = r).card

theorem occupancyCount_def (r : ℕ) (k : ι → ℕ) :
    occupancyCount r k = (Finset.univ.filter fun i ↦ k i = r).card := by rfl

@[simp, grind =] theorem occupancyCount_of_isEmpty [IsEmpty ι] (r : ℕ) (k : ι → ℕ) :
    occupancyCount r k = 0 := by simp [occupancyCount_def]

@[simp] theorem occupancyCount_const (r c : ℕ) :
    occupancyCount r (fun _ : ι ↦ c) = if c = r then Fintype.card ι else 0 := by
  rw [occupancyCount_def]; split_ifs with h <;> simp [h]

@[grind =] theorem occupancyCount_eq_zero_iff (r : ℕ) (k : ι → ℕ) :
    occupancyCount r k = 0 ↔ ∀ i, k i ≠ r := by
  simp [occupancyCount_def, Finset.filter_eq_empty_iff]

@[grind =] theorem occupancyCount_pos_iff (r : ℕ) (k : ι → ℕ) :
    0 < occupancyCount r k ↔ ∃ i, k i = r := by
  simp [occupancyCount_def, Finset.card_pos, Finset.Nonempty]

/-- If every coordinate of `k` is strictly less than `r`, then `occupancyCount r k` vanishes. -/
theorem occupancyCount_eq_zero_of_lt {r : ℕ} {k : ι → ℕ} (hk : ∀ i, k i < r) :
    occupancyCount r k = 0 := (occupancyCount_eq_zero_iff r k).2 fun i ↦ ne_of_lt (hk i)

/-- Every cell occupancy count is bounded above by `Fintype.card ι`. -/
theorem occupancyCount_le_card (r : ℕ) (k : ι → ℕ) : occupancyCount r k ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- Indicator-sum representation of `occupancyCount` in `ℕ`. -/
theorem occupancyCount_eq_sum_boole (r : ℕ) (k : ι → ℕ) :
    occupancyCount r k = ∑ i : ι, if k i = r then 1 else 0 := Finset.card_filter _ _

/-- Indicator-sum representation of `(occupancyCount r k : ℝ)` in `ℝ`. -/
theorem cast_occupancyCount_eq_sum_boole (r : ℕ) (k : ι → ℕ) :
    (occupancyCount r k : ℝ) = ∑ i : ι, if k i = r then (1 : ℝ) else 0 := by
  rw [occupancyCount_eq_sum_boole, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- Reindexing the cell set along an equivalence preserves `occupancyCount`. -/
@[simp, grind =] theorem occupancyCount_comp_equiv {ι' : Type*} [Fintype ι'] (r : ℕ) (k : ι → ℕ)
    (e : ι' ≃ ι) : occupancyCount r (k ∘ e) = occupancyCount r k := by
  rw [occupancyCount_eq_sum_boole, occupancyCount_eq_sum_boole]
  exact Equiv.sum_comp e fun i ↦ if k i = r then 1 else 0

/-- The cell occupancy count is measurable on `ι → ℕ`. -/
@[fun_prop] theorem measurable_occupancyCount (r : ℕ) :
    Measurable (occupancyCount r : (ι → ℕ) → ℕ) := by
  rw [show (occupancyCount r : (ι → ℕ) → ℕ) = fun k ↦ ∑ i : ι, if k i = r then 1 else 0 from
    funext (occupancyCount_eq_sum_boole r)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite ((measurableSet_singleton r).preimage (measurable_pi_apply i))
      measurable_const measurable_const

/-- Off-diagonal indicator sum for `(occupancyCount r k) * (occupancyCount r k - 1)`. -/
theorem cast_occupancyCount_mul_sub_one_eq_sum [DecidableEq ι] (r : ℕ) (k : ι → ℕ) :
    (occupancyCount r k : ℝ) * ((occupancyCount r k : ℝ) - 1) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, if k i = r ∧ k j = r then (1 : ℝ) else 0 := by
  have hdiag (i : ι) : (if k i = r then (1 : ℝ) else 0) * (if k i = r then (1 : ℝ) else 0) =
      if k i = r then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  calc
    (occupancyCount r k : ℝ) * ((occupancyCount r k : ℝ) - 1) =
        (occupancyCount r k : ℝ) * (occupancyCount r k : ℝ) - (occupancyCount r k : ℝ) := by ring
    _ = ∑ i : ι, ((∑ j : ι,
          (if k i = r then (1 : ℝ) else 0) * (if k j = r then (1 : ℝ) else 0)) -
          (if k i = r then (1 : ℝ) else 0) * (if k i = r then (1 : ℝ) else 0)) := by
      rw [cast_occupancyCount_eq_sum_boole, Finset.sum_mul_sum]
      simp_rw [hdiag, ← Finset.sum_sub_distrib]
    _ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, if k i = r ∧ k j = r then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : k i = r <;> by_cases hj : k j = r <;> simp [hi, hj]

/-- Off-diagonal indicator sum for `(occupancyCount r k) * (occupancyCount t k)` when `r ≠ t`. -/
theorem cast_occupancyCount_mul_eq_sum [DecidableEq ι] {r t : ℕ} (hrt : r ≠ t) (k : ι → ℕ) :
    (occupancyCount r k : ℝ) * (occupancyCount t k : ℝ) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, if k i = r ∧ k j = t then (1 : ℝ) else 0 := by
  rw [cast_occupancyCount_eq_sum_boole r k, cast_occupancyCount_eq_sum_boole t k,
    Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : (if k i = r then (1 : ℝ) else 0) * (if k i = t then (1 : ℝ) else 0) = 0 := by
    by_cases hi : k i = r <;> simp [hi, hrt]
  rw [hdiag, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : k i = r <;> by_cases hj : k j = t <;> simp [hi, hj]

/-- Conservation of cells: if `∀ i, k i ≤ n`, occupancy counts on `0 ≤ r ≤ n` sum to `|ι|`. -/
theorem sum_occupancyCount_eq_card {n : ℕ} {k : ι → ℕ} (hk : ∀ i, k i ≤ n) :
    ∑ r ∈ Finset.range (n + 1), occupancyCount r k = Fintype.card ι := by
  simp_rw [occupancyCount_eq_sum_boole]; rw [Finset.sum_comm]
  calc
    (∑ i : ι, ∑ r ∈ Finset.range (n + 1), if k i = r then 1 else 0) = ∑ _i : ι, 1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (k i)]; · simp
      · exact fun _ _ hne ↦ ite_eq_right_iff.2 fun h ↦ (hne h.symm).elim
      · exact fun hnot ↦ (hnot (Finset.mem_range.2 (Nat.lt_succ_of_le (hk i)))).elim
    _ = Fintype.card ι := by simp

/-- Conservation of cells for a count vector of total load `n`. -/
theorem sum_occupancyCount_eq_card_of_sum_eq {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ∑ r ∈ Finset.range (n + 1), occupancyCount r k = Fintype.card ι :=
  sum_occupancyCount_eq_card fun i ↦
    hk ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Conservation of load: if `∀ i, k i ≤ n`, `∑_{r ≤ n} r * occupancyCount r k = ∑ i, k i`. -/
theorem sum_mul_occupancyCount_eq_sum {n : ℕ} {k : ι → ℕ} (hk : ∀ i, k i ≤ n) :
    ∑ r ∈ Finset.range (n + 1), r * occupancyCount r k = ∑ i, k i := by
  simp_rw [occupancyCount_eq_sum_boole, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (k i)]; · simp
  · intro r _ hne; simp [hne.symm]
  · exact fun hnot ↦ (hnot (Finset.mem_range.2 (Nat.lt_succ_of_le (hk i)))).elim

/-- Conservation of load for a count vector of total load `n` over `0 ≤ r ≤ n`. -/
theorem sum_mul_occupancyCount_eq_of_sum_eq {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ∑ r ∈ Finset.range (n + 1), r * occupancyCount r k = n := by
  rw [sum_mul_occupancyCount_eq_sum (fun i ↦
    hk ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)), hk]

/-- Conservation of load for a count vector of total load `n` over `1 ≤ r ≤ n`. -/
theorem sum_Icc_mul_occupancyCount_eq_of_sum_eq {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ∑ r ∈ Finset.Icc 1 n, r * occupancyCount r k = n := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum := sum_mul_occupancyCount_eq_of_sum_eq hk
  rwa [hrange, Finset.sum_insert (by simp), zero_mul, zero_add] at hsum
end OccupancyCount

noncomputable section OccupancyProportion
variable {ι : Type*} [Fintype ι]

/-- The empirical proportion of cells in `ι` whose count under `k : ι → ℕ` equals `r`. -/
def occupancyProportion (r : ℕ) (k : ι → ℕ) : ℝ := (occupancyCount r k : ℝ) / Fintype.card ι

theorem occupancyProportion_def (r : ℕ) (k : ι → ℕ) :
    occupancyProportion r k = (occupancyCount r k : ℝ) / Fintype.card ι := by rfl

/-- Every empirical occupancy proportion is nonnegative. -/
theorem occupancyProportion_nonneg (r : ℕ) (k : ι → ℕ) : 0 ≤ occupancyProportion r k := by
  rw [occupancyProportion_def]; positivity

/-- Every empirical occupancy proportion is at most `1`. -/
theorem occupancyProportion_le_one (r : ℕ) (k : ι → ℕ) : occupancyProportion r k ≤ 1 := by
  rw [occupancyProportion_def]; by_cases hcard : Fintype.card ι = 0; · simp [hcard]
  · exact (div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard))).2
      (by exact_mod_cast occupancyCount_le_card r k)

@[simp, grind =] theorem occupancyProportion_of_isEmpty [IsEmpty ι] (r : ℕ) (k : ι → ℕ) :
    occupancyProportion r k = 0 := by simp [occupancyProportion_def]

/-- Reindexing the cell set along an equivalence preserves `occupancyProportion`. -/
@[simp, grind =] theorem occupancyProportion_comp_equiv {ι' : Type*} [Fintype ι'] (r : ℕ)
    (k : ι → ℕ) (e : ι' ≃ ι) : occupancyProportion r (k ∘ e) = occupancyProportion r k := by
  simp [occupancyProportion_def, Fintype.card_congr e]

/-- The empirical occupancy proportion is measurable on `ι → ℕ`. -/
@[fun_prop] theorem measurable_occupancyProportion (r : ℕ) :
    Measurable (occupancyProportion r : (ι → ℕ) → ℝ) :=
  (measurable_from_nat.comp (measurable_occupancyCount r)).div_const _

/-- On a nonempty cell set, for total load `n`, empirical occupancy proportions sum to `1`. -/
theorem sum_occupancyProportion_eq_one [Nonempty ι] {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ∑ r ∈ Finset.range (n + 1), occupancyProportion r k = 1 := by
  simp_rw [occupancyProportion_def]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_occupancyCount_eq_card_of_sum_eq hk]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- First moment of the empirical occupancy proportions over `1 ≤ r ≤ n` for total load `n`. -/
theorem sum_mul_occupancyProportion_eq_div {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ∑ r ∈ Finset.Icc 1 n, (r : ℝ) * occupancyProportion r k = (n : ℝ) / Fintype.card ι := by
  simp_rw [occupancyProportion_def, ← mul_div_assoc]
  rw [← Finset.sum_div, show (∑ r ∈ Finset.Icc 1 n, (r : ℝ) * (occupancyCount r k : ℝ)) =
    ((∑ r ∈ Finset.Icc 1 n, r * occupancyCount r k : ℕ) : ℝ) by push_cast; rfl,
    sum_Icc_mul_occupancyCount_eq_of_sum_eq hk]
end OccupancyProportion

/-! ### Trinomial Coefficients -/

section TrinomialCoeff

/-- The three-part trinomial coefficient `n! / (r! * t! * (n - r - t)!)` for `r + t ≤ n`, and `0`
when `r + t > n`. -/
def trinomialCoeff (n r t : ℕ) : ℕ :=
  if r + t ≤ n then n.factorial / (r.factorial * t.factorial * (n - r - t).factorial) else 0

theorem trinomialCoeff_def (n r t : ℕ) : trinomialCoeff n r t =
    if r + t ≤ n then n.factorial / (r.factorial * t.factorial * (n - r - t).factorial) else 0 :=
  by rfl

/-- The trinomial coefficient vanishes whenever `n < r + t`. -/
@[simp] theorem trinomialCoeff_of_gt {n r t : ℕ} (h : n < r + t) : trinomialCoeff n r t = 0 := by
  rw [trinomialCoeff_def, ite_eq_right_iff.2 fun hle ↦ (not_le_of_gt h hle).elim]

/-- Symmetry of the trinomial coefficient in its two cell-count arguments. -/
theorem trinomialCoeff_comm (n r t : ℕ) : trinomialCoeff n r t = trinomialCoeff n t r := by
  rw [trinomialCoeff_def, trinomialCoeff_def, add_comm r t,
    show n - r - t = n - t - r by omega, mul_comm r.factorial t.factorial]

private lemma multinomial_fin_three {n r t : ℕ} (h : r + t ≤ n) :
    (r.factorial * t.factorial * (n - r - t).factorial) *
      Nat.multinomial Finset.univ ![r, t, n - r - t] = n.factorial := by
  have hspec := Nat.multinomial_spec Finset.univ ![r, t, n - r - t]
  rw [Fin.prod_univ_three, Fin.sum_univ_three] at hspec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hspec
  rwa [show r + t + (n - r - t) = n by omega] at hspec

/-- When `r + t ≤ n`, `trinomialCoeff n r t` agrees with `Nat.multinomial` on `Fin 3`. -/
theorem trinomialCoeff_eq_multinomial {n r t : ℕ} (h : r + t ≤ n) :
    trinomialCoeff n r t = Nat.multinomial Finset.univ ![r, t, n - r - t] := by
  rw [trinomialCoeff_def, ite_eq_left_iff.2 fun hnot ↦ (hnot h).elim, ← multinomial_fin_three h,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- Exact factorial-clearing identity for `trinomialCoeff` in `ℕ`. -/
theorem trinomialCoeff_mul_factorial (n r t : ℕ) :
    trinomialCoeff n r t * (r.factorial * t.factorial * (n - r - t).factorial) =
      if r + t ≤ n then n.factorial else 0 := by
  split_ifs with h
  · rw [trinomialCoeff_eq_multinomial h, mul_comm, multinomial_fin_three h]
  · rw [trinomialCoeff_of_gt (lt_of_not_ge h), zero_mul]

/-- Exact factorial-clearing identity for `trinomialCoeff` in `ℝ`. -/
theorem cast_trinomialCoeff_mul_factorial (n r t : ℕ) :
    (trinomialCoeff n r t : ℝ) * r.factorial * t.factorial * (n - r - t).factorial =
      if r + t ≤ n then (n.factorial : ℝ) else 0 := by
  have h := congr_arg (Nat.cast (R := ℝ)) (trinomialCoeff_mul_factorial n r t); push_cast at h
  rw [show (trinomialCoeff n r t : ℝ) * r.factorial * t.factorial * (n - r - t).factorial =
    (trinomialCoeff n r t : ℝ) * (r.factorial * t.factorial * (n - r - t).factorial) by ring]
  simpa using h

/-- Real-valued quotient formula for `trinomialCoeff`. -/
theorem cast_trinomialCoeff (n r t : ℕ) : (trinomialCoeff n r t : ℝ) =
    if r + t ≤ n then (n.factorial : ℝ) / (r.factorial * t.factorial * (n - r - t).factorial)
    else 0 := by
  split_ifs with hle
  · have h := cast_trinomialCoeff_mul_factorial n r t
    rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hle).elim] at h
    exact (eq_div_iff (by positivity)).2 (by linear_combination h)
  · rw [trinomialCoeff_of_gt (lt_of_not_ge hle), Nat.cast_zero]

/-- Factorization of `trinomialCoeff` into two binomial coefficients, valid unconditionally. -/
theorem trinomialCoeff_eq_choose_mul_choose (n r t : ℕ) :
    trinomialCoeff n r t = n.choose r * (n - r).choose t := by
  by_cases h : r + t ≤ n
  · have hpos : 0 < r.factorial * t.factorial * (n - r - t).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [trinomialCoeff_mul_factorial, ite_eq_left_iff.2 fun hnot ↦ (hnot h).elim]
    calc
      n.factorial = n.choose r * r.factorial * (n - r).factorial :=
        (Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)).symm
      _ = n.choose r * r.factorial * ((n - r).choose t * t.factorial * (n - r - t).factorial) := by
        rw [← Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ n - r)]
      _ = n.choose r * (n - r).choose t *
            (r.factorial * t.factorial * (n - r - t).factorial) := by ring
  · rw [trinomialCoeff_of_gt (lt_of_not_ge h)]
    by_cases hr : r ≤ n
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - r < t), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hr), zero_mul]

@[simp, grind =] theorem trinomialCoeff_zero_left (n t : ℕ) :
    trinomialCoeff n 0 t = n.choose t := by simp [trinomialCoeff_eq_choose_mul_choose]

@[simp, grind =] theorem trinomialCoeff_zero_right (n r : ℕ) :
    trinomialCoeff n r 0 = n.choose r := by simp [trinomialCoeff_eq_choose_mul_choose]
end TrinomialCoeff

/-! ### Single-Cell and Distinct Two-Cell Marginals of the Multinomial Law -/

noncomputable section Marginals

/-- Any two distinct cells of `p : StdSimplex NNReal ι` have combined weight at most `1`. -/
theorem weights_add_le_one_of_ne {ι : Type*} (p : StdSimplex NNReal ι) {i j : ι} (hij : i ≠ j) :
    (p.weights i : ℝ) + (p.weights j : ℝ) ≤ 1 := by
  classical
  have htot : ∑ x ∈ ({i, j} : Finset ι) ∪ p.weights.support, p.weights x = 1 :=
    (Finsupp.sum_of_support_subset p.weights Finset.subset_union_right
      (fun _ w ↦ w) (by simp)).symm.trans p.total
  have hle := Finset.sum_le_sum_of_subset (f := p.weights)
    (Finset.subset_union_left (s₁ := ({i, j} : Finset ι)) (s₂ := p.weights.support))
  rw [Finset.sum_pair hij, htot] at hle; exact_mod_cast hle

/-- For distinct cells `i ≠ j` of `p : StdSimplex NNReal ι`, `1 - p_i - p_j` is nonnegative. -/
theorem sub_two_weights_nonneg_of_ne {ι : Type*} (p : StdSimplex NNReal ι) {i j : ι}
    (hij : i ≠ j) : 0 ≤ 1 - (p.weights i : ℝ) - (p.weights j : ℝ) := by
  linarith [weights_add_le_one_of_ne p hij]

private def threeCellMap {ι : Type*} [DecidableEq ι] (i j : ι) (x : ι) : Fin 3 :=
  if x = i then 0 else if x = j then 1 else 2

private lemma filter_threeCellMap_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Finset.univ.filter (fun x ↦ threeCellMap i j x = 0) = {i} := by
  ext x; rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, threeCellMap]
  by_cases hxi : x = i; · subst hxi; simp
  · by_cases hxj : x = j <;> simp [hxi, hxj]

private lemma filter_threeCellMap_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) : Finset.univ.filter (fun x ↦ threeCellMap i j x = 1) = {j} := by
  ext x; rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, threeCellMap]
  by_cases hxj : x = j; · subst hxj; simp [hij.symm]
  · by_cases hxi : x = i; · simp [hxi, hij]
    · simp [hxi, hxj]

/-- Single-cell binomial marginal probability under `multinomialMeasure n p`. -/
theorem multinomialMeasure_real_eval_eq {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex NNReal ι) (i : ι) (r : ℕ) :
    (multinomialMeasure n p).real {k | k i = r} =
      (n.choose r : ℝ) * (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (n - r) := by
  rw [show {k : ι → ℕ | k i = r} = (fun k : ι → ℕ ↦ k i) ⁻¹' {r} from rfl,
    ← map_measureReal_apply (measurable_pi_apply i) (MeasurableSet.singleton r),
    map_eval_multinomialMeasure, binomial_real_singleton, StdSimplex.coe_multinomialCellProbability]

/-- Distinct two-cell trinomial marginal probability under `multinomialMeasure n p`. -/
theorem multinomialMeasure_real_eval_pair_eq {ι : Type*} [Fintype ι]
    (n : ℕ) (p : StdSimplex NNReal ι) {i j : ι} (hij : i ≠ j) (r t : ℕ) :
    (multinomialMeasure n p).real {k | k i = r ∧ k j = t} =
      (trinomialCoeff n r t : ℝ) * (p.weights i : ℝ) ^ r * (p.weights j : ℝ) ^ t *
        (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t) := by
  classical
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hcompl : multinomialMeasure n p {k : ι → ℕ | ∑ x, k x = n}ᶜ = 0 :=
    (prob_compl_eq_zero_iff MeasurableSet.of_discrete).2 (multinomialMeasure_sum_eq n p)
  by_cases hle : r + t ≤ n
  · set f := threeCellMap i j; set v : Fin 3 → ℕ := ![r, t, n - r - t]
    have hf0 (k : ι → ℕ) : FunOnFinite.map f k 0 = k i := by
      rw [FunOnFinite.map_apply_apply, filter_threeCellMap_zero, Finset.sum_singleton]
    have hf1 (k : ι → ℕ) : FunOnFinite.map f k 1 = k j := by
      rw [FunOnFinite.map_apply_apply, filter_threeCellMap_one hij, Finset.sum_singleton]
    have hfsum (k : ι → ℕ) : ∑ a : Fin 3, FunOnFinite.map f k a = ∑ x : ι, k x := by
      simp_rw [FunOnFinite.map_apply_apply]; exact Finset.sum_fiberwise Finset.univ f k
    have hw0 : (p.map f).weights 0 = p.weights i := by
      rw [StdSimplex.weights_map_apply, filter_threeCellMap_zero, Finset.sum_singleton]
    have hw1 : (p.map f).weights 1 = p.weights j := by
      rw [StdSimplex.weights_map_apply, filter_threeCellMap_one hij, Finset.sum_singleton]
    have hw2 : (((p.map f).weights 2 : NNReal) : ℝ) =
        1 - (p.weights i : ℝ) - (p.weights j : ℝ) := by
      have htot := congr_arg NNReal.toReal (p.map f).total_fin_three
      push_cast at htot; rw [hw0, hw1] at htot; linarith
    have hae : ({k : ι → ℕ | k i = r ∧ k j = t} : Set (ι → ℕ)) =ᵐ[multinomialMeasure n p]
        (FunOnFinite.map (M := ℕ) f) ⁻¹' {v} := by
      refine ae_eq_set.2 ⟨measure_mono_null ?_ hcompl, measure_mono_null ?_ hcompl⟩
      · intro k ⟨⟨hir, hjt⟩, hnv⟩ hsum
        have htot : ∑ a : Fin 3, FunOnFinite.map f k a = n := (hfsum k).trans hsum
        rw [Fin.sum_univ_three, hf0 k, hf1 k] at htot; apply hnv; ext a
        match a with
        | 0 => simpa [v] using (hf0 k).trans hir
        | 1 => simpa [v] using (hf1 k).trans hjt
        | 2 => change FunOnFinite.map f k 2 = n - r - t; omega
      · intro k ⟨hv, hnot⟩ _
        exact hnot ⟨(hf0 k).symm.trans (congr_fun hv 0), (hf1 k).symm.trans (congr_fun hv 1)⟩
    rw [measureReal_congr hae, ← map_measureReal_apply
      (FunOnFinite.continuous_map ℕ f).measurable (MeasurableSet.singleton v),
      map_funOnFinite_map_multinomialMeasure, multinomialMeasure_real_singleton]
    have hvsum : ∑ a : Fin 3, v a = n := by
      rw [Fin.sum_univ_three]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hvsum).elim, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hw0, hw1, hw2, cast_trinomialCoeff, ite_eq_left_iff.2 fun hnot ↦ (hnot hle).elim]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [trinomialCoeff_of_gt (lt_of_not_ge hle), Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    have hnull : multinomialMeasure n p {k : ι → ℕ | k i = r ∧ k j = t} = 0 := by
      refine measure_mono_null ?_ hcompl; intro k ⟨hir, hjt⟩ hsum
      have hsum' : ∑ x : ι, k x = n := hsum
      have hpair : k i + k j ≤ ∑ x : ι, k x := by
        rw [← Finset.sum_pair hij]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    simp [measureReal_def, hnull]
end Marginals

/-! ### Kolchin–Sevast'yanov–Chistyakov Exact Occupancy Moments, Variances, and Covariances -/

noncomputable section Moments
variable {ι : Type*} [Fintype ι]

/-- Every cell occupancy count belongs to `L²` under `multinomialMeasure n p`. -/
theorem memLp_occupancyCount_multinomialMeasure (n r : ℕ) (p : StdSimplex NNReal ι) :
    MemLp (fun k : ι → ℕ ↦ (occupancyCount r k : ℝ)) 2 (multinomialMeasure n p) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_multinomialMeasure _ n p)

/-- Every empirical occupancy proportion belongs to `L²` under `multinomialMeasure n p`. -/
theorem memLp_occupancyProportion_multinomialMeasure (n r : ℕ) (p : StdSimplex NNReal ι) :
    MemLp (occupancyProportion r) 2 (multinomialMeasure n p) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_multinomialMeasure _ n p)

private lemma integral_sum_multinomialMeasure {α : Type*} (s : Finset α) (f : α → (ι → ℕ) → ℝ)
    (n : ℕ) (p : StdSimplex NNReal ι) :
    ∫ k, (∑ a ∈ s, f a k) ∂multinomialMeasure n p =
      ∑ a ∈ s, ∫ k, f a k ∂multinomialMeasure n p := by
  simp_rw [integral_multinomialMeasure, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_comm

private lemma integral_boole_eval_multinomialMeasure (n : ℕ) (p : StdSimplex NNReal ι) (i : ι)
    (r : ℕ) : ∫ k, (if k i = r then (1 : ℝ) else 0) ∂multinomialMeasure n p =
      (n.choose r : ℝ) * (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (n - r) := by
  have hind : (fun k : ι → ℕ ↦ if k i = r then (1 : ℝ) else 0) =
      ({k : ι → ℕ | k i = r}).indicator (fun _ ↦ (1 : ℝ)) := by funext k; simp [Set.indicator]
  have hmeas : MeasurableSet {k : ι → ℕ | k i = r} := MeasurableSet.of_discrete
  rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, multinomialMeasure_real_eval_eq]

private lemma integral_sum_erase_boole_multinomialMeasure [DecidableEq ι] (n r t : ℕ)
    (p : StdSimplex NNReal ι) :
    ∫ k, (∑ i : ι, ∑ j ∈ Finset.univ.erase i, if k i = r ∧ k j = t then (1 : ℝ) else 0)
        ∂multinomialMeasure n p = (trinomialCoeff n r t : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (p.weights i : ℝ) ^ r * (p.weights j : ℝ) ^ t *
            (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t) := by
  rw [integral_sum_multinomialMeasure, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_multinomialMeasure, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hind : (fun k : ι → ℕ ↦ if k i = r ∧ k j = t then (1 : ℝ) else 0) =
      ({k : ι → ℕ | k i = r ∧ k j = t}).indicator (fun _ ↦ (1 : ℝ)) := by
    funext k; simp [Set.indicator]
  have hmeas : MeasurableSet {k : ι → ℕ | k i = r ∧ k j = t} := MeasurableSet.of_discrete
  rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one,
    multinomialMeasure_real_eval_pair_eq n p (Finset.ne_of_mem_erase hj).symm r t]; ring

/-- Exact expected value of `occupancyCount r` under `multinomialMeasure n p`. -/
theorem integral_occupancyCount_multinomialMeasure (n r : ℕ) (p : StdSimplex NNReal ι) :
    ∫ k, (occupancyCount r k : ℝ) ∂multinomialMeasure n p =
      (n.choose r : ℝ) * ∑ i, (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (n - r) := by
  simp_rw [cast_occupancyCount_eq_sum_boole]; rw [integral_sum_multinomialMeasure]
  simp_rw [integral_boole_eval_multinomialMeasure, mul_assoc, ← Finset.mul_sum]

/-- Exact expected value of `occupancyProportion r` under `multinomialMeasure n p`. -/
theorem integral_occupancyProportion_multinomialMeasure (n r : ℕ) (p : StdSimplex NNReal ι) :
    ∫ k, occupancyProportion r k ∂multinomialMeasure n p = (n.choose r : ℝ) *
      (∑ i, (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (n - r)) / Fintype.card ι := by
  simp_rw [occupancyProportion_def]; rw [integral_div, integral_occupancyCount_multinomialMeasure]

/-- Exact second factorial moment of `occupancyCount r` under `multinomialMeasure n p`. -/
theorem integral_occupancyCount_mul_sub_one_multinomialMeasure [DecidableEq ι] (n r : ℕ)
    (p : StdSimplex NNReal ι) :
    ∫ k, (occupancyCount r k : ℝ) * ((occupancyCount r k : ℝ) - 1) ∂multinomialMeasure n p =
      (trinomialCoeff n r r : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r *
        (p.weights j : ℝ) ^ r * (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - 2 * r) := by
  simp_rw [cast_occupancyCount_mul_sub_one_eq_sum,
    integral_sum_erase_boole_multinomialMeasure n r r p, show n - r - r = n - 2 * r by omega]

/-- Exact mixed product moment of `occupancyCount r` and `occupancyCount t` (`r ≠ t`). -/
theorem integral_occupancyCount_mul_multinomialMeasure [DecidableEq ι] (n : ℕ)
    (p : StdSimplex NNReal ι) {r t : ℕ} (hrt : r ≠ t) :
    ∫ k, (occupancyCount r k : ℝ) * (occupancyCount t k : ℝ) ∂multinomialMeasure n p =
      (trinomialCoeff n r t : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r *
        (p.weights j : ℝ) ^ t * (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t) := by
  simp_rw [cast_occupancyCount_mul_eq_sum hrt, integral_sum_erase_boole_multinomialMeasure]

/-- Exact variance of `occupancyCount r` under `multinomialMeasure n p`. -/
theorem variance_occupancyCount_multinomialMeasure [DecidableEq ι] (n r : ℕ)
    (p : StdSimplex NNReal ι) :
    Var[fun k ↦ (occupancyCount r k : ℝ); multinomialMeasure n p] =
      (trinomialCoeff n r r : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r *
        (p.weights j : ℝ) ^ r * (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - 2 * r)) +
      (∫ k, (occupancyCount r k : ℝ) ∂multinomialMeasure n p) -
      (∫ k, (occupancyCount r k : ℝ) ∂multinomialMeasure n p) ^ 2 := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  rw [variance_eq_sub (memLp_occupancyCount_multinomialMeasure n r p)]
  have hsq : (fun k : ι → ℕ ↦ (occupancyCount r k : ℝ) ^ 2) = fun k ↦
    (occupancyCount r k : ℝ) * ((occupancyCount r k : ℝ) - 1) + (occupancyCount r k : ℝ) := by
    funext k; ring
  simp only [Pi.pow_apply]; rw [hsq, integral_add (integrable_multinomialMeasure _ n p)
    (integrable_multinomialMeasure _ n p), integral_occupancyCount_mul_sub_one_multinomialMeasure]

/-- Exact variance of `occupancyProportion r` under `multinomialMeasure n p`. -/
theorem variance_occupancyProportion_multinomialMeasure (n r : ℕ) (p : StdSimplex NNReal ι) :
    Var[occupancyProportion r; multinomialMeasure n p] =
      Var[fun k ↦ (occupancyCount r k : ℝ); multinomialMeasure n p] / (Fintype.card ι : ℝ) ^ 2 := by
  rw [show (occupancyProportion r : (ι → ℕ) → ℝ) =
      fun k ↦ (occupancyCount r k : ℝ) * (Fintype.card ι : ℝ)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _, variance_mul_const, div_eq_mul_inv, inv_pow]

/-- Exact covariance of `occupancyCount r` and `occupancyCount t` (`r ≠ t`). -/
theorem covariance_occupancyCount_multinomialMeasure [DecidableEq ι] (n : ℕ)
    (p : StdSimplex NNReal ι) {r t : ℕ} (hrt : r ≠ t) :
    cov[fun k ↦ (occupancyCount r k : ℝ), fun k ↦ (occupancyCount t k : ℝ);
        multinomialMeasure n p] =
      (trinomialCoeff n r t : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r *
        (p.weights j : ℝ) ^ t * (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t)) -
      (∫ k, (occupancyCount r k : ℝ) ∂multinomialMeasure n p) *
        (∫ k, (occupancyCount t k : ℝ) ∂multinomialMeasure n p) := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  rw [covariance_eq_sub (memLp_occupancyCount_multinomialMeasure n r p)
    (memLp_occupancyCount_multinomialMeasure n t p)]
  simp only [Pi.mul_apply]; rw [integral_occupancyCount_mul_multinomialMeasure n p hrt]

/-- Exact scaling relation between the covariance of `occupancyProportion` and `occupancyCount`. -/
theorem covariance_occupancyProportion_multinomialMeasure (n : ℕ) (p : StdSimplex NNReal ι)
    (r t : ℕ) : cov[occupancyProportion r, occupancyProportion t; multinomialMeasure n p] =
      cov[fun k ↦ (occupancyCount r k : ℝ), fun k ↦ (occupancyCount t k : ℝ);
          multinomialMeasure n p] / (Fintype.card ι : ℝ) ^ 2 := by
  rw [show (occupancyProportion r : (ι → ℕ) → ℝ) = fun k ↦ (occupancyCount r k : ℝ) / Fintype.card ι
      from rfl, show (occupancyProportion t : (ι → ℕ) → ℝ) =
      fun k ↦ (occupancyCount t k : ℝ) / Fintype.card ι from rfl,
    covariance_fun_div_left, covariance_fun_div_right, div_div, sq]
end Moments

/-! ### Uniform-Box Randomization Representation -/

noncomputable section UniformRandomization
section MeasurableBox
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma offDiag_sum_eq_indepFun_diff [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ι} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformOn (Set.univ : Set ι)) P)
    (hY : HasLaw Y (uniformOn (Set.univ : Set ι)) P) (n r t : ℕ) (p : StdSimplex NNReal ι) :
    ((∑ i : ι, ∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r * (p.weights j : ℝ) ^ t *
        (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t)) / (Fintype.card ι : ℝ) ^ 2) =
      (∫ ω, (p.weights (X ω) : ℝ) ^ r * (p.weights (Y ω) : ℝ) ^ t *
          max (1 - (p.weights (X ω) : ℝ) - (p.weights (Y ω) : ℝ)) 0 ^ (n - r - t) ∂P) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ ω, (p.weights (X ω) : ℝ) ^ (r + t) *
          max (1 - 2 * (p.weights (X ω) : ℝ)) 0 ^ (n - r - t) ∂P := by
  have : Nonempty ι := p.nonempty
  have hU : IsProbabilityMeasure (uniformOn (Set.univ : Set ι)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff]
    have hmap := congr_arg (fun ν : Measure ι ↦ ν Set.univ) hX.map_eq
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
      Set.preimage_univ] at hmap; exact hmap.trans hU.measure_univ
  set G : ι × ι → ℝ := fun z ↦ (p.weights z.1 : ℝ) ^ r * (p.weights z.2 : ℝ) ^ t *
    max (1 - (p.weights z.1 : ℝ) - (p.weights z.2 : ℝ)) 0 ^ (n - r - t)
  have hoff : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r * (p.weights j : ℝ) ^ t *
      (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t)) =
      (∑ i : ι, ∑ j : ι, G (i, j)) - ∑ i : ι, G (i, i) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase : (∑ j ∈ Finset.univ.erase i, (p.weights i : ℝ) ^ r * (p.weights j : ℝ) ^ t *
        (1 - (p.weights i : ℝ) - (p.weights j : ℝ)) ^ (n - r - t)) =
        ∑ j ∈ Finset.univ.erase i, G (i, j) := Finset.sum_congr rfl fun j hj ↦ by
      simp [G, max_eq_left (sub_two_weights_nonneg_of_ne p (Finset.ne_of_mem_erase hj).symm)]
    rw [herase]; linarith [Finset.add_sum_erase Finset.univ (fun j ↦ G (i, j)) (Finset.mem_univ i)]
  have hint1 := (hXY.hasLaw_prod hX hY).integral_comp (f := G)
    Measurable.of_discrete.aestronglyMeasurable
  have hint2 := hX.integral_comp (f := fun x : ι ↦ (p.weights x : ℝ) ^ (r + t) *
    max (1 - 2 * (p.weights x : ℝ)) 0 ^ (n - r - t)) Measurable.of_discrete.aestronglyMeasurable
  simp only [Function.comp_def] at hint1 hint2
  rw [hint1, hint2, integral_prod G Integrable.of_finite]
  simp_rw [integral_uniformOn_univ, smul_eq_mul, ← Finset.mul_sum]
  have hdiag (x : ι) : G (x, x) =
      (p.weights x : ℝ) ^ (r + t) * max (1 - 2 * (p.weights x : ℝ)) 0 ^ (n - r - t) := by
    simp only [G, show 1 - (p.weights x : ℝ) - (p.weights x : ℝ) = 1 - 2 * (p.weights x : ℝ) by
      ring, pow_add]
  simp_rw [← hdiag]; rw [hoff]; ring

/-- Uniform-box randomization formula for `𝔼[occupancyProportion r]` over `uniformOn Set.univ`. -/
theorem integral_occupancyProportion_eq_uniformOn (n r : ℕ) (p : StdSimplex NNReal ι) :
    ∫ k, occupancyProportion r k ∂multinomialMeasure n p =
      (n.choose r : ℝ) * ∫ x, (p.weights x : ℝ) ^ r * (1 - (p.weights x : ℝ)) ^ (n - r)
        ∂uniformOn (Set.univ : Set ι) := by
  rw [integral_occupancyProportion_multinomialMeasure, integral_uniformOn_univ]
  simp only [smul_eq_mul]; ring

/-- Uniform-box randomization formula for `𝔼[occupancyProportion r]` via `HasLaw`. -/
theorem integral_occupancyProportion_of_hasLaw_uniformOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ι} (hX : HasLaw X (uniformOn (Set.univ : Set ι)) P)
    (n r : ℕ) (p : StdSimplex NNReal ι) :
    ∫ k, occupancyProportion r k ∂multinomialMeasure n p = (n.choose r : ℝ) *
      ∫ ω, (p.weights (X ω) : ℝ) ^ r * (1 - (p.weights (X ω) : ℝ)) ^ (n - r) ∂P := by
  rw [integral_occupancyProportion_eq_uniformOn]; congr 1
  exact (hX.integral_comp Measurable.of_discrete.aestronglyMeasurable).symm

/-- Uniform-box randomization formula for `Var[occupancyProportion r]` via `IndepFun`. -/
theorem variance_occupancyProportion_of_indepFun_uniformOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ι} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformOn (Set.univ : Set ι)) P)
    (hY : HasLaw Y (uniformOn (Set.univ : Set ι)) P) (n r : ℕ) (p : StdSimplex NNReal ι) :
    Var[occupancyProportion r; multinomialMeasure n p] = (trinomialCoeff n r r : ℝ) *
      ((∫ ω, (p.weights (X ω) : ℝ) ^ r * (p.weights (Y ω) : ℝ) ^ r *
          max (1 - (p.weights (X ω) : ℝ) - (p.weights (Y ω) : ℝ)) 0 ^ (n - r - r) ∂P) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ ω, (p.weights (X ω) : ℝ) ^ (r + r) *
          max (1 - 2 * (p.weights (X ω) : ℝ)) 0 ^ (n - r - r) ∂P) -
      (∫ k, occupancyProportion r k ∂multinomialMeasure n p) *
        (∫ k, occupancyProportion r k ∂multinomialMeasure n p) +
      (Fintype.card ι : ℝ)⁻¹ * ∫ k, occupancyProportion r k ∂multinomialMeasure n p := by
  classical
  have : Nonempty ι := p.nonempty
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmean : ∫ k, occupancyProportion r k ∂multinomialMeasure n p =
      (∫ k, (occupancyCount r k : ℝ) ∂multinomialMeasure n p) / Fintype.card ι :=
    integral_div _ _
  rw [variance_occupancyProportion_multinomialMeasure, variance_occupancyCount_multinomialMeasure]
  simp_rw [show n - 2 * r = n - r - r by omega]
  rw [hmean, ← offDiag_sum_eq_indepFun_diff hXY hX hY n r r p]; field_simp [hcard]; ring

/-- Uniform-box randomization formula for `cov[occupancyProportion r, occupancyProportion t]`
(`r ≠ t`) via `IndepFun`. -/
theorem covariance_occupancyProportion_of_indepFun_uniformOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ι} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformOn (Set.univ : Set ι)) P)
    (hY : HasLaw Y (uniformOn (Set.univ : Set ι)) P)
    (n : ℕ) (p : StdSimplex NNReal ι) {r t : ℕ} (hrt : r ≠ t) :
    cov[occupancyProportion r, occupancyProportion t; multinomialMeasure n p] =
      (trinomialCoeff n r t : ℝ) *
        ((∫ ω, (p.weights (X ω) : ℝ) ^ r * (p.weights (Y ω) : ℝ) ^ t *
            max (1 - (p.weights (X ω) : ℝ) - (p.weights (Y ω) : ℝ)) 0 ^ (n - r - t) ∂P) -
          (Fintype.card ι : ℝ)⁻¹ * ∫ ω, (p.weights (X ω) : ℝ) ^ (r + t) *
            max (1 - 2 * (p.weights (X ω) : ℝ)) 0 ^ (n - r - t) ∂P) -
      (∫ k, occupancyProportion r k ∂multinomialMeasure n p) *
        (∫ k, occupancyProportion t k ∂multinomialMeasure n p) := by
  classical
  have hmean (m : ℕ) : ∫ k, occupancyProportion m k ∂multinomialMeasure n p =
      (∫ k, (occupancyCount m k : ℝ) ∂multinomialMeasure n p) / Fintype.card ι := integral_div _ _
  rw [covariance_occupancyProportion_multinomialMeasure,
    covariance_occupancyCount_multinomialMeasure n p hrt, hmean r, hmean t,
    ← offDiag_sum_eq_indepFun_diff hXY hX hY n r t p]; ring

/-- Uniform-box randomization formula for `Var[occupancyProportion r]` over `uniformOn Set.univ`. -/
theorem variance_occupancyProportion_eq_uniformOn (n r : ℕ) (p : StdSimplex NNReal ι) :
    Var[occupancyProportion r; multinomialMeasure n p] = (trinomialCoeff n r r : ℝ) *
      ((∫ z : ι × ι, (p.weights z.1 : ℝ) ^ r * (p.weights z.2 : ℝ) ^ r *
          max (1 - (p.weights z.1 : ℝ) - (p.weights z.2 : ℝ)) 0 ^ (n - r - r)
          ∂(uniformOn (Set.univ : Set ι)).prod (uniformOn (Set.univ : Set ι))) -
        (Fintype.card ι : ℝ)⁻¹ * ∫ x : ι, (p.weights x : ℝ) ^ (r + r) *
          max (1 - 2 * (p.weights x : ℝ)) 0 ^ (n - r - r) ∂uniformOn (Set.univ : Set ι)) -
      (∫ k, occupancyProportion r k ∂multinomialMeasure n p) *
        (∫ k, occupancyProportion r k ∂multinomialMeasure n p) +
      (Fintype.card ι : ℝ)⁻¹ * ∫ k, occupancyProportion r k ∂multinomialMeasure n p := by
  have : Nonempty ι := p.nonempty; let μ := uniformOn (Set.univ : Set ι)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hf := (measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  rw [variance_occupancyProportion_of_indepFun_uniformOn
    (indepFun_prod measurable_id measurable_id) hf (measurePreserving_snd (μ := μ) (ν := μ)).hasLaw]
  have hint := hf.integral_comp (f := fun x : ι ↦ (p.weights x : ℝ) ^ (r + r) *
    max (1 - 2 * (p.weights x : ℝ)) 0 ^ (n - r - r)) Measurable.of_discrete.aestronglyMeasurable
  simp only [Function.comp_def] at hint; simp only [id_eq]; rw [hint]

/-- Uniform-box randomization formula for `cov[occupancyProportion r, occupancyProportion t]`
(`r ≠ t`) over `uniformOn Set.univ`. -/
theorem covariance_occupancyProportion_eq_uniformOn
    (n : ℕ) (p : StdSimplex NNReal ι) {r t : ℕ} (hrt : r ≠ t) :
    cov[occupancyProportion r, occupancyProportion t; multinomialMeasure n p] =
      (trinomialCoeff n r t : ℝ) *
        ((∫ z : ι × ι, (p.weights z.1 : ℝ) ^ r * (p.weights z.2 : ℝ) ^ t *
            max (1 - (p.weights z.1 : ℝ) - (p.weights z.2 : ℝ)) 0 ^ (n - r - t)
            ∂(uniformOn (Set.univ : Set ι)).prod (uniformOn (Set.univ : Set ι))) -
          (Fintype.card ι : ℝ)⁻¹ * ∫ x : ι, (p.weights x : ℝ) ^ (r + t) *
            max (1 - 2 * (p.weights x : ℝ)) 0 ^ (n - r - t) ∂uniformOn (Set.univ : Set ι)) -
      (∫ k, occupancyProportion r k ∂multinomialMeasure n p) *
        (∫ k, occupancyProportion t k ∂multinomialMeasure n p) := by
  have : Nonempty ι := p.nonempty; let μ := uniformOn (Set.univ : Set ι)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hf := (measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  rw [covariance_occupancyProportion_of_indepFun_uniformOn (indepFun_prod measurable_id
    measurable_id) hf (measurePreserving_snd (μ := μ) (ν := μ)).hasLaw n p hrt]
  have hint := hf.integral_comp (f := fun x : ι ↦ (p.weights x : ℝ) ^ (r + t) *
    max (1 - 2 * (p.weights x : ℝ)) 0 ^ (n - r - t)) Measurable.of_discrete.aestronglyMeasurable
  simp only [Function.comp_def] at hint; simp only [id_eq]; rw [hint]
end MeasurableBox

/-- When all cell weights are at most `1 / 2`, `max (1 - p_x - p_y) 0 = 1 - p_x - p_y`. -/
theorem max_one_sub_two_weights_eq_of_le_half {ι : Type*} {p : StdSimplex NNReal ι}
    (hp : ∀ i, (p.weights i : ℝ) ≤ 1 / 2) (x y : ι) :
    max (1 - (p.weights x : ℝ) - (p.weights y : ℝ)) 0 =
      1 - (p.weights x : ℝ) - (p.weights y : ℝ) := max_eq_left (by linarith [hp x, hp y])

/-- When all cell weights are at most `1 / 2`, `max (1 - 2 * p_x) 0 = 1 - 2 * p_x`. -/
theorem max_one_sub_two_mul_weight_eq_of_le_half {ι : Type*} {p : StdSimplex NNReal ι}
    (hp : ∀ i, (p.weights i : ℝ) ≤ 1 / 2) (x : ι) :
    max (1 - 2 * (p.weights x : ℝ)) 0 = 1 - 2 * (p.weights x : ℝ) :=
  max_eq_left (by linarith [hp x])
end UniformRandomization

/-! ### Pushforward Transfer via `HasLaw` and Independent Categorical Ball Placements -/

noncomputable section SamplingTransfer
section HasLawTransfer
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {P : Measure Ω} {K : Ω → ι → ℕ} {n : ℕ} {p : StdSimplex NNReal ι}

private lemma HasLaw.variance_comp_eq (hK : HasLaw K (multinomialMeasure n p) P)
    {f : (ι → ℕ) → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (K ω); P] = Var[f; multinomialMeasure n p] := by
  have hm1 : AEMeasurable (fun ω ↦ f (K ω)) P := hf.comp_aemeasurable hK.aemeasurable
  rw [← covariance_self hm1, ← covariance_self hf.aemeasurable]
  exact hK.covariance_fun_comp hf.aemeasurable hf.aemeasurable

/-- Expected cell occupancy count of any random count vector `K` with law `multinomialMeasure`. -/
theorem HasLaw.integral_occupancyCount (hK : HasLaw K (multinomialMeasure n p) P) (r : ℕ) :
    ∫ ω, (occupancyCount r (K ω) : ℝ) ∂P =
      (n.choose r : ℝ) * ∑ i, (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (n - r) :=
  (hK.integral_comp (f := fun k ↦ (occupancyCount r k : ℝ)) (by fun_prop)).trans
    (integral_occupancyCount_multinomialMeasure n r p)

/-- Expected empirical occupancy proportion of `K` with law `multinomialMeasure`. -/
theorem HasLaw.integral_occupancyProportion (hK : HasLaw K (multinomialMeasure n p) P) (r : ℕ) :
    ∫ ω, occupancyProportion r (K ω) ∂P = (n.choose r : ℝ) *
      (∑ i, (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (n - r)) / Fintype.card ι :=
  (hK.integral_comp (f := occupancyProportion r) (by fun_prop)).trans
    (integral_occupancyProportion_multinomialMeasure n r p)

/-- Variance of the cell occupancy count of `K` with law `multinomialMeasure`. -/
theorem HasLaw.variance_occupancyCount (hK : HasLaw K (multinomialMeasure n p) P) (r : ℕ) :
    Var[fun ω ↦ (occupancyCount r (K ω) : ℝ); P] =
      Var[fun k ↦ (occupancyCount r k : ℝ); multinomialMeasure n p] :=
  HasLaw.variance_comp_eq hK (f := fun k ↦ (occupancyCount r k : ℝ)) (by fun_prop)

/-- Variance of the empirical occupancy proportion of `K` with law `multinomialMeasure`. -/
theorem HasLaw.variance_occupancyProportion (hK : HasLaw K (multinomialMeasure n p) P) (r : ℕ) :
    Var[fun ω ↦ occupancyProportion r (K ω); P] =
      Var[occupancyProportion r; multinomialMeasure n p] :=
  HasLaw.variance_comp_eq hK (measurable_occupancyProportion r)

/-- Covariance of cell occupancy counts of `K` with law `multinomialMeasure`. -/
theorem HasLaw.covariance_occupancyCount (hK : HasLaw K (multinomialMeasure n p) P) (r t : ℕ) :
    cov[fun ω ↦ (occupancyCount r (K ω) : ℝ), fun ω ↦ (occupancyCount t (K ω) : ℝ); P] =
      cov[fun k ↦ (occupancyCount r k : ℝ), fun k ↦ (occupancyCount t k : ℝ);
          multinomialMeasure n p] :=
  hK.covariance_fun_comp (f := fun k ↦ (occupancyCount r k : ℝ))
    (g := fun k ↦ (occupancyCount t k : ℝ)) (by fun_prop) (by fun_prop)

/-- Covariance of empirical occupancy proportions of `K` with law `multinomialMeasure`. -/
theorem HasLaw.covariance_occupancyProportion (hK : HasLaw K (multinomialMeasure n p) P) (r t : ℕ) :
    cov[fun ω ↦ occupancyProportion r (K ω), fun ω ↦ occupancyProportion t (K ω); P] =
      cov[occupancyProportion r, occupancyProportion t; multinomialMeasure n p] :=
  hK.covariance_fun_comp (f := occupancyProportion r) (g := occupancyProportion t)
    (by fun_prop) (by fun_prop)
end HasLawTransfer

section CategoricalBallPlacement
variable {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype J] {P : Measure Ω} {p : StdSimplex ℝ≥0 ι} {X : J → Ω → ι}

private lemma hasLaw_univ_card_filter (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) :
    HasLaw (fun ω i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card)
      (multinomialMeasure (Fintype.card J) p) P := by
  simpa using hind.hasLaw_card_filter_multinomialMeasure hX Finset.univ

/-- Expected cell occupancy count for i.i.d. categorical ball placements `X : J → Ω → ι`. -/
theorem iIndepFun.integral_occupancyCount_categoricalMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (r : ℕ) :
    ∫ ω, (occupancyCount r (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card) : ℝ) ∂P =
      ((Fintype.card J).choose r : ℝ) *
        ∑ i, (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (Fintype.card J - r) :=
  HasLaw.integral_occupancyCount (hasLaw_univ_card_filter hind hX) r

/-- Expected empirical occupancy proportion for i.i.d. categorical ball placements `X`. -/
theorem iIndepFun.integral_occupancyProportion_categoricalMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (r : ℕ) :
    ∫ ω, occupancyProportion r (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card) ∂P =
      ((Fintype.card J).choose r : ℝ) *
        (∑ i, (p.weights i : ℝ) ^ r * (1 - (p.weights i : ℝ)) ^ (Fintype.card J - r)) /
        Fintype.card ι :=
  HasLaw.integral_occupancyProportion (hasLaw_univ_card_filter hind hX) r

/-- Variance of the cell occupancy count for i.i.d. categorical ball placements `X`. -/
theorem iIndepFun.variance_occupancyCount_categoricalMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (r : ℕ) :
    Var[fun ω ↦ (occupancyCount r (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card) : ℝ); P] =
      Var[fun k ↦ (occupancyCount r k : ℝ); multinomialMeasure (Fintype.card J) p] :=
  HasLaw.variance_occupancyCount (hasLaw_univ_card_filter hind hX) r

/-- Variance of the empirical occupancy proportion for i.i.d. categorical ball placements `X`. -/
theorem iIndepFun.variance_occupancyProportion_categoricalMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (r : ℕ) :
    Var[fun ω ↦ occupancyProportion r (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card); P] =
      Var[occupancyProportion r; multinomialMeasure (Fintype.card J) p] :=
  HasLaw.variance_occupancyProportion (hasLaw_univ_card_filter hind hX) r

/-- Covariance of cell occupancy counts for i.i.d. categorical ball placements `X`. -/
theorem iIndepFun.covariance_occupancyCount_categoricalMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (r t : ℕ) :
    cov[fun ω ↦ (occupancyCount r (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card) : ℝ),
        fun ω ↦ (occupancyCount t (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card) : ℝ); P] =
      cov[fun k ↦ (occupancyCount r k : ℝ), fun k ↦ (occupancyCount t k : ℝ);
          multinomialMeasure (Fintype.card J) p] :=
  HasLaw.covariance_occupancyCount (hasLaw_univ_card_filter hind hX) r t

/-- Covariance of empirical occupancy proportions for i.i.d. categorical ball placements `X`. -/
theorem iIndepFun.covariance_occupancyProportion_categoricalMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (r t : ℕ) :
    cov[fun ω ↦ occupancyProportion r (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card),
        fun ω ↦ occupancyProportion t (fun i ↦ (Finset.univ.filter fun j ↦ X j ω = i).card); P] =
      cov[occupancyProportion r, occupancyProportion t; multinomialMeasure (Fintype.card J) p] :=
  HasLaw.covariance_occupancyProportion (hasLaw_univ_card_filter hind hX) r t
end CategoricalBallPlacement
end SamplingTransfer

/-! ### Concrete Heterogeneous Three-Box Benchmark Witness -/

noncomputable section Witness

private def finThreeHeterogeneousSimplex : StdSimplex NNReal (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 / 2 : NNReal), (1 / 3 : NNReal), (1 / 6 : NNReal)]
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ext; push_cast; norm_num

private lemma integral_occupancyCount_finThree (r : ℕ) :
    ∫ k, (occupancyCount r k : ℝ) ∂multinomialMeasure 2 finThreeHeterogeneousSimplex =
      (Nat.choose 2 r : ℝ) * ((1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (2 - r) +
        (1 / 3 : ℝ) ^ r * (2 / 3 : ℝ) ^ (2 - r) + (1 / 6 : ℝ) ^ r * (5 / 6 : ℝ) ^ (2 - r)) := by
  rw [integral_occupancyCount_multinomialMeasure, Fin.sum_univ_three]
  simp only [finThreeHeterogeneousSimplex, Finsupp.coe_equivFunOnFinite_symm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

private lemma erase_sum_finThree_zero (t : ℕ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, (finThreeHeterogeneousSimplex.weights i : ℝ) ^ 0 *
      (finThreeHeterogeneousSimplex.weights j : ℝ) ^ t *
      (1 - (finThreeHeterogeneousSimplex.weights i : ℝ) -
        (finThreeHeterogeneousSimplex.weights j : ℝ)) ^ (2 - t)) =
      (1 / 3 : ℝ) ^ t * (1 / 6 : ℝ) ^ (2 - t) + (1 / 6 : ℝ) ^ t * (1 / 3 : ℝ) ^ (2 - t) +
      (1 / 2 : ℝ) ^ t * (1 / 6 : ℝ) ^ (2 - t) + (1 / 6 : ℝ) ^ t * (1 / 2 : ℝ) ^ (2 - t) +
      (1 / 2 : ℝ) ^ t * (1 / 3 : ℝ) ^ (2 - t) + (1 / 3 : ℝ) ^ t * (1 / 2 : ℝ) ^ (2 - t) := by
  rw [Fin.sum_univ_three, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    finThreeHeterogeneousSimplex, Finsupp.coe_equivFunOnFinite_symm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- Concrete non-vacuity and exact numerical moment benchmark for `n = 2` balls in `Fin 3` with
heterogeneous probability vector `(1/2, 1/3, 1/6)`. -/
private theorem witness_multinomialOccupancy_fin3 :
    ∃ p : StdSimplex NNReal (Fin 3),
      (p.weights 0 : ℝ) = 1 / 2 ∧ (p.weights 1 : ℝ) = 1 / 3 ∧ (p.weights 2 : ℝ) = 1 / 6 ∧
      ∫ k, (occupancyCount 0 k : ℝ) ∂multinomialMeasure 2 p = 25 / 18 ∧
      ∫ k, (occupancyCount 1 k : ℝ) ∂multinomialMeasure 2 p = 11 / 9 ∧
      ∫ k, (occupancyCount 2 k : ℝ) ∂multinomialMeasure 2 p = 7 / 18 ∧
      ∫ k, (occupancyCount 0 k : ℝ) * ((occupancyCount 0 k : ℝ) - 1) ∂multinomialMeasure 2 p =
        7 / 9 ∧
      ∫ k, (occupancyCount 0 k : ℝ) * (occupancyCount 2 k : ℝ) ∂multinomialMeasure 2 p = 7 / 9 ∧
      Var[fun k ↦ (occupancyCount 0 k : ℝ); multinomialMeasure 2 p] = 77 / 324 ∧
      cov[fun k ↦ (occupancyCount 0 k : ℝ), fun k ↦ (occupancyCount 2 k : ℝ);
          multinomialMeasure 2 p] = 77 / 324 ∧
      Var[occupancyProportion 0; multinomialMeasure 2 p] = 77 / 2916 ∧
      cov[occupancyProportion 0, occupancyProportion 2; multinomialMeasure 2 p] = 77 / 2916 := by
  let p := finThreeHeterogeneousSimplex
  have hE0 : ∫ k, (occupancyCount 0 k : ℝ) ∂multinomialMeasure 2 p = 25 / 18 := by
    rw [integral_occupancyCount_finThree]; norm_num
  have hE2 : ∫ k, (occupancyCount 2 k : ℝ) ∂multinomialMeasure 2 p = 7 / 18 := by
    rw [integral_occupancyCount_finThree]; norm_num
  have hV0 : Var[fun k ↦ (occupancyCount 0 k : ℝ); multinomialMeasure 2 p] = 77 / 324 := by
    rw [variance_occupancyCount_multinomialMeasure, show 2 - 2 * 0 = 2 - 0 by rfl,
      erase_sum_finThree_zero 0, hE0]; norm_num [trinomialCoeff_def]
  have hC02 : cov[fun k ↦ (occupancyCount 0 k : ℝ), fun k ↦ (occupancyCount 2 k : ℝ);
      multinomialMeasure 2 p] = 77 / 324 := by
    rw [covariance_occupancyCount_multinomialMeasure 2 p (by decide), show 2 - 0 - 2 = 2 - 2 by rfl,
      erase_sum_finThree_zero 2, hE0, hE2]; norm_num [trinomialCoeff_def]
  refine ⟨p, by simp [p, finThreeHeterogeneousSimplex], by simp [p, finThreeHeterogeneousSimplex],
    by simp [p, finThreeHeterogeneousSimplex], hE0,
    by rw [integral_occupancyCount_finThree]; norm_num, hE2,
    by rw [integral_occupancyCount_mul_sub_one_multinomialMeasure,
         show 2 - 2 * 0 = 2 - 0 by rfl, erase_sum_finThree_zero 0]; norm_num [trinomialCoeff_def],
    by rw [integral_occupancyCount_mul_multinomialMeasure 2 p (by decide),
         show 2 - 0 - 2 = 2 - 2 by rfl, erase_sum_finThree_zero 2]; norm_num [trinomialCoeff_def],
    hV0, hC02,
    by rw [variance_occupancyProportion_multinomialMeasure, hV0, Fintype.card_fin]; norm_num,
    by rw [covariance_occupancyProportion_multinomialMeasure, hC02, Fintype.card_fin]; norm_num⟩
end Witness

end PaperLib.ProbabilityTheory
