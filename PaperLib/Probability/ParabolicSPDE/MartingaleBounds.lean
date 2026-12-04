module

public import PaperLib.Probability.ParabolicSPDE.MeasureApproximation
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.MaximalInequality.L2

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.Order.Compact

/-!
# Martingale Increment Orthogonality and Continuous-Time Doob's $L^2$ Maximal Inequality

This module provides (under standard Lean axioms) martingale bounds needed for the Perkins–Walsh
stochastic calculus of
measure-valued diffusions:

1. Weighted elementary quadratic comparison inequalities used to pass to the limit in quadratic
   variations and cross-variation terms without requiring Banach-space Cauchy–Schwarz boilerplate.
2. Increment orthogonality and telescoping identities for square-integrable martingales along
   uniform partitions `uniformGrid s t n`.
3. Continuous-time Doob's $L^2$ maximal inequality for pathwise-continuous nonnegative
   square-integrable martingales `Z : ℝ≥0 → Ω → ℝ`, yielding `StronglyMeasurable[ℱ t]`, `MemLp 2`,
   `Integrable (· ^ 2)`, and `∫ (runningSup Z t)^2 ≤ 4 ∫ (Z t)^2` via nested dyadic grids and
   monotone convergence from `TauCeti`'s discrete `Submartingale.integral_sq_partialSups_le`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Weighted Quadratic Comparison Inequalities -/

section WeightedComparison

/-- Elementary weighted bound `|a^2 - b^2| ≤ (1 + ε⁻¹) (a - b)^2 + ε b^2` for `ε > 0`. -/
theorem abs_sq_sub_sq_le_weighted {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |a ^ 2 - b ^ 2| ≤ (1 + ε⁻¹) * (a - b) ^ 2 + ε * b ^ 2 := by
  have h1 : 2 * |a - b| * |b| ≤ ε⁻¹ * (a - b) ^ 2 + ε * b ^ 2 := by
    have hsq : 0 ≤ (|a - b| - ε * |b|) ^ 2 := sq_nonneg _
    have hmul : 2 * ε * (|a - b| * |b|) ≤ (a - b) ^ 2 + ε ^ 2 * b ^ 2 := by
      have hab : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
      have hb : |b| ^ 2 = b ^ 2 := sq_abs _
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul hε.le
    have hL : 2 * ε * (|a - b| * |b|) / ε = 2 * |a - b| * |b| := by field_simp
    have hR : ((a - b) ^ 2 + ε ^ 2 * b ^ 2) / ε = ε⁻¹ * (a - b) ^ 2 + ε * b ^ 2 := by
      field_simp
    linarith
  have hdiff : |a ^ 2 - b ^ 2| ≤ (a - b) ^ 2 + 2 * |a - b| * |b| := by
    have heq : a ^ 2 - b ^ 2 = (a - b) ^ 2 + 2 * (a - b) * b := by ring
    rw [heq]
    calc |(a - b) ^ 2 + 2 * (a - b) * b|
        ≤ |(a - b) ^ 2| + |2 * (a - b) * b| := abs_add_le _ _
      _ = (a - b) ^ 2 + 2 * |a - b| * |b| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos two_pos]
  linarith

/-- Elementary weighted bound `|2 a b| ≤ ε⁻¹ a^2 + ε b^2` for `ε > 0`. -/
theorem abs_two_mul_le_weighted {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |2 * a * b| ≤ ε⁻¹ * a ^ 2 + ε * b ^ 2 := by
  have hsq : 0 ≤ (|a| - ε * |b|) ^ 2 := sq_nonneg _
  have hmul : 2 * ε * (|a| * |b|) ≤ a ^ 2 + ε ^ 2 * b ^ 2 := by
    have ha : |a| ^ 2 = a ^ 2 := sq_abs _
    have hb : |b| ^ 2 = b ^ 2 := sq_abs _
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul hε.le
  have hL : 2 * ε * (|a| * |b|) / ε = |2 * a * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; field_simp
  have hR : (a ^ 2 + ε ^ 2 * b ^ 2) / ε = ε⁻¹ * a ^ 2 + ε * b ^ 2 := by field_simp
  linarith

/-- Limit transfer under a family of weighted quadratic error bounds. -/
theorem tendsto_of_abs_sub_le_weighted {u v d : ℕ → ℝ} {L : ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 L))
    (hv_nn : ∀ n, 0 ≤ v n)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ n, |u n - v n| ≤ (1 + ε⁻¹) * d n + ε * v n) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hB : 0 < |L| + 2 := by positivity
  set ε : ℝ := δ / (3 * (|L| + 2))
  have hε : 0 < ε := by positivity
  have h1ε : 0 < 1 + ε⁻¹ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hv) (min (δ / 3) 1) (lt_min (by positivity) one_pos)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hd) (δ / (3 * (1 + ε⁻¹))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hvn := hN₁ n (le_trans (le_max_left _ _) hn)
  have hdn := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at hvn ⊢
  rw [Real.dist_eq, sub_zero] at hdn
  have hv_lt : |v n - L| < δ / 3 := lt_of_lt_of_le hvn (min_le_left _ _)
  have hv_le : v n ≤ |L| + 1 := by
    have hv1 : |v n - L| < 1 := lt_of_lt_of_le hvn (min_le_right _ _)
    have htri := abs_sub_abs_le_abs_sub (v n) L
    rw [abs_of_nonneg (hv_nn n)] at htri
    linarith
  have hd_term : (1 + ε⁻¹) * d n < δ / 3 := by
    have hd_le : d n ≤ |d n| := le_abs_self _
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hd_le hdn) h1ε
    have hsimp : (1 + ε⁻¹) * (δ / (3 * (1 + ε⁻¹))) = δ / 3 := by field_simp
    linarith
  have hv_term : ε * v n < δ / 3 := by
    calc ε * v n ≤ ε * (|L| + 1) := mul_le_mul_of_nonneg_left hv_le hε.le
      _ < ε * (|L| + 2) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = δ / 3 := by dsimp [ε]; field_simp
  have huv := hbound ε hε n
  calc |u n - L| = |(u n - v n) + (v n - L)| := by ring_nf
    _ ≤ |u n - v n| + |v n - L| := abs_add_le _ _
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring

/-- Convergence to zero under a family of weighted cross-term bounds `|c n| ≤ ε⁻¹ a n + ε b n`. -/
theorem tendsto_zero_of_abs_le_weighted {c a b : ℕ → ℝ} {B : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ n, 0 ≤ b n ∧ b n ≤ B)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ n, |c n| ≤ ε⁻¹ * a n + ε * b n) :
    Tendsto c atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hBp : 0 < max B 0 + 1 := by positivity
  set ε : ℝ := δ / (2 * (max B 0 + 1))
  have hε : 0 < ε := by positivity
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha) (δ / (2 * ε⁻¹)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have han := hN n hn
  rw [Real.dist_eq, sub_zero] at han ⊢
  have ha_term : ε⁻¹ * a n < δ / 2 := by
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self _) han) hεinv
    have hsimp : ε⁻¹ * (δ / (2 * ε⁻¹)) = δ / 2 := by field_simp
    linarith
  have hb_term : ε * b n < δ / 2 := by
    have hb_le : b n ≤ max B 0 := (hb n).2.trans (le_max_left _ _)
    calc ε * b n ≤ ε * max B 0 := mul_le_mul_of_nonneg_left hb_le hε.le
      _ < ε * (max B 0 + 1) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = δ / 2 := by dsimp [ε]; field_simp
  linarith [hbound ε hε n]

end WeightedComparison

/-! ### 2. Martingale Increment Orthogonality and Telescoping -/

section MartingaleOrthogonality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- Increment orthogonality on an `ℱ s`-measurable event: for a martingale `M`, an `ℱ s`-strongly
measurable multiplier `a`, and `s ≤ t`, `∫_A a (M t - M s) = 0`. -/
theorem setIntegral_mul_sub_eq_zero {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) {a : Ω → ℝ} (ha : StronglyMeasurable[ℱ s] a)
    (has : Integrable (fun ω ↦ a ω * M s ω) P) (hat : Integrable (fun ω ↦ a ω * M t ω) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, a ω * (M t ω - M s ω) ∂P = 0 := by
  have hAm : MeasurableSet A := ℱ.le s A hA
  have haA : StronglyMeasurable[ℱ s] (A.indicator a) := ha.indicator hA
  have hmul_eq : ∀ r : ℝ≥0, (A.indicator a * M r) = A.indicator (fun ω ↦ a ω * M r ω) := by
    intro r; ext ω
    by_cases hω : ω ∈ A <;> simp [Pi.mul_apply, hω]
  have hint_t : Integrable (A.indicator a * M t) P := by
    rw [hmul_eq t]; exact hat.indicator hAm
  have he := condExp_mul_of_stronglyMeasurable_left haA hint_t (hM.integrable t)
  have hcond : P[A.indicator a * M t | ℱ s] =ᵐ[P] A.indicator a * M s :=
    he.trans ((EventuallyEq.refl _ _).mul (hM.condExp_ae_eq hst))
  have heq : ∫ ω, (A.indicator a * M t) ω ∂P = ∫ ω, (A.indicator a * M s) ω ∂P := by
    rw [← integral_condExp (ℱ.le s), integral_congr_ae hcond]
  rw [hmul_eq t, hmul_eq s, integral_indicator hAm, integral_indicator hAm] at heq
  have hsub : (fun ω ↦ a ω * (M t ω - M s ω)) =
      fun ω ↦ a ω * M t ω - a ω * M s ω := by ext ω; ring
  rw [hsub, integral_sub hat.integrableOn has.integrableOn, heq, sub_self]

/-- Square-increment orthogonality for an `L^2`-martingale on an `ℱ s`-measurable event:
`∫_A (M t - M s)^2 = ∫_A (M t)^2 - ∫_A (M s)^2`. -/
theorem setIntegral_sq_sub_eq_sq_sub {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (hMs : MemLp (M s) 2 P) (hMt : MemLp (M t) 2 P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (M t ω - M s ω) ^ 2 ∂P =
      ∫ ω in A, (M t ω) ^ 2 ∂P - ∫ ω in A, (M s ω) ^ 2 ∂P := by
  have hss : Integrable (fun ω ↦ M s ω * M s ω) P := by
    simpa only [Pi.mul_def] using hMs.integrable_mul hMs
  have hst_int : Integrable (fun ω ↦ M s ω * M t ω) P := by
    simpa only [Pi.mul_def] using hMs.integrable_mul hMt
  have horth := setIntegral_mul_sub_eq_zero hM hst (hM.stronglyAdapted s) hss hst_int hA
  have h2orth : ∫ ω in A, 2 * (M s ω * (M t ω - M s ω)) ∂P = 0 := by
    rw [integral_const_mul, horth, mul_zero]
  have hdec : (fun ω ↦ (M t ω - M s ω) ^ 2) =
      fun ω ↦ ((M t ω) ^ 2 - (M s ω) ^ 2) - 2 * (M s ω * (M t ω - M s ω)) := by
    ext ω; ring
  have hcross : Integrable (fun ω ↦ 2 * (M s ω * (M t ω - M s ω))) P := by
    have hmul : Integrable (fun ω ↦ M s ω * (M t ω - M s ω)) P := by
      have heq : (fun ω ↦ M s ω * (M t ω - M s ω)) =
          fun ω ↦ M s ω * M t ω - M s ω * M s ω := by ext ω; ring
      rw [heq]; exact hst_int.sub hss
    exact hmul.const_mul 2
  have hsq_sub : Integrable (fun ω ↦ (M t ω) ^ 2 - (M s ω) ^ 2) P :=
    hMt.integrable_sq.sub hMs.integrable_sq
  rw [hdec, integral_sub hsq_sub.integrableOn hcross.integrableOn, h2orth, sub_zero,
    integral_sub hMt.integrable_sq.integrableOn hMs.integrable_sq.integrableOn]

/-- Telescoping of squared martingale increments along `uniformGrid s t n`. -/
theorem setIntegral_sq_sub_eq_sum_increments {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hL2 : ∀ r : ℝ≥0, MemLp (M r) 2 P) {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (M t ω) ^ 2 ∂P - ∫ ω in A, (M s ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range (n + 1),
        ∫ ω in A, (M (uniformGrid s t n (k + 1)) ω - M (uniformGrid s t n k) ω) ^ 2 ∂P := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ∫ ω in A, (M (uniformGrid s t n (k + 1)) ω - M (uniformGrid s t n k) ω) ^ 2 ∂P =
        ∫ ω in A, (M (uniformGrid s t n (k + 1)) ω) ^ 2 ∂P -
          ∫ ω in A, (M (uniformGrid s t n k) ω) ^ 2 ∂P := by
    intro k _
    have hle : uniformGrid s t n k ≤ uniformGrid s t n (k + 1) :=
      uniformGrid_mono s t n (Nat.le_succ k)
    have hsk : s ≤ uniformGrid s t n k := by
      simpa [uniformGrid_zero] using uniformGrid_mono s t n (Nat.zero_le k)
    exact setIntegral_sq_sub_eq_sq_sub hM hle (hL2 _) (hL2 _) (ℱ.mono hsk A hA)
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub (fun k ↦ ∫ ω in A, (M (uniformGrid s t n k) ω) ^ 2 ∂P) (n + 1),
    uniformGrid_zero, uniformGrid_end hst]

/-- When `M^2 - Q` is a martingale, the `L^2`-increment integral equals the increment of `Q`. -/
theorem setIntegral_sq_sub_eq_setIntegral_sub_of_quadVar {M Q : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hbr : Martingale (fun r ω ↦ (M r ω) ^ 2 - Q r ω) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (hMs : MemLp (M s) 2 P) (hMt : MemLp (M t) 2 P)
    (hQs : Integrable (Q s) P) (hQt : Integrable (Q t) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (M t ω - M s ω) ^ 2 ∂P = ∫ ω in A, (Q t ω - Q s ω) ∂P := by
  have heq := hbr.setIntegral_eq hst hA
  rw [integral_sub hMs.integrable_sq.integrableOn hQs.integrableOn,
    integral_sub hMt.integrable_sq.integrableOn hQt.integrableOn] at heq
  rw [setIntegral_sq_sub_eq_sq_sub hM hst hMs hMt hA,
    integral_sub hQt.integrableOn hQs.integrableOn]
  linarith

end MartingaleOrthogonality

/-! ### 3. Continuous-Time Doob's $L^2$ Maximal Inequality -/

section DyadicGrid

/-- Dyadic grid point `min(k, 2^N) / 2^N * t` on `[0, t]`. -/
noncomputable def dyadicGrid (t : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  ((min k (2 ^ N) : ℕ) : ℝ≥0) / ((2 ^ N : ℕ) : ℝ≥0) * t

/-- The initial dyadic grid point is `0`. -/
@[simp] lemma dyadicGrid_zero (t : ℝ≥0) (N : ℕ) : dyadicGrid t N 0 = 0 := by
  simp [dyadicGrid]

/-- At index `2^N`, the dyadic grid reaches the right endpoint `t`. -/
@[simp] lemma dyadicGrid_end (t : ℝ≥0) (N : ℕ) : dyadicGrid t N (2 ^ N) = t := by
  simp [dyadicGrid]

/-- The dyadic grid is monotone in the step index `k`. -/
lemma dyadicGrid_mono (t : ℝ≥0) (N : ℕ) : Monotone (dyadicGrid t N) := by
  intro i j hij
  dsimp [dyadicGrid]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact_mod_cast min_le_min_right (2 ^ N) hij

/-- Every dyadic grid point lies in `[0, t]`. -/
lemma dyadicGrid_le (t : ℝ≥0) (N k : ℕ) : dyadicGrid t N k ≤ t := by
  have h1 : ((min k (2 ^ N) : ℕ) : ℝ≥0) / ((2 ^ N : ℕ) : ℝ≥0) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (pow_pos two_pos N))]
    exact_mod_cast min_le_right k (2 ^ N)
  calc dyadicGrid t N k ≤ 1 * t := mul_le_mul_of_nonneg_right h1 zero_le
    _ = t := one_mul t

/-- Refinement nesting: level `N` grid points embed into level `N + 1` at even indices. -/
lemma dyadicGrid_succ_two_mul (t : ℝ≥0) (N k : ℕ) :
    dyadicGrid t (N + 1) (2 * k) = dyadicGrid t N k := by
  have hmin : min (2 * k) (2 ^ (N + 1)) = 2 * min k (2 ^ N) := by
    rw [pow_succ', mul_min_of_nonneg _ _ (Nat.zero_le 2)]
  have h2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  dsimp [dyadicGrid]
  rw [hmin, pow_succ', Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ h2]

variable {Ω : Type*}

/-- Pathwise running supremum `sup_{s ∈ [0, t]} Z s ω`. -/
noncomputable def runningSup (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun s ↦ Z s ω) '' Icc 0 t)

/-- Any value of a continuous process `Z` at `s ≤ t` is bounded by `runningSup Z t`. -/
theorem le_runningSup {Z : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω))
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) : Z s ω ≤ runningSup Z t ω := by
  have hbdd : BddAbove ((fun u ↦ Z u ω) '' Icc 0 t) :=
    (isCompact_Icc.image (hcont ω)).bddAbove
  exact le_csSup hbdd ⟨s, ⟨zero_le, hst⟩, rfl⟩

/-- The running supremum of a nonnegative continuous process is nonnegative. -/
theorem runningSup_nonneg {Z : ℝ≥0 → Ω → ℝ} (hnonneg : ∀ s ω, 0 ≤ Z s ω)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) (t : ℝ≥0) (ω : Ω) :
    0 ≤ runningSup Z t ω :=
  (hnonneg 0 ω).trans (le_runningSup hcont zero_le ω)

/-- Dyadic discrete running maximum up to level `N` on `[0, t]`. -/
private noncomputable def dyadicSup (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N : ℕ) (ω : Ω) : ℝ :=
  partialSups (fun k ω ↦ Z (dyadicGrid t N k) ω) (2 ^ N) ω

private lemma dyadicSup_eq_sup' (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N : ℕ) (ω : Ω) :
    dyadicSup Z t N ω =
      (Finset.Iic (2 ^ N)).sup' Finset.nonempty_Iic (fun k ↦ Z (dyadicGrid t N k) ω) := by
  dsimp [dyadicSup]
  rw [Pi.partialSups_apply, partialSups_apply]

private lemma dyadicSup_nonneg {Z : ℝ≥0 → Ω → ℝ} (hnonneg : ∀ s ω, 0 ≤ Z s ω)
    (t : ℝ≥0) (N : ℕ) (ω : Ω) : 0 ≤ dyadicSup Z t N ω := by
  rw [dyadicSup_eq_sup']
  exact (hnonneg _ ω).trans
    (Finset.le_sup' (f := fun k ↦ Z (dyadicGrid t N k) ω)
      (Finset.mem_Iic.mpr (Nat.zero_le _)))

private lemma dyadicSup_le_runningSup {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) (t : ℝ≥0) (N : ℕ) (ω : Ω) :
    dyadicSup Z t N ω ≤ runningSup Z t ω := by
  rw [dyadicSup_eq_sup']
  exact Finset.sup'_le _ _ fun k _ ↦ le_runningSup hcont (dyadicGrid_le t N k) ω

private lemma dyadicSup_mono (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Monotone (fun N ↦ dyadicSup Z t N ω) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [dyadicSup_eq_sup', dyadicSup_eq_sup']
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hk' : 2 * k ∈ Finset.Iic (2 ^ (N + 1)) := by
    rw [Finset.mem_Iic] at hk ⊢
    rw [pow_succ']
    omega
  rw [← dyadicGrid_succ_two_mul t N k]
  exact Finset.le_sup' (f := fun j ↦ Z (dyadicGrid t (N + 1) j) ω) hk'

private lemma tendsto_dyadicSup_runningSup {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun N ↦ dyadicSup Z t N ω) atTop (𝓝 (runningSup Z t ω)) := by
  have hmono := dyadicSup_mono Z t ω
  have hbdd : BddAbove (Set.range fun N ↦ dyadicSup Z t N ω) :=
    ⟨runningSup Z t ω, by rintro _ ⟨N, rfl⟩; exact dyadicSup_le_runningSup hcont t N ω⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  suffices hEq : (⨆ N, dyadicSup Z t N ω) = runningSup Z t ω by rwa [hEq] at hlim
  apply le_antisymm
  · exact ciSup_le fun N ↦ dyadicSup_le_runningSup hcont t N ω
  · refine csSup_le ⟨Z 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨s, ⟨_, hst⟩, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht_pos
    · have hs0 : s = 0 := le_antisymm (hst.trans ht0.symm.le) zero_le
      subst hs0
      have h0 : Z 0 ω ≤ dyadicSup Z t 0 ω := by
        rw [dyadicSup_eq_sup']
        have hmem : (0 : ℕ) ∈ Finset.Iic (2 ^ 0) := Finset.mem_Iic.mpr (Nat.zero_le _)
        simpa [dyadicGrid_zero] using
          Finset.le_sup' (f := fun k ↦ Z (dyadicGrid t 0 k) ω) hmem
      linarith [h0.trans (le_ciSup hbdd 0)]
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((hcont ω).continuousAt (x := s)) ε hε
      have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
      obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
      have h2N_gt : (t : ℝ) / δ < (2 : ℝ) ^ N := by
        have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        linarith
      have hstep : (t : ℝ) / (2 : ℝ) ^ N < δ := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [div_lt_iff₀ h2pos]
        have hmul := (div_lt_iff₀ hδ_pos).mp h2N_gt
        linarith
      set x : ℝ := ((s : ℝ) / (t : ℝ)) * (2 : ℝ) ^ N
      have hx_nn : 0 ≤ x := by positivity
      set k : ℕ := Nat.floor x
      have hk_le : k ≤ 2 ^ N := by
        have hx_le : x ≤ ((2 ^ N : ℕ) : ℝ) := by
          have hst_div : (s : ℝ) / (t : ℝ) ≤ 1 := (div_le_one htR).mpr (NNReal.coe_le_coe.mpr hst)
          calc x = ((s : ℝ) / (t : ℝ)) * (2 : ℝ) ^ N := rfl
            _ ≤ 1 * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_right hst_div (by positivity)
            _ = ((2 ^ N : ℕ) : ℝ) := by simp
        exact Nat.floor_le_of_le hx_le
      have hgrid_coe : (dyadicGrid t N k : ℝ) = ((k : ℝ) / (2 : ℝ) ^ N) * (t : ℝ) := by
        simp [dyadicGrid, min_eq_left hk_le]
      have hdist : dist (dyadicGrid t N k) s < δ := by
        rw [NNReal.dist_eq, hgrid_coe]
        have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx_nn
        have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hle : ((k : ℝ) / (2 : ℝ) ^ N) * (t : ℝ) ≤ (s : ℝ) := by
          have h1 : (k : ℝ) / (2 : ℝ) ^ N ≤ (s : ℝ) / (t : ℝ) := by
            rw [div_le_iff₀ h2pos]; exact hk1
          calc ((k : ℝ) / (2 : ℝ) ^ N) * (t : ℝ)
              ≤ ((s : ℝ) / (t : ℝ)) * (t : ℝ) := mul_le_mul_of_nonneg_right h1 htR.le
            _ = (s : ℝ) := div_mul_cancel₀ _ htR.ne'
        have hge : (s : ℝ) - (t : ℝ) / (2 : ℝ) ^ N < ((k : ℝ) / (2 : ℝ) ^ N) * (t : ℝ) := by
          have h1 : (s : ℝ) / (t : ℝ) - 1 / (2 : ℝ) ^ N < (k : ℝ) / (2 : ℝ) ^ N := by
            rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]
            have heq : ((s : ℝ) / (t : ℝ)) * (2 : ℝ) ^ N = x := rfl
            rw [heq]; linarith
          have hmul := mul_lt_mul_of_pos_right h1 htR
          have hL : ((s : ℝ) / (t : ℝ) - 1 / (2 : ℝ) ^ N) * (t : ℝ) =
              (s : ℝ) - (t : ℝ) / (2 : ℝ) ^ N := by field_simp
          linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      have hZdiff := hδ hdist
      rw [Real.dist_eq] at hZdiff
      have hle_sup : Z (dyadicGrid t N k) ω ≤ dyadicSup Z t N ω := by
        rw [dyadicSup_eq_sup']
        exact Finset.le_sup' (f := fun j ↦ Z (dyadicGrid t N j) ω) (Finset.mem_Iic.mpr hk_le)
      have hle_iSup : dyadicSup Z t N ω ≤ ⨆ M, dyadicSup Z t M ω := le_ciSup hbdd N
      have habs : Z s ω - Z (dyadicGrid t N k) ω < ε := by
        linarith [(abs_lt.mp hZdiff).1]
      linarith

end DyadicGrid

section ContinuousDoobL2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma stronglyMeasurable_dyadicSup {Z : ℝ≥0 → Ω → ℝ}
    (hadapt : StronglyAdapted ℱ Z) (t : ℝ≥0) (N : ℕ) :
    StronglyMeasurable[ℱ t] (dyadicSup Z t N) := by
  have heq : dyadicSup Z t N =
      fun ω ↦ (Finset.Iic (2 ^ N)).sup' Finset.nonempty_Iic (fun k ↦ Z (dyadicGrid t N k) ω) := by
    ext ω; exact dyadicSup_eq_sup' Z t N ω
  rw [heq]
  have hrec : ∀ (s : Finset ℕ) (hs : s.Nonempty),
      (∀ k ∈ s, StronglyMeasurable[ℱ t] (fun ω ↦ Z (dyadicGrid t N k) ω)) →
      StronglyMeasurable[ℱ t] (fun ω ↦ s.sup' hs (fun k ↦ Z (dyadicGrid t N k) ω)) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun a h ↦ ?_) (fun a s ha hs ih h ↦ ?_) hs
    · simpa using h a (Finset.mem_singleton_self a)
    · have hEq : (fun ω ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
          (fun k ↦ Z (dyadicGrid t N k) ω)) =
          fun ω ↦ max (Z (dyadicGrid t N a) ω) (s.sup' hs (fun k ↦ Z (dyadicGrid t N k) ω)) := by
        ext ω; exact Finset.sup'_cons hs _
      rw [hEq]
      exact continuous_sup.comp_stronglyMeasurable
        ((h a (Finset.mem_cons_self a s)).prodMk (ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk)))
  exact hrec _ _ fun k _ ↦ (hadapt (dyadicGrid t N k)).mono (ℱ.mono (dyadicGrid_le t N k))

/-- The running supremum `runningSup Z t` of a continuous adapted process is `ℱ t`-strongly
measurable. -/
theorem stronglyMeasurable_runningSup {Z : ℝ≥0 → Ω → ℝ}
    (hadapt : StronglyAdapted ℱ Z) (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (runningSup Z t) :=
  stronglyMeasurable_of_tendsto atTop (fun N ↦ stronglyMeasurable_dyadicSup hadapt t N)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_dyadicSup_runningSup hcont t ω)

/-- Discrete dyadic Doob `L^2` bound for level `N`. -/
private lemma integral_sq_dyadicSup_le [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (hnonneg : ∀ s ω, 0 ≤ Z s ω) {t : ℝ≥0}
    (hL2 : MemLp (Z t) 2 P) (N : ℕ) :
    ∫ ω, (dyadicSup Z t N ω) ^ 2 ∂P ≤ 4 * ∫ ω, (Z t ω) ^ 2 ∂P := by
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (dyadicGrid t N k), fun _ _ hij ↦ ℱ.mono (dyadicGrid_mono t N hij),
      fun _ ↦ ℱ.le _⟩
  let Y : ℕ → Ω → ℝ := fun k ↦ Z (dyadicGrid t N k)
  have hY_mart : Martingale Y 𝒢 P :=
    ⟨fun k ↦ hZ.stronglyAdapted (dyadicGrid t N k),
      fun _ _ hij ↦ hZ.condExp_ae_eq (dyadicGrid_mono t N hij)⟩
  have hY_L2 : MemLp (Y (2 ^ N)) 2 P := by
    simpa [Y, dyadicGrid_end] using hL2
  have hbound := hY_mart.submartingale.integral_sq_partialSups_le
    (fun k ↦ Eventually.of_forall fun ω ↦ hnonneg (dyadicGrid t N k) ω) (2 ^ N) hY_L2
  simpa only [dyadicSup, Y, dyadicGrid_end] using hbound

/-- Continuous-time Doob `L^2` maximal inequality (Lebesgue integral form): the squared running
supremum has finite `lintegral` bounded by `4 ∫ (Z t)^2`. -/
private lemma lintegral_sq_runningSup_le [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (hnonneg : ∀ s ω, 0 ≤ Z s ω)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) {t : ℝ≥0} (hL2 : MemLp (Z t) 2 P) :
    ∫⁻ ω, ENNReal.ofReal ((runningSup Z t ω) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω, (Z t ω) ^ 2 ∂P) := by
  have hfn_meas : ∀ N, Measurable fun ω ↦ ENNReal.ofReal ((dyadicSup Z t N ω) ^ 2) := fun N ↦
    (((stronglyMeasurable_dyadicSup hZ.stronglyAdapted t N).mono (ℱ.le t)).measurable.pow_const
      2).ennreal_ofReal
  have hfn_mono : Monotone fun N ω ↦ ENNReal.ofReal ((dyadicSup Z t N ω) ^ 2) := by
    intro M N hMN ω
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (dyadicSup_nonneg hnonneg t M ω) (dyadicSup_mono Z t ω hMN) 2
  have hEq : (fun ω ↦ ENNReal.ofReal ((runningSup Z t ω) ^ 2)) =
      fun ω ↦ ⨆ N, ENNReal.ofReal ((dyadicSup Z t N ω) ^ 2) := by
    ext ω
    have htend : Tendsto (fun N ↦ ENNReal.ofReal ((dyadicSup Z t N ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((runningSup Z t ω) ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
        (tendsto_dyadicSup_runningSup hcont t ω)
    exact tendsto_nhds_unique htend (tendsto_atTop_iSup fun M N hMN ↦ hfn_mono hMN ω)
  rw [hEq, lintegral_iSup hfn_meas hfn_mono]
  refine iSup_le fun N ↦ ?_
  have hdyad_int : Integrable (fun ω ↦ (dyadicSup Z t N ω) ^ 2) P := by
    have hL2_k : ∀ k, MemLp (Z (dyadicGrid t N k)) 2 P := fun k ↦
      hZ.submartingale.memLp_of_le (dyadicGrid_le t N k)
        (Eventually.of_forall fun ω ↦ hnonneg _ ω) one_le_two hL2
    have hsup_L2 : MemLp (dyadicSup Z t N) 2 P := by
      have heq : dyadicSup Z t N = fun ω ↦
          (Finset.Iic (2 ^ N)).sup' Finset.nonempty_Iic (fun k ↦ Z (dyadicGrid t N k) ω) := by
        ext ω; exact dyadicSup_eq_sup' Z t N ω
      rw [heq]
      have hrec : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          (∀ k ∈ s, MemLp (Z (dyadicGrid t N k)) 2 P) →
          MemLp (fun ω ↦ s.sup' hs (fun k ↦ Z (dyadicGrid t N k) ω)) 2 P := by
        intro s hs
        refine Finset.Nonempty.cons_induction (fun a h ↦ ?_) (fun a s ha hs ih h ↦ ?_) hs
        · simpa using h a (Finset.mem_singleton_self a)
        · have hEq' : (fun ω ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
              (fun k ↦ Z (dyadicGrid t N k) ω)) =
              fun ω ↦ max (Z (dyadicGrid t N a) ω)
                (s.sup' hs (fun k ↦ Z (dyadicGrid t N k) ω)) := by
            ext ω; exact Finset.sup'_cons hs _
          rw [hEq']
          exact (h a (Finset.mem_cons_self a s)).sup
            (ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk))
      exact hrec _ _ fun k _ ↦ hL2_k k
    exact hsup_L2.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hdyad_int (Eventually.of_forall fun ω ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_sq_dyadicSup_le hZ hnonneg hL2 N)

/-- The squared running supremum of a continuous nonnegative `L^2`-martingale is integrable. -/
theorem integrable_sq_runningSup [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (hnonneg : ∀ s ω, 0 ≤ Z s ω)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) {t : ℝ≥0} (hL2 : MemLp (Z t) 2 P) :
    Integrable (fun ω ↦ (runningSup Z t ω) ^ 2) P := by
  refine ⟨(((stronglyMeasurable_runningSup hZ.stronglyAdapted hcont t).mono
    (ℱ.le t)).pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ sq_nonneg _)]
  exact (lintegral_sq_runningSup_le hZ hnonneg hcont hL2).trans_lt ENNReal.ofReal_lt_top

/-- The running supremum of a continuous nonnegative `L^2`-martingale belongs to `L^2`. -/
theorem memLp_runningSup [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (hnonneg : ∀ s ω, 0 ≤ Z s ω)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) {t : ℝ≥0} (hL2 : MemLp (Z t) 2 P) :
    MemLp (runningSup Z t) 2 P :=
  (memLp_two_iff_integrable_sq
    ((stronglyMeasurable_runningSup hZ.stronglyAdapted hcont t).mono
      (ℱ.le t)).aestronglyMeasurable).mpr
    (integrable_sq_runningSup hZ hnonneg hcont hL2)

/-- **Continuous-time Doob's $L^2$ maximal inequality**: `∫ (runningSup Z t)^2 ≤ 4 ∫ (Z t)^2`. -/
theorem integral_sq_runningSup_le [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (hnonneg : ∀ s ω, 0 ≤ Z s ω)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ Z s ω)) {t : ℝ≥0} (hL2 : MemLp (Z t) 2 P) :
    ∫ ω, (runningSup Z t ω) ^ 2 ∂P ≤ 4 * ∫ ω, (Z t ω) ^ 2 ∂P := by
  have hint := integrable_sq_runningSup hZ hnonneg hcont hL2
  have hlin := lintegral_sq_runningSup_le hZ hnonneg hcont hL2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun ω ↦ sq_nonneg _))).mp hlin

end ContinuousDoobL2

end ProbabilityTheory
