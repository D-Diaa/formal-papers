/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Harmonic Sums, Power Sums, `p`-Series Tails, and Iterated-Logarithm Sums

This module provides a self-contained catalogue of quantitative integral-comparison sandwiches and
asymptotic equivalences for classical discrete sums arising in analytic combinatorics, analytic
number theory, and asymptotic analysis, proved unconditionally under standard Lean axioms.

## Main results

### Monotone and antitone integral-comparison sandwiches
- `PaperLib.Asymptotics.GrowthCat.integral_comparison_monotone_Ico`,
  `PaperLib.Asymptotics.GrowthCat.integral_comparison_antitone_Ico`: half-open `Finset.Ico`
  integral-comparison sandwiches for monotone and antitone functions.
- `PaperLib.Asymptotics.GrowthCat.integral_comparison_monotone`,
  `PaperLib.Asymptotics.GrowthCat.integral_comparison_antitone`: closed `Finset.Icc`
  integral-comparison sandwiches for monotone and antitone functions on `[a, b]`.
- `PaperLib.Asymptotics.GrowthCat.tsum_comparison_antitone`: improper-integral tail sandwich for
  `∑' k : ℕ, f (k + n)` when `f` is antitone, nonnegative, and integrable on `(n - 1, ∞)`.

### Harmonic sums and the Euler–Mascheroni constant
- `PaperLib.Asymptotics.GrowthCat.sum_Icc_inv_eq_harmonic`,
  `PaperLib.Asymptotics.GrowthCat.sum_Icc_one_div_eq_harmonic`: real reciprocal sums over
  `Finset.Icc 1 n` equal `(harmonic n : ℝ)`.
- `PaperLib.Asymptotics.GrowthCat.harmonicSum_two_sided_bound`: `log (n + 1) ≤ H_n ≤ 1 + log n`
  for `n ≥ 1`.
- `PaperLib.Asymptotics.GrowthCat.harmonicSum_sub_log_tendsto_eulerMascheroni`: `H_n - log n → γ`.
- `PaperLib.Asymptotics.GrowthCat.harmonicSum_sub_log_sub_eulerMascheroni_sharp`,
  `PaperLib.Asymptotics.GrowthCat.harmonicSum_sub_log_sub_eulerMascheroni_bounds`:
  `1 / (2 (n + 1)) < H_n - log n - γ < 1 / (2 n)` and `0 < H_n - log n - γ ≤ 1 / (2 n)` for
  `n ≥ 1`.
- `PaperLib.Asymptotics.GrowthCat.harmonicSum_isEquivalent_log`,
  `PaperLib.Asymptotics.GrowthCat.harmonicSum_sub_log_sub_eulerMascheroni_isBigO`,
  `PaperLib.Asymptotics.GrowthCat.harmonicSum_sub_log_sub_eulerMascheroni_isEquivalent`:
  asymptotics `H_n ~ log n`, `H_n - log n - γ = O(n⁻¹)`, and `H_n - log n - γ ~ 1 / (2 n)`.

### Power sums
- `PaperLib.Asymptotics.GrowthCat.sum_rpow_two_sided_bound_of_nonneg`,
  `PaperLib.Asymptotics.GrowthCat.sum_rpow_two_sided_bound_of_nonpos`: integral sandwiches for
  `∑_{k=1}^n k^α` when `α ≥ 0` and `-1 < α ≤ 0`.
- `PaperLib.Asymptotics.GrowthCat.sum_rpow_isEquivalent_atTop`,
  `PaperLib.Asymptotics.GrowthCat.sum_range_rpow_isEquivalent_atTop`,
  `PaperLib.Asymptotics.GrowthCat.sum_pow_isEquivalent_atTop`: power-sum asymptotic equivalences
  `∑ k^α ~ n^(α + 1) / (α + 1)` and integer specialization `∑ k^m ~ n^(m + 1) / (m + 1)`.

### Sharp `p`-series tail sandwich
- `PaperLib.Asymptotics.GrowthCat.pSeries_tail_two_sided_bound`,
  `PaperLib.Asymptotics.GrowthCat.pSeries_tail_one_div_two_sided_bound`,
  `PaperLib.Asymptotics.GrowthCat.pSeries_tsum_sub_sum_Ico_bounds`: two-sided bounds between
  `(p - 1)⁻¹ n^(1 - p)` and `(p - 1)⁻¹ (n - 1)^(1 - p)` for `p > 1, n ≥ 2`.
- `PaperLib.Asymptotics.GrowthCat.pSeries_tail_isEquivalent_atTop`:
  `∑_{k=0}^∞ (k + n)^(-p) ~ (p - 1)⁻¹ n^(1 - p)`.

### Iterated-logarithm sum
- `PaperLib.Asymptotics.GrowthCat.sum_inv_mul_log_two_sided_bound`,
  `PaperLib.Asymptotics.GrowthCat.sum_inv_mul_log_sub_log_log_isBigO`,
  `PaperLib.Asymptotics.GrowthCat.sum_inv_mul_log_isEquivalent_log_log`: integral bounds,
  `O(1)` remainder bound, and asymptotic equivalence `∑_{k=2}^n 1 / (k log k) ~ log log n`.

## References

* [D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*][knuth1997],
  3rd ed., Addison-Wesley, Reading, MA (1997), Sections 1.2.7 and 1.2.11, ISBN 0-201-89683-4,
  Zbl 0895.68055.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley (1994), Sections 6.3 and 9.1--9.5, ISBN 978-0-201-55802-9.

## Tags

asymptotics, harmonic numbers, Euler-Mascheroni constant, power sums, p-series, integral test
-/

public section

open Filter MeasureTheory Set
open _root_.Asymptotics
open scoped Topology Asymptotics

namespace PaperLib.Asymptotics.GrowthCat

/-! ### Section 1: Monotone & Antitone Integral-Comparison Sandwiches -/

private lemma sum_Icc_eq_sum_Ico_add_right {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  rw [← Finset.insert_right_Ico hab, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_eq_left_add_sum_Ico_succ {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Ico a b, f (k + 1 : ℕ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.succ_eq_add_one,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hab)]
  congr 1
  rw [Nat.succ_eq_add_one, Finset.sum_Ico_add' (fun k : ℕ ↦ f k) a b 1]

/-- Half-open integral-comparison bounds for a monotone function on `[a, b]`:
`∑ k ∈ Finset.Ico a b, f k ≤ ∫ x in a..b, f x ≤ ∑ k ∈ Finset.Ico a b, f (k + 1)`. -/
theorem integral_comparison_monotone_Ico {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : MonotoneOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    ∑ k ∈ Finset.Ico a b, f k ≤ ∫ x in (a : ℝ)..(b : ℝ), f x ∧
      ∫ x in (a : ℝ)..(b : ℝ), f x ≤ ∑ k ∈ Finset.Ico a b, f (k + 1 : ℕ) :=
  ⟨hf.sum_le_integral_Ico hab, hf.integral_le_sum_Ico hab⟩

/-- Half-open integral-comparison bounds for an antitone function on `[a, b]`:
`∑ k ∈ Finset.Ico a b, f (k + 1) ≤ ∫ x in a..b, f x ≤ ∑ k ∈ Finset.Ico a b, f k`. -/
theorem integral_comparison_antitone_Ico {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : AntitoneOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    ∑ k ∈ Finset.Ico a b, f (k + 1 : ℕ) ≤ ∫ x in (a : ℝ)..(b : ℝ), f x ∧
      ∫ x in (a : ℝ)..(b : ℝ), f x ≤ ∑ k ∈ Finset.Ico a b, f k :=
  ⟨hf.sum_le_integral_Ico hab, hf.integral_le_sum_Ico hab⟩

/-- Closed-interval integral-comparison sandwich for a monotone function on `[a, b]`:
`(∫ x in a..b, f x) + f a ≤ ∑ k ∈ Finset.Icc a b, f k ≤ (∫ x in a..b, f x) + f b`. -/
theorem integral_comparison_monotone {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : MonotoneOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    (∫ x in (a : ℝ)..(b : ℝ), f x) + f a ≤ ∑ k ∈ Finset.Icc a b, f k ∧
      ∑ k ∈ Finset.Icc a b, f k ≤ (∫ x in (a : ℝ)..(b : ℝ), f x) + f b := by
  constructor
  · rw [sum_Icc_eq_left_add_sum_Ico_succ hab, add_comm (f a)]
    linarith [hf.integral_le_sum_Ico hab]
  · rw [sum_Icc_eq_sum_Ico_add_right hab]
    linarith [hf.sum_le_integral_Ico hab]

/-- Closed-interval integral-comparison sandwich for an antitone function on `[a, b]`:
`(∫ x in a..b, f x) + f b ≤ ∑ k ∈ Finset.Icc a b, f k ≤ (∫ x in a..b, f x) + f a`. -/
theorem integral_comparison_antitone {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : AntitoneOn f (Set.Icc (a : ℝ) (b : ℝ))) :
    (∫ x in (a : ℝ)..(b : ℝ), f x) + f b ≤ ∑ k ∈ Finset.Icc a b, f k ∧
      ∑ k ∈ Finset.Icc a b, f k ≤ (∫ x in (a : ℝ)..(b : ℝ), f x) + f a := by
  constructor
  · rw [sum_Icc_eq_sum_Ico_add_right hab]
    linarith [hf.integral_le_sum_Ico hab]
  · rw [sum_Icc_eq_left_add_sum_Ico_succ hab, add_comm (f a)]
    linarith [hf.sum_le_integral_Ico hab]

/-- Improper-integral tail sandwich for an antitone, nonnegative, integrable function on
`(n - 1, ∞)` with `n ≥ 1`:
`∫ x in Ioi n, f x ≤ ∑' k : ℕ, f (k + n) ≤ ∫ x in Ioi (n - 1), f x`. -/
theorem tsum_comparison_antitone {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : AntitoneOn f (Set.Ici ((n - 1 : ℕ) : ℝ)))
    (hint : MeasureTheory.IntegrableOn f (Set.Ioi ((n - 1 : ℕ) : ℝ)))
    (hnonneg : ∀ t ∈ Set.Ioi ((n - 1 : ℕ) : ℝ), 0 ≤ f t) :
    ∫ x in Set.Ioi (n : ℝ), f x ≤ ∑' k : ℕ, f (k + n : ℕ) ∧
      ∑' k : ℕ, f (k + n : ℕ) ≤ ∫ x in Set.Ioi ((n - 1 : ℕ) : ℝ), f x := by
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
  have hsumm : Summable (fun k : ℕ ↦ f k) :=
    hf.summable_of_integrableOn_Ioi hint hnonneg
  constructor
  · refine (hf.mono (Set.Ici_subset_Ici.mpr hle)).integral_le_tsum_comp_add n hsumm ?_
    intro t ht
    exact hnonneg t (Set.Ioi_subset_Ioi hle ht)
  · have hup := hf.tsum_comp_add_le_integral (n - 1) hint hnonneg
    have hshift : (fun k : ℕ ↦ f ((k + (n - 1) + 1 : ℕ) : ℝ)) =
        (fun k : ℕ ↦ f ((k + n : ℕ) : ℝ)) := by
      ext k
      congr 2
      omega
    rwa [hshift] at hup

/-! ### Section 2: Harmonic Sums & Euler–Mascheroni Constant -/

/-- The finite sum of reciprocals `∑_{k=1}^n k⁻¹` in `ℝ` equals the cast harmonic number
`(harmonic n : ℝ)`. -/
theorem sum_Icc_inv_eq_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

/-- The finite sum `∑_{k=1}^n (1 / k)` in `ℝ` equals the cast harmonic number
`(harmonic n : ℝ)`. -/
theorem sum_Icc_one_div_eq_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) = (harmonic n : ℝ) := by
  simpa [one_div] using sum_Icc_inv_eq_harmonic n

/-- Two-sided logarithmic sandwich for the `n`-th harmonic number:
`log (n + 1) ≤ H_n ≤ 1 + log n` for every integer `n ≥ 1`. -/
theorem harmonicSum_two_sided_bound {n : ℕ} (_hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) ∧
      (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) :=
  ⟨by simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic n,
    harmonic_le_one_add_log n⟩

/-- The sequence `H_n - log n` converges to the Euler–Mascheroni constant `γ`. -/
theorem harmonicSum_sub_log_tendsto_eulerMascheroni :
    Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

private lemma pos_of_zero_of_hasDerivAt_pos {g : ℝ → ℝ} (g' : ℝ → ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hg0 : g 0 = 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) t, 0 < g' x) :
    0 < g t := by
  have hcont : ContinuousOn g (Set.Icc 0 t) := fun x hx ↦
    (hderiv x ⟨hx.1, lt_of_le_of_lt hx.2 ht1⟩).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ x ∈ interior (Set.Icc 0 t), 0 < deriv g x := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x ⟨hx.1.le, lt_trans hx.2 ht1⟩).deriv]
    exact hpos x hx
  have hsm : StrictMonoOn g (Set.Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont hderiv_pos
  linarith [hsm ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0, hg0]

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t < Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) < 2 * t / (1 - t ^ 2) := by
  have hlog_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := (hasDerivAt_id x).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := (hasDerivAt_id x).const_sub 1
    have hdl := (hd1.div hd2 hx2.ne').log (div_pos hx1 hx2).ne'
    convert hdl using 1
    dsimp only [Pi.div_apply]
    field_simp [hx1.ne', hx2.ne', hden.ne']
    ring
  constructor
  · let g₁ : ℝ → ℝ := fun s ↦ Real.log ((1 + s) / (1 - s)) - 2 * s
    have hg₁_pos : 0 < g₁ t := by
      refine pos_of_zero_of_hasDerivAt_pos (fun x ↦ 2 / (1 - x ^ 2) - 2) ht0 ht1
        (by simp [g₁]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        exact (hlog_deriv x hx).sub hd2
      · have hx0 : 0 < x := hx.1
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx0, lt_trans hx.2 ht1]
        have heq : 2 / (1 - x ^ 2) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by
          field_simp [hden.ne']
          ring
        rw [heq]
        positivity
    linarith [hg₁_pos]
  · let g₂ : ℝ → ℝ := fun s ↦ 2 * s / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s))
    have hg₂_pos : 0 < g₂ t := by
      refine pos_of_zero_of_hasDerivAt_pos (fun x ↦ 4 * x ^ 2 / (1 - x ^ 2) ^ 2) ht0 ht1
        (by simp [g₂]) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hdnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have hdden : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_sub 1
        convert (hdnum.div hdden hden.ne').sub (hlog_deriv x hx) using 1
        field_simp [hden.ne']
        ring
      · have hx0 : 0 < x := hx.1
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx0, lt_trans hx.2 ht1]
        positivity
    linarith [hg₂_pos]

private lemma log_succ_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 / (2 * (n : ℝ) + 1) < Real.log (((n : ℝ) + 1) / (n : ℝ)) ∧
      Real.log (((n : ℝ) + 1) / (n : ℝ)) < 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  let t : ℝ := 1 / (2 * (n : ℝ) + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one hden_pos]
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have ⟨hl, hu⟩ := log_one_add_div_one_sub_bounds ht0 ht1
  have harg : (1 + t) / (1 - t) = ((n : ℝ) + 1) / (n : ℝ) := by
    dsimp [t]
    field_simp [hden_pos.ne', hn_pos.ne']
    ring
  have hlow : 2 * t = 2 / (2 * (n : ℝ) + 1) := by
    dsimp [t]
    ring
  have hup : 2 * t / (1 - t ^ 2) = 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
    have hnp1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1t : 1 - t ^ 2 = 4 * (n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ 2 := by
      dsimp [t]
      field_simp [hden_pos.ne']
      ring
    rw [h1t]
    dsimp [t]
    field_simp [hden_pos.ne', hn_pos.ne', hnp1.ne']
    ring
  rw [harg, hlow] at hl
  rw [harg, hup] at hu
  exact ⟨hl, hu⟩

private lemma log_succ_div_eq (k : ℕ) :
    Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) =
      Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ)) := by
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hkp2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by linarith
  rw [Real.log_div hkp2_pos.ne' hkp1_pos.ne']
  push_cast
  ring_nf

private lemma tendsto_one_div_two_mul_add_atTop (c : ℝ) :
    Tendsto (fun k : ℕ ↦ 1 / (2 * (((k + 1 : ℕ) : ℝ) + c))) atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) + c)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
      tendsto_const_nhds).const_mul_atTop zero_lt_two
  exact tendsto_const_nhds.div_atTop htop

/-- Sharp two-sided bounds on the Euler–Mascheroni remainder for `n ≥ 1`:
`1 / (2 (n + 1)) < H_n - log n - γ < 1 / (2 n)`. -/
theorem harmonicSum_sub_log_sub_eulerMascheroni_sharp {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * ((n : ℝ) + 1)) <
        (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant <
        1 / (2 * (n : ℝ)) := by
  -- Step 1: Define bracketing sequences `u_k < γ < v_k` shifted to `k + 1`.
  let u : ℕ → ℝ := fun k ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) -
    1 / (2 * ((k + 1 : ℕ) : ℝ))
  let v : ℕ → ℝ := fun k ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) -
    1 / (2 * (((k + 1 : ℕ) : ℝ) + 1))
  -- Step 2: Establish strict monotonicity of `u` and strict antitonicity of `v`.
  have hu_step : ∀ k : ℕ, u k < u (k + 1) := by
    intro k
    have hlog := (log_succ_div_bounds (Nat.succ_le_succ (Nat.zero_le k))).2
    have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hkp2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    have hdiff : u (k + 1) - u k =
        (1 / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1))) -
          Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) := by
      dsimp [u]
      rw [log_succ_div_eq k, harmonic_succ (k + 1)]
      push_cast
      field_simp [hkp1_pos.ne', hkp2_pos.ne']
      ring_nf
    linarith
  have hv_step : ∀ k : ℕ, v (k + 1) < v k := by
    intro k
    have hlog := (log_succ_div_bounds (Nat.succ_le_succ (Nat.zero_le k))).1
    have hkp2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    have hkp3_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by linarith
    have h2k_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    have hdiff : v k - v (k + 1) =
        Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) -
          (1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) -
            1 / (2 * (((k + 1 : ℕ) : ℝ) + 2))) := by
      dsimp [v]
      rw [log_succ_div_eq k, harmonic_succ (k + 1)]
      push_cast
      field_simp [hkp2_pos.ne', hkp3_pos.ne']
      ring_nf
    have halg : 1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) -
        1 / (2 * (((k + 1 : ℕ) : ℝ) + 2)) < 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      have hrew : 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) -
          (1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) -
            1 / (2 * (((k + 1 : ℕ) : ℝ) + 2))) =
          3 / (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1) *
            (((k + 1 : ℕ) : ℝ) + 2)) := by
        field_simp [h2k_pos.ne', hkp2_pos.ne', hkp3_pos.ne']
        ring
      have hpos_rhs : 0 < 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) -
          (1 / (((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) -
            1 / (2 * (((k + 1 : ℕ) : ℝ) + 2))) := by
        rw [hrew]
        positivity
      linarith
    linarith
  -- Step 3: Pass to the limit `γ` and compare `u m < γ < v m` at `n = m + 1`.
  have hu_mono : Monotone u := monotone_nat_of_le_succ (fun k ↦ (hu_step k).le)
  have hv_anti : Antitone v := antitone_nat_of_succ_le (fun k ↦ (hv_step k).le)
  have hbase : Tendsto (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hu_lim : Tendsto u atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [u, sub_zero, add_zero] using hbase.sub (tendsto_one_div_two_mul_add_atTop 0)
  have hv_lim : Tendsto v atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [v, sub_zero] using hbase.sub (tendsto_one_div_two_mul_add_atTop 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hu_le : u (m + 1) ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto hu_lim (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hu_mono hk⟩)
  have hv_ge : Real.eulerMascheroniConstant ≤ v (m + 1) :=
    le_of_tendsto hv_lim (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hv_anti hk⟩)
  have hu_lt : u m < Real.eulerMascheroniConstant := lt_of_lt_of_le (hu_step m) hu_le
  have hv_gt : Real.eulerMascheroniConstant < v m := lt_of_le_of_lt hv_ge (hv_step m)
  dsimp only [u, v] at hu_lt hv_gt
  constructor <;> linarith

/-- Non-strict Euler–Mascheroni remainder bounds for `n ≥ 1`:
`0 < H_n - log n - γ ≤ 1 / (2 n)`. -/
theorem harmonicSum_sub_log_sub_eulerMascheroni_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ≤
        1 / (2 * (n : ℝ)) := by
  have ⟨hl, hu⟩ := harmonicSum_sub_log_sub_eulerMascheroni_sharp hn
  have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  exact ⟨lt_trans hpos hl, hu.le⟩

/-- First-order asymptotic equivalence for harmonic numbers: `H_n ~ log n` as `n → ∞`. -/
theorem harmonicSum_isEquivalent_log :
    (fun n : ℕ ↦ (harmonic n : ℝ)) ~[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
    have hO : (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Real.tendsto_harmonic_sub_log.isBigO_one ℝ
    have ho : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
      rw [isLittleO_const_left]
      exact Or.inr (tendsto_norm_atTop_atTop.comp hlog)
    exact hO.trans_isLittleO ho
  exact hsub

/-- Order bound for the Euler–Mascheroni remainder: `H_n - log n - γ = O(n⁻¹)` as `n → ∞`. -/
theorem harmonicSum_sub_log_sub_eulerMascheroni_isBigO :
    (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  refine IsBigO.of_bound (1 / 2) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ⟨hpos, hle⟩ := harmonicSum_sub_log_sub_eulerMascheroni_bounds hn
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)]
  calc
    (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant
      ≤ 1 / (2 * (n : ℝ)) := hle
    _ = 1 / 2 * (n : ℝ)⁻¹ := by ring

/-- Exact second-order asymptotic for harmonic numbers:
`H_n - log n - γ ~ 1 / (2 n)` as `n → ∞`. -/
theorem harmonicSum_sub_log_sub_eulerMascheroni_isEquivalent :
    (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) ~[atTop]
      (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hlow : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using hinv.inv₀ (by norm_num)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      field_simp [hn_pos.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [Pi.div_apply]
      have ⟨hl, _⟩ := harmonicSum_sub_log_sub_eulerMascheroni_sharp hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hden_pos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      rw [le_div_iff₀ hden_pos]
      have heq : (n : ℝ) / ((n : ℝ) + 1) * (1 / (2 * (n : ℝ))) = 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp [hn_pos.ne']
      rw [heq]
      exact hl.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [Pi.div_apply]
      have ⟨_, hu⟩ := harmonicSum_sub_log_sub_eulerMascheroni_sharp hn
      have hden_pos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      exact (div_le_one hden_pos).mpr hu.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    positivity

/-! ### Section 3: Power Sums `∑_{k=1}^n k^α ~ n^{α+1} / (α + 1)` for `α > -1` -/

/-- Two-sided integral-comparison bound for power sums `∑_{k=1}^n k^α` with `α ≥ 0` and `n ≥ 1`. -/
theorem sum_rpow_two_sided_bound_of_nonneg {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (α + 1) - 1) / (α + 1) + 1 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α ≤
        ((n : ℝ) ^ (α + 1) - 1) / (α + 1) + (n : ℝ) ^ α := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := by linarith [hx.1]
    exact Real.rpow_le_rpow hx0 hxy hα
  have hint : ∫ x in ((1 : ℕ) : ℝ)..(n : ℝ), x ^ α = ((n : ℝ) ^ (α + 1) - 1) / (α + 1) := by
    rw [Nat.cast_one, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
  have ⟨hl, hu⟩ := integral_comparison_monotone hn hmono
  rw [hint, Nat.cast_one, Real.one_rpow] at hl
  rw [hint] at hu
  exact ⟨hl, hu⟩

/-- Two-sided integral-comparison bound for power sums `∑_{k=1}^n k^α` with `-1 < α ≤ 0` and
`n ≥ 1`. -/
theorem sum_rpow_two_sided_bound_of_nonpos {α : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    ((n : ℝ) ^ (α + 1) - 1) / (α + 1) + (n : ℝ) ^ α ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α ≤ ((n : ℝ) ^ (α + 1) - 1) / (α + 1) + 1 := by
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by
      have h1 : (1 : ℝ) ≤ x := by simpa using hx.1
      linarith
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy hα₂
  have hint : ∫ x in ((1 : ℕ) : ℝ)..(n : ℝ), x ^ α = ((n : ℝ) ^ (α + 1) - 1) / (α + 1) := by
    rw [Nat.cast_one, integral_rpow (Or.inl hα₁), Real.one_rpow]
  have ⟨hl, hu⟩ := integral_comparison_antitone hn hanti
  rw [hint] at hl
  rw [hint, Nat.cast_one, Real.one_rpow] at hu
  exact ⟨hl, hu⟩

private lemma rpow_ratio_one_mul {α : ℝ} (hα1 : α + 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ((n : ℝ) ^ (α + 1))⁻¹ + (α + 1) * ((n : ℝ) ^ (α + 1))⁻¹) *
        ((n : ℝ) ^ (α + 1) / (α + 1)) =
      ((n : ℝ) ^ (α + 1) - 1) / (α + 1) + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos hn_pos _
  field_simp [hrpow_pos.ne', hα1]

private lemma rpow_ratio_self_mul {α : ℝ} (hα1 : α + 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ((n : ℝ) ^ (α + 1))⁻¹ + (α + 1) * (n : ℝ)⁻¹) *
        ((n : ℝ) ^ (α + 1) / (α + 1)) =
      ((n : ℝ) ^ (α + 1) - 1) / (α + 1) + (n : ℝ) ^ α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos hn_pos _
  have hpow_split : (n : ℝ) ^ (α + 1) = (n : ℝ) ^ α * (n : ℝ) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  field_simp [hrpow_pos.ne', hα1, hn_pos.ne']
  rw [hpow_split]
  ring

/-- Power-sum asymptotic equivalence over `Finset.Icc 1 n`:
`∑_{k=1}^n k^α ~ n^(α + 1) / (α + 1)` as `n → ∞` for every `α > -1`. -/
theorem sum_rpow_isEquivalent_atTop {α : ℝ} (hα : -1 < α) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α + 1)) atTop atTop :=
    (tendsto_rpow_atTop hα1).comp tendsto_natCast_atTop_atTop
  have hinv_rpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (α + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hinv_n : Tendsto (fun n : ℕ ↦ (α + 1) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (α + 1)
  have hconst_inv : Tendsto (fun n : ℕ ↦ (α + 1) * ((n : ℝ) ^ (α + 1))⁻¹) atTop (𝓝 0) := by
    simpa using hinv_rpow.const_mul (α + 1)
  have hlim_one : Tendsto
      (fun n : ℕ ↦ 1 - ((n : ℝ) ^ (α + 1))⁻¹ + (α + 1) * ((n : ℝ) ^ (α + 1))⁻¹)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv_rpow).add hconst_inv
  have hlim_self : Tendsto
      (fun n : ℕ ↦ 1 - ((n : ℝ) ^ (α + 1))⁻¹ + (α + 1) * (n : ℝ)⁻¹)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv_rpow).add hinv_n
  have hden_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < (n : ℝ) ^ (α + 1) / (α + 1) := by
    intro n hn
    exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hα1
  rw [isEquivalent_iff_tendsto_one]
  · rcases le_or_gt 0 α with hα_nonneg | hα_neg
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_one hlim_self ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Pi.div_apply]
        rw [le_div_iff₀ (hden_pos hn), rpow_ratio_one_mul hα1.ne' hn]
        exact (sum_rpow_two_sided_bound_of_nonneg hα_nonneg hn).1
      · filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Pi.div_apply]
        rw [div_le_iff₀ (hden_pos hn), rpow_ratio_self_mul hα1.ne' hn]
        exact (sum_rpow_two_sided_bound_of_nonneg hα_nonneg hn).2
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_self hlim_one ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Pi.div_apply]
        rw [le_div_iff₀ (hden_pos hn), rpow_ratio_self_mul hα1.ne' hn]
        exact (sum_rpow_two_sided_bound_of_nonpos hα hα_neg.le hn).1
      · filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Pi.div_apply]
        rw [div_le_iff₀ (hden_pos hn), rpow_ratio_one_mul hα1.ne' hn]
        exact (sum_rpow_two_sided_bound_of_nonpos hα hα_neg.le hn).2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hden_pos hn).ne'

/-- Power-sum asymptotic equivalence over `Finset.range (n + 1)` (starting from `k = 0`):
`∑_{k=0}^n k^α ~ n^(α + 1) / (α + 1)` as `n → ∞` for every `α ≥ 0` (with `0 ^ 0 = 1`). -/
theorem sum_range_rpow_isEquivalent_atTop {α : ℝ} (hα : 0 ≤ α) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ α) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1)) := by
  have hα_gt : (-1 : ℝ) < α := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hsplit : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ α =
      (0 : ℝ) ^ α + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α := by
    intro n
    have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
    rw [hset, Finset.sum_insert hmem, Nat.cast_zero]
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1)) atTop atTop :=
    ((tendsto_rpow_atTop hα1).comp tendsto_natCast_atTop_atTop).atTop_div_const hα1
  have hconst : (fun _ : ℕ ↦ (0 : ℝ) ^ α) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1)) := by
    rw [isLittleO_const_left]
    exact Or.inr (tendsto_norm_atTop_atTop.comp htop)
  have hbase : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1)) :=
    sum_rpow_isEquivalent_atTop hα_gt
  have hsum : (fun n : ℕ ↦ (0 : ℝ) ^ α + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ α) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1)) := by
    rw [IsEquivalent]
    convert hconst.add hbase using 1
    ext n
    dsimp only [Pi.sub_apply]
    ring
  exact hsum.congr_left (Filter.Eventually.of_forall fun n ↦ (hsplit n).symm)

/-- Natural-number power-sum asymptotic equivalence:
`∑_{k=1}^n k^m ~ n^(m + 1) / (m + 1)` as `n → ∞` for every `m : ℕ`. -/
theorem sum_pow_isEquivalent_atTop (m : ℕ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ m) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := sum_rpow_isEquivalent_atTop hm
  refine (h.congr_left (Filter.Eventually.of_forall fun n ↦ ?_)).congr_right
    (Filter.Eventually.of_forall fun n ↦ ?_)
  · refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    exact Real.rpow_natCast (k : ℝ) m
  · dsimp only
    rw [← Nat.cast_add_one (m : ℕ), Real.rpow_natCast]

/-! ### Section 4: Sharp `p`-Series Tail Sandwich (`p > 1, n ≥ 2`) -/

/-- Two-sided improper-integral sandwich for the `p`-series tail starting at `n ≥ 2` with `p > 1`:
`(p - 1)⁻¹ n^(1 - p) ≤ ∑' k, (k + n)^(-p) ≤ (p - 1)⁻¹ (n - 1)^(1 - p)`. -/
theorem pSeries_tail_two_sided_bound {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (p - 1)⁻¹ * (n : ℝ) ^ (1 - p) ≤ ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-p) ∧
      ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-p) ≤ (p - 1)⁻¹ * ((n : ℝ) - 1) ^ (1 - p) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ici ((n - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hnm1_pos hx
    exact Real.rpow_le_rpow_of_nonpos hx_pos hxy (by linarith)
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi ((n - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hnm1_pos
  have hnonneg : ∀ t ∈ Set.Ioi ((n - 1 : ℕ) : ℝ), 0 ≤ t ^ (-p) := by
    intro t ht
    exact Real.rpow_nonneg (lt_trans hnm1_pos ht).le _
  have ⟨hl, hu⟩ := tsum_comparison_antitone hn1 hanti hint hnonneg
  have hint_eval : ∀ c : ℝ, 0 < c →
      ∫ x in Set.Ioi c, x ^ (-p) = (p - 1)⁻¹ * c ^ (1 - p) := by
    intro c hc
    rw [integral_Ioi_rpow_of_lt (by linarith) hc]
    have hp1 : p - 1 ≠ 0 := by linarith
    have h1p : 1 - p ≠ 0 := by linarith
    have heq : -p + 1 = 1 - p := by ring
    rw [heq]
    field_simp [hp1, h1p]
    ring
  rw [hint_eval (n : ℝ) hn_pos] at hl
  rw [hint_eval ((n - 1 : ℕ) : ℝ) hnm1_pos, Nat.cast_sub hn1, Nat.cast_one] at hu
  exact ⟨hl, hu⟩

/-- Two-sided sandwich for the `p`-series tail written with `1 / (k + n)^p`. -/
theorem pSeries_tail_one_div_two_sided_bound {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (p - 1)⁻¹ * (n : ℝ) ^ (1 - p) ≤ ∑' k : ℕ, 1 / ((k + n : ℕ) : ℝ) ^ p ∧
      ∑' k : ℕ, 1 / ((k + n : ℕ) : ℝ) ^ p ≤ (p - 1)⁻¹ * ((n : ℝ) - 1) ^ (1 - p) := by
  have heq : (fun k : ℕ ↦ ((k + n : ℕ) : ℝ) ^ (-p)) =
      (fun k : ℕ ↦ 1 / ((k + n : ℕ) : ℝ) ^ p) := by
    ext k
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
  rw [← heq]
  exact pSeries_tail_two_sided_bound hp hn

/-- Two-sided sandwich for the positive-index remainder
`(∑' k, ((k + 1)^p)⁻¹) - ∑ k ∈ Finset.Ico 1 n, (k^p)⁻¹` for `p > 1` and `n ≥ 2`. -/
theorem pSeries_tsum_sub_sum_Ico_bounds {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (p - 1)⁻¹ * (n : ℝ) ^ (1 - p) ≤
        (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) - ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ p)⁻¹ ∧
      (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) - ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ p)⁻¹ ≤
        (p - 1)⁻¹ * ((n : ℝ) - 1) ^ (1 - p) := by
  have hsumm0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have hsumm : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff 1).mpr hsumm0
  have hsplit := hsumm.sum_add_tsum_nat_add (n - 1)
  have hpart : ∑ k ∈ Finset.range (n - 1), (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ =
      ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ p)⁻¹ := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' (fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) 0 (n - 1) 1]
    simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have htail : ∑' k : ℕ, ((((k + (n - 1)) + 1 : ℕ) : ℝ) ^ p)⁻¹ =
      ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-p) := by
    congr 1
    ext k
    have hidx : k + (n - 1) + 1 = k + n := by omega
    rw [hidx, Real.rpow_neg (Nat.cast_nonneg _)]
  have hrem : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) - ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ p)⁻¹ =
      ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-p) := by
    rw [← hpart, ← htail]
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hrem]
  exact pSeries_tail_two_sided_bound hp hn

/-- Sharp asymptotic equivalence for the `p`-series tail (`p > 1`):
`∑' k, (k + n)^(-p) ~ (p - 1)⁻¹ n^(1 - p)` as `n → ∞`. -/
theorem pSeries_tail_isEquivalent_atTop {p : ℝ} (hp : 1 < p) :
    (fun n : ℕ ↦ ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-p)) ~[atTop]
      (fun n : ℕ ↦ (p - 1)⁻¹ * (n : ℝ) ^ (1 - p)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [isEquivalent_iff_tendsto_one]
  · have hratio : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ (1 - p)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (n : ℝ)⁻¹) ^ (1 - p)) atTop
          (𝓝 ((1 - 0 : ℝ) ^ (1 - p))) :=
        hbase.rpow_const (Or.inl (by norm_num))
      simpa using hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      dsimp only [Pi.div_apply]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < (p - 1)⁻¹ * (n : ℝ) ^ (1 - p) :=
        mul_pos (inv_pos.mpr hp1) (Real.rpow_pos_of_pos hn_pos _)
      exact (one_le_div hden_pos).mpr (pSeries_tail_two_sided_bound hp hn).1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      dsimp only [Pi.div_apply]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < (p - 1)⁻¹ * (n : ℝ) ^ (1 - p) :=
        mul_pos (inv_pos.mpr hp1) (Real.rpow_pos_of_pos hn_pos _)
      rw [div_le_iff₀ hden_pos]
      have h1n_nonneg : 0 ≤ 1 - (n : ℝ)⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))
      have hpow_eq : (1 - (n : ℝ)⁻¹) ^ (1 - p) * ((p - 1)⁻¹ * (n : ℝ) ^ (1 - p)) =
          (p - 1)⁻¹ * ((n : ℝ) - 1) ^ (1 - p) := by
        have hsub : (1 - (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) - 1 := by
          field_simp [hn_pos.ne']
        calc
          (1 - (n : ℝ)⁻¹) ^ (1 - p) * ((p - 1)⁻¹ * (n : ℝ) ^ (1 - p))
            = (p - 1)⁻¹ * ((1 - (n : ℝ)⁻¹) ^ (1 - p) * (n : ℝ) ^ (1 - p)) := by ring
          _ = (p - 1)⁻¹ * (((1 - (n : ℝ)⁻¹) * (n : ℝ)) ^ (1 - p)) := by
              rw [← Real.mul_rpow h1n_nonneg hn_pos.le]
          _ = (p - 1)⁻¹ * ((n : ℝ) - 1) ^ (1 - p) := by rw [hsub]
      rw [hpow_eq]
      exact (pSeries_tail_two_sided_bound hp hn).2
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact (mul_pos (inv_pos.mpr hp1) (Real.rpow_pos_of_pos hn_pos _)).ne'

/-! ### Section 5: Iterated-Logarithm Sum `∑_{k=2}^n 1 / (k log k) = log log n + O(1)` -/

/-- Two-sided integral-comparison bound for the iterated-logarithm sum `∑_{k=2}^n 1 / (k log k)`
for `n ≥ 2`. -/
theorem sum_inv_mul_log_two_sided_bound {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) +
        1 / ((n : ℝ) * Real.log (n : ℝ)) ≤
      ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * Real.log (k : ℝ)) ∧
    ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) + 1 / (2 * Real.log 2) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ 1 / (x * Real.log x)) (Set.Icc ((2 : ℕ) : ℝ) (n : ℝ)) := by
    intro x hx y hy hxy
    have hx2 : (2 : ℝ) ≤ x := by simpa using hx.1
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    have hmul_le : x * Real.log x ≤ y * Real.log y :=
      mul_le_mul hxy hlog_le hlogx_pos.le (by linarith)
    exact one_div_le_one_div_of_le (mul_pos hx_pos hlogx_pos) hmul_le
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) (n : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    rw [Set.uIcc_of_le h2n] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hd := (Real.hasDerivAt_log hx_pos.ne').log hlogx_pos.ne'
    convert hd using 1
    field_simp [hx_pos.ne', hlogx_pos.ne']
  have hint_int : IntervalIntegrable (fun x : ℝ ↦ 1 / (x * Real.log x)) volume (2 : ℝ) (n : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h2n]
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hmul_cont : ContinuousAt (fun t : ℝ ↦ t * Real.log t) x :=
      continuousAt_id.mul (Real.continuousAt_log hx_pos.ne')
    exact (continuousAt_const.div hmul_cont (mul_pos hx_pos hlogx_pos).ne').continuousWithinAt
  have hint : ∫ x in ((2 : ℕ) : ℝ)..(n : ℝ), 1 / (x * Real.log x) =
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
    rw [Nat.cast_ofNat]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int
  have ⟨hl, hu⟩ := integral_comparison_antitone hn hanti
  rw [hint] at hl
  rw [hint, Nat.cast_ofNat] at hu
  exact ⟨hl, hu⟩

/-- Boundedness of the iterated-logarithm remainder:
`∑_{k=2}^n 1 / (k log k) - log log n = O(1)` as `n → ∞`. -/
theorem sum_inv_mul_log_sub_log_log_isBigO :
    (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * Real.log (k : ℝ))) - Real.log (Real.log (n : ℝ)))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (|Real.log (Real.log 2)| + 1 / (2 * Real.log 2)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ⟨hl, hu⟩ := sum_inv_mul_log_two_sided_bound hn
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm_pos : 0 < 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    positivity
  have hC_nonneg : 0 ≤ 1 / (2 * Real.log 2) := by positivity
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  constructor
  · have h1 : -|Real.log (Real.log 2)| ≤ -Real.log (Real.log 2) :=
      neg_le_neg (le_abs_self _)
    linarith
  · have h2 : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
    linarith

/-- First-order asymptotic equivalence for the iterated-logarithm sum:
`∑_{k=2}^n 1 / (k log k) ~ log log n` as `n → ∞`. -/
theorem sum_inv_mul_log_isEquivalent_log_log :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * Real.log (k : ℝ))) ~[atTop]
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ho : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) := by
    rw [isLittleO_const_left]
    exact Or.inr (tendsto_norm_atTop_atTop.comp hloglog)
  exact sum_inv_mul_log_sub_log_log_isBigO.trans_isLittleO ho

end PaperLib.Asymptotics.GrowthCat
