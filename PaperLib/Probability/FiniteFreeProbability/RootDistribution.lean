module

public import PaperLib.Probability.Cdf.LevyDistance
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Data.Nat.Cast.Field
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Empirical Root Distributions, Polynomial Moments, and Lévy Distance Bridges

This module connects finite real tuples and real polynomials to Borel probability measures on `ℝ`
and `ProbabilityTheory.levyDist` (`PaperLib.Probability.Cdf.LevyDistance`):

1. **Empirical root measures** `ProbabilityTheory.empiricalRootMeasure` for `r : Fin d → ℝ` and
   `Polynomial.rootDistribution` for `p : ℝ[X]`, together with probability-measure instances,
   explicit CDF formulas, Bochner integral evaluation, and permutation invariance.
2. **Polynomial root moments** `Polynomial.rootMoment p k = (1 / d) ∑_i λ_i^k`, matching
   `∫ x, x ^ k ∂p.rootDistribution`, together with support moment bounds.
3. **Lévy distance of polynomials** `Polynomial.polyLevyDist p q = levyDist μ_p μ_q`, metric
   properties, rootwise-coupling upper bounds, and shifted order-statistic inequalities for
   monotone root tuples under `levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < η`.

## Main declarations

* `ProbabilityTheory.empiricalRootMeasure`, `ProbabilityTheory.empiricalRootMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_empiricalRootMeasure`,
  `ProbabilityTheory.empiricalRootMeasure_comp_equiv`,
  `ProbabilityTheory.cdf_empiricalRootMeasure`, `ProbabilityTheory.integral_empiricalRootMeasure`.
* `Polynomial.rootDistribution`, `Polynomial.rootDistribution_def`,
  `Polynomial.rootDistribution_eq_empiricalRootMeasure`,
  `Polynomial.isProbabilityMeasure_rootDistribution`,
  `Polynomial.cdf_rootDistribution`.
* `Polynomial.rootMoment`, `Polynomial.rootMoment_def`,
  `Polynomial.rootMoment_eq_integral`, `Polynomial.rootMoment_eq_avg_sum`,
  `Polynomial.abs_rootMoment_le_pow`.
* `Polynomial.polyLevyDist`, `Polynomial.polyLevyDist_def`,
  `Polynomial.polyLevyDist_nonneg`, `Polynomial.polyLevyDist_symm`,
  `Polynomial.polyLevyDist_self`, `Polynomial.polyLevyDist_triangle`.
* `ProbabilityTheory.levyDist_empiricalRootMeasure_le_of_forall_abs_sub_le`,
  `ProbabilityTheory.levyDist_empiricalRootMeasure_lt_of_equiv`,
  `ProbabilityTheory.le_add_of_levyDist_empiricalRootMeasure_lt`,
  `ProbabilityTheory.sub_le_of_levyDist_empiricalRootMeasure_lt`,
  `ProbabilityTheory.abs_sub_lt_of_levyDist_empiricalRootMeasure_lt_inv`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Empirical root measure of a finite tuple -/

/-- The uniform empirical probability measure `(1 / d) ∑_{i : Fin d} δ_{r i}` on `ℝ`. -/
def empiricalRootMeasure {d : ℕ} (r : Fin d → ℝ) : Measure ℝ :=
  (1 / (d : ℝ≥0∞)) • ∑ i : Fin d, Measure.dirac (r i)

/-- Definitional unfolding of `ProbabilityTheory.empiricalRootMeasure`. -/
theorem empiricalRootMeasure_def {d : ℕ} (r : Fin d → ℝ) :
    empiricalRootMeasure r = (1 / (d : ℝ≥0∞)) • ∑ i : Fin d, Measure.dirac (r i) := rfl

/-- Permutation invariance of `empiricalRootMeasure`. -/
theorem empiricalRootMeasure_comp_equiv {d : ℕ} (r : Fin d → ℝ) (e : Fin d ≃ Fin d) :
    empiricalRootMeasure (r ∘ e) = empiricalRootMeasure r := by
  rw [empiricalRootMeasure_def, empiricalRootMeasure_def]
  congr 1
  exact Equiv.sum_comp e fun i ↦ Measure.dirac (r i)

private lemma measure_finset_sum_apply {ι : Type*} (t : Finset ι) (μ : ι → Measure ℝ)
    (s : Set ℝ) : (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Evaluation of `empiricalRootMeasure r` on a measurable set `s`. -/
theorem empiricalRootMeasure_apply {d : ℕ} (r : Fin d → ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred fun i : Fin d ↦ r i ∈ s] :
    empiricalRootMeasure r s =
      (((Finset.univ : Finset (Fin d)).filter fun i ↦ r i ∈ s).card : ℝ≥0∞) / (d : ℝ≥0∞) := by
  rw [empiricalRootMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_finset_sum_apply, one_div, div_eq_mul_inv, mul_comm]
  congr 1
  simp_rw [Measure.dirac_apply' _ hs]
  rw [Finset.sum_indicator_eq_sum_filter]
  simp

/-- For `d > 0`, `empiricalRootMeasure r` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_empiricalRootMeasure {d : ℕ} (hd : 0 < d) (r : Fin d → ℝ) :
    IsProbabilityMeasure (empiricalRootMeasure r) := by
  classical
  refine ⟨?_⟩
  rw [empiricalRootMeasure_apply r MeasurableSet.univ]
  simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)

/-- Explicit formula for the cumulative distribution function of `empiricalRootMeasure r`. -/
theorem cdf_empiricalRootMeasure {d : ℕ} (hd : 0 < d) (r : Fin d → ℝ) (x : ℝ) :
    cdf (empiricalRootMeasure r) x =
      (((Finset.univ : Finset (Fin d)).filter fun i ↦ r i ≤ x).card : ℝ) / (d : ℝ) := by
  have : IsProbabilityMeasure (empiricalRootMeasure r) :=
    isProbabilityMeasure_empiricalRootMeasure hd r
  rw [cdf_eq_real, Measure.real_def, empiricalRootMeasure_apply r measurableSet_Iic,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rfl

private lemma integral_finset_sum_dirac {ι : Type*} (t : Finset ι) (r : ι → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ i ∈ t, Measure.dirac (r i)) = ∑ i ∈ t, f (r i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hia : Integrable f (Measure.dirac (r a)) := integrable_dirac (by simp)
    have hit : Integrable f (∑ i ∈ t, Measure.dirac (r i)) :=
      integrable_finsetSum_measure.mpr fun i _ ↦ integrable_dirac (by simp)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hia hit,
      integral_dirac, ih]

/-- Bochner integral against `empiricalRootMeasure r` is the uniform average
`(1 / d) ∑_i f(r i)`. -/
theorem integral_empiricalRootMeasure {d : ℕ} (r : Fin d → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(empiricalRootMeasure r) = (1 / (d : ℝ)) * ∑ i : Fin d, f (r i) := by
  rw [empiricalRootMeasure_def, integral_smul_measure, integral_finset_sum_dirac,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul]

/-! ### 2. Coupling upper bounds and order-statistic inequalities for Lévy distance -/

/-- Rootwise coupling upper bound: if `|a i - b i| ≤ ε` for all `i : Fin d`, then
`levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) ≤ ε`. -/
theorem levyDist_empiricalRootMeasure_le_of_forall_abs_sub_le {d : ℕ} (hd : 0 < d)
    {a b : Fin d → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i : Fin d, |a i - b i| ≤ ε) :
    levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) ≤ ε := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine levyDist_le_of_forall_cdf_nonneg hε fun x ↦ ?_
  rw [cdf_empiricalRootMeasure hd a, cdf_empiricalRootMeasure hd b, cdf_empiricalRootMeasure hd a]
  constructor
  · have hsub : ((Finset.univ : Finset (Fin d)).filter fun i ↦ a i ≤ x - ε) ⊆
        ((Finset.univ : Finset (Fin d)).filter fun i ↦ b i ≤ x) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      have hab := (abs_le.mp (h i)).1
      linarith [hi.2]
    have hcard : (((Finset.univ : Finset (Fin d)).filter fun i ↦ a i ≤ x - ε).card : ℝ) / (d : ℝ) ≤
        (((Finset.univ : Finset (Fin d)).filter fun i ↦ b i ≤ x).card : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hd_pos.le
    linarith
  · have hsub : ((Finset.univ : Finset (Fin d)).filter fun i ↦ b i ≤ x) ⊆
        ((Finset.univ : Finset (Fin d)).filter fun i ↦ a i ≤ x + ε) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      have hab := (abs_le.mp (h i)).2
      linarith [hi.2]
    have hcard : (((Finset.univ : Finset (Fin d)).filter fun i ↦ b i ≤ x).card : ℝ) / (d : ℝ) ≤
        (((Finset.univ : Finset (Fin d)).filter fun i ↦ a i ≤ x + ε).card : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hd_pos.le
    linarith

/-- Strict bijection coupling upper bound: if `e : Fin d ≃ Fin d` matches roots within strict
tolerance `|a i - b (e i)| < ε`, then
`levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < ε`. -/
theorem levyDist_empiricalRootMeasure_lt_of_equiv {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (e : Fin d ≃ Fin d) {ε : ℝ} (h : ∀ i : Fin d, |a i - b (e i)| < ε) :
    levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < ε := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set M := Finset.univ.sup' hne fun i : Fin d ↦ |a i - b (e i)|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i ↦ |a i - b (e i)|) (Finset.mem_univ ⟨0, hd⟩))
  have hM_lt : M < ε := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ h i
  have hle : levyDist (empiricalRootMeasure a) (empiricalRootMeasure (b ∘ e)) ≤ M :=
    levyDist_empiricalRootMeasure_le_of_forall_abs_sub_le hd hM_nonneg fun i ↦
      Finset.le_sup' (fun j ↦ |a j - b (e j)|) (Finset.mem_univ i)
  rw [empiricalRootMeasure_comp_equiv] at hle
  exact lt_of_le_of_lt hle hM_lt

/-- Upper shifted order-statistic inequality from a strict Lévy distance bound: if `a, b` are
monotone `Fin d → ℝ` tuples and `levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < η`,
then with `k = ⌊d · η⌋₊`, every index `i` with `i + k < d` satisfies `a i ≤ b (i + k) + η`. -/
theorem le_add_of_levyDist_empiricalRootMeasure_lt {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (ha : Monotone a) (hb : Monotone b) {η : ℝ}
    (hη : levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < η)
    (i : Fin d) (hik : (i : ℕ) + ⌊(d : ℝ) * η⌋₊ < d) :
    a i ≤ b ⟨(i : ℕ) + ⌊(d : ℝ) * η⌋₊, hik⟩ + η := by
  set k := ⌊(d : ℝ) * η⌋₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_contra hgt
  push Not at hgt
  set x := (b ⟨(i : ℕ) + k, hik⟩ + η + a i) / 2
  have hx_lt : x < a i := by dsimp only [x]; linarith
  have hb_lt : b ⟨(i : ℕ) + k, hik⟩ < x - η := by dsimp only [x]; linarith
  have ha_sub : ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ a j ≤ x) ⊆
      ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ (j : ℕ) < (i : ℕ)) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hge
    have hle : i ≤ j := Fin.le_def.mpr (not_lt.mp hge)
    linarith [ha hle, hj.2]
  have ha_card_le :
      ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ a j ≤ x).card ≤ (i : ℕ) := by
    refine (Finset.card_le_card ha_sub).trans ?_
    have hbij : ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ (j : ℕ) < (i : ℕ)) =
        (range (i : ℕ)).attach.image
          fun t ↦ (⟨t.1, (mem_range.mp t.2).trans i.isLt⟩ : Fin d) := by
      ext j
      rw [mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, mem_attach, Subtype.exists]
      exact ⟨fun hj ↦ ⟨j.1, mem_range.mpr hj, rfl⟩,
        by rintro ⟨t, ht, rfl⟩; exact mem_range.mp ht⟩
    rw [hbij, Finset.card_image_of_injective, card_attach, card_range]
    intro t₁ t₂ ht
    exact Subtype.ext (congrArg Fin.val ht)
  have hb_sub :
      ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ) + k) ⊆
      ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ b j ≤ x - η) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    have hle : j ≤ ⟨(i : ℕ) + k, hik⟩ := Fin.le_def.mpr hj.2
    linarith [hb hle]
  have hb_card_ge :
      (i : ℕ) + k + 1 ≤
        ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ b j ≤ x - η).card := by
    refine le_trans ?_ (Finset.card_le_card hb_sub)
    have hbij :
        ((Finset.univ : Finset (Fin d)).filter fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ) + k) =
        (range ((i : ℕ) + k + 1)).attach.image
          fun t ↦ (⟨t.1, by have := mem_range.mp t.2; omega⟩ : Fin d) := by
      ext j
      rw [mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, mem_attach, Subtype.exists]
      exact ⟨fun hj ↦ ⟨j.1, mem_range.mpr (by omega), rfl⟩,
        by rintro ⟨t, ht, rfl⟩; have := mem_range.mp ht; dsimp only; omega⟩
    rw [hbij, Finset.card_image_of_injective, card_attach, card_range]
    intro t₁ t₂ ht
    exact Subtype.ext (congrArg Fin.val ht)
  have hcdf := cdf_sub_le_cdf_add_of_levyDist_lt
    (by rwa [levyDist_symm] : levyDist (empiricalRootMeasure b) (empiricalRootMeasure a) < η) x
  rw [cdf_empiricalRootMeasure hd b, cdf_empiricalRootMeasure hd a] at hcdf
  have h1 : (((i : ℕ) + k + 1 : ℕ) : ℝ) / (d : ℝ) ≤
      (((Finset.univ : Finset (Fin d)).filter fun j ↦ b j ≤ x - η).card : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hb_card_ge) hd_pos.le
  have h2 : (((Finset.univ : Finset (Fin d)).filter fun j ↦ a j ≤ x).card : ℝ) / (d : ℝ) ≤
      ((i : ℕ) : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha_card_le) hd_pos.le
  have h3 : (((i : ℕ) + k + 1 : ℕ) : ℝ) / (d : ℝ) - η ≤ ((i : ℕ) : ℝ) / (d : ℝ) := by linarith
  have h4 : (((i : ℕ) + k + 1 : ℕ) : ℝ) - (d : ℝ) * η ≤ ((i : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h3 hd_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne',
      mul_comm η (d : ℝ)] at hmul
    exact hmul
  have h5 : (k : ℝ) + 1 ≤ (d : ℝ) * η := by
    push_cast at h4; linarith
  have hfloor : (d : ℝ) * η < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- Lower shifted order-statistic inequality from a strict Lévy distance bound: if `a, b` are
monotone `Fin d → ℝ` tuples and `levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < η`,
then with `k = ⌊d · η⌋₊`, every index `j` with `k ≤ j` satisfies `b (j - k) - η ≤ a j`. -/
theorem sub_le_of_levyDist_empiricalRootMeasure_lt {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (ha : Monotone a) (hb : Monotone b) {η : ℝ}
    (hη : levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < η)
    (j : Fin d) (hjk : ⌊(d : ℝ) * η⌋₊ ≤ (j : ℕ)) :
    b ⟨(j : ℕ) - ⌊(d : ℝ) * η⌋₊, by omega⟩ - η ≤ a j := by
  have hsymm : levyDist (empiricalRootMeasure b) (empiricalRootMeasure a) < η := by
    rwa [levyDist_symm]
  have hlt : (j : ℕ) - ⌊(d : ℝ) * η⌋₊ + ⌊(d : ℝ) * η⌋₊ < d := by
    rw [Nat.sub_add_cancel hjk]; exact j.isLt
  have h := le_add_of_levyDist_empiricalRootMeasure_lt hd hb ha hsymm
    ⟨(j : ℕ) - ⌊(d : ℝ) * η⌋₊, by omega⟩ hlt
  have heq : (⟨(j : ℕ) - ⌊(d : ℝ) * η⌋₊ + ⌊(d : ℝ) * η⌋₊, hlt⟩ : Fin d) = j := by
    ext; exact Nat.sub_add_cancel hjk
  rw [heq] at h
  linarith

/-- Small-distance order-statistic bound: when `d · η < 1`, a strict Lévy bound `d_L(μ_a, μ_b) < η`
forces `|a i - b i| < η` for every `i : Fin d`. -/
theorem abs_sub_lt_of_levyDist_empiricalRootMeasure_lt_inv {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (ha : Monotone a) (hb : Monotone b) {η : ℝ}
    (hη : levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < η)
    (hsmall : (d : ℝ) * η < 1) (i : Fin d) :
    |a i - b i| < η := by
  set δ := (levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) + η) / 2
  have hLδ : levyDist (empiricalRootMeasure a) (empiricalRootMeasure b) < δ := by
    dsimp only [δ]; linarith
  have hδη : δ < η := by dsimp only [δ]; linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfl : ⌊(d : ℝ) * δ⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr (lt_trans (mul_lt_mul_of_pos_left hδη hd_pos) hsmall)
  have hup := le_add_of_levyDist_empiricalRootMeasure_lt hd ha hb hLδ i (by rw [hfl]; omega)
  have hlo := sub_le_of_levyDist_empiricalRootMeasure_lt hd ha hb hLδ i (by rw [hfl]; omega)
  have hi1 : (⟨(i : ℕ) + ⌊(d : ℝ) * δ⌋₊, by rw [hfl]; omega⟩ : Fin d) = i := by
    ext; simp [hfl]
  have hi2 : (⟨(i : ℕ) - ⌊(d : ℝ) * δ⌋₊, by omega⟩ : Fin d) = i := by
    ext; simp [hfl]
  rw [hi1] at hup
  rw [hi2] at hlo
  rw [abs_lt]
  constructor <;> linarith

/-- Non-degenerate concrete witness: `empiricalRootMeasure ![(-1 : ℝ), 1] = symBernoulli`,
so its Lévy distance to `empiricalRootMeasure ![(0 : ℝ), 0]` equals `1 / 2`. -/
theorem levyDist_empiricalRootMeasure_witness :
    levyDist (empiricalRootMeasure ![(-1 : ℝ), 1]) (empiricalRootMeasure ![(0 : ℝ), 0]) =
      1 / 2 := by
  have h1 : empiricalRootMeasure ![(-1 : ℝ), 1] = symBernoulli := by
    rw [empiricalRootMeasure_def, symBernoulli_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_add]
    norm_num
  have h2 : empiricalRootMeasure ![(0 : ℝ), 0] = Measure.dirac (0 : ℝ) := by
    rw [empiricalRootMeasure_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_add]
    ext s _
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← add_mul]
    have hcast : ((Nat.succ 0).succ : ℝ≥0∞) = 2 := by norm_num
    rw [hcast, ENNReal.add_halves, one_mul]
  rw [h1, h2, levyDist_symm, levyDist_dirac_zero_symBernoulli]

end ProbabilityTheory

/-! ### 3. Polynomial root distribution, moments, and Lévy distance -/

namespace Polynomial

/-- The empirical root distribution `μ_p = (1 / deg p) ∑_{λ ∈ roots p} δ_λ` of a real
polynomial. -/
def rootDistribution (p : ℝ[X]) : Measure ℝ :=
  (1 / (p.natDegree : ℝ≥0∞)) • (p.roots.map Measure.dirac).sum

/-- Definitional unfolding of `Polynomial.rootDistribution`. -/
theorem rootDistribution_def (p : ℝ[X]) :
    p.rootDistribution = (1 / (p.natDegree : ℝ≥0∞)) • (p.roots.map Measure.dirac).sum := rfl

private lemma exists_tuple_eq_roots {p : ℝ[X]} {d : ℕ} (hcard : p.roots.card = d) :
    ∃ r : Fin d → ℝ, (Finset.univ : Finset (Fin d)).val.map r = p.roots := by
  let l := p.roots.toList
  have hl : l.length = d := by simp [l, hcard]
  refine ⟨fun i ↦ l.get (i.cast hl.symm), ?_⟩
  have h1 : (Finset.univ : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := rfl
  rw [h1, Multiset.map_coe]
  have hlist : (List.finRange d).map (fun i ↦ l.get (i.cast hl.symm)) = l := by
    refine List.ext_get (by simp [hl]) fun n hn1 hn2 ↦ ?_
    simp [List.getElem_finRange]
  rw [hlist, Multiset.coe_toList]

/-- If `r : Fin d → ℝ` enumerates `p.roots` (`univ.val.map r = p.roots`) and `p.natDegree = d`,
then `p.rootDistribution = empiricalRootMeasure r`. -/
theorem rootDistribution_eq_empiricalRootMeasure {d : ℕ} {p : ℝ[X]} (hd : p.natDegree = d)
    {r : Fin d → ℝ} (hr : (Finset.univ : Finset (Fin d)).val.map r = p.roots) :
    p.rootDistribution = ProbabilityTheory.empiricalRootMeasure r := by
  rw [rootDistribution_def, ProbabilityTheory.empiricalRootMeasure_def, hd, ← hr,
    Multiset.map_map]
  rfl

/-- If `0 < p.natDegree` and `p.roots.card = p.natDegree`, then `p.rootDistribution` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rootDistribution {p : ℝ[X]} (hd : 0 < p.natDegree)
    (hcard : p.roots.card = p.natDegree) : IsProbabilityMeasure p.rootDistribution := by
  obtain ⟨r, hr⟩ := exists_tuple_eq_roots hcard
  rw [rootDistribution_eq_empiricalRootMeasure rfl hr]
  exact ProbabilityTheory.isProbabilityMeasure_empiricalRootMeasure hd r

/-- Explicit CDF of `p.rootDistribution` when `0 < p.natDegree` and `p.roots.card = p.natDegree`. -/
theorem cdf_rootDistribution {p : ℝ[X]} (hd : 0 < p.natDegree) (hcard : p.roots.card = p.natDegree)
    (x : ℝ) :
    ProbabilityTheory.cdf p.rootDistribution x =
      ((p.roots.countP (· ≤ x) : ℕ) : ℝ) / (p.natDegree : ℝ) := by
  obtain ⟨r, hr⟩ := exists_tuple_eq_roots hcard
  rw [rootDistribution_eq_empiricalRootMeasure rfl hr,
    ProbabilityTheory.cdf_empiricalRootMeasure hd r x, ← hr, Multiset.countP_map]
  rfl

/-- The `k`-th moment `m_k(p) = (1 / deg p) ∑_{λ ∈ roots p} λ^k` of a real polynomial `p`. -/
def rootMoment (p : ℝ[X]) (k : ℕ) : ℝ :=
  (1 / (p.natDegree : ℝ)) * (p.roots.map (· ^ k)).sum

/-- Definitional unfolding of `Polynomial.rootMoment`. -/
theorem rootMoment_def (p : ℝ[X]) (k : ℕ) :
    p.rootMoment k = (1 / (p.natDegree : ℝ)) * (p.roots.map (· ^ k)).sum := rfl

/-- When `r : Fin d → ℝ` enumerates `p.roots` and `p.natDegree = d`,
`p.rootMoment k = (1 / d) ∑_i (r i)^k`. -/
theorem rootMoment_eq_avg_sum {d : ℕ} {p : ℝ[X]} (hd : p.natDegree = d)
    {r : Fin d → ℝ} (hr : (Finset.univ : Finset (Fin d)).val.map r = p.roots) (k : ℕ) :
    p.rootMoment k = (1 / (d : ℝ)) * ∑ i : Fin d, (r i) ^ k := by
  rw [rootMoment_def, hd, ← hr, Multiset.map_map]
  rfl

/-- `p.rootMoment k` equals the `k`-th moment integral `∫ x, x^k ∂p.rootDistribution`. -/
theorem rootMoment_eq_integral {p : ℝ[X]} (hcard : p.roots.card = p.natDegree) (k : ℕ) :
    p.rootMoment k = ∫ x, x ^ k ∂p.rootDistribution := by
  obtain ⟨r, hr⟩ := exists_tuple_eq_roots hcard
  rw [rootDistribution_eq_empiricalRootMeasure rfl hr,
    ProbabilityTheory.integral_empiricalRootMeasure r,
    rootMoment_eq_avg_sum rfl hr k]

/-- Moment bound from root support: if every root `λ ∈ p.roots` satisfies `|λ| ≤ B`,
then `|p.rootMoment k| ≤ B ^ k`. -/
theorem abs_rootMoment_le_pow {p : ℝ[X]} (hd : 0 < p.natDegree)
    (hcard : p.roots.card = p.natDegree) {B : ℝ}
    (hroots : ∀ x ∈ p.roots, |x| ≤ B) (k : ℕ) :
    |p.rootMoment k| ≤ B ^ k := by
  obtain ⟨r, hr⟩ := exists_tuple_eq_roots hcard
  rw [rootMoment_eq_avg_sum rfl hr k, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / p.natDegree)]
  have hsum : |∑ i : Fin p.natDegree, (r i) ^ k| ≤ (p.natDegree : ℝ) * B ^ k := by
    calc
      |∑ i : Fin p.natDegree, (r i) ^ k|
        ≤ ∑ i : Fin p.natDegree, |(r i) ^ k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin p.natDegree, B ^ k := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_pow]
          have hmem : r i ∈ p.roots := hr ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
          exact pow_le_pow_left₀ (abs_nonneg _) (hroots (r i) hmem) k
      _ = (p.natDegree : ℝ) * B ^ k := by simp
  have hd_pos : (0 : ℝ) < p.natDegree := Nat.cast_pos.mpr hd
  calc
    1 / (p.natDegree : ℝ) * |∑ i : Fin p.natDegree, (r i) ^ k|
      ≤ 1 / (p.natDegree : ℝ) * ((p.natDegree : ℝ) * B ^ k) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B ^ k := by field_simp [hd_pos.ne']

/-- The Lévy distance `L(p, q) := d_L(μ_p, μ_q)` between the empirical root distributions of two
real polynomials. -/
def polyLevyDist (p q : ℝ[X]) : ℝ :=
  ProbabilityTheory.levyDist p.rootDistribution q.rootDistribution

/-- Definitional unfolding of `Polynomial.polyLevyDist`. -/
theorem polyLevyDist_def (p q : ℝ[X]) :
    polyLevyDist p q = ProbabilityTheory.levyDist p.rootDistribution q.rootDistribution := rfl

theorem polyLevyDist_nonneg (p q : ℝ[X]) : 0 ≤ polyLevyDist p q :=
  ProbabilityTheory.levyDist_nonneg _ _

@[simp]
theorem polyLevyDist_self (p : ℝ[X]) : polyLevyDist p p = 0 :=
  ProbabilityTheory.levyDist_self _

theorem polyLevyDist_symm (p q : ℝ[X]) : polyLevyDist p q = polyLevyDist q p :=
  ProbabilityTheory.levyDist_symm _ _

theorem polyLevyDist_triangle (p q r : ℝ[X]) :
    polyLevyDist p r ≤ polyLevyDist p q + polyLevyDist q r :=
  ProbabilityTheory.levyDist_triangle _ _ _

end Polynomial

end
