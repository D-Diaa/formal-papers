/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Asymptotic.EmpiricalLikelihood
public import PaperLib.Statistics.Asymptotic.JackknifeUStatistic

/-!
# Jackknife Empirical Likelihood and Wilks' Theorem for $U$-Statistics

This module builds jackknife empirical likelihood (JEL) for Hoeffding's complete ordered
$U$-statistics (`ProbabilityTheory.orderedUStatistic`) of arbitrary degree $r + 1$ by combining
one-dimensional empirical likelihood (`PaperLib.Statistics.Asymptotic.EmpiricalLikelihood`) with
jackknife pseudo-value asymptotics (`PaperLib.Statistics.Asymptotic.JackknifeUStatistic`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.uStatJelPseudoValue`: centered Tukey delete-one jackknife pseudo-values
  `V_i(x) - θ` for `orderedUStatistic h`.
* `ProbabilityTheory.uStatJelLambda`: JEL Lagrange multiplier `λ_n(θ)`.
* `ProbabilityTheory.uStatJelLogRatio`: JEL log-likelihood ratio `log R_n(θ)`.
* `ProbabilityTheory.uStatJelRatio`: JEL likelihood ratio `R_n(θ)`.
* `ProbabilityTheory.uStatJelWilksStat`: JEL Wilks statistic `-2 log R_n(θ)`.

## Main results

* `ProbabilityTheory.existsUnique_isEmpLikMultiplier_of_exists_neg_pos`,
  `ProbabilityTheory.isEmpLikMultiplier_empLikLambda_of_exists_neg_pos`,
  `ProbabilityTheory.exists_isEmpLikMultiplier_iff_exists_neg_pos`,
  `ProbabilityTheory.not_exists_isEmpLikMultiplier_of_nonneg_of_pos`,
  `ProbabilityTheory.inf'_lt_zero_lt_sup'_iff`: finite-sample open convex-hull characterization
  of existence, uniqueness, and sharpness for 1D empirical likelihood Lagrange multipliers.
* `ProbabilityTheory.avg_uStatJelPseudoValue`,
  `ProbabilityTheory.empLikMean_uStatJelPseudoValue`,
  `ProbabilityTheory.uStatJelWilksStat_nonneg`,
  `ProbabilityTheory.measurable_uStatJelWilksStat`,
  `ProbabilityTheory.existsUnique_isEmpLikMultiplier_uStatJelPseudoValue_of_inf_lt_lt_sup`:
  exact sample mean, nonnegativity, measurability, and finite-sample multiplier existence for
  `uStatJelWilksStat`.
* `ProbabilityTheory.tendstoInDistribution_uStatJelWilksStat`: Jing--Yuan--Zhou (2009) $\chi^2_1$
  Wilks limit theorem for arbitrary-degree $U$-statistics with positive first-order projection
  variance.
* `ProbabilityTheory.uStatJelWilksStat_rademacherPairProd_pos_witness`,
  `ProbabilityTheory.uStatJelWilksStat_rademacherPairProd_balanced_witness`,
  `ProbabilityTheory.not_exists_isEmpLikMultiplier_uStatJelPseudoValue_rademacherPairProd_ones`:
  concrete degree-2 positive, balanced, and one-sided witnesses on `Fin 3 → ℝ`.

## References

* B.-Y. Jing, J. Yuan, and W. Zhou, *Jackknife Empirical Likelihood*,
  J. Amer. Statist. Assoc. 104 (2009), no. 487, 1224--1232, `doi:10.1198/jasa.2009.tm08260`.
* A. B. Owen, *Empirical Likelihood Ratio Confidence Intervals for a Single Functional*,
  Biometrika 75 (1988), no. 2, 237--249, `doi:10.1093/biomet/75.2.237`.
* A. B. Owen, *Empirical Likelihood Ratio Confidence Regions*,
  Ann. Statist. 18 (1990), no. 1, 90--120, `doi:10.1214/aos/1176347494`.

## Tags

jackknife empirical likelihood, U-statistics, Wilks theorem, chi-squared limit
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Sample Open Convex-Hull Lagrange Multiplier Characterization -/

section OpenConvexHull

private lemma empLikSecondMoment_pos_of_exists_ne_zero {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hne : ∃ i : ι, v i ≠ 0) : 0 < empLikSecondMoment v := by
  obtain ⟨i₀, hi₀⟩ := hne
  have : Nonempty ι := ⟨i₀⟩
  rw [empLikSecondMoment_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀)))

private lemma empLikScore_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) :
    empLikScore (-v) (-t) = -empLikScore v t := by
  simp [empLikScore_def, neg_div, Finset.sum_neg_distrib]

private lemma isEmpLikMultiplier_neg {ι : Type*} [Fintype ι] {v : ι → ℝ} {t : ℝ}
    (ht : IsEmpLikMultiplier v t) : IsEmpLikMultiplier (-v) (-t) := by
  rw [isEmpLikMultiplier_iff] at ht ⊢
  refine ⟨fun i ↦ by simpa using ht.1 i, ?_⟩
  rw [empLikScore_neg, ht.2, neg_zero]

private lemma continuousOn_empLikScore_of_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} {s : Set ℝ}
    (hpos : ∀ t ∈ s, ∀ i : ι, 0 < 1 + t * v i) : ContinuousOn (empLikScore v) s := by
  classical
  have hfun : empLikScore v =
      fun t : ℝ ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, v i / (1 + t * v i) :=
    funext fun t ↦ empLikScore_def v t
  rw [hfun]
  have hterm (i : ι) : ContinuousOn (fun t : ℝ ↦ v i / (1 + t * v i)) s :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (hpos t ht i).ne'
  refine continuousOn_const.mul ?_
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hterm i).add ih

/-- Near the left boundary pole `a = -(v imax)⁻¹ < 0` of the admissible domain `(a, b)`, the
empirical likelihood score `empLikScore v` becomes nonnegative at a point `u ∈ (a, 0)`. -/
private lemma exists_empLikScore_nonneg_near_left_pole {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → ℝ} {a b : ℝ} {imax : ι} (hvimax : 0 < v imax) (ha_eq : a = -(v imax)⁻¹)
    (hb_pos : 0 < b) (hdom : ∀ t : ℝ, a < t → t < b → ∀ i : ι, 0 < 1 + t * v i) :
    ∃ u : ℝ, a < u ∧ u < 0 ∧ 0 ≤ empLikScore v u := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha_neg : a < 0 := ha_eq ▸ neg_lt_zero.mpr (inv_pos.mpr hvimax)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (abs_pos.mpr hvimax.ne') (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ imax))
  let C : ℝ := (Fintype.card ι : ℝ) * M + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min ((-a) / 2) C⁻¹
  have hδ_pos : 0 < δ := lt_min (half_pos (neg_pos.mpr ha_neg)) (inv_pos.mpr hC_pos)
  let u : ℝ := a + δ
  have hu_gt_a : a < u := lt_add_of_pos_right a hδ_pos
  have hu_neg : u < 0 := by linarith [min_le_left ((-a) / 2) C⁻¹]
  have hu_lt_b : u < b := lt_trans hu_neg hb_pos
  refine ⟨u, hu_gt_a, hu_neg, ?_⟩
  rw [empLikScore_def]
  refine mul_nonneg (inv_nonneg.mpr hn_pos.le) ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ imax)]
  have himax_term : v imax / (1 + u * v imax) = δ⁻¹ := by
    have h1 : 1 + u * v imax = δ * v imax := by
      dsimp only [u]; rw [ha_eq]
      calc 1 + (-(v imax)⁻¹ + δ) * v imax
          = 1 - (v imax)⁻¹ * v imax + δ * v imax := by ring
        _ = δ * v imax := by rw [inv_mul_cancel₀ hvimax.ne', sub_self, zero_add]
    rw [h1, mul_comm δ (v imax), div_mul_cancel_left₀ hvimax.ne']
  have herase_ge : -((Fintype.card ι : ℝ) * M) ≤
      ∑ i ∈ Finset.univ.erase imax, v i / (1 + u * v i) := by
    calc -((Fintype.card ι : ℝ) * M) ≤ ∑ _i ∈ Finset.univ.erase imax, (-M) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_neg]
          refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ hM_pos.le)
          exact_mod_cast (Finset.card_erase_le.trans (by simp))
      _ ≤ ∑ i ∈ Finset.univ.erase imax, v i / (1 + u * v i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hMi : |v i| ≤ M := Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ i)
          rcases le_or_gt 0 (v i) with hvi | hvi
          · exact le_trans (neg_nonpos.mpr hM_pos.le)
              (div_nonneg hvi (hdom u hu_gt_a hu_lt_b i).le)
          · have hden : 1 ≤ 1 + u * v i := by nlinarith [hu_neg, hvi]
            have hdiv : v i ≤ v i / (1 + u * v i) := by
              rw [le_div_iff₀ (by linarith)]
              nlinarith [hvi, hden]
            linarith [(abs_le.mp hMi).1]
  have hδ_inv : C ≤ δ⁻¹ := (le_inv_comm₀ hδ_pos hC_pos).mp (min_le_right _ _)
  rw [himax_term]; dsimp only [C] at hδ_inv; linarith

/-- **Finite-sample existence and uniqueness of the 1D empirical likelihood multiplier**: whenever
`v : ι → ℝ` takes at least one strictly negative value and one strictly positive value, there is
a unique `t : ℝ` satisfying `IsEmpLikMultiplier v t`. -/
theorem existsUnique_isEmpLikMultiplier_of_exists_neg_pos {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hneg : ∃ i : ι, v i < 0) (hpos : ∃ j : ι, 0 < v j) :
    ∃! t : ℝ, IsEmpLikMultiplier v t := by
  classical
  obtain ⟨i₀, hi₀⟩ := hneg
  obtain ⟨j₀, hj₀⟩ := hpos
  have : Nonempty ι := ⟨j₀⟩
  have hS : 0 < empLikSecondMoment v := empLikSecondMoment_pos_of_exists_ne_zero ⟨j₀, hj₀.ne'⟩
  -- Step 1: Identify the open admissible domain `(a, b)` where `1 + t * v i > 0` for all `i`.
  let Ipos : Finset ι := Finset.univ.filter fun i ↦ 0 < v i
  let Ineg : Finset ι := Finset.univ.filter fun i ↦ v i < 0
  have hIpos : Ipos.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  have hIneg : Ineg.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let a : ℝ := Ipos.sup' hIpos fun i ↦ -(v i)⁻¹
  let b : ℝ := Ineg.inf' hIneg fun i ↦ -(v i)⁻¹
  obtain ⟨imax, himax_mem, himax_eq⟩ := Finset.exists_mem_eq_sup' hIpos (fun i ↦ -(v i)⁻¹)
  obtain ⟨imin, himin_mem, himin_eq⟩ := Finset.exists_mem_eq_inf' hIneg (fun i ↦ -(v i)⁻¹)
  have hvimax : 0 < v imax := (Finset.mem_filter.mp himax_mem).2
  have hvimin : v imin < 0 := (Finset.mem_filter.mp himin_mem).2
  have ha_neg : a < 0 := by
    dsimp only [a]; rw [himax_eq]; exact neg_lt_zero.mpr (inv_pos.mpr hvimax)
  have hb_pos : 0 < b := by
    dsimp only [b]; rw [himin_eq, neg_pos, inv_lt_zero]; exact hvimin
  have hdom : ∀ t : ℝ, a < t → t < b → ∀ i : ι, 0 < 1 + t * v i := by
    intro t hat htb i
    rcases lt_trichotomy (v i) 0 with hvi | hvi | hvi
    · have hi : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      have hle : b ≤ -(v i)⁻¹ := Finset.inf'_le (fun k ↦ -(v k)⁻¹) hi
      have h1 : t < (-v i)⁻¹ := by linarith [show -(v i)⁻¹ = (-v i)⁻¹ by ring]
      have h2 := mul_lt_mul_of_pos_right h1 (neg_pos.mpr hvi)
      rw [inv_mul_cancel₀ (neg_ne_zero.mpr hvi.ne)] at h2
      linarith
    · simp [hvi]
    · have hi : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      have hle : -(v i)⁻¹ ≤ a := Finset.le_sup' (fun k ↦ -(v k)⁻¹) hi
      have h1 : -(v i)⁻¹ < t := lt_of_le_of_lt hle hat
      have h2 := mul_lt_mul_of_pos_right h1 hvi
      rw [neg_mul, inv_mul_cancel₀ hvi.ne'] at h2
      linarith
  -- Step 2: Bracket a sign change of `empLikScore v` on `[u, w] ⊂ (a, b)` using pole symmetry.
  obtain ⟨u, hu_gt_a, hu_neg, hscore_u⟩ :=
    exists_empLikScore_nonneg_near_left_pole hvimax himax_eq hb_pos hdom
  have hdom_neg : ∀ t : ℝ, -b < t → t < -a → ∀ i : ι, 0 < 1 + t * (-v) i := fun t h1 h2 i ↦ by
    simpa [Pi.neg_apply, mul_neg, neg_mul] using hdom (-t) (by linarith) (by linarith) i
  have hb_neg_eq : -b = -((-v) imin)⁻¹ := by
    dsimp only [b]; rw [himin_eq, Pi.neg_apply, inv_neg, neg_neg]
  obtain ⟨u', hu'_gt, hu'_neg, hscore_u'⟩ :=
    exists_empLikScore_nonneg_near_left_pole (v := -v) (neg_pos.mpr hvimin) hb_neg_eq
      (neg_pos.mpr ha_neg) hdom_neg
  let w : ℝ := -u'
  have hw_pos : 0 < w := neg_pos.mpr hu'_neg
  have hw_lt_b : w < b := by dsimp only [w]; linarith
  have hscore_w : empLikScore v w ≤ 0 := by
    have hneg_sc : -empLikScore v w = empLikScore (-v) u' := by
      simpa [w] using (empLikScore_neg v w).symm
    linarith
  -- Step 3: Apply the intermediate value theorem on `[u, w]` and conclude uniqueness from `hS > 0`.
  have huw : u ≤ w := le_of_lt (lt_trans hu_neg hw_pos)
  have hcont : ContinuousOn (empLikScore v) (Set.Icc u w) :=
    continuousOn_empLikScore_of_pos fun t ht ↦
      hdom t (lt_of_lt_of_le hu_gt_a ht.1) (lt_of_le_of_lt ht.2 hw_lt_b)
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' huw hcont ⟨hscore_w, hscore_u⟩
  have ht_mult : IsEmpLikMultiplier v t :=
    (isEmpLikMultiplier_iff v t).mpr
      ⟨hdom t (lt_of_lt_of_le hu_gt_a ht_mem.1) (lt_of_le_of_lt ht_mem.2 hw_lt_b), ht_eq⟩
  exact ⟨t, ht_mult, fun t' ht' ↦ ht'.eq_of_empLikSecondMoment_pos ht_mult hS⟩

/-- Under the open convex-hull condition `(∃ i, v i < 0)` and `(∃ j, 0 < v j)`, the totalized
multiplier `empLikLambda v` satisfies `IsEmpLikMultiplier v (empLikLambda v)`. -/
theorem isEmpLikMultiplier_empLikLambda_of_exists_neg_pos {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hneg : ∃ i : ι, v i < 0) (hpos : ∃ j : ι, 0 < v j) :
    IsEmpLikMultiplier v (empLikLambda v) :=
  let ⟨j, hj⟩ := hpos
  isEmpLikMultiplier_empLikLambda (empLikSecondMoment_pos_of_exists_ne_zero ⟨j, hj.ne'⟩)
    (existsUnique_isEmpLikMultiplier_of_exists_neg_pos hneg hpos).exists

/-- **Sharpness companion**: if all entries of `v : ι → ℝ` are nonnegative and at least one entry
is strictly positive, no empirical likelihood Lagrange multiplier exists. -/
theorem not_exists_isEmpLikMultiplier_of_nonneg_of_pos {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hnn : ∀ i : ι, 0 ≤ v i) (hpos : ∃ j : ι, 0 < v j) :
    ¬ ∃ t : ℝ, IsEmpLikMultiplier v t := by
  rintro ⟨t, ht⟩
  obtain ⟨ht_pos, ht_sc⟩ := (isEmpLikMultiplier_iff v t).mp ht
  obtain ⟨j, hj⟩ := hpos
  have : Nonempty ι := ⟨j⟩
  have hc_pos : 0 < ((Fintype.card ι : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum_pos : 0 < ∑ i : ι, v i / (1 + t * v i) :=
    Finset.sum_pos' (fun i _ ↦ div_nonneg (hnn i) (ht_pos i).le)
      ⟨j, Finset.mem_univ j, div_pos hj (ht_pos j)⟩
  rw [empLikScore_def] at ht_sc
  exact (mul_pos hc_pos hsum_pos).ne' ht_sc

/-- **Exact finite-sample open convex-hull characterization**: for a non-identically-zero sample
`v : ι → ℝ`, an empirical likelihood Lagrange multiplier exists if and only if `v` takes at least
one strictly negative value and at least one strictly positive value. -/
theorem exists_isEmpLikMultiplier_iff_exists_neg_pos {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hne : ∃ i : ι, v i ≠ 0) :
    (∃ t : ℝ, IsEmpLikMultiplier v t) ↔ (∃ i : ι, v i < 0) ∧ (∃ j : ι, 0 < v j) := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨hneg, hpos⟩ ↦
    (existsUnique_isEmpLikMultiplier_of_exists_neg_pos hneg hpos).exists⟩
  obtain ⟨i₀, hi₀⟩ := hne
  constructor
  · by_contra! hnn
    exact not_exists_isEmpLikMultiplier_of_nonneg_of_pos hnn
      ⟨i₀, lt_of_le_of_ne (hnn i₀) hi₀.symm⟩ ⟨t, ht⟩
  · by_contra! hnp
    exact not_exists_isEmpLikMultiplier_of_nonneg_of_pos (v := -v)
      (fun i ↦ neg_nonneg.mpr (hnp i))
      ⟨i₀, neg_pos.mpr (lt_of_le_of_ne (hnp i₀) hi₀)⟩ ⟨-t, isEmpLikMultiplier_neg ht⟩

/-- Equivalence between strict open-interval containment `min_i v i < 0 < max_i v i` and existence
of both a strictly negative and a strictly positive coordinate of `v : ι → ℝ`. -/
theorem inf'_lt_zero_lt_sup'_iff {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty v < 0 ∧
        0 < Finset.univ.sup' Finset.univ_nonempty v) ↔
      (∃ i : ι, v i < 0) ∧ (∃ j : ι, 0 < v j) := by
  simp only [Finset.inf'_lt_iff, Finset.lt_sup'_iff, Finset.mem_univ, true_and]

end OpenConvexHull

/-! ### 2. Jackknife Empirical Likelihood for Ordered $U$-Statistics -/

section UStatJelDefinitions

/-- Centered Tukey jackknife pseudo-values `V_i(x) - θ` for the complete ordered $U$-statistic
`orderedUStatistic h` at parameter value `θ : ℝ`. -/
noncomputable def uStatJelPseudoValue {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) (i : Fin (n + 1)) : ℝ :=
  jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - θ

/-- Defining formula for `ProbabilityTheory.uStatJelPseudoValue`. -/
theorem uStatJelPseudoValue_def {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) :
    uStatJelPseudoValue h θ x = fun i ↦
      jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - θ := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.uStatJelPseudoValue`. -/
@[simp]
theorem uStatJelPseudoValue_apply {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) (i : Fin (n + 1)) :
    uStatJelPseudoValue h θ x i =
      jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i - θ := by
  rfl

/-- Sample average identity: for `r + 1 ≤ n`, the mean of the centered jackknife pseudo-values
`uStatJelPseudoValue h θ x` equals `orderedUStatistic h x - θ`. -/
theorem avg_uStatJelPseudoValue {r n : ℕ} (hrn : r + 1 ≤ n) {α : Type*}
    (h : (Fin (r + 1) → α) → ℝ) (θ : ℝ) (x : Fin (n + 1) → α) :
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), uStatJelPseudoValue h θ x i =
      orderedUStatistic h x - θ := by
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp_rw [uStatJelPseudoValue_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
  rw [avg_jackknifePseudoValue_orderedUStatistic hrn h x, ← mul_assoc,
    inv_mul_cancel₀ hn1_ne, one_mul]

/-- Empirical mean of `uStatJelPseudoValue h θ x` equals `orderedUStatistic h x - θ` whenever
`r + 1 ≤ n`. -/
theorem empLikMean_uStatJelPseudoValue {r n : ℕ} (hrn : r + 1 ≤ n) {α : Type*}
    (h : (Fin (r + 1) → α) → ℝ) (θ : ℝ) (x : Fin (n + 1) → α) :
    empLikMean (uStatJelPseudoValue h θ x) = orderedUStatistic h x - θ := by
  simpa only [empLikMean_def, Fintype.card_fin] using avg_uStatJelPseudoValue hrn h θ x

/-- Jackknife empirical likelihood Lagrange multiplier `λ_n(θ)` for `orderedUStatistic h`. -/
noncomputable def uStatJelLambda {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) : ℝ :=
  empLikLambda (uStatJelPseudoValue h θ x)

/-- Defining formula for `ProbabilityTheory.uStatJelLambda`. -/
theorem uStatJelLambda_def {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) :
    uStatJelLambda h θ x = empLikLambda (uStatJelPseudoValue h θ x) := by
  rfl

/-- Jackknife empirical log-likelihood ratio `log R_n(θ)` for `orderedUStatistic h`. -/
noncomputable def uStatJelLogRatio {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) : ℝ :=
  empLikLogRatio (uStatJelPseudoValue h θ x)

/-- Defining formula for `ProbabilityTheory.uStatJelLogRatio`. -/
theorem uStatJelLogRatio_def {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) :
    uStatJelLogRatio h θ x = empLikLogRatio (uStatJelPseudoValue h θ x) := by
  rfl

/-- Jackknife empirical likelihood ratio `R_n(θ)` for `orderedUStatistic h`. -/
noncomputable def uStatJelRatio {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) : ℝ :=
  empLikRatio (uStatJelPseudoValue h θ x)

/-- Defining formula for `ProbabilityTheory.uStatJelRatio`. -/
theorem uStatJelRatio_def {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) :
    uStatJelRatio h θ x = empLikRatio (uStatJelPseudoValue h θ x) := by
  rfl

/-- Jackknife empirical likelihood Wilks statistic `-2 log R_n(θ)` for `orderedUStatistic h`. -/
noncomputable def uStatJelWilksStat {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) : ℝ :=
  empLikWilksStat (uStatJelPseudoValue h θ x)

/-- Defining formula for `ProbabilityTheory.uStatJelWilksStat`. -/
theorem uStatJelWilksStat_def {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) :
    uStatJelWilksStat h θ x = empLikWilksStat (uStatJelPseudoValue h θ x) := by
  rfl

/-- Relation between `uStatJelWilksStat` and `-2 * empLikLogRatio`. -/
theorem uStatJelWilksStat_eq_neg_two_mul_empLikLogRatio {r n : ℕ} {α : Type*}
    (h : (Fin (r + 1) → α) → ℝ) (θ : ℝ) (x : Fin (n + 1) → α) :
    uStatJelWilksStat h θ x = -2 * empLikLogRatio (uStatJelPseudoValue h θ x) := by
  rw [uStatJelWilksStat_def, empLikWilksStat_def]

private lemma empLikLambda_eq_zero_of_forall_nonneg {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hnn : ∀ i : ι, 0 ≤ v i) : empLikLambda v = 0 := by
  rw [empLikLambda_def]
  split_ifs with hS0
  · rfl
  · have hS : 0 < empLikSecondMoment v :=
      lt_of_le_of_ne (empLikSecondMoment_nonneg v) (Ne.symm hS0)
    have hcard : 0 < ((Fintype.card ι : ℕ) : ℝ)⁻¹ := by
      rw [empLikSecondMoment_def] at hS
      exact pos_of_mul_pos_left hS (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
    let L : EReal :=
      ⨆ q : ℚ, if (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)
        then ((q : ℝ) : EReal) else ⊥
    change L.toReal = 0
    have hge : ∀ n : ℕ, ((n : ℝ) : EReal) ≤ L := fun n ↦ by
      have hpos : ∀ i : ι, 0 < 1 + ((n : ℚ) : ℝ) * v i := fun i ↦ by
        have := mul_nonneg (Nat.cast_nonneg n) (hnn i)
        norm_cast; linarith
      have hsc : 0 ≤ empLikScore v ((n : ℚ) : ℝ) := by
        rw [empLikScore_def]
        exact mul_nonneg hcard.le (Finset.sum_nonneg fun i _ ↦
          div_nonneg (hnn i) (hpos i).le)
      refine le_iSup_of_le (n : ℚ) ?_
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hpos, hsc⟩ hnot]
      norm_cast
    have htop : L = ⊤ := by
      by_contra hne_top
      have hne_bot : L ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe (0 : ℝ)) (by simpa using hge 0)).ne'
      obtain ⟨N, hN⟩ := exists_nat_gt L.toReal
      have hle : ((N : ℝ) : EReal) ≤ (L.toReal : EReal) :=
        (EReal.coe_toReal hne_top hne_bot).symm ▸ hge N
      exact absurd (EReal.coe_le_coe_iff.mp hle) (not_le_of_gt hN)
    rw [htop, EReal.toReal_top]

private lemma empLikLambda_eq_zero_of_forall_nonpos {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hnp : ∀ i : ι, v i ≤ 0) : empLikLambda v = 0 := by
  rw [empLikLambda_def]
  split_ifs with hS0
  · rfl
  · have hS : 0 < empLikSecondMoment v :=
      lt_of_le_of_ne (empLikSecondMoment_nonneg v) (Ne.symm hS0)
    have hne : ∃ i : ι, v i ≠ 0 := by
      by_contra! h0
      have hS_zero : empLikSecondMoment v = 0 := by
        rw [empLikSecondMoment_def]; simp [h0]
      exact hS0 hS_zero
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_neg : v i₀ < 0 := lt_of_le_of_ne (hnp i₀) hi₀
    have hcard : 0 < ((Fintype.card ι : ℕ) : ℝ)⁻¹ := by
      rw [empLikSecondMoment_def] at hS
      exact pos_of_mul_pos_left hS (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
    have hbot : ∀ q : ℚ,
        (if (∀ i : ι, 0 < 1 + (q : ℝ) * v i) ∧ 0 ≤ empLikScore v (q : ℝ)
          then ((q : ℝ) : EReal) else ⊥) = ⊥ := fun q ↦ by
      refine ite_eq_right_iff.mpr fun ⟨hq_pos, hq_sc⟩ ↦ ?_
      have hsum_neg : ∑ i : ι, v i / (1 + (q : ℝ) * v i) < 0 := by
        have hpos_neg : 0 < ∑ i : ι, -(v i / (1 + (q : ℝ) * v i)) :=
          Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr
            (div_nonpos_of_nonpos_of_nonneg (hnp i) (hq_pos i).le))
            ⟨i₀, Finset.mem_univ i₀,
              neg_pos.mpr (div_neg_of_neg_of_pos hi₀_neg (hq_pos i₀))⟩
        rw [Finset.sum_neg_distrib] at hpos_neg
        linarith
      rw [empLikScore_def] at hq_sc
      linarith [mul_neg_of_pos_of_neg hcard hsum_neg]
    simp_rw [hbot, iSup_const, EReal.toReal_bot]

private lemma empLikWilksStat_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ empLikWilksStat v := by
  by_cases hneg : ∃ i : ι, v i < 0
  · by_cases hpos : ∃ j : ι, 0 < v j
    · obtain ⟨hmult_pos, hmult_sc⟩ :=
        (isEmpLikMultiplier_iff v (empLikLambda v)).mp
          (isEmpLikMultiplier_empLikLambda_of_exists_neg_pos hneg hpos)
      have hS : 0 < empLikSecondMoment v := by
        obtain ⟨j, hj⟩ := hpos
        exact empLikSecondMoment_pos_of_exists_ne_zero ⟨j, hj.ne'⟩
      have hc_pos : 0 < ((Fintype.card ι : ℕ) : ℝ)⁻¹ := by
        rw [empLikSecondMoment_def] at hS
        exact pos_of_mul_pos_left hS (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
      let t := empLikLambda v
      have hsum_sc : ∑ i : ι, v i / (1 + t * v i) = 0 := by
        rw [empLikScore_def] at hmult_sc
        exact (mul_eq_zero.mp hmult_sc).resolve_left hc_pos.ne'
      have hterm : ∀ i : ι, t * (v i / (1 + t * v i)) ≤ Real.log (1 + t * v i) := fun i ↦ by
        have hd : 1 + t * v i ≠ 0 := (hmult_pos i).ne'
        have h1 := Real.one_sub_inv_le_log_of_pos (hmult_pos i)
        have h2 : 1 - (1 + t * v i)⁻¹ = t * (v i / (1 + t * v i)) := by field_simp [hd]; ring
        linarith
      have hsum : 0 ≤ ∑ i : ι, Real.log (1 + t * v i) := by
        calc (0 : ℝ) = t * ∑ i : ι, v i / (1 + t * v i) := by rw [hsum_sc, mul_zero]
          _ = ∑ i : ι, t * (v i / (1 + t * v i)) := Finset.mul_sum _ _ _
          _ ≤ ∑ i : ι, Real.log (1 + t * v i) := Finset.sum_le_sum fun i _ ↦ hterm i
      rw [empLikWilksStat_def, empLikLogRatio_def]
      linarith
    · push Not at hpos
      rw [empLikWilksStat_def, empLikLogRatio_def, empLikLambda_eq_zero_of_forall_nonpos hpos]
      simp
  · push Not at hneg
    rw [empLikWilksStat_def, empLikLogRatio_def, empLikLambda_eq_zero_of_forall_nonneg hneg]
    simp

/-- **Nonnegativity of `uStatJelWilksStat`**: `0 ≤ uStatJelWilksStat h θ x` holds identically
for all kernels `h`, parameter values `θ`, and samples `x`. -/
theorem uStatJelWilksStat_nonneg {r n : ℕ} {α : Type*} (h : (Fin (r + 1) → α) → ℝ)
    (θ : ℝ) (x : Fin (n + 1) → α) : 0 ≤ uStatJelWilksStat h θ x :=
  empLikWilksStat_nonneg _

private lemma measurable_orderedUStatistic_aux {m k : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin m → α) → ℝ} (hh : Measurable h) :
    Measurable (fun x : Fin k → α ↦ orderedUStatistic h x) := by
  simp only [orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    hh.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)))

private lemma measurable_uStatJelPseudoValue {r n : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin (r + 1) → α) → ℝ} (hh : Measurable h) (θ : ℝ) (i : Fin (n + 1)) :
    Measurable (fun x : Fin (n + 1) → α ↦ uStatJelPseudoValue h θ x i) := by
  simp only [uStatJelPseudoValue_apply, jackknifePseudoValue_def, jackknifeReplicate_apply,
    smul_eq_mul]
  have hrm : Measurable (fun x : Fin (n + 1) → α ↦ i.removeNth x) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)
  exact ((measurable_const.mul (measurable_orderedUStatistic_aux hh)).sub
    (measurable_const.mul ((measurable_orderedUStatistic_aux hh).comp hrm))).sub measurable_const

/-- **Borel measurability of `uStatJelWilksStat`**: whenever the kernel `h` is measurable,
`x ↦ uStatJelWilksStat h θ x` is measurable on `Fin (n + 1) → α`. -/
theorem measurable_uStatJelWilksStat {r n : ℕ} {α : Type*} [MeasurableSpace α]
    {h : (Fin (r + 1) → α) → ℝ} (hh : Measurable h) (θ : ℝ) :
    Measurable (fun x : Fin (n + 1) → α ↦ uStatJelWilksStat h θ x) := by
  simp only [uStatJelWilksStat_def]
  exact measurable_empLikWilksStat.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_uStatJelPseudoValue hh θ i)

/-- **Finite-sample JEL multiplier existence**: whenever `θ` lies strictly between the minimum
and maximum Tukey jackknife pseudo-values of `orderedUStatistic h` at `x`, there is a unique
empirical likelihood Lagrange multiplier for `uStatJelPseudoValue h θ x`. -/
theorem existsUnique_isEmpLikMultiplier_uStatJelPseudoValue_of_inf_lt_lt_sup {r n : ℕ}
    {α : Type*} (h : (Fin (r + 1) → α) → ℝ) (θ : ℝ) (x : Fin (n + 1) → α)
    (hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x k) < θ)
    (hsup : θ < Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x k)) :
    ∃! t : ℝ, IsEmpLikMultiplier (uStatJelPseudoValue h θ x) t := by
  obtain ⟨i, _, hi⟩ := (Finset.inf'_lt_iff Finset.univ_nonempty).mp hinf
  obtain ⟨j, _, hj⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hsup
  exact existsUnique_isEmpLikMultiplier_of_exists_neg_pos
    ⟨i, by rw [uStatJelPseudoValue_apply]; linarith⟩
    ⟨j, by rw [uStatJelPseudoValue_apply]; linarith⟩

end UStatJelDefinitions

/-! ### 3. Jing--Yuan--Zhou (2009) $\chi^2_1$ Wilks Limit Theorem -/

section WilksLimitTheorem

/-- Local probability-measure instance for `chiSquaredMeasure 1`. -/
local instance instIsProbabilityMeasureChiSquaredOneJel :
    IsProbabilityMeasure (chiSquaredMeasure 1) :=
  isProbabilityMeasure_chiSquaredMeasure zero_le_one

/-- **Jing--Yuan--Zhou (2009) JEL Wilks limit theorem for arbitrary-degree $U$-statistics**: for
any probability measure `μ` and measurable symmetric kernel `h ∈ L^2(μ^{\otimes (r + 1)})` with
strictly positive first-order projection variance `0 < Var[uStatProj1 μ h; μ]`, the jackknife
empirical likelihood Wilks statistic `uStatJelWilksStat h (uStatMean μ h)` converges in
distribution under `μ^{\otimes (n + 1)}` to `chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_uStatJelWilksStat {r : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (Fin (r + 1) → α) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    (hvar : 0 < Var[uStatProj1 μ h; μ]) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → α) ↦ uStatJelWilksStat h (uStatMean μ h) x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (chiSquaredMeasure 1) := by
  let θ := uStatMean μ h
  let σSq : ℝ := ((r + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ h; μ]
  have hσ : 0 < σSq := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos r))) hvar
  let v : ℝ≥0 := NNReal.mk σSq hσ.le
  let V : (n : ℕ) → (Fin (n + 1) → α) → Fin (n + 1) → ℝ :=
    fun _ x i ↦ uStatJelPseudoValue h θ x i
  have hV : ∀ n i,
      AEMeasurable (fun x : Fin (n + 1) → α ↦ V n x i) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    fun _ i ↦ (measurable_uStatJelPseudoValue hh_meas θ i).aemeasurable
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hW : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure 1) (chiSquaredMeasure 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  -- Step 1: Asymptotic normality of `√(n + 1) * empLikMean (V n x)` via Hoeffding's CLT.
  have hclt0 := tendstoInDistribution_orderedUStatistic (r := r) μ hh_sym hh2
  have hv_eq :
      NNReal.mk (((r + 1 : ℝ) ^ 2) * Var[uStatProj1 μ h; μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) = v :=
    NNReal.coe_injective (by dsimp only [v, σSq]; push_cast; rfl)
  rw [hv_eq] at hclt0
  have hclt_shift : TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → α) ↦ √((n + 1 : ℕ) : ℝ) * (orderedUStatistic h x - θ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) (gaussianReal 0 v) :=
    ⟨fun n ↦ hclt0.forall_aemeasurable (n + 1), hclt0.aemeasurable_limit,
      hclt0.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hclt : TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → α) ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n x))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) (gaussianReal 0 v) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_shift
      (fun n ↦ (measurable_empLikMean.comp (measurable_pi_iff.mpr fun i ↦
        measurable_uStatJelPseudoValue hh_meas θ i)).aemeasurable.const_mul _)
      fun ε hε ↦ ?_
    refine tendsto_atTop_of_eventually_const (i₀ := r + 1) fun n hrn ↦ ?_
    have hempty : {x : Fin (n + 1) → α |
        ε ≤ dist (√((n + 1 : ℕ) : ℝ) * empLikMean (V n x))
          (√((n + 1 : ℕ) : ℝ) * (orderedUStatistic h x - θ))} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have heq : empLikMean (V n x) = orderedUStatistic h x - θ :=
        empLikMean_uStatJelPseudoValue hrn h θ x
      rw [heq, dist_self]
      exact hε
    rw [hempty, measureReal_empty]
  -- Step 2: Variance consistency of the pseudo-value second moment via Arvesen's theorem.
  have hwlln : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x | ε ≤ |empLikSecondMoment (V n x) - σSq|}) atTop (𝓝 0) := by
    intro ε hε
    have hrew : (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → α | ε ≤ |empLikSecondMoment (V n x) - σSq|}) =
        fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
          {x : Fin (n + 1) → α |
            ε ≤ |((n + 1 : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin (n + 1),
                (jackknifePseudoValue (orderedUStatistic h) (orderedUStatistic h) x i -
                  uStatMean μ h) ^ 2 -
              ((r + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ h; μ]|} := by
      ext n
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, empLikSecondMoment_def, Fintype.card_fin, V,
        uStatJelPseudoValue_apply, θ, σSq]
    rw [hrew]
    exact tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge μ hh_meas hh_sym hh2 hε
  -- Step 3: `o_p(√(n + 1))` negligibility of the maximal pseudo-value deviation.
  have hmax : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x | ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |V n x i|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [V, uStatJelPseudoValue_apply, θ] using
      tendsto_measureReal_exists_abs_jackknifePseudoValue_sub_ge_sqrt μ hh_meas hh_sym hh2 hε
  -- Step 4: Conclude `χ²_1` convergence via the 1D empirical likelihood Wilks theorem.
  simpa only [uStatJelWilksStat_def, θ, V] using
    tendstoInDistribution_empLikWilksStat hσ hV hZ hW hclt hwlln hmax

end WilksLimitTheorem

/-! ### 4. Concrete Degree-2 Witnesses -/

section Witnesses

private lemma jackknifeReplicate_rademacherPairProd_neg_one_one_one :
    jackknifeReplicate (orderedUStatistic rademacherPairProd) ![(-1 : ℝ), 1, 1] =
      ![1, -1, -1] := by
  have hc2 : ∀ e : Fin 2 ↪ Fin 2, e = ⟨![0, 1], by decide⟩ ∨ e = ⟨![1, 0], by decide⟩ := by
    intro e
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    rcases h0 : e 0 with ⟨a, ha⟩
    rcases h1 : e 1 with ⟨b, hb⟩
    have hab : a ≠ b := fun h ↦ h01 (by rw [h0, h1]; exact Fin.ext h)
    interval_cases a <;> interval_cases b
    · exact absurd rfl hab
    · left; ext k; fin_cases k <;> simp [h0, h1]
    · right; ext k; fin_cases k <;> simp [h0, h1]
    · exact absurd rfl hab
  ext i
  rw [jackknifeReplicate_apply, orderedUStatistic_def, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Fin 2 ↪ Fin 2)) =
      {⟨![0, 1], by decide⟩, ⟨![1, 0], by decide⟩} := by
    ext e; simp [hc2 e]
  have hsum_eq :
      (∑ e : Fin 2 ↪ Fin 2, rademacherPairProd ((i.removeNth ![(-1 : ℝ), 1, 1]) ∘ e)) =
        rademacherPairProd ((i.removeNth ![(-1 : ℝ), 1, 1]) ∘ ![0, 1]) +
          rademacherPairProd ((i.removeNth ![(-1 : ℝ), 1, 1]) ∘ ![1, 0]) := by
    rw [huniv, Finset.sum_pair (by decide)]
    rfl
  rw [hsum_eq]
  fin_cases i <;> simp [rademacherPairProd_apply, Fin.removeNth, Fin.succAbove] <;> norm_num

private lemma orderedUStatistic_rademacherPairProd_neg_one_one_one :
    orderedUStatistic rademacherPairProd ![(-1 : ℝ), 1, 1] = -1 / 3 := by
  rw [← jackknifeMean_orderedUStatistic (r := 1) (n := 2) (le_refl 2)
      rademacherPairProd ![(-1 : ℝ), 1, 1],
    jackknifeMean_def, jackknifeReplicate_rademacherPairProd_neg_one_one_one,
    Fin.sum_univ_three, smul_eq_mul]
  norm_num

private lemma uStatJelPseudoValue_rademacherPairProd_neg_one_one_one :
    uStatJelPseudoValue rademacherPairProd 0 ![(-1 : ℝ), 1, 1] = ![-3, 1, 1] := by
  ext i
  rw [uStatJelPseudoValue_apply, sub_zero, jackknifePseudoValue_def, smul_eq_mul, smul_eq_mul,
    orderedUStatistic_rademacherPairProd_neg_one_one_one,
    jackknifeReplicate_rademacherPairProd_neg_one_one_one]
  fin_cases i <;> norm_num

/-- **Positive degree-2 JEL witness on `Fin 3 → ℝ`**: for `rademacherPairProd` on
`x = ![-1, 1, 1]` at null value `θ = 0`, the pseudo-values equal `![-3, 1, 1]`, contain `0` in
their open convex hull, admit the unique Lagrange multiplier `t = -1 / 9`, and satisfy
`0 < uStatJelWilksStat rademacherPairProd 0 ![-1, 1, 1]`. -/
theorem uStatJelWilksStat_rademacherPairProd_pos_witness :
    (∃ i : Fin 3, uStatJelPseudoValue rademacherPairProd 0 ![(-1 : ℝ), 1, 1] i < 0) ∧
      (∃ j : Fin 3, 0 < uStatJelPseudoValue rademacherPairProd 0 ![(-1 : ℝ), 1, 1] j) ∧
      (∃! t : ℝ, IsEmpLikMultiplier
        (uStatJelPseudoValue rademacherPairProd 0 ![(-1 : ℝ), 1, 1]) t) ∧
      uStatJelLambda rademacherPairProd 0 ![(-1 : ℝ), 1, 1] = -1 / 9 ∧
      0 < uStatJelWilksStat rademacherPairProd 0 ![(-1 : ℝ), 1, 1] := by
  let v := uStatJelPseudoValue rademacherPairProd 0 ![(-1 : ℝ), 1, 1]
  have hv : v = ![-3, 1, 1] := uStatJelPseudoValue_rademacherPairProd_neg_one_one_one
  have hneg : ∃ i : Fin 3, v i < 0 := ⟨0, by rw [hv]; norm_num⟩
  have hpos : ∃ j : Fin 3, 0 < v j := ⟨1, by rw [hv]; norm_num⟩
  have huniq := existsUnique_isEmpLikMultiplier_of_exists_neg_pos hneg hpos
  have hmult : IsEmpLikMultiplier v (-1 / 9) := by
    refine (isEmpLikMultiplier_iff v (-1 / 9)).mpr ⟨fun i ↦ ?_, ?_⟩
    · rw [hv]; fin_cases i <;> norm_num
    · rw [empLikScore_def, hv, Fin.sum_univ_three]
      norm_num
  have hS : 0 < empLikSecondMoment v :=
    empLikSecondMoment_pos_of_exists_ne_zero ⟨1, by rw [hv]; norm_num⟩
  have hlam : uStatJelLambda rademacherPairProd 0 ![(-1 : ℝ), 1, 1] = -1 / 9 := by
    rw [uStatJelLambda_def]
    exact hmult.empLikLambda_eq hS
  have hlam_emp : empLikLambda v = -1 / 9 := (uStatJelLambda_def _ _ _).symm.trans hlam
  have hwilks : 0 < uStatJelWilksStat rademacherPairProd 0 ![(-1 : ℝ), 1, 1] := by
    rw [uStatJelWilksStat_def, empLikWilksStat_def, empLikLogRatio_def]
    change 0 < -2 * -∑ i : Fin 3, Real.log (1 + empLikLambda v * v i)
    rw [hlam_emp, hv, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : 1 + (-1 / 9 : ℝ) * (-3 : ℝ) = 4 / 3 := by norm_num
    have h2 : 1 + (-1 / 9 : ℝ) * (1 : ℝ) = 8 / 9 := by norm_num
    rw [h1, h2, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    have hprod : (4 / 3 : ℝ) * (8 / 9) * (8 / 9) = 256 / 243 := by norm_num
    rw [hprod, neg_mul, mul_neg, neg_neg]
    exact mul_pos zero_lt_two (Real.log_pos (by norm_num))
  exact ⟨hneg, hpos, huniq, hlam, hwilks⟩

/-- **Balanced degree-2 JEL witness on `Fin 3 → ℝ`**: testing the exact sample $U$-statistic
value `θ = -1 / 3` on `x = ![-1, 1, 1]` yields centered pseudo-values with mean `0`, multiplier
`uStatJelLambda = 0`, and Wilks statistic `uStatJelWilksStat = 0`. -/
theorem uStatJelWilksStat_rademacherPairProd_balanced_witness :
    empLikMean (uStatJelPseudoValue rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1]) = 0 ∧
      uStatJelLambda rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1] = 0 ∧
      uStatJelWilksStat rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1] = 0 := by
  have hmean : empLikMean
      (uStatJelPseudoValue rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1]) = 0 := by
    rw [empLikMean_uStatJelPseudoValue (r := 1) (n := 2) (le_refl 2),
      orderedUStatistic_rademacherPairProd_neg_one_one_one, sub_self]
  have hlam : uStatJelLambda rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1] = 0 := by
    rw [uStatJelLambda_def]
    exact empLikLambda_of_empLikMean_eq_zero hmean
  have hlam_emp :
      empLikLambda (uStatJelPseudoValue rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1]) = 0 :=
    (uStatJelLambda_def _ _ _).symm.trans hlam
  have hwilks : uStatJelWilksStat rademacherPairProd (-1 / 3) ![(-1 : ℝ), 1, 1] = 0 := by
    rw [uStatJelWilksStat_def, empLikWilksStat_def, empLikLogRatio_def, hlam_emp]
    simp
  exact ⟨hmean, hlam, hwilks⟩

private lemma orderedUStatistic_rademacherPairProd_ones {k : ℕ} (hk : 2 ≤ k) :
    orderedUStatistic rademacherPairProd (fun _ : Fin k ↦ (1 : ℝ)) = 1 := by
  have hterm : ∀ e : Fin 2 ↪ Fin k,
      rademacherPairProd ((fun _ : Fin k ↦ (1 : ℝ)) ∘ e) = 1 := fun _ ↦ by
    rw [rademacherPairProd_apply]; norm_num
  have hcard : (Fintype.card (Fin 2 ↪ Fin k) : ℝ) ≠ 0 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  rw [orderedUStatistic_def, smul_eq_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard

/-- **One-sided negative JEL witness on `Fin 3 → ℝ`**: for `rademacherPairProd` on `x = ![1, 1, 1]`
at `θ = 0`, all jackknife pseudo-values equal `1 > 0`, so no Lagrange multiplier exists and the
totalized Wilks statistic equals `0`. -/
theorem not_exists_isEmpLikMultiplier_uStatJelPseudoValue_rademacherPairProd_ones :
    (∀ i : Fin 3, uStatJelPseudoValue rademacherPairProd 0 ![(1 : ℝ), 1, 1] i = 1) ∧
      (¬ ∃ t : ℝ, IsEmpLikMultiplier
        (uStatJelPseudoValue rademacherPairProd 0 ![(1 : ℝ), 1, 1]) t) ∧
      uStatJelWilksStat rademacherPairProd 0 ![(1 : ℝ), 1, 1] = 0 := by
  have hpv : ∀ i : Fin 3,
      uStatJelPseudoValue rademacherPairProd 0 ![(1 : ℝ), 1, 1] i = 1 := fun i ↦ by
    have hconst : ![(1 : ℝ), 1, 1] = fun _ : Fin 3 ↦ (1 : ℝ) := by
      ext j; fin_cases j <;> rfl
    have hc_rm (j : Fin 3) :
        j.removeNth (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ (1 : ℝ) := rfl
    have hU : orderedUStatistic rademacherPairProd (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 :=
      orderedUStatistic_rademacherPairProd_ones (by norm_num)
    have hR (j : Fin 3) :
        jackknifeReplicate (orderedUStatistic rademacherPairProd) (fun _ : Fin 3 ↦ (1 : ℝ)) j =
          1 := by
      rw [jackknifeReplicate_apply, hc_rm j]
      exact orderedUStatistic_rademacherPairProd_ones (le_refl 2)
    rw [uStatJelPseudoValue_apply, sub_zero, jackknifePseudoValue_def, smul_eq_mul, smul_eq_mul,
      hconst, hU, hR i]
    norm_num
  have hno : ¬ ∃ t : ℝ,
      IsEmpLikMultiplier (uStatJelPseudoValue rademacherPairProd 0 ![(1 : ℝ), 1, 1]) t :=
    not_exists_isEmpLikMultiplier_of_nonneg_of_pos
      (fun i ↦ by rw [hpv i]; norm_num) ⟨0, by rw [hpv 0]; norm_num⟩
  have hwilks : uStatJelWilksStat rademacherPairProd 0 ![(1 : ℝ), 1, 1] = 0 := by
    rw [uStatJelWilksStat_def, empLikWilksStat_def, empLikLogRatio_def,
      empLikLambda_eq_zero_of_forall_nonneg (fun i ↦ by rw [hpv i]; norm_num)]
    simp
  exact ⟨hpv, hno, hwilks⟩

end Witnesses

end ProbabilityTheory
