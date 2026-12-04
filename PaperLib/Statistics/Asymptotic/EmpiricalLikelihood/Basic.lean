module

public import PaperLib.Statistics.Asymptotic.EmpiricalLikelihood
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Topology.Order.IntermediateValue

/-!
# Profile Empirical Likelihood, Adjusted Empirical Likelihood, and Transformed Empirical Likelihood

Foundational theory extending `PaperLib.Statistics.Asymptotic.EmpiricalLikelihood` with the
primal simplex profile empirical likelihood, extended-real `ℝ≥0∞` log-likelihood ratios,
Chen–Variyath–Abraham's adjusted empirical likelihood (AEL, 2008), Jing–Tsao–Zhou's transformed
empirical likelihood (TEL, 2017), and Stewart–Ning's transformed adjusted empirical likelihood
(TAEL, 2020):

1. **Primal profile empirical likelihood and extended-real `ℝ≥0∞` ratio (`empLikProfile`,
   `empLikProfileRatio`, `empLogLikRatioEReal`)**: supremum of probability-simplex weights
   satisfying the zero-mean constraint `∑ i, p i * w i = 0`, AM-GM upper bound and attainment from
   `PaperLib.Statistics.Asymptotic.EmpiricalLikelihood`, strict positivity iff `w = 0` or `w` is
   two-sided, convex-hull feasibility `empLikProfile_pos_of_mean_lt_sq`, general two-sided
   multiplier existence for `IsEmpLikMultiplier`, exact primal-dual agreement with
   `empLikWeight` / `empLikRatio` / `empLikWilksStat`, extended-real `⊤` guard at infeasible
   configurations, and Borel measurability `measurable_empLikProfile` via `measurable_empLikLambda`.
2. **Adjusted empirical likelihood (`aelAugment`, `aelProfile`, `aelRatio`, `aelLogLikRatio`)**:
   artificial pseudo-observation `-a * empLikMean w` appended via `Fin.snoc`, guaranteeing
   strictly positive profile likelihood, `IsEmpLikMultiplier` existence, and Borel measurability
   for every sample configuration when `0 < n` and `0 < a`.
3. **Transformed empirical likelihood (`telTransform`, `telLogLikRatio`, `taelLogLikRatio`)**:
   calibration `ℓ ↦ ℓ * max (1 - ℓ / n) (1 - γ)`, piecewise forms, nonnegativity, upper bound by
   `empLikWilksStat` and `aelLogLikRatio`, quadratic closeness `|telTransform n γ ℓ - ℓ| ≤
   ℓ ^ 2 / n`, strict monotonicity and bijectivity on `[0, ∞)` for `γ ≤ 1 / 2`, sharpness failure
   of strict monotonicity for `1 / 2 < γ`, and Borel measurability.

## Main declarations

- Primal profile empirical likelihood and `empLikWilksStat` bridges:
  `PaperLib.ProbabilityTheory.empLikProfile`, `PaperLib.ProbabilityTheory.empLikProfile_def`,
  `PaperLib.ProbabilityTheory.empLikProfile_nonneg`,
  `PaperLib.ProbabilityTheory.empLikProfile_le_inv_card_pow`,
  `PaperLib.ProbabilityTheory.empLikProfile_eq_inv_card_pow_of_sum_eq_zero`,
  `PaperLib.ProbabilityTheory.empLikProfile_zero`,
  `PaperLib.ProbabilityTheory.empLikProfile_pos_iff`,
  `PaperLib.ProbabilityTheory.empLikProfile_pos_of_mean_lt_sq`,
  `PaperLib.ProbabilityTheory.empLikSecondMoment_pos_iff`,
  `PaperLib.ProbabilityTheory.exists_isEmpLikMultiplier_of_two_sided`,
  `PaperLib.ProbabilityTheory.exists_isEmpLikMultiplier_of_pos`,
  `PaperLib.ProbabilityTheory.empLikProfile_eq_of_isEmpLikMultiplier`,
  `PaperLib.ProbabilityTheory.empLikProfile_pos_of_isEmpLikMultiplier`,
  `PaperLib.ProbabilityTheory.empLikProfileRatio`,
  `PaperLib.ProbabilityTheory.empLikProfileRatio_def`,
  `PaperLib.ProbabilityTheory.empLikProfileRatio_nonneg`,
  `PaperLib.ProbabilityTheory.empLikProfileRatio_le_one`,
  `PaperLib.ProbabilityTheory.empLikProfileRatio_eq_empLikRatio_of_pos`,
  `PaperLib.ProbabilityTheory.empLikWilksStat_eq_two_sum_log`,
  `PaperLib.ProbabilityTheory.empLikWilksStat_eq_neg_two_mul_log_of_pos`,
  `PaperLib.ProbabilityTheory.empLikWilksStat_eq_zero_of_empLikProfile_eq_zero`,
  `PaperLib.ProbabilityTheory.empLikWilksStat_nonneg`,
  `PaperLib.ProbabilityTheory.empLikWilksStat_zero`,
  `PaperLib.ProbabilityTheory.empLogLikRatioEReal`,
  `PaperLib.ProbabilityTheory.empLogLikRatioEReal_def`,
  `PaperLib.ProbabilityTheory.empLogLikRatioEReal_of_pos`,
  `PaperLib.ProbabilityTheory.empLogLikRatioEReal_of_eq_zero`,
  `PaperLib.ProbabilityTheory.empLogLikRatioEReal_toReal_eq_empLikWilksStat`,
  `PaperLib.ProbabilityTheory.measurable_empLikProfile`.
- Adjusted empirical likelihood: `PaperLib.ProbabilityTheory.aelAugment`,
  `PaperLib.ProbabilityTheory.aelAugment_def`, `PaperLib.ProbabilityTheory.aelAugment_castSucc`,
  `PaperLib.ProbabilityTheory.aelAugment_last`, `PaperLib.ProbabilityTheory.aelProfile`,
  `PaperLib.ProbabilityTheory.aelProfile_def`, `PaperLib.ProbabilityTheory.aelRatio`,
  `PaperLib.ProbabilityTheory.aelRatio_def`, `PaperLib.ProbabilityTheory.aelLogLikRatio`,
  `PaperLib.ProbabilityTheory.aelLogLikRatio_def`, `PaperLib.ProbabilityTheory.aelProfile_pos`,
  `PaperLib.ProbabilityTheory.aelLogLikRatio_nonneg`,
  `PaperLib.ProbabilityTheory.exists_ael_multiplier`,
  `PaperLib.ProbabilityTheory.measurable_aelLogLikRatio`.
- Transformed empirical likelihood: `PaperLib.ProbabilityTheory.telTransform`,
  `PaperLib.ProbabilityTheory.telTransform_def`,
  `PaperLib.ProbabilityTheory.telTransform_zero_right`,
  `PaperLib.ProbabilityTheory.telLogLikRatio`, `PaperLib.ProbabilityTheory.telLogLikRatio_def`,
  `PaperLib.ProbabilityTheory.taelLogLikRatio`, `PaperLib.ProbabilityTheory.taelLogLikRatio_def`,
  `PaperLib.ProbabilityTheory.telTransform_eq_ite`,
  `PaperLib.ProbabilityTheory.telTransform_half_eq_ite`,
  `PaperLib.ProbabilityTheory.telTransform_nonneg`,
  `PaperLib.ProbabilityTheory.telTransform_le_self`,
  `PaperLib.ProbabilityTheory.abs_telTransform_sub_le`,
  `PaperLib.ProbabilityTheory.strictMonoOn_telTransform`,
  `PaperLib.ProbabilityTheory.not_strictMonoOn_telTransform_of_half_lt`,
  `PaperLib.ProbabilityTheory.bijOn_telTransform_Ici`,
  `PaperLib.ProbabilityTheory.telLogLikRatio_le_empLikWilksStat`,
  `PaperLib.ProbabilityTheory.taelLogLikRatio_le_aelLogLikRatio`,
  `PaperLib.ProbabilityTheory.measurable_telLogLikRatio`,
  `PaperLib.ProbabilityTheory.measurable_taelLogLikRatio`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Primal Profile Empirical Likelihood and Duality Bridges -/

/-- The nonparametric profile empirical likelihood of a finite weight family `w : κ → ℝ`,
defined as the supremum of `∏ i, p i` over probability vectors `p` with `∑ i, p i * w i = 0`. -/
def empLikProfile {κ : Type*} [Fintype κ] (w : κ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∑ i, p i * w i = 0) ∧ r = ∏ i, p i }

/-- Definitional unfolding of `empLikProfile`. -/
lemma empLikProfile_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    empLikProfile w = sSup { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i * w i = 0) ∧ r = ∏ i, p i } := by rfl

private lemma bddAbove_empLikSet {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    BddAbove { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i * w i = 0) ∧ r = ∏ i, p i } := by
  refine ⟨1, ?_⟩
  rintro r ⟨p, hp0, hp1, -, rfl⟩
  refine Finset.prod_le_one₀ (fun i _ => hp0 i) (fun i _ => ?_)
  calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
    _ = 1 := hp1

/-- The profile empirical likelihood is always nonnegative. -/
theorem empLikProfile_nonneg {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    0 ≤ empLikProfile w := by
  rw [empLikProfile_def]
  set S := { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∑ i, p i * w i = 0) ∧ r = ∏ i, p i }
  by_cases hne : S.Nonempty
  · rcases hne with ⟨_, ⟨p, hp0, hp1, hpw, rfl⟩⟩
    exact (Finset.prod_nonneg fun i _ => hp0 i).trans
      (le_csSup (bddAbove_empLikSet w) ⟨p, hp0, hp1, hpw, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

/-- By `prod_le_inv_card_pow_of_sum_eq_one`, the profile empirical likelihood on a nonempty finite
index type `κ` never exceeds `(card κ)⁻¹ ^ (card κ)`. -/
theorem empLikProfile_le_inv_card_pow {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → ℝ) :
    empLikProfile w ≤ ((Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card κ) := by
  rw [empLikProfile_def]
  set S := { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∑ i, p i * w i = 0) ∧ r = ∏ i, p i }
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨p, hp0, hp1, -, rfl⟩
    exact prod_le_inv_card_pow_of_sum_eq_one hp0 hp1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    positivity

/-- When the weights `w` sum to zero, the uniform distribution attains the AM-GM maximum
`(card κ)⁻¹ ^ (card κ)`. -/
theorem empLikProfile_eq_inv_card_pow_of_sum_eq_zero {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} (hw : ∑ i, w i = 0) :
    empLikProfile w = ((Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card κ) := by
  refine le_antisymm (empLikProfile_le_inv_card_pow w) ?_
  obtain ⟨hp1, hprod⟩ := prod_uniform_eq_inv_card_pow κ
  let p : κ → ℝ := fun _ => ((Fintype.card κ : ℕ) : ℝ)⁻¹
  have hpw : ∑ i, p i * w i = 0 := by simp only [p, ← Finset.mul_sum, hw, mul_zero]
  rw [← hprod, empLikProfile_def]
  exact le_csSup (bddAbove_empLikSet w) ⟨p, fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),
    hp1, hpw, rfl⟩

/-- Uniform weights `0` attain the maximal profile empirical likelihood `(card κ)⁻¹ ^ (card κ)`. -/
@[simp]
theorem empLikProfile_zero {κ : Type*} [Fintype κ] [Nonempty κ] :
    empLikProfile (0 : κ → ℝ) = ((Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card κ) :=
  empLikProfile_eq_inv_card_pow_of_sum_eq_zero (by simp)

/-- The profile empirical likelihood is strictly positive if and only if either all weights `w i`
vanish or `w` takes both strictly negative and strictly positive values. -/
theorem empLikProfile_pos_iff {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → ℝ) :
    0 < empLikProfile w ↔ (∀ i, w i = 0) ∨ ((∃ i, w i < 0) ∧ (∃ j, 0 < w j)) := by
  classical
  constructor
  · intro hpos
    by_cases hall : ∀ i, w i = 0
    · exact Or.inl hall
    · push Not at hall
      rcases hall with ⟨k₀, hk₀⟩
      rw [empLikProfile_def] at hpos
      set S := { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∑ i, p i * w i = 0) ∧ r = ∏ i, p i }
      have hne : S.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Real.sSup_empty] at hpos
        linarith
      obtain ⟨r, ⟨p, hp0, _, hpw, rfl⟩, hr_pos⟩ := exists_lt_of_lt_csSup hne hpos
      have hp_pos : ∀ i, 0 < p i := by
        intro i
        rcases (hp0 i).eq_or_lt with h0 | hlt
        · exfalso
          have hzero : ∏ j, p j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
          linarith
        · exact hlt
      refine Or.inr ⟨?_, ?_⟩
      · by_contra hno_neg
        push Not at hno_neg
        have hsum_pos : 0 < ∑ i, p i * w i := by
          refine Finset.sum_pos' (fun i _ => mul_nonneg (hp0 i) (hno_neg i)) ?_
          refine ⟨k₀, Finset.mem_univ k₀, mul_pos (hp_pos k₀) ?_⟩
          exact lt_of_le_of_ne (hno_neg k₀) hk₀.symm
        linarith
      · by_contra hno_pos
        push Not at hno_pos
        have hsum_neg : 0 < ∑ i, -(p i * w i) := by
          refine Finset.sum_pos' (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
            (hp0 i) (hno_pos i))) ?_
          refine ⟨k₀, Finset.mem_univ k₀, neg_pos.mpr (mul_neg_of_pos_of_neg (hp_pos k₀) ?_)⟩
          exact lt_of_le_of_ne (hno_pos k₀) hk₀
        rw [Finset.sum_neg_distrib, hpw, neg_zero] at hsum_neg
        linarith
  · rintro (hall | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · rw [empLikProfile_eq_inv_card_pow_of_sum_eq_zero (by simp [hall])]
      have : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    · have hij : i ≠ j := fun h => by subst h; linarith
      let s : Finset κ := {i, j}
      let m : ℝ := ((Finset.univ \ s).card : ℝ)
      let S : ℝ := ∑ k ∈ Finset.univ \ s, w k
      let a : ℝ := -w i
      let b : ℝ := w j
      have ha : 0 < a := neg_pos.mpr hi
      have hb : 0 < b := hj
      have hab : 0 < a + b := add_pos ha hb
      have hm : 0 ≤ m := Nat.cast_nonneg _
      let M : ℝ := m * (a + b) + |S| + 1
      have hM : 0 < M := by positivity
      let ε : ℝ := min a b / (2 * M)
      have hmin : 0 < min a b := lt_min ha hb
      have hε : 0 < ε := by positivity
      have hεM : ε * M = min a b / 2 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, mul_comm 2 M, ← div_div, mul_div_cancel_right₀ _ hM.ne']
      let p : κ → ℝ := fun k =>
        if k = i then ((1 - m * ε) * b + ε * S) / (a + b)
        else if k = j then ((1 - m * ε) * a - ε * S) / (a + b)
        else ε
      have hpi_num : 0 < (1 - m * ε) * b + ε * S := by
        have hlt : m * b - S < M := by
          have : m * b ≤ m * (a + b) := by nlinarith
          linarith [neg_le_abs S]
        have hmul : ε * (m * b - S) ≤ b / 2 := by
          calc ε * (m * b - S) ≤ ε * M := mul_le_mul_of_nonneg_left hlt.le hε.le
            _ = min a b / 2 := hεM
            _ ≤ b / 2 := by linarith [min_le_right a b]
        linarith
      have hpj_num : 0 < (1 - m * ε) * a - ε * S := by
        have hlt : m * a + S < M := by
          have : m * a ≤ m * (a + b) := by nlinarith
          linarith [le_abs_self S]
        have hmul : ε * (m * a + S) ≤ a / 2 := by
          calc ε * (m * a + S) ≤ ε * M := mul_le_mul_of_nonneg_left hlt.le hε.le
            _ = min a b / 2 := hεM
            _ ≤ a / 2 := by linarith [min_le_left a b]
        linarith
      have hp_pos : ∀ k, 0 < p k := by
        intro k
        dsimp [p]
        split_ifs
        · exact div_pos hpi_num hab
        · exact div_pos hpj_num hab
        · exact hε
      have hsplit : ∀ f : κ → ℝ, ∑ k, f k = (f i + f j) + ∑ k ∈ Finset.univ \ s, f k := by
        intro f
        rw [← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
        congr 1
        exact Finset.sum_pair hij
      have hpi : p i = ((1 - m * ε) * b + ε * S) / (a + b) := by simp [p]
      have hpj : p j = ((1 - m * ε) * a - ε * S) / (a + b) := by simp [p, hij.symm]
      have hp_rem : ∀ k ∈ Finset.univ \ s, p k = ε := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hk
        simp [p, hk.1, hk.2]
      have hp1 : ∑ k, p k = 1 := by
        rw [hsplit p, hpi, hpj]
        have hsum_rem : ∑ k ∈ Finset.univ \ s, p k = m * ε := by
          rw [Finset.sum_congr rfl hp_rem, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_rem, ← add_div, div_add' _ _ _ hab.ne', div_eq_iff hab.ne']
        ring
      have hpw : ∑ k, p k * w k = 0 := by
        rw [hsplit (fun k => p k * w k)]
        have hsum_rem : ∑ k ∈ Finset.univ \ s, p k * w k = ε * S := by
          calc ∑ k ∈ Finset.univ \ s, p k * w k
              = ∑ k ∈ Finset.univ \ s, ε * w k :=
                Finset.sum_congr rfl fun k hk => by rw [hp_rem k hk]
            _ = ε * S := by rw [← Finset.mul_sum]
        rw [hsum_rem]
        have hwi : w i = -a := by simp [a]
        have hwj : w j = b := by simp [b]
        have hmul0 : (p i * w i + p j * w j + ε * S) * (a + b) = 0 := by
          rw [hpi, hpj, hwi, hwj]
          have h1 : ((1 - m * ε) * b + ε * S) / (a + b) * (-a) * (a + b) =
              ((1 - m * ε) * b + ε * S) * (-a) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hab.ne']
          have h2 : ((1 - m * ε) * a - ε * S) / (a + b) * b * (a + b) =
              ((1 - m * ε) * a - ε * S) * b := by
            rw [mul_right_comm, div_mul_cancel₀ _ hab.ne']
          calc (((1 - m * ε) * b + ε * S) / (a + b) * (-a) +
                  ((1 - m * ε) * a - ε * S) / (a + b) * b + ε * S) * (a + b)
              = ((1 - m * ε) * b + ε * S) / (a + b) * (-a) * (a + b) +
                  ((1 - m * ε) * a - ε * S) / (a + b) * b * (a + b) + ε * S * (a + b) := by ring
            _ = ((1 - m * ε) * b + ε * S) * (-a) +
                  ((1 - m * ε) * a - ε * S) * b + ε * S * (a + b) := by rw [h1, h2]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul0).resolve_right hab.ne'
      have hprod_pos : 0 < ∏ k, p k := Finset.prod_pos fun k _ => hp_pos k
      exact hprod_pos.trans_le (le_csSup (bddAbove_empLikSet w)
        ⟨p, fun k => (hp_pos k).le, hp1, hpw, rfl⟩)

/-- **Interior convex-hull feasibility criterion**: if every coordinate of `w : κ → ℝ` satisfies
`|w i| ≤ M`, `s₂ ≤ empLikSecondMoment w`, and `M * |empLikMean w| < s₂`, then `w` takes both
strictly positive and strictly negative values and `0 < empLikProfile w`. -/
theorem empLikProfile_pos_of_mean_lt_sq {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} {M s₂ : ℝ} (hM : ∀ i, |w i| ≤ M)
    (hs₂ : s₂ ≤ empLikSecondMoment w) (hlt : M * |empLikMean w| < s₂) :
    0 < empLikProfile w := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M := by
    by_contra hM0; push Not at hM0
    have hw0 : ∀ i, w i = 0 := fun i => abs_nonpos_iff.mp ((hM i).trans hM0)
    rw [empLikSecondMoment_def] at hs₂
    simp [hw0] at hs₂
    linarith [mul_nonneg ((abs_nonneg _).trans (hM (Classical.arbitrary κ)))
      (abs_nonneg (empLikMean w))]
  rw [empLikSecondMoment_def] at hs₂
  rw [empLikMean_def] at hlt
  rw [empLikProfile_pos_iff]; refine Or.inr ⟨?_, ?_⟩
  · by_contra hno_neg; push Not at hno_neg
    have hle_M : ∀ i, (w i) ^ 2 ≤ M * w i := fun i => by
      calc (w i) ^ 2 = w i * w i := sq (w i)
        _ ≤ M * w i := mul_le_mul_of_nonneg_right (abs_of_nonneg (hno_neg i) ▸ hM i) (hno_neg i)
    have hsum_le : ∑ i, (w i) ^ 2 ≤ M * ∑ i, w i :=
      (Finset.sum_le_sum fun i _ => hle_M i).trans_eq (Finset.mul_sum _ _ _).symm
    have havg_le : ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (w i) ^ 2 ≤
        M * |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, w i| := by
      calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (w i) ^ 2
          ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (M * ∑ i, w i) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = M * (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, w i) := by ring
        _ ≤ M * |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, w i| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hM_pos.le
    linarith
  · by_contra hno_pos; push Not at hno_pos
    have hle_M : ∀ i, (w i) ^ 2 ≤ M * (-w i) := fun i => by
      calc (w i) ^ 2 = (-w i) * (-w i) := by ring
        _ ≤ M * (-w i) :=
            mul_le_mul_of_nonneg_right
              (abs_of_nonpos (hno_pos i) ▸ hM i) (neg_nonneg.mpr (hno_pos i))
    have hsum_le : ∑ i, (w i) ^ 2 ≤ M * (-∑ i, w i) := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum fun i _ => hle_M i).trans_eq (Finset.mul_sum _ _ _).symm
    have havg_le : ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (w i) ^ 2 ≤
        M * |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, w i| := by
      calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (w i) ^ 2
          ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (M * (-∑ i, w i)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = M * (-(((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, w i)) := by ring
        _ ≤ M * |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, w i| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) hM_pos.le
    linarith

/-- On a nonempty finite index type `κ`, `0 < empLikSecondMoment w` if and only if some
coordinate `w i` is nonzero. -/
theorem empLikSecondMoment_pos_iff {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → ℝ) :
    0 < empLikSecondMoment w ↔ ∃ i, w i ≠ 0 := by
  have hc : (0 : ℝ) < ((Fintype.card κ : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [empLikSecondMoment_def]
  constructor
  · intro hS
    by_contra! hall
    simp [hall] at hS
  · rintro ⟨i, hi⟩
    exact mul_pos hc (Finset.sum_pos' (fun j _ => sq_nonneg (w j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)

private lemma exists_nonneg_empLikScore_nonpos {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hneg : ∃ i, w i < 0) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ lam ∈ Set.Icc 0 R, ∀ i, 0 < 1 + lam * w i) ∧ empLikScore w R ≤ 0 := by
  classical
  rcases hneg with ⟨i₀, hi₀⟩
  have : Nonempty κ := ⟨i₀⟩
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ w ⟨i₀, Finset.mem_univ i₀⟩
  have hwMin : w iMin < 0 := lt_of_le_of_lt (hiMin i₀ (Finset.mem_univ i₀)) hi₀
  let C : ℝ := (∑ i, max (w i) 0) + 1
  have hC_sum : ∑ i, max (w i) 0 ≤ C := by dsimp [C]; linarith
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i, max (w i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
    dsimp [C]; linarith
  have hneg_wMin : 0 < -w iMin := neg_pos.mpr hwMin
  let tR : ℝ := max 0 (1 - (-w iMin) / (2 * C))
  have htR_nonneg : 0 ≤ tR := le_max_left _ _
  have htR_lt : tR < 1 :=
    max_lt zero_lt_one (sub_lt_self 1 (div_pos hneg_wMin (by positivity)))
  let R : ℝ := tR / (-w iMin)
  have hR_nonneg : 0 ≤ R := div_nonneg htR_nonneg hneg_wMin.le
  have hdom : ∀ lam ∈ Set.Icc 0 R, ∀ i, 0 < 1 + lam * w i := by
    intro lam hlam i
    by_cases hwi : 0 ≤ w i
    · have : 0 ≤ lam * w i := mul_nonneg hlam.1 hwi
      linarith
    · push Not at hwi
      have hle : -w i ≤ -w iMin := neg_le_neg (hiMin i (Finset.mem_univ i))
      have hprod : -(lam * w i) ≤ tR := by
        calc -(lam * w i) = lam * (-w i) := by ring
          _ ≤ R * (-w iMin) := mul_le_mul hlam.2 hle (neg_nonneg.mpr hwi.le) hR_nonneg
          _ = tR := div_mul_cancel₀ tR hneg_wMin.ne'
      linarith
  refine ⟨R, hR_nonneg, hdom, ?_⟩
  have h1_pos : 0 < 1 + R * w iMin := hdom R ⟨hR_nonneg, le_rfl⟩ iMin
  have h1_le : 1 + R * w iMin ≤ (-w iMin) / (2 * C) := by
    have hRW : R * w iMin = -tR := by
      dsimp [R]; rw [div_mul_eq_mul_div, div_eq_iff hneg_wMin.ne']; ring
    have htR_ge : 1 - (-w iMin) / (2 * C) ≤ tR := le_max_right _ _
    linarith
  have hdiv : 2 * C ≤ (-w iMin) / (1 + R * w iMin) := by
    calc 2 * C = (-w iMin) / ((-w iMin) / (2 * C)) := by
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hneg_wMin.ne']
      _ ≤ (-w iMin) / (1 + R * w iMin) :=
          div_le_div_of_nonneg_left hneg_wMin.le h1_pos h1_le
  have hmin_term : w iMin / (1 + R * w iMin) ≤ -2 * C := by
    have hid : w iMin / (1 + R * w iMin) = -((-w iMin) / (1 + R * w iMin)) := by ring
    linarith
  have hterm : ∀ i, w i / (1 + R * w i) ≤ max (w i) 0 := by
    intro i
    have hi_pos : 0 < 1 + R * w i := hdom R ⟨hR_nonneg, le_rfl⟩ i
    by_cases hwi : 0 ≤ w i
    · have hge1 : 1 ≤ 1 + R * w i := by nlinarith
      exact (div_le_self hwi hge1).trans (le_max_left _ _)
    · push Not at hwi
      exact (div_nonpos_of_nonpos_of_nonneg hwi.le hi_pos.le).trans (le_max_right _ _)
  have herase : ∑ i ∈ Finset.univ.erase iMin, w i / (1 + R * w i) ≤ C := by
    calc ∑ i ∈ Finset.univ.erase iMin, w i / (1 + R * w i)
        ≤ ∑ i ∈ Finset.univ.erase iMin, max (w i) 0 := Finset.sum_le_sum fun i _ => hterm i
      _ ≤ ∑ i, max (w i) 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun i _ _ => le_max_right _ _
      _ ≤ C := hC_sum
  have hsum_le : ∑ i, w i / (1 + R * w i) ≤ 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMin)]
    linarith
  rw [empLikScore_def]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_le

/-- Whenever `w` has both a strictly negative and a strictly positive coordinate, there exists
a Lagrange multiplier `lam : ℝ` satisfying `IsEmpLikMultiplier w lam`. -/
theorem exists_isEmpLikMultiplier_of_two_sided {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hneg : ∃ i, w i < 0) (hpos : ∃ j, 0 < w j) :
    ∃ lam : ℝ, IsEmpLikMultiplier w lam := by
  obtain ⟨R, hR0, hdomR, hscoreR⟩ := exists_nonneg_empLikScore_nonpos hneg
  rcases hpos with ⟨j₀, hj₀⟩
  obtain ⟨L', hL'0, hdomL', hscoreL'⟩ :=
    exists_nonneg_empLikScore_nonpos (w := fun i => -w i) ⟨j₀, neg_lt_zero.mpr hj₀⟩
  let L : ℝ := -L'
  have hL0 : L ≤ 0 := neg_nonpos.mpr hL'0
  have hLR : L ≤ R := hL0.trans hR0
  have hdom : ∀ lam ∈ Set.Icc L R, ∀ i, 0 < 1 + lam * w i := by
    intro lam hlam i
    by_cases hlam0 : 0 ≤ lam
    · exact hdomR lam ⟨hlam0, hlam.2⟩ i
    · push Not at hlam0
      have hneg_lam : -lam ∈ Set.Icc 0 L' := ⟨neg_nonneg.mpr hlam0.le, neg_le.mp hlam.1⟩
      have hpos' := hdomL' (-lam) hneg_lam i
      have hid : 1 + lam * w i = 1 + (-lam) * (-w i) := by ring
      rwa [hid]
  have hscoreL : 0 ≤ empLikScore w L := by
    have hsym : empLikScore (fun i => -w i) L' = -empLikScore w L := by
      simp only [empLikScore_def, ← Finset.sum_neg_distrib, ← mul_neg]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; dsimp [L]; ring
    linarith
  have hcont : ContinuousOn (empLikScore w) (Set.Icc L R) := by
    simp_rw [funext (empLikScore_def w)]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ => ?_)
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun lam hlam => (hdom lam hlam i).ne'
  obtain ⟨lam, hlam_mem, hlam_zero⟩ := intermediate_value_Icc' hLR hcont ⟨hscoreR, hscoreL⟩
  exact ⟨lam, (isEmpLikMultiplier_iff w lam).mpr ⟨hdom lam hlam_mem, hlam_zero⟩⟩

/-- Whenever `0 < empLikProfile w` on a nonempty finite index type, there exists a Lagrange
multiplier `lam : ℝ` satisfying `IsEmpLikMultiplier w lam`. -/
theorem exists_isEmpLikMultiplier_of_pos {κ : Type*} [Fintype κ] [Nonempty κ] {w : κ → ℝ}
    (hw : 0 < empLikProfile w) :
    ∃ lam : ℝ, IsEmpLikMultiplier w lam := by
  rcases (empLikProfile_pos_iff w).mp hw with hall | ⟨hneg, hpos⟩
  · refine ⟨0, isEmpLikMultiplier_zero_of_empLikMean_eq_zero ?_⟩
    simp [empLikMean_def, hall]
  · exact exists_isEmpLikMultiplier_of_two_sided hneg hpos

/-- Exact Lagrange duality formula via `IsEmpLikMultiplier.prod_card_mul_le`: if
`IsEmpLikMultiplier w lam` on a nonempty finite index type, then `empLikProfile w` is attained
at `empLikWeight w lam`. -/
theorem empLikProfile_eq_of_isEmpLikMultiplier {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} {lam : ℝ} (ht : IsEmpLikMultiplier w lam) :
    empLikProfile w = ∏ i, empLikWeight w lam i := by
  have hc_pos : (0 : ℝ) < (Fintype.card κ : ℝ) ^ Fintype.card κ :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hmem : (∏ i, empLikWeight w lam i) ∈ { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧
      (∑ i, p i = 1) ∧ (∑ i, p i * w i = 0) ∧ r = ∏ i, p i } :=
    ⟨empLikWeight w lam, fun i => (ht.empLikWeight_pos i).le, ht.sum_empLikWeight_eq_one,
      ht.sum_empLikWeight_mul_eq_zero, rfl⟩
  refine le_antisymm ?_ (le_csSup (bddAbove_empLikSet w) hmem)
  rw [empLikProfile_def]
  refine csSup_le ⟨∏ i, empLikWeight w lam i, hmem⟩ ?_
  rintro _ ⟨p, hp0, hp1, hpw, rfl⟩
  have hopt := ht.prod_card_mul_le hp0 hp1 hpw
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hopt
  exact le_of_mul_le_mul_left hopt hc_pos

/-- Whenever `IsEmpLikMultiplier w lam` on a nonempty finite index type, `0 < empLikProfile w`. -/
theorem empLikProfile_pos_of_isEmpLikMultiplier {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} {lam : ℝ} (ht : IsEmpLikMultiplier w lam) :
    0 < empLikProfile w := by
  rw [empLikProfile_eq_of_isEmpLikMultiplier ht]
  exact Finset.prod_pos fun i _ => ht.empLikWeight_pos i

/-- The nonparametric empirical likelihood ratio `((card κ) ^ (card κ)) * empLikProfile w`
(taking value `0` when infeasible, as opposed to `empLikRatio w`). -/
def empLikProfileRatio {κ : Type*} [Fintype κ] (w : κ → ℝ) : ℝ :=
  ((Fintype.card κ : ℝ) ^ (Fintype.card κ)) * empLikProfile w

/-- Definitional unfolding of `empLikProfileRatio`. -/
lemma empLikProfileRatio_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    empLikProfileRatio w = ((Fintype.card κ : ℝ) ^ (Fintype.card κ)) * empLikProfile w := by rfl

/-- The empirical likelihood ratio is nonnegative. -/
theorem empLikProfileRatio_nonneg {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    0 ≤ empLikProfileRatio w :=
  mul_nonneg (by positivity) (empLikProfile_nonneg w)

/-- The empirical likelihood ratio is at most `1` on any nonempty finite index type. -/
theorem empLikProfileRatio_le_one {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → ℝ) :
    empLikProfileRatio w ≤ 1 := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  calc empLikProfileRatio w
      ≤ ((Fintype.card κ : ℝ) ^ (Fintype.card κ)) *
          ((Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card κ) :=
        mul_le_mul_of_nonneg_left (empLikProfile_le_inv_card_pow w) (by positivity)
    _ = ((Fintype.card κ : ℝ) * (Fintype.card κ : ℝ)⁻¹) ^ (Fintype.card κ) := by rw [← mul_pow]
    _ = 1 := by simp [hn_pos.ne']

/-- When `IsEmpLikMultiplier w lam` on a nonempty finite index type, `empLikProfileRatio w` equals
`∏ i, (1 + lam * w i)⁻¹` and agrees with `empLikRatio w`. -/
theorem empLikProfileRatio_eq_empLikRatio_of_isEmpLikMultiplier {κ : Type*} [Fintype κ]
    [Nonempty κ] {w : κ → ℝ} {lam : ℝ} (ht : IsEmpLikMultiplier w lam) :
    empLikProfileRatio w = ∏ i, (1 + lam * w i)⁻¹ ∧ empLikProfileRatio w = empLikRatio w := by
  have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprof : empLikProfileRatio w = ∏ i, (1 + lam * w i)⁻¹ := by
    rw [empLikProfileRatio_def, empLikProfile_eq_of_isEmpLikMultiplier ht,
      ← Finset.card_univ (α := κ), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [empLikWeight_apply, mul_inv, Finset.card_univ, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  refine ⟨hprof, ?_⟩
  by_cases hS : empLikSecondMoment w = 0
  · have hw0 : ∀ i, w i = 0 := by
      by_contra! hne
      exact hS.not_gt ((empLikSecondMoment_pos_iff w).mpr hne)
    rw [hprof, empLikRatio_def, empLikLogRatio_def]
    simp [hw0]
  · have hlam : empLikLambda w = lam :=
      ht.empLikLambda_eq (lt_of_le_of_ne (empLikSecondMoment_nonneg w) (Ne.symm hS))
    have hden_pos : ∀ i, 0 < 1 + lam * w i := ((isEmpLikMultiplier_iff w lam).mp ht).1
    rw [hprof, empLikRatio_def, empLikLogRatio_def, hlam, Real.exp_neg, Real.exp_sum,
      Finset.prod_congr rfl fun i _ => Real.exp_log (hden_pos i), ← Finset.prod_inv_distrib]

/-- When `0 < empLikProfile w` on a nonempty finite index type, `empLikProfileRatio w` agrees with
`empLikRatio w`. -/
theorem empLikProfileRatio_eq_empLikRatio_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} (hw : 0 < empLikProfile w) :
    empLikProfileRatio w = empLikRatio w := by
  obtain ⟨lam, ht⟩ := exists_isEmpLikMultiplier_of_pos hw
  exact (empLikProfileRatio_eq_empLikRatio_of_isEmpLikMultiplier ht).2

/-- Dual log-likelihood representation: when `IsEmpLikMultiplier w lam` on a nonempty finite
index type, `empLikWilksStat w = 2 * ∑ i, Real.log (1 + lam * w i)`. -/
theorem empLikWilksStat_eq_two_sum_log {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} {lam : ℝ} (ht : IsEmpLikMultiplier w lam) :
    empLikWilksStat w = 2 * ∑ i, Real.log (1 + lam * w i) := by
  by_cases hS : empLikSecondMoment w = 0
  · have hw0 : ∀ i, w i = 0 := by
      by_contra! hne
      exact hS.not_gt ((empLikSecondMoment_pos_iff w).mpr hne)
    rw [empLikWilksStat_def, empLikLogRatio_def,
      empLikLambda_of_empLikMean_eq_zero (by simp [empLikMean_def, hw0])]
    simp [hw0]
  · have hlam := ht.empLikLambda_eq (lt_of_le_of_ne (empLikSecondMoment_nonneg w) (Ne.symm hS))
    rw [empLikWilksStat_def, empLikLogRatio_def, hlam]
    ring

/-- When `0 < empLikProfile w`, `empLikWilksStat w` equals `-2 * Real.log (empLikProfileRatio w)`.
-/
theorem empLikWilksStat_eq_neg_two_mul_log_of_pos {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : 0 < empLikProfile w) :
    empLikWilksStat w = -2 * Real.log (empLikProfileRatio w) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hzero : empLikProfile w = 0 := by
      rw [empLikProfile_def]
      have hempty : { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
          (∑ i, p i * w i = 0) ∧ r = ∏ i, p i } = ∅ := by
        ext r; simp
      rw [hempty, Real.sSup_empty]
    linarith
  · obtain ⟨lam, ht⟩ := exists_isEmpLikMultiplier_of_pos hw
    obtain ⟨hprof, _⟩ := empLikProfileRatio_eq_empLikRatio_of_isEmpLikMultiplier ht
    have hden_pos : ∀ i, 0 < 1 + lam * w i := ((isEmpLikMultiplier_iff w lam).mp ht).1
    rw [empLikWilksStat_eq_two_sum_log ht, hprof,
      Real.log_prod (fun i _ => (inv_pos.mpr (hden_pos i)).ne')]
    simp only [Real.log_inv, Finset.sum_neg_distrib]
    ring

/-- When `empLikProfile w = 0`, the totalized statistic `empLikWilksStat w` evaluates to `0`. -/
theorem empLikWilksStat_eq_zero_of_empLikProfile_eq_zero {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : empLikProfile w = 0) :
    empLikWilksStat w = 0 := by
  by_cases hS : empLikSecondMoment w = 0
  · rw [empLikWilksStat_def, empLikLogRatio_def, empLikLambda_def,
      ite_eq_left_iff.mpr fun h => absurd hS h]
    simp
  · have hS_pos : 0 < empLikSecondMoment w :=
      lt_of_le_of_ne (empLikSecondMoment_nonneg w) (Ne.symm hS)
    have hne_κ : Nonempty κ := by
      by_contra hκ
      have : IsEmpty κ := not_nonempty_iff.mp hκ
      rw [empLikSecondMoment_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hS_pos
      exact lt_irrefl 0 hS_pos
    have hnot_pos : ¬ 0 < empLikProfile w := hw.not_gt
    rw [empLikProfile_pos_iff, not_or] at hnot_pos
    have hlam0 : empLikLambda w = 0 := by
      rw [empLikLambda_def, ite_eq_right_iff.mpr fun h => absurd h hS]
      set L : EReal := ⨆ q : ℚ,
        if (∀ i : κ, 0 < 1 + (q : ℝ) * w i) ∧ 0 ≤ empLikScore w (q : ℝ)
        then ((q : ℝ) : EReal) else ⊥
      by_cases hno_neg : ∀ i, 0 ≤ w i
      · have htop : L = ⊤ := by
          by_contra hne_top
          have hne_bot : L ≠ ⊥ := by
            intro hbot
            have h0 : ((0 : ℝ) : EReal) ≤ L := by
              refine le_iSup_of_le 0 ?_
              have hc : (∀ i : κ, 0 < 1 + ((0 : ℚ) : ℝ) * w i) ∧
                  0 ≤ empLikScore w ((0 : ℚ) : ℝ) := by
                refine ⟨fun _ => by norm_num, ?_⟩
                rw [Rat.cast_zero, empLikScore_zero, empLikMean_def]
                exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                  (Finset.sum_nonneg fun i _ => hno_neg i)
              rw [ite_eq_left_iff.mpr fun h => absurd hc h, Rat.cast_zero]
            rw [hbot] at h0
            exact not_le_of_gt (EReal.bot_lt_coe 0) h0
          have hcoe := EReal.coe_toReal hne_top hne_bot
          obtain ⟨n, hn⟩ := exists_nat_gt L.toReal
          have hn_le : ((n : ℝ) : EReal) ≤ L := by
            refine le_iSup_of_le (n : ℚ) ?_
            have hc : (∀ i : κ, 0 < 1 + ((n : ℚ) : ℝ) * w i) ∧
                0 ≤ empLikScore w ((n : ℚ) : ℝ) := by
              have hdom : ∀ i : κ, 0 < 1 + ((n : ℚ) : ℝ) * w i := fun i => by
                rw [Rat.cast_natCast]
                linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hno_neg i)]
              refine ⟨hdom, ?_⟩
              rw [empLikScore_def]
              exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (Finset.sum_nonneg fun i _ => div_nonneg (hno_neg i) (hdom i).le)
            rw [ite_eq_left_iff.mpr fun h => absurd hc h, Rat.cast_natCast]
          rw [← hcoe] at hn_le
          linarith [EReal.coe_le_coe_iff.mp hn_le]
        rw [htop, EReal.toReal_top]
      · push Not at hno_neg
        rcases hno_neg with ⟨i₁, hi₁⟩
        have hno_pos : ∀ i, w i ≤ 0 := by
          by_contra! hex
          exact hnot_pos.2 ⟨⟨i₁, hi₁⟩, hex⟩
        have hbot : L = ⊥ := by
          rw [iSup_eq_bot]
          intro q
          rw [ite_eq_right_iff]
          rintro ⟨hdom, hscore⟩
          have hsum_neg : ∑ i : κ, w i / (1 + (q : ℝ) * w i) < 0 := by
            refine Finset.sum_neg' (fun i _ => div_nonpos_of_nonpos_of_nonneg (hno_pos i)
              (hdom i).le) ⟨i₁, Finset.mem_univ i₁, div_neg_of_neg_of_pos hi₁ (hdom i₁)⟩
          have hc_pos : (0 : ℝ) < ((Fintype.card κ : ℕ) : ℝ)⁻¹ :=
            inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
          rw [empLikScore_def] at hscore
          linarith [mul_neg_of_pos_of_neg hc_pos hsum_neg]
        rw [hbot, EReal.toReal_bot]
    rw [empLikWilksStat_def, empLikLogRatio_def, hlam0]
    simp

/-- The real-valued Wilks empirical log-likelihood ratio `empLikWilksStat w` is always nonnegative.
-/
theorem empLikWilksStat_nonneg {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    0 ≤ empLikWilksStat w := by
  by_cases hp0 : empLikProfile w = 0
  · rw [empLikWilksStat_eq_zero_of_empLikProfile_eq_zero hp0]
  · have hpos : 0 < empLikProfile w := lt_of_le_of_ne (empLikProfile_nonneg w) (Ne.symm hp0)
    have hne : Nonempty κ := by
      by_contra hκ
      have : IsEmpty κ := not_nonempty_iff.mp hκ
      have hz : empLikProfile w = 0 := by
        rw [empLikProfile_def]
        have hempty : { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
            (∑ i, p i * w i = 0) ∧ r = ∏ i, p i } = ∅ := by ext r; simp
        rw [hempty, Real.sSup_empty]
      exact hp0 hz
    have hrat_pos : 0 < empLikProfileRatio w := by
      rw [empLikProfileRatio_def]
      exact mul_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _) hpos
    have hlog_nonpos : Real.log (empLikProfileRatio w) ≤ 0 :=
      Real.log_nonpos hrat_pos.le (empLikProfileRatio_le_one w)
    rw [empLikWilksStat_eq_neg_two_mul_log_of_pos hpos]
    linarith

/-- At the zero weight vector, `empLikWilksStat` vanishes. -/
@[simp]
theorem empLikWilksStat_zero {κ : Type*} [Fintype κ] :
    empLikWilksStat (0 : κ → ℝ) = 0 := by
  rw [empLikWilksStat_def, empLikLogRatio_def,
    empLikLambda_of_empLikMean_eq_zero (by simp [empLikMean_def])]
  simp

/-- The extended-real empirical log-likelihood ratio statistic in `ℝ≥0∞`, taking value `⊤` when
`empLikProfile w = 0` and `ENNReal.ofReal (empLikWilksStat w)` otherwise. -/
def empLogLikRatioEReal {κ : Type*} [Fintype κ] (w : κ → ℝ) : ℝ≥0∞ :=
  if empLikProfile w = 0 then ⊤ else ENNReal.ofReal (empLikWilksStat w)

/-- Definitional unfolding of `empLogLikRatioEReal`. -/
lemma empLogLikRatioEReal_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    empLogLikRatioEReal w =
      if empLikProfile w = 0 then ⊤ else ENNReal.ofReal (empLikWilksStat w) := by rfl

/-- When `0 < empLikProfile w`, `empLogLikRatioEReal w` equals `ENNReal.ofReal (empLikWilksStat w)`.
-/
@[simp]
lemma empLogLikRatioEReal_of_pos {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : 0 < empLikProfile w) :
    empLogLikRatioEReal w = ENNReal.ofReal (empLikWilksStat w) := by
  rw [empLogLikRatioEReal_def, ite_eq_right_iff.mpr fun h => absurd h hw.ne']

/-- When `empLikProfile w = 0`, `empLogLikRatioEReal w` equals `⊤`. -/
@[simp]
lemma empLogLikRatioEReal_of_eq_zero {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : empLikProfile w = 0) :
    empLogLikRatioEReal w = ⊤ := by
  rw [empLogLikRatioEReal_def, ite_eq_left_iff.mpr fun h => absurd hw h]

/-- On every finite weight vector `w : κ → ℝ`, `(empLogLikRatioEReal w).toReal` agrees with
`empLikWilksStat w`. -/
lemma empLogLikRatioEReal_toReal_eq_empLikWilksStat {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    (empLogLikRatioEReal w).toReal = empLikWilksStat w := by
  by_cases hw : empLikProfile w = 0
  · rw [empLogLikRatioEReal_of_eq_zero hw, ENNReal.toReal_top,
      empLikWilksStat_eq_zero_of_empLikProfile_eq_zero hw]
  · have hpos : 0 < empLikProfile w := lt_of_le_of_ne (empLikProfile_nonneg w) (Ne.symm hw)
    rw [empLogLikRatioEReal_of_pos hpos, ENNReal.toReal_ofReal (empLikWilksStat_nonneg w)]

private def twoSidedCone (κ : Type*) : Set (κ → ℝ) :=
  { w : κ → ℝ | (∃ i, w i < 0) ∧ (∃ j, 0 < w j) }

private lemma isOpen_twoSidedCone (κ : Type*) : IsOpen (twoSidedCone κ) := by
  have h1 : IsOpen { w : κ → ℝ | ∃ i, w i < 0 } := by
    have : { w : κ → ℝ | ∃ i, w i < 0 } = ⋃ i : κ, (fun w : κ → ℝ => w i) ⁻¹' Set.Iio 0 := by
      ext w; simp
    rw [this]
    exact isOpen_iUnion fun i => isOpen_Iio.preimage (continuous_apply i)
  have h2 : IsOpen { w : κ → ℝ | ∃ j, 0 < w j } := by
    have : { w : κ → ℝ | ∃ j, 0 < w j } = ⋃ j : κ, (fun w : κ → ℝ => w j) ⁻¹' Set.Ioi 0 := by
      ext w; simp
    rw [this]
    exact isOpen_iUnion fun j => isOpen_Ioi.preimage (continuous_apply j)
  exact h1.inter h2

/-- Borel measurability of the profile empirical likelihood `empLikProfile : (κ → ℝ) → ℝ`,
derived from `measurable_empLikLambda`. -/
theorem measurable_empLikProfile {κ : Type*} [Fintype κ] :
    Measurable (empLikProfile : (κ → ℝ) → ℝ) := by
  classical
  let f : (κ → ℝ) → ℝ := fun w => ∏ i : κ, empLikWeight w (empLikLambda w) i
  have hf_meas : Measurable f := Finset.measurable_prod Finset.univ fun i _ => by
    simp_rw [funext fun w => empLikWeight_apply w (empLikLambda w) i]
    exact (measurable_const.mul
      (measurable_const.add (measurable_empLikLambda.mul (measurable_pi_apply i)))).inv
  have hg_meas : Measurable ((twoSidedCone κ).piecewise f 0) :=
    Measurable.ite (isOpen_twoSidedCone κ).measurableSet hf_meas measurable_const
  have h_eq : (empLikProfile : (κ → ℝ) → ℝ) =
      fun w => if w = 0 then empLikProfile (0 : κ → ℝ) else (twoSidedCone κ).piecewise f 0 w := by
    ext w
    by_cases hw0 : w = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte]
      by_cases hcone : w ∈ twoSidedCone κ
      · simp only [Set.piecewise_eq_of_mem _ _ _ hcone]
        have : Nonempty κ := ⟨hcone.2.choose⟩
        have hall_not : ∃ i, w i ≠ 0 := ⟨hcone.2.choose, hcone.2.choose_spec.ne'⟩
        have hS_pos : 0 < empLikSecondMoment w := (empLikSecondMoment_pos_iff w).mpr hall_not
        have hex := exists_isEmpLikMultiplier_of_two_sided hcone.1 hcone.2
        exact empLikProfile_eq_of_isEmpLikMultiplier (isEmpLikMultiplier_empLikLambda hS_pos hex)
      · simp only [Set.piecewise_eq_of_notMem _ _ _ hcone]
        rcases isEmpty_or_nonempty κ with hκ | hκ
        · rw [empLikProfile_def]
          have hempty : { r : ℝ | ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
              (∑ i, p i * w i = 0) ∧ r = ∏ i, p i } = ∅ := by ext r; simp
          rw [hempty, Real.sSup_empty]; rfl
        · have hall_not : ¬ ∀ i, w i = 0 := fun h => hw0 (funext h)
          have hnot_pos : ¬ 0 < empLikProfile w := by
            rw [empLikProfile_pos_iff]; exact not_or.mpr ⟨hall_not, hcone⟩
          exact le_antisymm (not_lt.mp hnot_pos) (empLikProfile_nonneg w)
  rw [h_eq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hg_meas

/-! ### Chen–Variyath–Abraham (2008) adjusted empirical likelihood (AEL) -/

/-- The Chen–Variyath–Abraham adjusted empirical likelihood pseudo-observation augmentation,
appending `-a * ((n : ℝ)⁻¹ * ∑ i, w i)` to `w : Fin n → ℝ`. -/
def aelAugment {n : ℕ} (a : ℝ) (w : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc w (-a * ((n : ℝ)⁻¹ * ∑ i, w i))

/-- Definitional unfolding of `aelAugment`. -/
lemma aelAugment_def {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    aelAugment a w = Fin.snoc w (-a * ((n : ℝ)⁻¹ * ∑ i, w i)) := by rfl

/-- Evaluation of `aelAugment` at the first `n` indices `i.castSucc`. -/
@[simp, grind =]
lemma aelAugment_castSucc {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    aelAugment a w i.castSucc = w i :=
  Fin.snoc_castSucc _ _ i

/-- Evaluation of `aelAugment` at the appended pseudo-observation index `Fin.last n`. -/
@[simp, grind =]
lemma aelAugment_last {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    aelAugment a w (Fin.last n) = -a * ((n : ℝ)⁻¹ * ∑ i, w i) :=
  Fin.snoc_last _ _

/-- The adjusted empirical likelihood (AEL) profile likelihood on `Fin n → ℝ`. -/
def aelProfile {n : ℕ} (a : ℝ) (w : Fin n → ℝ) : ℝ :=
  empLikProfile (aelAugment a w)

/-- Definitional unfolding of `aelProfile`. -/
lemma aelProfile_def {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    aelProfile a w = empLikProfile (aelAugment a w) := by rfl

/-- The adjusted empirical likelihood (AEL) ratio on `Fin n → ℝ`. -/
def aelRatio {n : ℕ} (a : ℝ) (w : Fin n → ℝ) : ℝ :=
  empLikProfileRatio (aelAugment a w)

/-- Definitional unfolding of `aelRatio`. -/
lemma aelRatio_def {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    aelRatio a w = empLikProfileRatio (aelAugment a w) := by rfl

/-- The adjusted empirical likelihood (AEL) log-likelihood ratio on `Fin n → ℝ`. -/
def aelLogLikRatio {n : ℕ} (a : ℝ) (w : Fin n → ℝ) : ℝ :=
  empLikWilksStat (aelAugment a w)

/-- Definitional unfolding of `aelLogLikRatio`. -/
lemma aelLogLikRatio_def {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    aelLogLikRatio a w = empLikWilksStat (aelAugment a w) := by rfl

/-- For `0 < n` and `0 < a`, the AEL profile likelihood is strictly positive for every `w`. -/
theorem aelProfile_pos {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (w : Fin n → ℝ) :
    0 < aelProfile a w := by
  rw [aelProfile_def, empLikProfile_pos_iff]
  by_cases hall : ∀ i : Fin n, w i = 0
  · refine Or.inl ?_
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [aelAugment_last, hall]
    · simp [aelAugment_castSucc, hall]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    refine Or.inr ?_
    set wbar : ℝ := (n : ℝ)⁻¹ * ∑ i, w i
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rcases lt_trichotomy wbar 0 with hbar_neg | hbar_zero | hbar_pos
    · have hsum_neg : ∑ i, w i < 0 := by
        by_contra hge
        push Not at hge
        have : 0 ≤ wbar := mul_nonneg (inv_nonneg.mpr hn_pos.le) hge
        linarith
      have hex_neg : ∃ i : Fin n, w i < 0 := by
        by_contra hno
        push Not at hno
        have hsum_nonneg : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hno i
        linarith
      rcases hex_neg with ⟨i, hi⟩
      refine ⟨⟨i.castSucc, by simpa using hi⟩, ⟨Fin.last n, ?_⟩⟩
      rw [aelAugment_last]
      change 0 < -a * wbar
      nlinarith
    · have hsum_zero : ∑ i, w i = 0 := by
        rcases mul_eq_zero.mp hbar_zero with hinv | hsum
        · exfalso; exact (inv_pos.mpr hn_pos).ne' hinv
        · exact hsum
      have hex_neg : ∃ i : Fin n, w i < 0 := by
        by_contra hno
        push Not at hno
        have hpos_sum : 0 < ∑ i, w i :=
          Finset.sum_pos' (fun i _ => hno i)
            ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hno i₀) hi₀.symm⟩
        linarith
      have hex_pos : ∃ j : Fin n, 0 < w j := by
        by_contra hno
        push Not at hno
        have hneg_sum : 0 < ∑ i, (-w i) :=
          Finset.sum_pos' (fun i _ => neg_nonneg.mpr (hno i))
            ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr (lt_of_le_of_ne (hno i₀) hi₀)⟩
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero] at hneg_sum
        linarith
      rcases hex_neg with ⟨i, hi⟩
      rcases hex_pos with ⟨j, hj⟩
      exact ⟨⟨i.castSucc, by simpa using hi⟩, ⟨j.castSucc, by simpa using hj⟩⟩
    · have hsum_pos : 0 < ∑ i, w i := by
        by_contra hle
        push Not at hle
        have : wbar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hle
        linarith
      have hex_pos : ∃ j : Fin n, 0 < w j := by
        by_contra hno
        push Not at hno
        have hsum_nonpos : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun j _ => hno j
        linarith
      rcases hex_pos with ⟨j, hj⟩
      refine ⟨⟨Fin.last n, ?_⟩, ⟨j.castSucc, by simpa using hj⟩⟩
      rw [aelAugment_last]
      change -a * wbar < 0
      nlinarith

/-- The AEL log-likelihood ratio is always nonnegative. -/
theorem aelLogLikRatio_nonneg {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :
    0 ≤ aelLogLikRatio a w :=
  empLikWilksStat_nonneg (aelAugment a w)

/-- Existence of the AEL Lagrange multiplier and dual log-likelihood representation for all
sample vectors `w : Fin n → ℝ` when `0 < n` and `0 < a`. -/
theorem exists_ael_multiplier {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (w : Fin n → ℝ) :
    ∃ lam : ℝ, IsEmpLikMultiplier (aelAugment a w) lam ∧
      aelLogLikRatio a w = 2 * ∑ j, Real.log (1 + lam * aelAugment a w j) := by
  have hpos : 0 < empLikProfile (aelAugment a w) := aelProfile_pos hn ha w
  obtain ⟨lam, hmult⟩ := exists_isEmpLikMultiplier_of_pos hpos
  exact ⟨lam, hmult, empLikWilksStat_eq_two_sum_log hmult⟩

/-- Borel measurability of the AEL log-likelihood ratio `aelLogLikRatio a : (Fin n → ℝ) → ℝ`. -/
theorem measurable_aelLogLikRatio {n : ℕ} (a : ℝ) :
    Measurable (aelLogLikRatio a : (Fin n → ℝ) → ℝ) := by
  have haug : Measurable (aelAugment a : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) := by
    rw [measurable_pi_iff]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [aelAugment_last]
      exact (measurable_const.mul (Finset.measurable_sum Finset.univ
        fun i _ => measurable_pi_apply i)).const_mul (-a)
    · simp only [aelAugment_castSucc]
      exact measurable_pi_apply i
  exact measurable_empLikWilksStat.comp haug

/-! ### Jing–Tsao–Zhou (2017) TEL and Stewart–Ning (2020) TAEL transformations -/

/-- The Jing–Tsao–Zhou transformed empirical likelihood calibration map
`ℓ ↦ ℓ * max (1 - ℓ / n) (1 - γ)`. -/
def telTransform (n : ℕ) (γ ℓ : ℝ) : ℝ :=
  ℓ * max (1 - ℓ / (n : ℝ)) (1 - γ)

/-- Definitional unfolding of `telTransform`. -/
lemma telTransform_def (n : ℕ) (γ ℓ : ℝ) :
    telTransform n γ ℓ = ℓ * max (1 - ℓ / (n : ℝ)) (1 - γ) := by rfl

/-- Evaluation of `telTransform` at `ℓ = 0`. -/
@[simp]
lemma telTransform_zero_right (n : ℕ) (γ : ℝ) :
    telTransform n γ 0 = 0 := by
  simp [telTransform]

/-- The transformed empirical likelihood (TEL) log-likelihood ratio on `Fin n → ℝ`. -/
def telLogLikRatio {n : ℕ} (γ : ℝ) (w : Fin n → ℝ) : ℝ :=
  telTransform n γ (empLikWilksStat w)

/-- Definitional unfolding of `telLogLikRatio`. -/
lemma telLogLikRatio_def {n : ℕ} (γ : ℝ) (w : Fin n → ℝ) :
    telLogLikRatio γ w = telTransform n γ (empLikWilksStat w) := by rfl

/-- The transformed adjusted empirical likelihood (TAEL) log-likelihood ratio on `Fin n → ℝ`. -/
def taelLogLikRatio {n : ℕ} (a γ : ℝ) (w : Fin n → ℝ) : ℝ :=
  telTransform n γ (aelLogLikRatio a w)

/-- Definitional unfolding of `taelLogLikRatio`. -/
lemma taelLogLikRatio_def {n : ℕ} (a γ : ℝ) (w : Fin n → ℝ) :
    taelLogLikRatio a γ w = telTransform n γ (aelLogLikRatio a w) := by rfl

/-- Piecewise representation of `telTransform n γ ℓ` around the threshold `γ * n`. -/
lemma telTransform_eq_ite {n : ℕ} (hn : 0 < n) (γ ℓ : ℝ) :
    telTransform n γ ℓ = if ℓ ≤ γ * (n : ℝ) then ℓ * (1 - ℓ / (n : ℝ)) else (1 - γ) * ℓ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [telTransform_def]
  split_ifs with hle
  · have hmax : 1 - γ ≤ 1 - ℓ / (n : ℝ) := by
      have : ℓ / (n : ℝ) ≤ γ := (div_le_iff₀ hn_pos).mpr hle
      linarith
    rw [max_eq_left hmax]
  · push Not at hle
    have hmax : 1 - ℓ / (n : ℝ) ≤ 1 - γ := by
      have : γ < ℓ / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hle
      linarith
    rw [max_eq_right hmax, mul_comm]

/-- Piecewise representation of `telTransform n (1 / 2) ℓ` at `γ = 1 / 2`. -/
lemma telTransform_half_eq_ite {n : ℕ} (hn : 0 < n) (ℓ : ℝ) :
    telTransform n (1 / 2) ℓ = if ℓ ≤ (n : ℝ) / 2 then ℓ * (1 - ℓ / (n : ℝ)) else ℓ / 2 := by
  rw [telTransform_eq_ite hn (1 / 2) ℓ]
  have h1 : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
  have h2 : (1 - (1 / 2 : ℝ)) * ℓ = ℓ / 2 := by ring
  rw [h1, h2]

/-- For `γ ≤ 1` and `0 ≤ ℓ`, `telTransform n γ ℓ` is nonnegative. -/
theorem telTransform_nonneg {n : ℕ} {γ ℓ : ℝ} (hγ : γ ≤ 1) (hℓ : 0 ≤ ℓ) :
    0 ≤ telTransform n γ ℓ := by
  rw [telTransform_def]
  have hmax : 0 ≤ max (1 - ℓ / (n : ℝ)) (1 - γ) :=
    le_trans (sub_nonneg.mpr hγ) (le_max_right _ _)
  exact mul_nonneg hℓ hmax

/-- For `0 < n`, `0 ≤ γ`, and `0 ≤ ℓ`, `telTransform n γ ℓ` never exceeds `ℓ`. -/
theorem telTransform_le_self {n : ℕ} (hn : 0 < n) {γ ℓ : ℝ} (hγ : 0 ≤ γ) (hℓ : 0 ≤ ℓ) :
    telTransform n γ ℓ ≤ ℓ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [telTransform_def]
  have h1 : 1 - ℓ / (n : ℝ) ≤ 1 := sub_le_self 1 (div_nonneg hℓ hn_pos.le)
  have h2 : 1 - γ ≤ 1 := sub_le_self 1 hγ
  exact mul_le_of_le_one_right hℓ (max_le h1 h2)

/-- Quadratic deviation bound `|telTransform n γ ℓ - ℓ| ≤ ℓ ^ 2 / n` for `0 ≤ γ ≤ 1` and `0 ≤ ℓ`. -/
theorem abs_telTransform_sub_le {n : ℕ} (hn : 0 < n) {γ ℓ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hℓ : 0 ≤ ℓ) :
    |telTransform n γ ℓ - ℓ| ≤ ℓ ^ 2 / (n : ℝ) := by
  have hle : telTransform n γ ℓ ≤ ℓ := telTransform_le_self hn hγ₀ hℓ
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  rcases le_or_gt ℓ (n : ℝ) with _ | hnℓ
  · have hge : ℓ * (1 - ℓ / (n : ℝ)) ≤ telTransform n γ ℓ := by
      rw [telTransform_def]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hℓ
    have hid : ℓ - ℓ * (1 - ℓ / (n : ℝ)) = ℓ ^ 2 / (n : ℝ) := by ring
    linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h0 : 0 ≤ telTransform n γ ℓ := telTransform_nonneg hγ₁ hℓ
    have h1 : 1 < ℓ / (n : ℝ) := (one_lt_div hn_pos).mpr hnℓ
    have h2 : ℓ ≤ ℓ ^ 2 / (n : ℝ) := by
      have hmul : ℓ * 1 ≤ ℓ * (ℓ / (n : ℝ)) := mul_le_mul_of_nonneg_left h1.le hℓ
      have hid : ℓ * (ℓ / (n : ℝ)) = ℓ ^ 2 / (n : ℝ) := by ring
      linarith
    linarith

/-- For `0 < n` and `γ ≤ 1 / 2`, `telTransform n γ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_telTransform {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≤ 1 / 2) :
    StrictMonoOn (telTransform n γ) (Set.Ici 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hquad : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ γ * (n : ℝ) →
      a * (1 - a / (n : ℝ)) < b * (1 - b / (n : ℝ)) := by
    intro a b _ hab hb
    have hsum : a + b < (n : ℝ) := by
      have : γ * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hγ hn_pos.le
      linarith
    have hdiv : (a + b) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hsum
    have hdiff : b * (1 - b / (n : ℝ)) - a * (1 - a / (n : ℝ)) =
        (b - a) * (1 - (a + b) / (n : ℝ)) := by ring
    have hpos : 0 < (b - a) * (1 - (a + b) / (n : ℝ)) :=
      mul_pos (sub_pos.mpr hab) (sub_pos.mpr hdiv)
    linarith
  have hlin : ∀ a b : ℝ, γ * (n : ℝ) ≤ a → a < b → (1 - γ) * a < (1 - γ) * b := by
    intro a b _ hab
    exact mul_lt_mul_of_pos_left hab (by linarith)
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [telTransform_eq_ite hn γ x, telTransform_eq_ite hn γ y]
  by_cases hxle : x ≤ γ * (n : ℝ)
  · simp only [hxle, ↓reduceIte]
    by_cases hyle : y ≤ γ * (n : ℝ)
    · simp only [hyle, ↓reduceIte]
      exact hquad x y hx hxy hyle
    · simp only [hyle, ↓reduceIte]
      have hygt : γ * (n : ℝ) < y := lt_of_not_ge hyle
      have hknot : (γ * (n : ℝ)) * (1 - (γ * (n : ℝ)) / (n : ℝ)) = (1 - γ) * (γ * (n : ℝ)) := by
        rw [mul_div_cancel_right₀ γ hn_pos.ne']
        ring
      rcases hxle.eq_or_lt with rfl | hxlt
      · rw [hknot]
        exact hlin _ y le_rfl hygt
      · calc x * (1 - x / (n : ℝ))
            < (γ * (n : ℝ)) * (1 - (γ * (n : ℝ)) / (n : ℝ)) := hquad x (γ * (n : ℝ)) hx hxlt le_rfl
          _ = (1 - γ) * (γ * (n : ℝ)) := hknot
          _ < (1 - γ) * y := hlin (γ * (n : ℝ)) y le_rfl hygt
  · have hxgt : γ * (n : ℝ) < x := lt_of_not_ge hxle
    have hygt : γ * (n : ℝ) < y := hxgt.trans hxy
    simp only [not_le.mpr hxgt, not_le.mpr hygt, ↓reduceIte]
    exact hlin x y hxgt.le hxy

/-- Sharpness of the `γ ≤ 1 / 2` threshold: for every `n > 0` and every `γ > 1 / 2`,
`telTransform n γ` fails to be strictly increasing on `[0, ∞)`. -/
theorem not_strictMonoOn_telTransform_of_half_lt {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 1 / 2 < γ) :
    ¬ StrictMonoOn (telTransform n γ) (Set.Ici 0) := by
  intro hmono
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x : ℝ := (n : ℝ) / 2
  let y : ℝ := min (γ * (n : ℝ)) (n : ℝ)
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := by rw [Set.mem_Ici]; dsimp [x]; positivity
  have hy_mem : y ∈ Set.Ici (0 : ℝ) := by
    rw [Set.mem_Ici]; dsimp [y]
    exact le_min (mul_nonneg (by linarith) hn_pos.le) hn_pos.le
  have hx_lt_γn : x < γ * (n : ℝ) := by dsimp [x]; nlinarith
  have hx_lt_n : x < (n : ℝ) := by dsimp [x]; linarith
  have hxy : x < y := lt_min hx_lt_γn hx_lt_n
  have hx_le : x ≤ γ * (n : ℝ) := hx_lt_γn.le
  have hy_le : y ≤ γ * (n : ℝ) := min_le_left _ _
  have hlt := hmono hx_mem hy_mem hxy
  rw [telTransform_eq_ite hn γ x, telTransform_eq_ite hn γ y] at hlt
  simp only [hx_le, hy_le, ↓reduceIte] at hlt
  have hsum : (n : ℝ) < x + y := by dsimp [x] at *; linarith
  have hdiv : 1 < (x + y) / (n : ℝ) := (one_lt_div hn_pos).mpr hsum
  have hdiff : y * (1 - y / (n : ℝ)) - x * (1 - x / (n : ℝ)) =
      (y - x) * (1 - (x + y) / (n : ℝ)) := by ring
  have hneg : (y - x) * (1 - (x + y) / (n : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr hdiv)
  linarith

/-- For `0 < n` and `γ ≤ 1 / 2`, `telTransform n γ` is a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem bijOn_telTransform_Ici {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≤ 1 / 2) :
    Set.BijOn (telTransform n γ) (Set.Ici 0) (Set.Ici 0) := by
  refine ⟨?_, (strictMonoOn_telTransform hn hγ).injOn, ?_⟩
  · intro ℓ hℓ
    exact telTransform_nonneg (by linarith) hℓ
  · intro y hy
    rw [Set.mem_Ici] at hy
    have hcont : Continuous (telTransform n γ) := by
      unfold telTransform
      fun_prop
    have h0 : telTransform n γ 0 = 0 := telTransform_zero_right n γ
    have hB_nonneg : 0 ≤ 2 * y := by linarith
    have hB : y ≤ telTransform n γ (2 * y) := by
      rw [telTransform_def]
      have hmax : 1 - γ ≤ max (1 - (2 * y) / (n : ℝ)) (1 - γ) := le_max_right _ _
      calc y = (2 * y) * (1 / 2) := by ring
        _ ≤ (2 * y) * (1 - γ) := mul_le_mul_of_nonneg_left (by linarith) hB_nonneg
        _ ≤ (2 * y) * max (1 - (2 * y) / (n : ℝ)) (1 - γ) :=
          mul_le_mul_of_nonneg_left hmax hB_nonneg
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hB_nonneg hcont.continuousOn
      ⟨by linarith, hB⟩
    exact ⟨x, hx_mem.1, hx_eq⟩

/-- For `0 < n` and `0 ≤ γ`, the TEL log-likelihood ratio never exceeds the uncalibrated
empirical likelihood Wilks statistic `empLikWilksStat`. -/
theorem telLogLikRatio_le_empLikWilksStat {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (w : Fin n → ℝ) :
    telLogLikRatio γ w ≤ empLikWilksStat w :=
  telTransform_le_self hn hγ (empLikWilksStat_nonneg w)

/-- For `0 < n` and `0 ≤ γ`, the TAEL log-likelihood ratio never exceeds the AEL
log-likelihood ratio. -/
theorem taelLogLikRatio_le_aelLogLikRatio {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (a : ℝ) (w : Fin n → ℝ) :
    taelLogLikRatio a γ w ≤ aelLogLikRatio a w :=
  telTransform_le_self hn hγ (aelLogLikRatio_nonneg a w)

/-- Borel measurability of the TEL log-likelihood ratio `telLogLikRatio γ : (Fin n → ℝ) → ℝ`. -/
theorem measurable_telLogLikRatio {n : ℕ} (γ : ℝ) :
    Measurable (telLogLikRatio γ : (Fin n → ℝ) → ℝ) := by
  have hcont : Continuous (telTransform n γ) := by
    unfold telTransform
    fun_prop
  exact hcont.measurable.comp measurable_empLikWilksStat

/-- Borel measurability of the TAEL log-likelihood ratio `taelLogLikRatio a γ : (Fin n → ℝ) → ℝ`. -/
theorem measurable_taelLogLikRatio {n : ℕ} (a γ : ℝ) :
    Measurable (taelLogLikRatio a γ : (Fin n → ℝ) → ℝ) := by
  have hcont : Continuous (telTransform n γ) := by
    unfold telTransform
    fun_prop
  exact hcont.measurable.comp (measurable_aelLogLikRatio a)

end PaperLib.ProbabilityTheory
