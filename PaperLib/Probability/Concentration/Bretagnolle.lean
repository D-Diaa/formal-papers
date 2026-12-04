module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Cdf

/-!
# Bretagnolle's Heterogeneous Dvoretzky–Kiefer–Wolfowitz Reduction

Bretagnolle's convex-ordering comparison for empirical distribution functions of independent,
non-identically distributed real random variables and the Shorack–Wellner reduction of
heterogeneous one-sided Dvoretzky–Kiefer–Wolfowitz (DKW) tail bounds to the uniform case
(Bretagnolle 1980; Shorack & Wellner 1986, Chapter 25, Section 25.1).

## Main declarations

- `ProbabilityTheory.empiricalExcessSup`, `ProbabilityTheory.uniformExcessSup`: one-sided empirical
  and uniform excess suprema, finite-maximum evaluation, bounds, measurability, quantile bound.
- `ProbabilityTheory.integral_posPart_empiricalExcessSup_pair_avg_sub`,
  `ProbabilityTheory.integral_posPart_empiricalExcessSup_pair_avg`: two-point averaging identity
  and inequality.
- `ProbabilityTheory.integral_posPart_empiricalExcessSup_le_iid`,
  `ProbabilityTheory.integral_posPart_empiricalExcessSup_le_uniform`,
  `ProbabilityTheory.integral_posPart_sq_empiricalExcessSup_le_uniform`: Bretagnolle's convex
  ordering, uniform comparison, and quadratic-truncation comparison.
- `ProbabilityTheory.bretagnolle_of_one_sided_dkw`: heterogeneous one-sided DKW reduction with
  multiplicative factor `Real.exp 1`.
- `ProbabilityTheory.exists_hetero_exceeding_dkw_without_e`: `N = 3` sharpness witness exceeding
  `exp (-2 * lam ^ 2)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Empirical and Uniform Excess Suprema -/

/-- The one-sided empirical excess supremum of a sample `x : Fin N → ℝ` over a baseline function
`Fbar : ℝ → ℝ`, defined as
`sup_{t ∈ ℝ} (N⁻¹ * ∑ i, 1_{x i ≤ t} - Fbar t)`. -/
def empiricalExcessSup {N : ℕ} (Fbar : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦
    (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - Fbar t)

/-- Unfolding identity for `ProbabilityTheory.empiricalExcessSup`. -/
theorem empiricalExcessSup_def {N : ℕ} (Fbar : ℝ → ℝ) (x : Fin N → ℝ) :
    empiricalExcessSup Fbar x =
      sSup (Set.range fun t : ℝ ↦
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - Fbar t) := by
  rfl

/-- The one-sided uniform empirical excess supremum of `x : Fin N → ℝ` over `[0, 1]`, defined as
`sup_{t ∈ [0, 1]} (N⁻¹ * ∑ i, 1_{x i ≤ t} - t)`. -/
def uniformExcessSup {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦
    (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - t) ''
      Set.Icc (0 : ℝ) 1)

/-- Unfolding identity for `ProbabilityTheory.uniformExcessSup`. -/
theorem uniformExcessSup_def {N : ℕ} (x : Fin N → ℝ) :
    uniformExcessSup x =
      sSup ((fun t : ℝ ↦
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - t) ''
          Set.Icc (0 : ℝ) 1) := by
  rfl

private lemma ind_le_one (t u : ℝ) : (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) u ≤ 1 := by
  by_cases h : u ∈ Set.Iic t <;> simp [h]

private lemma ind_nonneg (t u : ℝ) : 0 ≤ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) u := by
  by_cases h : u ∈ Set.Iic t <;> simp [h]

private lemma inv_sum_ind_le_one {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum : ∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ (N : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ ind_le_one t (x i)).trans_eq (by simp)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
      (inv_mul_cancel₀ hNpos.ne')

private lemma bddAbove_empiricalExcess {N : ℕ} {Fbar : ℝ → ℝ} (h0 : ∀ t, 0 ≤ Fbar t)
    (x : Fin N → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦
      (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - Fbar t) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; linarith [inv_sum_ind_le_one x t, h0 t]⟩

/-- For a nonnegative baseline function `Fbar`, the empirical excess supremum is at most `1`. -/
theorem empiricalExcessSup_le_one {N : ℕ} {Fbar : ℝ → ℝ} (h0 : ∀ t, 0 ≤ Fbar t) (x : Fin N → ℝ) :
    empiricalExcessSup Fbar x ≤ 1 := by
  rw [empiricalExcessSup_def]
  exact csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨t, rfl⟩; linarith [inv_sum_ind_le_one x t, h0 t])

/-- If `Fbar` is nonnegative and vanishes at `-∞`, the empirical excess supremum is nonnegative. -/
theorem empiricalExcessSup_nonneg {N : ℕ} {Fbar : ℝ → ℝ} (h0 : ∀ t, 0 ≤ Fbar t)
    (hbot : Tendsto Fbar atBot (𝓝 0)) (x : Fin N → ℝ) :
    0 ≤ empiricalExcessSup Fbar x := by
  rw [empiricalExcessSup_def]; by_contra hlt; push Not at hlt
  set S := sSup (Set.range fun t : ℝ ↦
    (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - Fbar t)
  rcases eventually_atBot.mp (hbot.eventually (Iio_mem_nhds (by linarith : 0 < -S))) with ⟨T, hT⟩
  have hle := le_csSup (bddAbove_empiricalExcess h0 x) ⟨T, rfl⟩
  have hnn : 0 ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic T).indicator (fun _ ↦ (1 : ℝ)) (x i)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ind_nonneg T (x i))
  linarith [hT T le_rfl]

/-- If `Fbar` is monotone, nonnegative, and vanishes at `-∞`, then for `0 < N` the supremum over
`t ∈ ℝ` in `empiricalExcessSup Fbar x` is attained either at `0` (as `t → -∞`) or at one of the
sample points `x i`. -/
theorem empiricalExcessSup_eq_max_sup' {N : ℕ} (hN : 0 < N) {Fbar : ℝ → ℝ}
    (hmono : Monotone Fbar) (h0 : ∀ t, 0 ≤ Fbar t) (hbot : Tendsto Fbar atBot (𝓝 0))
    (x : Fin N → ℝ) :
    empiricalExcessSup Fbar x =
      max 0 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i : Fin N ↦
        (N : ℝ)⁻¹ * (∑ j : Fin N, (Set.Iic (x i)).indicator (fun _ ↦ (1 : ℝ)) (x j)) -
          Fbar (x i)) := by
  classical
  set hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  set f : ℝ → ℝ := fun t ↦
    (N : ℝ)⁻¹ * (∑ j : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x j)) - Fbar t
  refine le_antisymm ?_ (max_le (empiricalExcessSup_nonneg h0 hbot x) (Finset.sup'_le hne _
    fun i _ ↦ by
      rw [empiricalExcessSup_def]; exact le_csSup (bddAbove_empiricalExcess h0 x) ⟨x i, rfl⟩))
  rw [empiricalExcessSup_def]
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨t, rfl⟩
  set S := Finset.univ.filter fun j : Fin N ↦ x j ≤ t
  by_cases hS : S.Nonempty
  · obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S x hS
    have hxit : x i ≤ t := (Finset.mem_filter.mp hiS).2
    have hsum_eq : ∑ j : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x j) =
        ∑ j : Fin N, (Set.Iic (x i)).indicator (fun _ ↦ (1 : ℝ)) (x j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hiff : x j ≤ t ↔ x j ≤ x i :=
          ⟨fun h ↦ himax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩), fun h ↦ h.trans hxit⟩
        simp only [Set.indicator, Set.mem_Iic, hiff]
    have hft : f t ≤ f (x i) := by dsimp only [f]; rw [hsum_eq]; linarith [hmono hxit]
    exact hft.trans
      ((Finset.le_sup' (fun k ↦ f (x k)) (Finset.mem_univ i)).trans (le_max_right _ _))
  · have hsum0 : ∑ j : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have : ¬ (x j ≤ t) := fun hj ↦ hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        simp [Set.indicator, this]
    exact (show f t ≤ 0 by dsimp only [f]; rw [hsum0, mul_zero, zero_sub]; linarith [h0 t]).trans
      (le_max_left _ _)

/-- `empiricalExcessSup Fbar` is Borel measurable whenever `Fbar` is monotone, nonnegative, and
vanishes at `-∞`. -/
theorem measurable_empiricalExcessSup {N : ℕ} {Fbar : ℝ → ℝ} (hmono : Monotone Fbar)
    (h0 : ∀ t, 0 ≤ Fbar t) (hbot : Tendsto Fbar atBot (𝓝 0)) :
    Measurable (empiricalExcessSup (N := N) Fbar) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show empiricalExcessSup (N := 0) Fbar = fun _ ↦ empiricalExcessSup Fbar Fin.elim0 from
      funext fun x ↦ by congr 1; exact Subsingleton.elim _ _]
    exact measurable_const
  · rw [funext (empiricalExcessSup_eq_max_sup' hN hmono h0 hbot)]
    refine measurable_const.max ?_
    rw [show (fun x : Fin N → ℝ ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i : Fin N ↦
          (N : ℝ)⁻¹ * (∑ j : Fin N, (Set.Iic (x i)).indicator (fun _ ↦ (1 : ℝ)) (x j)) -
            Fbar (x i)) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun (i : Fin N) (x : Fin N → ℝ) ↦
          (N : ℝ)⁻¹ * (∑ j : Fin N, (Set.Iic (x i)).indicator (fun _ ↦ (1 : ℝ)) (x j)) -
            Fbar (x i) by ext x; simp [Finset.sup'_apply]]
    refine Finset.measurable_sup' (ι := Fin N) (α := ℝ) (δ := Fin N → ℝ)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i _ ↦
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)).sub
        (hmono.measurable.comp (measurable_pi_apply i))
    rw [show (fun x : Fin N → ℝ ↦ (Set.Iic (x i)).indicator (fun _ ↦ (1 : ℝ)) (x j)) =
        Set.indicator {x : Fin N → ℝ | x j ≤ x i} (fun _ ↦ (1 : ℝ)) by
      ext x; by_cases h : x j ≤ x i <;> simp [Set.indicator, h]]
    exact measurable_const.indicator
      (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))

/-- Antitonicity of `empiricalExcessSup` in the baseline function `Fbar`. -/
theorem empiricalExcessSup_anti {N : ℕ} {F₁ F₂ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ F₁ t)
    (hle : ∀ t, F₁ t ≤ F₂ t) (x : Fin N → ℝ) :
    empiricalExcessSup F₂ x ≤ empiricalExcessSup F₁ x := by
  rw [empiricalExcessSup_def, empiricalExcessSup_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
    le_trans (by linarith [ht, hle t]) (le_csSup (bddAbove_empiricalExcess h0 x) ⟨t, rfl⟩)

/-- Unconditional identification of `uniformExcessSup` with `empiricalExcessSup` for the uniform
distribution function `t ↦ max 0 (min t 1)`. -/
theorem uniformExcessSup_eq_empiricalExcessSup {N : ℕ} (x : Fin N → ℝ) :
    uniformExcessSup x = empiricalExcessSup (fun t : ℝ ↦ max 0 (min t 1)) x := by
  set F : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  set g : ℝ → ℝ := fun t ↦
    (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - t
  have hbdd_g : BddAbove (g '' Set.Icc (0 : ℝ) 1) :=
    ⟨1, by rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩; dsimp only [g]; linarith [inv_sum_ind_le_one x t]⟩
  have hg0_nn : 0 ≤ g 0 := by
    dsimp only [g]; rw [sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ ↦ ind_nonneg 0 (x i))
  have hg0_le : g 0 ≤ sSup (g '' Set.Icc (0 : ℝ) 1) :=
    le_csSup hbdd_g ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [uniformExcessSup_def, empiricalExcessSup_def]
  refine le_antisymm (csSup_le ⟨g 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_)
    (csSup_le (Set.range_nonempty _) ?_)
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hFt : F t = t := by dsimp only [F]; rw [min_eq_left ht1, max_eq_right ht0]
    exact le_csSup (bddAbove_empiricalExcess (fun _ ↦ le_max_left _ _) x)
      ⟨t, by dsimp only [g]; rw [hFt]⟩
  · rintro _ ⟨t, rfl⟩; dsimp only
    by_cases ht0 : t < 0
    · have hsum : ∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤
          ∑ i : Fin N, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
        Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : x i ≤ t
          · simp [Set.indicator, hi, hi.trans ht0.le]
          · rw [Set.indicator_of_notMem hi]; exact ind_nonneg 0 (x i)
      have hle : (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) -
          F t ≤ g 0 := by
        dsimp only [F, g]; rw [max_eq_left ((min_le_left t 1).trans ht0.le), sub_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
      exact hle.trans hg0_le
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · have hFt : F t = t := by dsimp only [F]; rw [min_eq_left ht1, max_eq_right ht0]
        exact le_csSup hbdd_g ⟨t, ⟨ht0, ht1⟩, by dsimp only [g]; rw [hFt]⟩
      · push Not at ht1
        have hFt : F t = 1 := by
          dsimp only [F]; rw [min_eq_right ht1.le, max_eq_right zero_le_one]
        exact (show _ ≤ (0 : ℝ) by rw [hFt]; linarith [inv_sum_ind_le_one x t]).trans
          (hg0_nn.trans hg0_le)

private lemma uniformCdf_tendsto_atBot :
    Tendsto (fun t : ℝ ↦ max (0 : ℝ) (min t 1)) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (max_eq_left ((min_le_left t 1).trans ht)).symm

/-- `uniformExcessSup x` is always nonnegative. -/
theorem uniformExcessSup_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ uniformExcessSup x :=
  uniformExcessSup_eq_empiricalExcessSup x ▸
    empiricalExcessSup_nonneg (fun _ ↦ le_max_left _ _) uniformCdf_tendsto_atBot x

/-- `uniformExcessSup x` is always at most `1`. -/
theorem uniformExcessSup_le_one {N : ℕ} (x : Fin N → ℝ) : uniformExcessSup x ≤ 1 :=
  uniformExcessSup_eq_empiricalExcessSup x ▸
    empiricalExcessSup_le_one (fun _ ↦ le_max_left _ _) x

/-- `uniformExcessSup` is Borel measurable on `Fin N → ℝ`. -/
theorem measurable_uniformExcessSup {N : ℕ} : Measurable (uniformExcessSup (N := N)) := by
  rw [funext (uniformExcessSup_eq_empiricalExcessSup (N := N))]
  exact measurable_empiricalExcessSup (fun _ _ h ↦ max_le_max_left 0 (min_le_min_right 1 h))
    (fun _ ↦ le_max_left _ _) uniformCdf_tendsto_atBot

/-- Quantile comparison: pushing uniform coordinates `u i ∈ (0, 1)` through the quantile function
of a measure `P` on `ℝ` does not increase the empirical excess supremum. -/
theorem empiricalExcessSup_quantile_le_uniformExcessSup {N : ℕ} (P : Measure ℝ)
    {u : Fin N → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    empiricalExcessSup (cdf P) (fun i ↦ P.quantile (u i)) ≤ uniformExcessSup u := by
  rw [empiricalExcessSup_def, uniformExcessSup_def]
  have hbdd : BddAbove ((fun s : ℝ ↦
      (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)) - s) ''
        Set.Icc (0 : ℝ) 1) :=
    ⟨1, by rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩; linarith [inv_sum_ind_le_one u s]⟩
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨t, rfl⟩; dsimp only
  have hsum : ∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (P.quantile (u i)) =
      ∑ i : Fin N, (Set.Iic (cdf P t)).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Set.indicator, Set.mem_Iic, P.quantile_le_iff (hu i).1 (hu i).2]
  rw [hsum]
  exact le_csSup hbdd ⟨cdf P t, ⟨cdf_nonneg P t, cdf_le_one P t⟩, rfl⟩

/-! ### 2. Bretagnolle's Two-Point Averaging Lemma -/

private lemma isUpperSet_measurableSet {s : Set ℝ} (hs : IsUpperSet s) : MeasurableSet s := by
  by_cases hne : s.Nonempty
  · by_cases hbdd : BddBelow s
    · by_cases hm : sInf s ∈ s
      · convert measurableSet_Ici (a := sInf s)
        exact Set.ext fun x ↦ ⟨fun hx ↦ csInf_le hbdd hx, fun hx ↦ hs hx hm⟩
      · convert measurableSet_Ioi (a := sInf s)
        refine Set.ext fun x ↦
          ⟨fun hx ↦ lt_of_le_of_ne (csInf_le hbdd hx) (fun h ↦ hm (h ▸ hx)), fun hx ↦ ?_⟩
        obtain ⟨y, hys, hyx⟩ := (csInf_lt_iff hbdd hne).mp hx
        exact hs hyx.le hys
    · convert MeasurableSet.univ
      refine Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_contra hx; refine hbdd ⟨x, fun y hy ↦ ?_⟩
      by_contra hlt; push Not at hlt; exact hx (hs hlt.le hy)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty

private def pairSup (g : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦
    g t + c * ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.1 +
      (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.2))

private def pairUpperSet (g : ℝ → ℝ) (c lam : ℝ) : Set ℝ :=
  {u : ℝ | ∀ t : ℝ, lam - c < g t → t < u}

private lemma measurableSet_pairUpperSet (g : ℝ → ℝ) (c lam : ℝ) :
    MeasurableSet (pairUpperSet g c lam) :=
  isUpperSet_measurableSet fun _ _ huv hu t ht ↦ lt_of_lt_of_le (hu t ht) huv

private lemma pairUpperSet_mono (g : ℝ → ℝ) (c : ℝ) : Monotone (pairUpperSet g c) :=
  fun _ _ hab _ hu t ht ↦ hu t (lt_of_le_of_lt (sub_le_sub_right hab c) ht)

private lemma bddAbove_pairSup {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 ≤ c)
    (p : ℝ × ℝ) :
    BddAbove (Set.range fun t : ℝ ↦
      g t + c * ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.1 +
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.2)) :=
  ⟨sSup (Set.range g) + 2 * c, by
    rintro _ ⟨t, rfl⟩; nlinarith [le_csSup hg ⟨t, rfl⟩, ind_le_one t p.1, ind_le_one t p.2]⟩

private lemma sSup_le_pairSup {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 ≤ c)
    (p : ℝ × ℝ) : sSup (Set.range g) ≤ pairSup g c p :=
  csSup_le (Set.range_nonempty g) fun _ ⟨t, ht⟩ ↦
    le_trans (by nlinarith [ht, ind_nonneg t p.1, ind_nonneg t p.2])
      (le_csSup (bddAbove_pairSup hg hc p) ⟨t, rfl⟩)

private lemma pairSup_le_add {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 ≤ c)
    (p : ℝ × ℝ) : pairSup g c p ≤ sSup (Set.range g) + 2 * c :=
  csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ by
    nlinarith [ht, le_csSup hg ⟨t, rfl⟩, ind_le_one t p.1, ind_le_one t p.2]

private lemma pairSup_le_iff {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 < c)
    {lam : ℝ} (hlam : sSup (Set.range g) ≤ lam) (p : ℝ × ℝ) :
    pairSup g c p ≤ lam ↔
      p.1 ∈ pairUpperSet g c lam ∧ p.2 ∈ pairUpperSet g c lam ∧
        (p.1 ∈ pairUpperSet g c (lam - c) ∨ p.2 ∈ pairUpperSet g c (lam - c)) := by
  have hall : pairSup g c p ≤ lam ↔
      ∀ t : ℝ, g t + c * ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.1 +
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.2) ≤ lam :=
    ⟨fun h t ↦ (le_csSup (bddAbove_pairSup hg hc.le p) ⟨t, rfl⟩).trans h,
      fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)⟩
  rw [hall]; constructor
  · intro h; refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · by_contra hle; push Not at hle
      have hpt := h t; simp [hle] at hpt; nlinarith [ind_nonneg t p.2]
    · by_contra hle; push Not at hle
      have hpt := h t; simp [hle] at hpt; nlinarith [ind_nonneg t p.1]
    · rcases le_total p.1 p.2 with h12 | h21
      · right; intro t ht; by_contra hle; push Not at hle
        have hpt := h t; simp [hle, h12.trans hle] at hpt; linarith
      · left; intro t ht; by_contra hle; push Not at hle
        have hpt := h t; simp [hle, h21.trans hle] at hpt; linarith
  · rintro ⟨hp1, hp2, hp12⟩ t
    by_cases h1 : p.1 ≤ t <;> by_cases h2 : p.2 ≤ t
    · have : g t ≤ lam - 2 * c := by
        by_contra hlt; push Not at hlt
        rcases hp12 with h' | h'
        · exact not_lt_of_ge h1 (h' t (by linarith))
        · exact not_lt_of_ge h2 (h' t (by linarith))
      simp [h1, h2]; linarith
    · have : g t ≤ lam - c := by by_contra hlt; push Not at hlt; exact not_lt_of_ge h1 (hp1 t hlt)
      simp [h1, h2]; linarith
    · have : g t ≤ lam - c := by by_contra hlt; push Not at hlt; exact not_lt_of_ge h2 (hp2 t hlt)
      simp [h1, h2]; linarith
    · simp [h1, h2]; linarith [le_csSup hg ⟨t, rfl⟩]

private lemma setOf_pairSup_le_eq {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 < c)
    {lam : ℝ} (hlam : sSup (Set.range g) ≤ lam) :
    {p : ℝ × ℝ | pairSup g c p ≤ lam} =
      (pairUpperSet g c lam ×ˢ pairUpperSet g c lam) \
        ((pairUpperSet g c lam \ pairUpperSet g c (lam - c)) ×ˢ
          (pairUpperSet g c lam \ pairUpperSet g c (lam - c))) := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, pairSup_le_iff hg hc hlam, Set.mem_sdiff, Set.mem_prod]; tauto

private lemma measurable_pairSup {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 < c) :
    Measurable (pairSup g c) := by
  refine measurable_of_Iic fun lam ↦ ?_
  change MeasurableSet {p : ℝ × ℝ | pairSup g c p ≤ lam}
  by_cases hlam : sSup (Set.range g) ≤ lam
  · rw [setOf_pairSup_le_eq hg hc hlam]
    have h1 := measurableSet_pairUpperSet g c lam
    have h2 := measurableSet_pairUpperSet g c (lam - c)
    exact (h1.prod h1).diff ((h1.diff h2).prod (h1.diff h2))
  · push Not at hlam
    rw [show {p : ℝ × ℝ | pairSup g c p ≤ lam} = ∅ by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hlam (sSup_le_pairSup hg hc.le p)]
    exact MeasurableSet.empty

private lemma isProbabilityMeasure_half_add (Q₁ Q₂ : Measure ℝ)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂) :=
  ⟨by simp [add_apply, smul_apply, -one_div, ENNReal.add_halves]⟩

private lemma pairSup_tail_diff {g : ℝ → ℝ} (hg : BddAbove (Set.range g)) {c : ℝ} (hc : 0 < c)
    (Q₁ Q₂ : Measure ℝ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {lam : ℝ} (hlam : sSup (Set.range g) ≤ lam) :
    let Qbar : Measure ℝ := (1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂
    let f : ℝ → ℝ := fun r ↦ Q₁.real (pairUpperSet g c r) - Q₂.real (pairUpperSet g c r)
    (Qbar.prod Qbar).real {p | lam < pairSup g c p} -
      (Q₁.prod Q₂).real {p | lam < pairSup g c p} =
      (1 / 4 : ℝ) * (f (lam - c) ^ 2 - 2 * f lam * f (lam - c)) := by
  intro Qbar f
  have : IsProbabilityMeasure Qbar := isProbabilityMeasure_half_add Q₁ Q₂
  have hA := measurableSet_pairUpperSet g c lam
  have hB := measurableSet_pairUpperSet g c (lam - c)
  have hBA : pairUpperSet g c (lam - c) ⊆ pairUpperSet g c lam :=
    pairUpperSet_mono g c (by linarith)
  have hSmeas : MeasurableSet {p : ℝ × ℝ | pairSup g c p ≤ lam} :=
    measurable_pairSup hg hc measurableSet_Iic
  have hprod_eval : ∀ (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂],
      (P₁.prod P₂).real {p | pairSup g c p ≤ lam} =
        P₁.real (pairUpperSet g c lam) * P₂.real (pairUpperSet g c lam) -
          (P₁.real (pairUpperSet g c lam) - P₁.real (pairUpperSet g c (lam - c))) *
            (P₂.real (pairUpperSet g c lam) - P₂.real (pairUpperSet g c (lam - c))) := by
    intro P₁ P₂ _ _
    rw [setOf_pairSup_le_eq hg hc hlam, measureReal_sdiff (μ := P₁.prod P₂)
        (Set.prod_mono Set.sdiff_subset Set.sdiff_subset) ((hA.diff hB).prod (hA.diff hB))]
    have hpr : ∀ s t : Set ℝ, (P₁.prod P₂).real (s ×ˢ t) = P₁.real s * P₂.real t :=
      fun _ _ ↦ by simp [Measure.real, Measure.prod_prod]
    rw [hpr, hpr, measureReal_sdiff (μ := P₁) hBA hB, measureReal_sdiff (μ := P₂) hBA hB]
  have hQbar_real : ∀ s : Set ℝ, Qbar.real s = (Q₁.real s + Q₂.real s) / 2 := fun s ↦ by
    simp only [Qbar, Measure.real, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top Q₁ s))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top Q₂ s)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]; ring
  rw [show {p : ℝ × ℝ | lam < pairSup g c p} = {p : ℝ × ℝ | pairSup g c p ≤ lam}ᶜ by
      ext p; simp [not_le],
    probReal_compl_eq_one_sub hSmeas, probReal_compl_eq_one_sub hSmeas,
    hprod_eval Qbar Qbar, hprod_eval Q₁ Q₂,
    hQbar_real (pairUpperSet g c lam), hQbar_real (pairUpperSet g c (lam - c))]
  dsimp only [f]; ring

private lemma integral_posPart_pairSup_eq_setIntegral {g : ℝ → ℝ} (hg : BddAbove (Set.range g))
    {c : ℝ} (hc : 0 < c) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (a : ℝ) :
    ∫ p, max 0 (pairSup g c p - a) ∂μ =
      ∫ lam in Set.Ioc a (max a (sSup (Set.range g)) + 2 * c),
        μ.real {p | lam < pairSup g c p} := by
  set lam₀ := sSup (Set.range g); set a' := max a lam₀; set M := a' + 2 * c - a
  have hM0 : 0 ≤ M := by linarith [le_max_left a lam₀]
  have hbound : ∀ p, ‖max 0 (pairSup g c p - a)‖ ≤ M := fun p ↦ by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hM0 (by linarith [pairSup_le_add hg hc.le p, le_max_right a lam₀])
  have hint : Integrable (fun p ↦ max 0 (pairSup g c p - a)) μ :=
    Integrable.of_bound
      (measurable_const.max ((measurable_pairSup hg hc).sub measurable_const)).aestronglyMeasurable
      M (ae_of_all μ hbound)
  have hcongr : ∫ t in Set.Ioc (0 : ℝ) M, μ.real {p | t < max 0 (pairSup g c p - a)} =
      ∫ t in Set.Ioc (0 : ℝ) M, μ.real {p | a + t < pairSup g c p} :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      congr 1; ext p; simp only [Set.mem_ofPred_eq, lt_max_iff]
      exact ⟨fun h ↦ by rcases h with h | h <;> linarith [ht.1], fun h ↦ Or.inr (by linarith)⟩
  rw [hint.integral_eq_integral_meas_lt (ae_of_all μ fun _ ↦ le_max_left _ _),
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Set.Ioc_subset_Ioi_self (ae_of_all _ fun t ht ↦ by
        have htM : M < t := by by_contra hle; push Not at hle; exact ht.2 ⟨ht.1, hle⟩
        rw [show {p : ℝ × ℝ | t < max 0 (pairSup g c p - a)} = ∅ by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          have hb := hbound p; rw [Real.norm_of_nonneg (le_max_left _ _)] at hb; linarith,
          measureReal_empty]),
    hcongr, ← intervalIntegral.integral_of_le hM0,
    intervalIntegral.integral_comp_add_left (fun lam ↦ μ.real {p | lam < pairSup g c p}) a,
    add_zero, show a + M = a' + 2 * c by dsimp only [M]; ring,
    intervalIntegral.integral_of_le (by linarith [le_max_left a lam₀])]

private lemma integrableOn_Ioc_of_meas_abs_le {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ r, |h r| ≤ C) (u v : ℝ) : IntegrableOn h (Set.Ioc u v) volume :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs]; exact hb r)

private lemma integral_posPart_pairSup_avg_sub {g : ℝ → ℝ} (hg : BddAbove (Set.range g))
    {c : ℝ} (hc : 0 < c) (Q₁ Q₂ : Measure ℝ)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (a : ℝ) :
    let Qbar : Measure ℝ := (1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂
    let f : ℝ → ℝ := fun r ↦ Q₁.real (pairUpperSet g c r) - Q₂.real (pairUpperSet g c r)
    let a' : ℝ := max a (sSup (Set.range g))
    (∫ p, max 0 (pairSup g c p - a) ∂(Qbar.prod Qbar)) -
      (∫ p, max 0 (pairSup g c p - a) ∂(Q₁.prod Q₂)) =
      (1 / 4 : ℝ) * ∫ lam in Set.Ioc a' (a' + c), (f (lam - c) - f lam) ^ 2 := by
  intro Qbar f a'
  have : IsProbabilityMeasure Qbar := isProbabilityMeasure_half_add Q₁ Q₂
  set lam₀ := sSup (Set.range g)
  have hint_tail : ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (u v : ℝ),
      IntegrableOn (fun lam ↦ μ.real {p | lam < pairSup g c p}) (Set.Ioc u v) volume :=
    fun μ _ u v ↦ integrableOn_Ioc_of_meas_abs_le
      (Antitone.measurable fun _ _ hr ↦ measureReal_mono fun _ hp ↦ lt_of_le_of_lt hr hp)
      (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) u v
  have hdiff_int : ∀ u v : ℝ,
      IntegrableOn (fun lam ↦ (Qbar.prod Qbar).real {p | lam < pairSup g c p} -
        (Q₁.prod Q₂).real {p | lam < pairSup g c p}) (Set.Ioc u v) volume :=
    fun u v ↦ (hint_tail (Qbar.prod Qbar) u v).sub (hint_tail (Q₁.prod Q₂) u v)
  have hf_meas : Measurable f :=
    (Monotone.measurable fun _ _ h ↦ measureReal_mono (pairUpperSet_mono g c h)).sub
      (Monotone.measurable fun _ _ h ↦ measureReal_mono (pairUpperSet_mono g c h))
  have hf_bdd : ∀ r, |f r| ≤ 1 := fun r ↦ abs_le.mpr
    ⟨by linarith [measureReal_nonneg (μ := Q₁) (s := pairUpperSet g c r),
        measureReal_le_one (μ := Q₂) (s := pairUpperSet g c r)],
     by linarith [measureReal_le_one (μ := Q₁) (s := pairUpperSet g c r),
        measureReal_nonneg (μ := Q₂) (s := pairUpperSet g c r)]⟩
  have hf_sq_int : ∀ u v, IntegrableOn (fun r ↦ f r ^ 2) (Set.Ioc u v) volume := fun u v ↦
    integrableOn_Ioc_of_meas_abs_le (C := 1) (hf_meas.pow_const 2) (fun r ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (f r), hf_bdd r]) u v
  have hint_h : ∀ u v, IntegrableOn (fun r ↦ f (r - c) ^ 2 - 2 * f r * f (r - c))
      (Set.Ioc u v) volume := fun u v ↦
    integrableOn_Ioc_of_meas_abs_le (h := fun r ↦ f (r - c) ^ 2 - 2 * f r * f (r - c)) (C := 3)
      (((hf_meas.comp (measurable_id.sub measurable_const)).pow_const 2).sub
        ((measurable_const.mul hf_meas).mul (hf_meas.comp (measurable_id.sub measurable_const))))
      (fun r ↦ by
        have h1 := abs_le.mp (hf_bdd r); have h2 := abs_le.mp (hf_bdd (r - c))
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩) u v
  rw [integral_posPart_pairSup_eq_setIntegral hg hc (Qbar.prod Qbar) a,
    integral_posPart_pairSup_eq_setIntegral hg hc (Q₁.prod Q₂) a,
    ← integral_sub (hint_tail (Qbar.prod Qbar) a (a' + 2 * c))
      (hint_tail (Q₁.prod Q₂) a (a' + 2 * c)),
    ← Set.Ioc_union_Ioc_eq_Ioc (le_max_left a lam₀) (by linarith),
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hdiff_int a a') (hdiff_int a' (a' + 2 * c))]
  have hzero : ∫ lam in Set.Ioc a a', ((Qbar.prod Qbar).real {p | lam < pairSup g c p} -
      (Q₁.prod Q₂).real {p | lam < pairSup g c p}) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun lam hlam ↦ ?_
    have hlt : lam < lam₀ := by
      rcases max_cases a lam₀ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hlam.1, hlam.2]
    rw [show {p : ℝ × ℝ | lam < pairSup g c p} = Set.univ by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le hlt (sSup_le_pairSup hg hc.le p), probReal_univ, probReal_univ, sub_self]
  rw [hzero, zero_add,
    setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦
      pairSup_tail_diff hg hc Q₁ Q₂ ((le_max_right a lam₀).trans hlam.1.le),
    integral_const_mul]
  congr 1
  rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : a' ≤ a' + c) (by linarith),
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_h a' (a' + c)) (hint_h (a' + c) (a' + 2 * c))]
  have htail : ∫ lam in Set.Ioc (a' + c) (a' + 2 * c),
      (f (lam - c) ^ 2 - 2 * f lam * f (lam - c)) =
      ∫ lam in Set.Ioc (a' + c) (a' + 2 * c), f (lam - c) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦ by
      have hu : pairUpperSet g c lam = Set.univ := Set.ext fun _ ↦
        ⟨fun _ ↦ trivial, fun _ t ht ↦ by
          linarith [le_csSup hg ⟨t, rfl⟩, le_max_right a lam₀, hlam.1]⟩
      have hfl : f lam = 0 := by dsimp only [f]; rw [hu, probReal_univ, probReal_univ, sub_self]
      rw [hfl]; ring
  rw [htail, ← intervalIntegral.integral_of_le (by linarith : a' + c ≤ a' + 2 * c),
    intervalIntegral.integral_comp_sub_right (fun r ↦ f r ^ 2) c,
    show a' + c - c = a' by ring, show a' + 2 * c - c = a' + c by ring,
    intervalIntegral.integral_of_le (by linarith : a' ≤ a' + c),
    ← integral_add (hint_h a' (a' + c)) (hf_sq_int a' (a' + c))]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

private lemma empiricalExcessSup_update_eq_pairSup {N : ℕ} {Fbar : ℝ → ℝ} (y : Fin N → ℝ)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (p : ℝ × ℝ) :
    empiricalExcessSup Fbar (Function.update (Function.update y i₁ p.1) i₂ p.2) =
      pairSup (fun t : ℝ ↦
        (N : ℝ)⁻¹ * (∑ j ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
          (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (y j)) - Fbar t) (N : ℝ)⁻¹ p := by
  classical
  rw [empiricalExcessSup_def]; dsimp only [pairSup]
  congr 1; ext v; simp only [Set.mem_range]; refine exists_congr fun t ↦ ?_
  set x := Function.update (Function.update y i₁ p.1) i₂ p.2
  have hsplit : ∑ j : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x j) =
      (∑ j ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (y j)) +
      (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.1 +
      (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({i₁, i₂} : Finset (Fin N))), Finset.sum_pair hne]
    simp only [x, Function.update_self, Function.update_of_ne hne]
    have hrest : ∑ j ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (x j) =
        ∑ j ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
          (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (y j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have h12 : j ≠ i₁ ∧ j ≠ i₂ := by simpa [not_or] using (Finset.mem_sdiff.mp hj).2
        simp [x, h12.1, h12.2]
    rw [hrest]; ring
  rw [hsplit]; constructor <;> intro h <;> linarith

/-- Bretagnolle's two-point averaging identity: replacing two distinct coordinates with independent
draws from `(1/2) Q₁ + (1/2) Q₂` increases the expectation of `(empiricalExcessSup Fbar - a)_+`
by an explicit nonnegative square integral. -/
theorem integral_posPart_empiricalExcessSup_pair_avg_sub {N : ℕ} (hN : 0 < N)
    {Fbar : ℝ → ℝ} (h0 : ∀ t, 0 ≤ Fbar t) (y : Fin N → ℝ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (Q₁ Q₂ : Measure ℝ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (a : ℝ) :
    let Qbar : Measure ℝ := (1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂
    let g : ℝ → ℝ := fun t ↦
      (N : ℝ)⁻¹ * (∑ j ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (y j)) - Fbar t
    let I₁ : ℝ → Set ℝ := fun lam ↦ {u : ℝ | ∀ t : ℝ, lam - (N : ℝ)⁻¹ < g t → t < u}
    let f : ℝ → ℝ := fun lam ↦ Q₁.real (I₁ lam) - Q₂.real (I₁ lam)
    let a' : ℝ := max a (sSup (Set.range g))
    (∫ p : ℝ × ℝ,
        max 0 (empiricalExcessSup Fbar (Function.update (Function.update y i₁ p.1) i₂ p.2) - a)
      ∂(Qbar.prod Qbar)) -
    (∫ p : ℝ × ℝ,
        max 0 (empiricalExcessSup Fbar (Function.update (Function.update y i₁ p.1) i₂ p.2) - a)
      ∂(Q₁.prod Q₂)) =
      (1 / 4 : ℝ) * ∫ lam in Set.Ioc a' (a' + (N : ℝ)⁻¹), (f (lam - (N : ℝ)⁻¹) - f lam) ^ 2 := by
  classical
  intro Qbar g I₁ f a'
  have hg : BddAbove (Set.range g) := ⟨1, by
    rintro _ ⟨t, rfl⟩
    have hmul := (mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ \ {i₁, i₂}) fun j ↦ ind_nonneg t (y j))
      (inv_nonneg.mpr (Nat.cast_nonneg N))).trans (inv_sum_ind_le_one y t)
    linarith [h0 t]⟩
  simp_rw [empiricalExcessSup_update_eq_pairSup y hne]
  exact integral_posPart_pairSup_avg_sub hg (inv_pos.mpr (Nat.cast_pos.mpr hN)) Q₁ Q₂ a

/-- Bretagnolle's two-point averaging inequality: averaging the marginal laws of any two distinct
coordinates does not decrease the expectation of `(empiricalExcessSup Fbar - a)_+`. -/
theorem integral_posPart_empiricalExcessSup_pair_avg {N : ℕ} (hN : 0 < N)
    {Fbar : ℝ → ℝ} (h0 : ∀ t, 0 ≤ Fbar t) (y : Fin N → ℝ) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (Q₁ Q₂ : Measure ℝ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (a : ℝ) :
    ∫ p : ℝ × ℝ,
        max 0 (empiricalExcessSup Fbar (Function.update (Function.update y i₁ p.1) i₂ p.2) - a)
      ∂(Q₁.prod Q₂) ≤
    ∫ p : ℝ × ℝ,
        max 0 (empiricalExcessSup Fbar (Function.update (Function.update y i₁ p.1) i₂ p.2) - a)
      ∂(((1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂).prod
        ((1 / 2 : ℝ≥0∞) • Q₁ + (1 / 2 : ℝ≥0∞) • Q₂)) := by
  rw [← sub_nonneg, integral_posPart_empiricalExcessSup_pair_avg_sub hN h0 y hne Q₁ Q₂ a]
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)

/-! ### 3. Bretagnolle's Convex-Ordering Theorem -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure t μ f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isProbabilityMeasure_sum_smul {ι : Type*} [Fintype ι] (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (w : ι → ℝ≥0∞) (hw : ∑ j : ι, w j = 1) :
    IsProbabilityMeasure (∑ j : ι, w j • P j) :=
  ⟨by rw [finset_sum_measure_apply]; simp [smul_apply, hw]⟩

private lemma measure_pi_finset_sum_smul {N : ℕ} (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (c : Fin N → Fin N → ℝ≥0∞) (hc : ∀ i, ∑ j, c i j = 1) :
    Measure.pi (fun i ↦ ∑ j : Fin N, c i j • P j) =
      ∑ σ : Fin N → Fin N, (∏ i : Fin N, c i (σ i)) • Measure.pi (fun i ↦ P (σ i)) := by
  have : ∀ i, IsProbabilityMeasure (∑ j : Fin N, c i j • P j) :=
    fun i ↦ isProbabilityMeasure_sum_smul P (c i) (hc i)
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul, Measure.pi_pi]
  calc ∑ σ : Fin N → Fin N, (∏ i : Fin N, c i (σ i)) * (∏ i : Fin N, P (σ i) (s i))
      = ∑ σ : Fin N → Fin N, ∏ i : Fin N, (c i (σ i) * P (σ i) (s i)) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin N, ∑ j : Fin N, c i j * P j (s i) :=
        (Fintype.prod_sum fun i j ↦ c i j * P j (s i)).symm

private lemma integrable_posPart_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ : Measurable Z) (hZ1 : ∀ x, Z x ≤ 1) (a : ℝ) :
    Integrable (fun x ↦ max 0 (Z x - a)) μ :=
  Integrable.of_bound (measurable_const.max (hZ.sub measurable_const)).aestronglyMeasurable
    (max 0 (1 - a)) (ae_of_all μ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le_max_left 0 (by linarith [hZ1 x]))

private lemma integral_pi_avg_pair_le {N : ℕ} (hN : 0 < N) {Fbar : ℝ → ℝ}
    (hmono : Monotone Fbar) (h0 : ∀ t, 0 ≤ Fbar t) (hbot : Tendsto Fbar atBot (𝓝 0))
    (Q : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)] {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (a : ℝ) :
    let Qbar : Measure ℝ := (1 / 2 : ℝ≥0∞) • Q i₁ + (1 / 2 : ℝ≥0∞) • Q i₂
    let Q' : Fin N → Measure ℝ := fun i ↦ if i = i₁ ∨ i = i₂ then Qbar else Q i
    ∫ x, max 0 (empiricalExcessSup Fbar x - a) ∂(Measure.pi Q) ≤
      ∫ x, max 0 (empiricalExcessSup Fbar x - a) ∂(Measure.pi Q') := by
  classical
  intro Qbar Q'
  have : IsProbabilityMeasure Qbar := isProbabilityMeasure_half_add (Q i₁) (Q i₂)
  have : ∀ i, IsProbabilityMeasure (Q' i) := fun i ↦ by
    dsimp only [Q']; split_ifs <;> infer_instance
  let T := {j : Fin N // j ≠ i₁ ∧ j ≠ i₂}
  let e : (Fin N → ℝ) ≃ᵐ (ℝ × ℝ) × (T → ℝ) :=
    { toFun := fun x ↦ ((x i₁, x i₂), fun j ↦ x j.1)
      invFun := fun p j ↦
        if h₁ : j = i₁ then p.1.1 else if h₂ : j = i₂ then p.1.2 else p.2 ⟨j, h₁, h₂⟩
      left_inv := fun x ↦ funext fun j ↦ by dsimp only; split_ifs <;> simp_all
      right_inv := fun ⟨⟨u, v⟩, y⟩ ↦
        Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
          (funext fun ⟨j, h1, h2⟩ ↦ by simp [h1, h2])
      measurable_toFun :=
        ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)).prodMk
          (Measurable.of_eval fun j : T ↦ measurable_pi_apply j.1)
      measurable_invFun := Measurable.of_eval fun j : Fin N ↦ by
        by_cases h₁ : j = i₁
        · subst h₁; convert measurable_fst.comp measurable_fst using 1; ext p; simp
        · by_cases h₂ : j = i₂
          · subst h₂; convert measurable_snd.comp measurable_fst using 1; ext p; simp [h₁]
          · convert (measurable_pi_apply (⟨j, h₁, h₂⟩ : T)).comp measurable_snd using 1
            ext p; simp [h₁, h₂] }
  have hmp : ∀ (P : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)],
      MeasurePreserving e.symm (((P i₁).prod (P i₂)).prod (Measure.pi fun j : T ↦ P j.1))
        (Measure.pi P) := by
    intro P _
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        (s i₁ ×ˢ s i₂) ×ˢ Set.univ.pi (fun j : T ↦ s j.1) := by
      ext ⟨⟨u, v⟩, y⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
      refine ⟨fun h ↦ ⟨⟨by simpa using h i₁, by simpa [hne.symm] using h i₂⟩,
          fun ⟨j, h1, h2⟩ ↦ by simpa [h1, h2] using h j⟩, fun ⟨⟨hu, hv⟩, hy⟩ j ↦ ?_⟩
      by_cases h₁ : j = i₁
      · subst h₁; simpa using hu
      · by_cases h₂ : j = i₂
        · subst h₂; simpa [h₁] using hv
        · simpa [h₁, h₂] using hy ⟨j, h₁, h₂⟩
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
      ← Finset.prod_mul_prod_compl ({i₁, i₂} : Finset (Fin N)) (fun i ↦ P i (s i)),
      Finset.prod_pair hne]
    congr 1
    exact (Finset.prod_subtype (Finset.univ \ {i₁, i₂} : Finset (Fin N))
      (p := fun j : Fin N ↦ j ≠ i₁ ∧ j ≠ i₂) (fun _ ↦ by simp [not_or])
      (fun j ↦ P j (s j))).symm
  set φ : (Fin N → ℝ) → ℝ := fun x ↦ max 0 (empiricalExcessSup Fbar x - a)
  have hD_meas : Measurable (empiricalExcessSup (N := N) Fbar) :=
    measurable_empiricalExcessSup hmono h0 hbot
  have hφ_int : ∀ (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (R : T → Measure ℝ) [∀ j, IsProbabilityMeasure (R j)],
      Integrable (fun q : (ℝ × ℝ) × (T → ℝ) ↦ φ (e.symm q)) ((P₁.prod P₂).prod (Measure.pi R)) :=
    fun P₁ P₂ _ _ R _ ↦ integrable_posPart_sub _ (hD_meas.comp e.symm.measurable)
      (fun _ ↦ empiricalExcessSup_le_one h0 _) a
  have hfub : ∀ (P : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)],
      ∫ x, φ x ∂(Measure.pi P) =
        ∫ y : T → ℝ, (∫ p : ℝ × ℝ, φ (e.symm (p, y)) ∂((P i₁).prod (P i₂)))
          ∂(Measure.pi fun j : T ↦ P j.1) := fun P _ ↦ by
    rw [← (hmp P).integral_comp' (g := φ), integral_prod_symm _ (hφ_int (P i₁) (P i₂) _)]
  rw [hfub Q, hfub Q',
    show (Measure.pi fun j : T ↦ Q' j.1) = Measure.pi fun j : T ↦ Q j.1 by
      congr 1; ext ⟨j, hj1, hj2⟩; simp [Q', hj1, hj2]]
  refine integral_mono (hφ_int (Q i₁) (Q i₂) _).integral_prod_right
    (hφ_int (Q' i₁) (Q' i₂) _).integral_prod_right fun y ↦ ?_
  rw [show Q' i₁ = Qbar by simp [Q'], show Q' i₂ = Qbar by simp [Q']]
  set y₀ : Fin N → ℝ := fun j ↦
    if h₁ : j = i₁ then 0 else if h₂ : j = i₂ then 0 else y ⟨j, h₁, h₂⟩
  have hupd : ∀ p : ℝ × ℝ, e.symm (p, y) = Function.update (Function.update y₀ i₁ p.1) i₂ p.2 :=
    fun p ↦ funext fun j ↦ by
      dsimp only [e, y₀]; by_cases h₁ : j = i₁
      · subst h₁; simp [hne]
      · by_cases h₂ : j = i₂
        · subst h₂; simp [h₁]
        · simp [h₁, h₂]
  simp_rw [φ, hupd]
  exact integral_posPart_empiricalExcessSup_pair_avg hN h0 y₀ hne (Q i₁) (Q i₂) a

private lemma isClosed_and_isCompact_doublyStochastic {N : ℕ} :
    IsClosed (doublyStochastic ℝ (Fin N) : Set (Matrix (Fin N) (Fin N) ℝ)) ∧
      IsCompact (doublyStochastic ℝ (Fin N) : Set (Matrix (Fin N) (Fin N) ℝ)) := by
  have hcont_entry : ∀ i j : Fin N, Continuous (fun W : Matrix (Fin N) (Fin N) ℝ ↦ W i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hK_eq : (doublyStochastic ℝ (Fin N) : Set (Matrix (Fin N) (Fin N) ℝ)) =
      (⋂ i : Fin N, ⋂ j : Fin N, {W : Matrix (Fin N) (Fin N) ℝ | 0 ≤ W i j}) ∩
        ((⋂ i : Fin N, {W : Matrix (Fin N) (Fin N) ℝ | ∑ j : Fin N, W i j = 1}) ∩
         (⋂ j : Fin N, {W : Matrix (Fin N) (Fin N) ℝ | ∑ i : Fin N, W i j = 1})) := by
    ext W
    simp only [SetLike.mem_coe, mem_doublyStochastic, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hnn, hr, hc⟩ ↦ ⟨hnn,
        fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congr_fun hr i,
        fun j ↦ by simpa [Matrix.vecMul, dotProduct] using congr_fun hc j⟩,
      fun ⟨hnn, hr, hc⟩ ↦ ⟨hnn,
        funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using hr i,
        funext fun j ↦ by simpa [Matrix.vecMul, dotProduct] using hc j⟩⟩
  have hcl : IsClosed (doublyStochastic ℝ (Fin N) : Set (Matrix (Fin N) (Fin N) ℝ)) := by
    rw [hK_eq]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hcont_entry i j)).inter
      ((isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const).inter
       (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const))
  refine ⟨hcl,
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl
      fun W hW i _ j _ ↦ ⟨nonneg_of_mem_doublyStochastic hW, le_one_of_mem_doublyStochastic hW⟩⟩

private def avgRowsMatrix {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (i₁ i₂ : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = i₁ ∨ i = i₂ then (W i₁ j + W i₂ j) / 2 else W i j

private lemma avgRowsMatrix_mem_doublyStochastic {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin N)) {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂) :
    avgRowsMatrix W i₁ i₂ ∈ doublyStochastic ℝ (Fin N) := by
  classical
  rw [mem_doublyStochastic]
  refine ⟨fun i j ↦ ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · dsimp only [avgRowsMatrix, Matrix.of_apply]; split_ifs
    · linarith [nonneg_of_mem_doublyStochastic hW (i := i₁) (j := j),
        nonneg_of_mem_doublyStochastic hW (i := i₂) (j := j)]
    · exact nonneg_of_mem_doublyStochastic hW
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, avgRowsMatrix, Matrix.of_apply]
    split_ifs
    · rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_row_of_mem_doublyStochastic hW i₁, sum_row_of_mem_doublyStochastic hW i₂]; norm_num
    · exact sum_row_of_mem_doublyStochastic hW i
  · simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, avgRowsMatrix, Matrix.of_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ ({i₁, i₂} : Finset (Fin N))), Finset.sum_pair hi]
    have hrest : ∑ i ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
        (if i = i₁ ∨ i = i₂ then (W i₁ j + W i₂ j) / 2 else W i j) =
        ∑ i ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)), W i j :=
      Finset.sum_congr rfl fun i hi' ↦ by
        have h12 : ¬ (i = i₁ ∨ i = i₂) := by simpa using (Finset.mem_sdiff.mp hi').2
        simp [h12]
    have hcol := sum_col_of_mem_doublyStochastic hW j
    rw [← Finset.sum_sdiff (Finset.subset_univ ({i₁, i₂} : Finset (Fin N))),
      Finset.sum_pair hi] at hcol
    rw [hrest]; simp only [true_or, or_true, ↓reduceIte]; linarith

private lemma sum_sq_avgRowsMatrix_lt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {i₁ i₂ j₀ : Fin N} (hi : i₁ ≠ i₂) (hne : W i₁ j₀ ≠ W i₂ j₀) :
    ∑ i : Fin N, ∑ j : Fin N, avgRowsMatrix W i₁ i₂ i j ^ 2 <
      ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2 := by
  classical
  have hdiff : (∑ i : Fin N, ∑ j : Fin N, W i j ^ 2) -
      (∑ i : Fin N, ∑ j : Fin N, avgRowsMatrix W i₁ i₂ i j ^ 2) =
      (1 / 2 : ℝ) * ∑ j : Fin N, (W i₁ j - W i₂ j) ^ 2 := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff (Finset.subset_univ ({i₁, i₂} : Finset (Fin N))), Finset.sum_pair hi]
    have hzero : ∑ i ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin N)),
        (∑ j : Fin N, W i j ^ 2 - ∑ j : Fin N, avgRowsMatrix W i₁ i₂ i j ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi' ↦ by
        have h12 : ¬ (i = i₁ ∨ i = i₂) := by simpa using (Finset.mem_sdiff.mp hi').2
        simp [avgRowsMatrix, h12]
    rw [hzero, zero_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [avgRowsMatrix, Matrix.of_apply, true_or, or_true, ↓reduceIte]; ring
  have hpos : 0 < ∑ j : Fin N, (W i₁ j - W i₂ j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (Finset.single_le_sum (f := fun j ↦ (W i₁ j - W i₂ j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  linarith

private lemma integral_posPart_empiricalExcessSup_le_iid_of_monotone {N : ℕ} (hN : 0 < N)
    {Fbar : ℝ → ℝ} (hmono : Monotone Fbar) (h0 : ∀ t, 0 ≤ Fbar t)
    (hbot : Tendsto Fbar atBot (𝓝 0)) (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (a : ℝ) :
    ∫ x, max 0 (empiricalExcessSup Fbar x - a) ∂(Measure.pi P) ≤
      ∫ x, max 0 (empiricalExcessSup Fbar x - a)
        ∂(Measure.pi fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) := by
  classical
  set φ : (Fin N → ℝ) → ℝ := fun x ↦ max 0 (empiricalExcessSup Fbar x - a)
  have hφ_int : ∀ (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ], Integrable φ μ :=
    fun μ _ ↦ integrable_posPart_sub μ (measurable_empiricalExcessSup hmono h0 hbot)
      (empiricalExcessSup_le_one h0) a
  let K : Set (Matrix (Fin N) (Fin N) ℝ) := (doublyStochastic ℝ (Fin N) : Set _)
  obtain ⟨hK_closed, hK_compact⟩ := isClosed_and_isCompact_doublyStochastic (N := N)
  let QOf : Matrix (Fin N) (Fin N) ℝ → Fin N → Measure ℝ :=
    fun W i ↦ ∑ j : Fin N, ENNReal.ofReal (W i j) • P j
  let Φ : Matrix (Fin N) (Fin N) ℝ → ℝ :=
    fun W ↦ ∑ σ : Fin N → Fin N,
      (∏ i : Fin N, W i (σ i)) * ∫ x, φ x ∂(Measure.pi fun i ↦ P (σ i))
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_eq : ∀ W ∈ K, ∫ x, φ x ∂(Measure.pi (QOf W)) = Φ W := by
    intro W hW
    have hc : ∀ i, ∑ j : Fin N, ENNReal.ofReal (W i j) = 1 := fun i ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ nonneg_of_mem_doublyStochastic hW),
        sum_row_of_mem_doublyStochastic hW i, ENNReal.ofReal_one]
    rw [measure_pi_finset_sum_smul P (fun i j ↦ ENNReal.ofReal (W i j)) hc,
      integral_finset_sum_measure _ _ _ fun σ _ ↦ (hφ_int _).smul_measure
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)]
  have h1K : (1 : Matrix (Fin N) (Fin N) ℝ) ∈ K := one_mem (doublyStochastic ℝ (Fin N))
  obtain ⟨W₀, hW₀K, hW₀max⟩ := hK_compact.exists_isMaxOn ⟨1, h1K⟩ hΦ_cont.continuousOn
  let Kstar : Set (Matrix (Fin N) (Fin N) ℝ) := K ∩ {W | Φ W = Φ W₀}
  have hKs_compact : IsCompact Kstar :=
    hK_compact.of_isClosed_subset (hK_closed.inter (isClosed_eq hΦ_cont continuous_const))
      Set.inter_subset_left
  let E : Matrix (Fin N) (Fin N) ℝ → ℝ := fun W ↦ ∑ i : Fin N, ∑ j : Fin N, W i j ^ 2
  obtain ⟨Wstar, hWstar, hWstar_min⟩ :=
    hKs_compact.exists_isMinOn ⟨W₀, hW₀K, rfl⟩ (by fun_prop : Continuous E).continuousOn
  have hrows : ∀ i₁ i₂ j : Fin N, Wstar i₁ j = Wstar i₂ j := by
    by_contra hne_all
    push Not at hne_all
    obtain ⟨i₁, i₂, j₀, hne_val⟩ := hne_all
    have hi : i₁ ≠ i₂ := fun h ↦ hne_val (by subst h; rfl)
    let W' := avgRowsMatrix Wstar i₁ i₂
    have hW'K : W' ∈ K := avgRowsMatrix_mem_doublyStochastic hWstar.1 hi
    have hQ_prob : ∀ i, IsProbabilityMeasure (QOf Wstar i) := fun i ↦
      isProbabilityMeasure_sum_smul P (fun j ↦ ENNReal.ofReal (Wstar i j)) <| by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ nonneg_of_mem_doublyStochastic hWstar.1),
          sum_row_of_mem_doublyStochastic hWstar.1 i, ENNReal.ofReal_one]
    have hQW'_eq : QOf W' = fun i ↦ if i = i₁ ∨ i = i₂ then
        (1 / 2 : ℝ≥0∞) • QOf Wstar i₁ + (1 / 2 : ℝ≥0∞) • QOf Wstar i₂ else QOf Wstar i := by
      ext i s; by_cases h12 : i = i₁ ∨ i = i₂
      · simp only [QOf, W', avgRowsMatrix, Matrix.of_apply, h12, ↓reduceIte,
          finset_sum_measure_apply, add_apply, smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 := nonneg_of_mem_doublyStochastic hWstar.1 (i := i₁) (j := j)
        have h2 := nonneg_of_mem_doublyStochastic hWstar.1 (i := i₂) (j := j)
        rw [show (Wstar i₁ j + Wstar i₂ j) / 2 =
            (1 / 2) * Wstar i₁ j + (1 / 2) * Wstar i₂ j by ring,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), one_div]; norm_num]
        ring
      · simp only [QOf, W', avgRowsMatrix, Matrix.of_apply, h12, ↓reduceIte]
    have hΦ_le : Φ Wstar ≤ Φ W' := by
      rw [← hΦ_eq Wstar hWstar.1, ← hΦ_eq W' hW'K, hQW'_eq]
      exact integral_pi_avg_pair_le hN hmono h0 hbot (QOf Wstar) hi a
    have hW'Ks : W' ∈ Kstar := ⟨hW'K, le_antisymm (hW₀max hW'K) (hWstar.2 ▸ hΦ_le)⟩
    exact not_lt_of_ge (hWstar_min hW'Ks) (sum_sq_avgRowsMatrix_lt Wstar hi hne_val)
  have hWstar_val : ∀ i j : Fin N, Wstar i j = (N : ℝ)⁻¹ := fun i j ↦ by
    have hcol := sum_col_of_mem_doublyStochastic hWstar.1 j
    rw [Finset.sum_congr rfl fun k _ ↦ hrows k i j] at hcol
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcol
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hQ1 : QOf 1 = P := by
    ext i s
    simp only [QOf, Matrix.one_apply, finset_sum_measure_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp
  have hQWstar : QOf Wstar = fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, P j := by
    ext i s
    simp only [QOf, hWstar_val, finset_sum_measure_apply, smul_apply, smul_eq_mul,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast, ← Finset.mul_sum]
  have hle : Φ 1 ≤ Φ Wstar := hWstar.2.symm ▸ hW₀max h1K
  rwa [← hΦ_eq 1 h1K, ← hΦ_eq Wstar hWstar.1, hQ1, hQWstar] at hle

private lemma isProbabilityMeasure_avg {N : ℕ} (hN : 0 < N) (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) := ⟨by
  rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top N)⟩

private lemma cdf_avg_measure {N : ℕ} (hN : 0 < N) (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (t : ℝ) :
    cdf ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) t = (N : ℝ)⁻¹ * ∑ i : Fin N, cdf (P i) t := by
  have : IsProbabilityMeasure ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) := isProbabilityMeasure_avg hN P
  rw [cdf_eq_real, Measure.real, smul_apply, finset_sum_measure_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (P i) _)]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ (cdf_eq_real (P i) t).symm)

private lemma measurable_empiricalExcessSup_avg {N : ℕ} (hN : 0 < N) (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] :
    Measurable (empiricalExcessSup (N := N) fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) := by
  have : IsProbabilityMeasure ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) := isProbabilityMeasure_avg hN P
  rw [show (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) =
      ⇑(cdf ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i)) from funext fun t ↦ (cdf_avg_measure hN P t).symm]
  exact measurable_empiricalExcessSup (monotone_cdf _) (cdf_nonneg _) (tendsto_cdf_atBot _)

private lemma empiricalExcessSup_avg_mem_Icc {N : ℕ} (hN : 0 < N) (P : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (x : Fin N → ℝ) :
    empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) := isProbabilityMeasure_avg hN P
  rw [show (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) =
      ⇑(cdf ((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i)) from funext fun t ↦ (cdf_avg_measure hN P t).symm]
  exact ⟨empiricalExcessSup_nonneg (cdf_nonneg _) (tendsto_cdf_atBot _) x,
    empiricalExcessSup_le_one (cdf_nonneg _) x⟩

/-- Bretagnolle's convex-ordering theorem: replacing the heterogeneous product law `Measure.pi P`
by the i.i.d. product of `Pbar = N⁻¹ • ∑ i, P i` does not decrease
`E[(empiricalExcessSup Fbar - a)_+]` for any real threshold `a`. -/
theorem integral_posPart_empiricalExcessSup_le_iid {N : ℕ} (hN : 0 < N)
    (P : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (a : ℝ) :
    ∫ x, max 0 (empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x - a)
        ∂(Measure.pi P) ≤
      ∫ x, max 0 (empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x - a)
        ∂(Measure.pi fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i) := by
  set Pbar : Measure ℝ := (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i
  rw [show (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) = ⇑(cdf Pbar) from
    funext fun t ↦ (cdf_avg_measure hN P t).symm]
  exact integral_posPart_empiricalExcessSup_le_iid_of_monotone hN (monotone_cdf Pbar)
    (cdf_nonneg Pbar) (tendsto_cdf_atBot Pbar) P a

private lemma isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩

/-- Bretagnolle–Shorack–Wellner comparison to the uniform empirical process: for any `a : ℝ`, the
heterogeneous expectation `E[(empiricalExcessSup Fbar - a)_+]` is bounded above by the i.i.d.
uniform expectation `E[(uniformExcessSup - a)_+]`. -/
theorem integral_posPart_empiricalExcessSup_le_uniform {N : ℕ} (hN : 0 < N)
    (P : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (a : ℝ) :
    ∫ x, max 0 (empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x - a)
        ∂(Measure.pi P) ≤
      ∫ u, max 0 (uniformExcessSup u - a)
        ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  set Pbar : Measure ℝ := (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, P i
  have : IsProbabilityMeasure Pbar := isProbabilityMeasure_avg hN P
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  refine (integral_posPart_empiricalExcessSup_le_iid hN P a).trans ?_
  rw [show (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) = ⇑(cdf Pbar) from
    funext fun t ↦ (cdf_avg_measure hN P t).symm,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  let qMap : (Fin N → ℝ) → Fin N → ℝ := fun u i ↦ Pbar.quantile (u i)
  have hq_meas : Measurable qMap :=
    Measurable.of_eval fun i ↦ Pbar.measurable_quantile.comp (measurable_pi_apply i)
  have hmp : MeasurePreserving qMap (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Measure.pi fun _ : Fin N ↦ Pbar) := by
    refine ⟨hq_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hq_meas (MeasurableSet.univ_pi hs),
      show qMap ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ Pbar.quantile ⁻¹' s i by ext u; simp [qMap],
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦
      Pbar.measurePreserving_quantile.measure_preimage (hs i).nullMeasurableSet
  have hD_meas : Measurable (empiricalExcessSup (N := N) (cdf Pbar)) :=
    measurable_empiricalExcessSup (monotone_cdf Pbar) (cdf_nonneg Pbar) (tendsto_cdf_atBot Pbar)
  have hφ_meas : Measurable (fun x : Fin N → ℝ ↦ max 0 (empiricalExcessSup (cdf Pbar) x - a)) :=
    measurable_const.max (hD_meas.sub measurable_const)
  rw [← hmp.map_eq, integral_map hq_meas.aemeasurable hφ_meas.aestronglyMeasurable]
  have hae : ∀ᵐ u ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1 := by
    have hfull : (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))
        (Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), Measure.pi_pi]
      simp [Real.volume_Ioo]
    filter_upwards [mem_ae_iff.mpr hfull] with u hu i using hu i (Set.mem_univ i)
  refine integral_mono_ae
    (integrable_posPart_sub _ (hD_meas.comp hq_meas)
      (fun u ↦ empiricalExcessSup_le_one (cdf_nonneg Pbar) (qMap u)) a)
    (integrable_posPart_sub _ measurable_uniformExcessSup uniformExcessSup_le_one a) ?_
  filter_upwards [hae] with u hu
  exact max_le_max_left 0
    (sub_le_sub_right (empiricalExcessSup_quantile_le_uniformExcessSup Pbar hu) a)

/-! ### 4. Quadratic Truncation and Bretagnolle's One-Sided DKW Reduction -/

private lemma posPart_sq_sub_eq_integral {x b : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (x ^ 2 - b ^ 2) = 2 * b * max 0 (x - b) + 2 * ∫ a in Set.Ioc b 1, max 0 (x - a) := by
  by_cases hxb : x ≤ b
  · have hsq : x ^ 2 - b ^ 2 ≤ 0 := by nlinarith [hx.1, hb.1]
    have hzero : ∫ a in Set.Ioc b 1, max 0 (x - a) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ max_eq_left (by linarith [ha.1])
    rw [max_eq_left hsq, max_eq_left (by linarith), hzero]; ring
  · push Not at hxb
    rw [max_eq_right (by nlinarith [hx.1, hb.1] : 0 ≤ x ^ 2 - b ^ 2), max_eq_right (by linarith)]
    have hint : ∀ u v : ℝ, IntegrableOn (fun a : ℝ ↦ max 0 (x - a)) (Set.Ioc u v) volume :=
      fun u v ↦ (continuous_const.max (continuous_const.sub continuous_id)).integrableOn_Ioc
    rw [← Set.Ioc_union_Ioc_eq_Ioc hxb.le hx.2,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint b x) (hint x 1)]
    have hright : ∫ a in Set.Ioc x 1, max 0 (x - a) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ max_eq_left (by linarith [ha.1])
    have hleft : ∫ a in Set.Ioc b x, max 0 (x - a) = (x - b) ^ 2 / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ max_eq_right (by linarith [ha.2]),
        ← intervalIntegral.integral_of_le hxb.le,
        intervalIntegral.integral_sub intervalIntegrable_const
          (show IntervalIntegrable (fun a : ℝ ↦ a) volume b x from
            continuous_id.intervalIntegrable b x),
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    rw [hleft, hright]; ring

private lemma integrable_posPart_prod_Ioc {N : ℕ} (μ : Measure (Fin N → ℝ))
    [IsProbabilityMeasure μ] {Z : (Fin N → ℝ) → ℝ} (hZ : Measurable Z)
    (hZb : ∀ x, Z x ∈ Set.Icc (0 : ℝ) 1) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun p : (Fin N → ℝ) × ℝ ↦ max 0 (Z p.1 - p.2))
      (μ.prod (volume.restrict (Set.Ioc b 1))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc b 1)) := ⟨by simp [Real.volume_Ioc]⟩
  refine Integrable.of_bound
    (measurable_const.max ((hZ.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable 1 ?_
  rw [show μ.prod (volume.restrict (Set.Ioc b 1)) =
      (μ.prod volume).restrict (Set.univ ×ˢ Set.Ioc b 1) by
    rw [← Measure.prod_restrict, Measure.restrict_univ]]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with ⟨x, a⟩ ha
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith [(hZb x).2, hb.1, ha.2.1])

private lemma integral_posPart_sq_eq {N : ℕ} (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ]
    {Z : (Fin N → ℝ) → ℝ} (hZ : Measurable Z) (hZb : ∀ x, Z x ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, max 0 (Z x ^ 2 - b ^ 2) ∂μ =
      2 * b * (∫ x, max 0 (Z x - b) ∂μ) +
        2 * ∫ a in Set.Ioc b 1, ∫ x, max 0 (Z x - a) ∂μ := by
  have hint_prod := integrable_posPart_prod_Ioc μ hZ hZb hb
  have h1 := integrable_posPart_sub μ hZ (fun x ↦ (hZb x).2) b
  calc ∫ x, max 0 (Z x ^ 2 - b ^ 2) ∂μ
      = ∫ x, (2 * b * max 0 (Z x - b) + 2 * (∫ a in Set.Ioc b 1, max 0 (Z x - a))) ∂μ :=
        integral_congr_ae (ae_of_all μ fun x ↦ posPart_sq_sub_eq_integral (hZb x) hb)
    _ = (∫ x, 2 * b * max 0 (Z x - b) ∂μ) +
        (∫ x, 2 * (∫ a in Set.Ioc b 1, max 0 (Z x - a)) ∂μ) :=
        integral_add (h1.const_mul _) (hint_prod.integral_prod_left.const_mul _)
    _ = 2 * b * (∫ x, max 0 (Z x - b) ∂μ) +
        2 * ∫ a in Set.Ioc b 1, ∫ x, max 0 (Z x - a) ∂μ := by
        rw [integral_const_mul, integral_const_mul, integral_integral_swap hint_prod]

/-- Quadratic-truncation comparison: for any `b ∈ [0, 1]`, the heterogeneous expectation
`E[(empiricalExcessSup Fbar ^ 2 - b ^ 2)_+]` is bounded above by the i.i.d. uniform expectation
`E[(uniformExcessSup ^ 2 - b ^ 2)_+]`. -/
theorem integral_posPart_sq_empiricalExcessSup_le_uniform {N : ℕ} (hN : 0 < N)
    (P : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] {b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, max 0 (empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x ^ 2 - b ^ 2)
        ∂(Measure.pi P) ≤
      ∫ u, max 0 (uniformExcessSup u ^ 2 - b ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  have hZ1_meas := measurable_empiricalExcessSup_avg hN P
  have hZ1_mem := empiricalExcessSup_avg_mem_Icc hN P
  have hZ2_mem : ∀ u : Fin N → ℝ, uniformExcessSup u ∈ Set.Icc (0 : ℝ) 1 :=
    fun u ↦ ⟨uniformExcessSup_nonneg u, uniformExcessSup_le_one u⟩
  rw [integral_posPart_sq_eq (Measure.pi P) hZ1_meas hZ1_mem hb,
    integral_posPart_sq_eq (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
      measurable_uniformExcessSup hZ2_mem hb]
  have h1 := integral_posPart_empiricalExcessSup_le_uniform hN P b
  have h2 : ∫ a in Set.Ioc b 1,
      ∫ x, max 0 (empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x - a)
        ∂(Measure.pi P) ≤
      ∫ a in Set.Ioc b 1, ∫ u, max 0 (uniformExcessSup u - a)
        ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    setIntegral_mono_on
      (integrable_posPart_prod_Ioc (Measure.pi P) hZ1_meas hZ1_mem hb).integral_prod_right
      (integrable_posPart_prod_Ioc _ measurable_uniformExcessSup hZ2_mem hb).integral_prod_right
      measurableSet_Ioc fun a _ ↦ integral_posPart_empiricalExcessSup_le_uniform hN P a
  nlinarith [hb.1]

private lemma integrableOn_and_integral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t))) (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α * t)) = α⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ -α⁻¹ * Real.exp (-(α * t))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-(α * t))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(α * s)) (-α) t := by
      rw [show (fun s : ℝ ↦ -(α * s)) = fun s ↦ -α * s from funext fun s ↦ by ring]
      simpa using (hasDerivAt_id t).const_mul (-α)
    convert (h1.exp).const_mul (-α⁻¹) using 1; field_simp [hα.ne']
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))).const_mul (-α⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hlim]; simp [g]

private lemma integral_posPart_sq_uniformExcessSup_le {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c)
    (hdkw : ∀ ν : ℝ, 0 ≤ ν →
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {u | ν < √(N : ℝ) * uniformExcessSup u} ≤ c * Real.exp (-2 * ν ^ 2))
    (b : ℝ) :
    ∫ u, max 0 (uniformExcessSup u ^ 2 - b ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      c * Real.exp (-2 * (N : ℝ) * b ^ 2) * (2 * (N : ℝ))⁻¹ := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  set μU : Measure (Fin N → ℝ) :=
    Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hU_bdd : ∀ u : Fin N → ℝ, max 0 (uniformExcessSup u ^ 2 - b ^ 2) ≤ 1 := fun u ↦
    max_le zero_le_one
      (by nlinarith [uniformExcessSup_nonneg u, uniformExcessSup_le_one u, sq_nonneg b])
  have hU_int := integrable_posPart_sub μU (measurable_uniformExcessSup.pow_const 2)
    (fun u ↦ by nlinarith [uniformExcessSup_nonneg u, uniformExcessSup_le_one u]) (b ^ 2)
  rw [hU_int.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ le_max_left _ _)]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    Set.Ioc_subset_Ioi_self (ae_of_all _ fun t ht ↦ by
      have ht1 : 1 < t := by by_contra hle; push Not at hle; exact ht.2 ⟨ht.1, hle⟩
      rw [show {u : Fin N → ℝ | t < max 0 (uniformExcessSup u ^ 2 - b ^ 2)} = ∅ by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hU_bdd u).trans ht1.le, measureReal_empty])]
  have hexp_int := integrableOn_and_integral_exp_neg_mul_Ioi (by positivity : 0 < 2 * (N : ℝ))
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      μU.real {u | t < max 0 (uniformExcessSup u ^ 2 - b ^ 2)} ≤
        c * Real.exp (-2 * (N : ℝ) * b ^ 2) * Real.exp (-(2 * (N : ℝ) * t)) := by
    intro t ht
    have hsub : {u : Fin N → ℝ | t < max 0 (uniformExcessSup u ^ 2 - b ^ 2)} ⊆
        {u : Fin N → ℝ | √((N : ℝ) * (b ^ 2 + t)) < √(N : ℝ) * uniformExcessSup u} := by
      intro u hu; simp only [Set.mem_ofPred_eq, lt_max_iff] at hu ⊢
      have hbt : b ^ 2 + t < uniformExcessSup u ^ 2 := by rcases hu with h | h <;> linarith [ht.1]
      have hu_pos : 0 < uniformExcessSup u := by
        nlinarith [uniformExcessSup_nonneg u, sq_nonneg b, ht.1]
      rw [Real.sqrt_lt' (mul_pos (Real.sqrt_pos.mpr hNpos) hu_pos), mul_pow, Real.sq_sqrt hNpos.le]
      exact mul_lt_mul_of_pos_left hbt hNpos
    refine (measureReal_mono hsub).trans ((hdkw _ (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sq_sqrt (mul_nonneg hNpos.le (add_nonneg (sq_nonneg b) ht.1.le)), mul_assoc c,
      ← Real.exp_add]
    congr 2; ring
  have hint_lhs : IntegrableOn
      (fun t ↦ μU.real {u | t < max 0 (uniformExcessSup u ^ 2 - b ^ 2)}) (Set.Ioc 0 1) volume :=
    integrableOn_Ioc_of_meas_abs_le
      (Antitone.measurable fun _ _ h ↦ measureReal_mono fun _ hu ↦ lt_of_le_of_lt h hu)
      (fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) 0 1
  have hint_rhs : IntegrableOn
      (fun t ↦ c * Real.exp (-2 * (N : ℝ) * b ^ 2) * Real.exp (-(2 * (N : ℝ) * t)))
      (Set.Ioi 0) volume := hexp_int.1.const_mul _
  calc ∫ t in Set.Ioc (0 : ℝ) 1, μU.real {u | t < max 0 (uniformExcessSup u ^ 2 - b ^ 2)}
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          c * Real.exp (-2 * (N : ℝ) * b ^ 2) * Real.exp (-(2 * (N : ℝ) * t)) :=
        setIntegral_mono_on hint_lhs (hint_rhs.mono_set Set.Ioc_subset_Ioi_self)
          measurableSet_Ioc hpt
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          c * Real.exp (-2 * (N : ℝ) * b ^ 2) * Real.exp (-(2 * (N : ℝ) * t)) :=
        setIntegral_mono_set hint_rhs (ae_of_all _ fun _ ↦ by positivity)
          (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    _ = c * Real.exp (-2 * (N : ℝ) * b ^ 2) * (2 * (N : ℝ))⁻¹ := by
        rw [integral_const_mul, hexp_int.2]

private lemma bretagnolle_pi_of_one_sided_dkw {N : ℕ} (hN : 0 < N)
    (P : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] {c : ℝ} (hc : 1 ≤ c)
    (hdkw : ∀ ν : ℝ, 0 ≤ ν →
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {u | ν < √(N : ℝ) * uniformExcessSup u} ≤ c * Real.exp (-2 * ν ^ 2))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi P).real
      {x | lam < √(N : ℝ) * empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x} ≤
      c * Real.exp 1 * Real.exp (-2 * lam ^ 2) := by
  set Fbar : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t
  have hD_meas := measurable_empiricalExcessSup_avg hN P
  have hD_mem := empiricalExcessSup_avg_mem_Icc hN P
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hsmall : lam ^ 2 < 1 / 2
  · have hexp : 1 ≤ Real.exp 1 * Real.exp (-2 * lam ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith [measureReal_le_one (μ := Measure.pi P)
      (s := {x | lam < √(N : ℝ) * empiricalExcessSup Fbar x}),
      Real.exp_pos 1, Real.exp_pos (-2 * lam ^ 2)]
  · push Not at hsmall
    by_cases hbig : √(N : ℝ) ≤ lam
    · rw [show {x : Fin N → ℝ | lam < √(N : ℝ) * empiricalExcessSup Fbar x} = ∅ by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        nlinarith [Real.sqrt_nonneg (N : ℝ), (hD_mem x).2], measureReal_empty]; positivity
    · push Not at hbig
      set b : ℝ := √((lam ^ 2 - 1 / 2) / (N : ℝ))
      have hb_sq : b ^ 2 = (lam ^ 2 - 1 / 2) / (N : ℝ) :=
        Real.sq_sqrt (div_nonneg (by linarith) hNpos.le)
      have hlam_sq_lt : lam ^ 2 < (N : ℝ) := by
        have := mul_self_lt_mul_self hlam hbig; rwa [Real.mul_self_sqrt hNpos.le, ← sq] at this
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Real.sqrt_nonneg _, by rw [Real.sqrt_le_one, div_le_one hNpos]; linarith⟩
      set S : Set (Fin N → ℝ) := {x | lam < √(N : ℝ) * empiricalExcessSup Fbar x}
      have hphi_int := integrable_posPart_sub (Measure.pi P) (hD_meas.pow_const 2)
        (fun x ↦ by nlinarith [(hD_mem x).1, (hD_mem x).2]) (b ^ 2)
      have hmarkov : (2 * (N : ℝ))⁻¹ * (Measure.pi P).real S ≤
          ∫ x, max 0 (empiricalExcessSup Fbar x ^ 2 - b ^ 2) ∂(Measure.pi P) := by
        calc (2 * (N : ℝ))⁻¹ * (Measure.pi P).real S
            = ∫ _ in S, (2 * (N : ℝ))⁻¹ ∂(Measure.pi P) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in S, max 0 (empiricalExcessSup Fbar x ^ 2 - b ^ 2) ∂(Measure.pi P) := by
              refine setIntegral_mono_on (integrableOn_const (by simp)) hphi_int.integrableOn
                (measurableSet_lt measurable_const (measurable_const.mul hD_meas)) fun x hx ↦ ?_
              have hx' : lam ^ 2 < (N : ℝ) * empiricalExcessSup Fbar x ^ 2 := by
                have hmul := mul_self_lt_mul_self hlam hx
                rw [← sq, ← sq, mul_pow, Real.sq_sqrt hNpos.le] at hmul; exact hmul
              exact (show (2 * (N : ℝ))⁻¹ ≤ empiricalExcessSup Fbar x ^ 2 - b ^ 2 by
                rw [hb_sq]; field_simp [hNpos.ne']; linarith).trans (le_max_right _ _)
          _ ≤ ∫ x, max 0 (empiricalExcessSup Fbar x ^ 2 - b ^ 2) ∂(Measure.pi P) :=
              setIntegral_le_integral hphi_int (ae_of_all _ fun _ ↦ le_max_left _ _)
      have hchain : (2 * (N : ℝ))⁻¹ * (Measure.pi P).real S ≤
          c * Real.exp (-2 * (N : ℝ) * b ^ 2) * (2 * (N : ℝ))⁻¹ :=
        hmarkov.trans ((integral_posPart_sq_empiricalExcessSup_le_uniform hN P hb_mem).trans
          (integral_posPart_sq_uniformExcessSup_le hN (by linarith) hdkw b))
      have hinv_pos : (0 : ℝ) < (2 * (N : ℝ))⁻¹ := by positivity
      have hfinal : (Measure.pi P).real S ≤ c * Real.exp (-2 * (N : ℝ) * b ^ 2) := by nlinarith
      refine hfinal.trans_eq ?_
      rw [hb_sq, mul_assoc c, ← Real.exp_add]; congr 2; field_simp [hNpos.ne']; ring

/-- Bretagnolle's heterogeneous one-sided DKW reduction: if the i.i.d. uniform empirical excess
satisfies a one-sided sub-Gaussian tail bound `c * exp (-2 * ν ^ 2)` (`1 ≤ c`), then for any
independent real random variables `X i` and upper-bounding functions `K i ≥ cdf (μ.map (X i))`,
the heterogeneous empirical excess satisfies the bound `c * exp 1 * exp (-2 * lam ^ 2)`. -/
theorem bretagnolle_of_one_sided_dkw {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin N → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) {K : Fin N → ℝ → ℝ} (hK : ∀ i x, cdf (μ.map (X i)) x ≤ K i x)
    {c : ℝ} (hc : 1 ≤ c)
    (hdkw : ∀ ν : ℝ, 0 ≤ ν →
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {u | ν < √(N : ℝ) * uniformExcessSup u} ≤ c * Real.exp (-2 * ν ^ 2))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < √(N : ℝ) * sSup (Set.range fun t : ℝ ↦
      (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, K i t)} ≤
      c * Real.exp 1 * Real.exp (-2 * lam ^ 2) := by
  set P : Fin N → Measure ℝ := fun i ↦ μ.map (X i)
  have : ∀ i, IsProbabilityMeasure (P i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  set Fbar : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t
  set Kbar : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ i, K i t
  have hF0 : ∀ t, 0 ≤ Fbar t := fun t ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ cdf_nonneg (P i) t)
  have hFK : ∀ t, Fbar t ≤ Kbar t := fun t ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hK i t)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hsub : {ω : Ω | lam < √(N : ℝ) * sSup (Set.range fun t : ℝ ↦
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - Kbar t)} ⊆
      (fun ω i ↦ X i ω) ⁻¹' {x : Fin N → ℝ | lam < √(N : ℝ) * empiricalExcessSup Fbar x} := by
    intro ω hω; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    rw [← empiricalExcessSup_def] at hω
    exact lt_of_lt_of_le hω
      (mul_le_mul_of_nonneg_left (empiricalExcessSup_anti hF0 hFK _) (Real.sqrt_nonneg _))
  have hmap : μ.map (fun ω i ↦ X i ω) = Measure.pi P :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).mp hindep
  have hmeas_S : MeasurableSet {x : Fin N → ℝ | lam < √(N : ℝ) * empiricalExcessSup Fbar x} :=
    measurableSet_lt measurable_const
      (measurable_const.mul (measurable_empiricalExcessSup_avg hN P))
  calc μ.real {ω | lam < √(N : ℝ) * sSup (Set.range fun t : ℝ ↦
          (N : ℝ)⁻¹ * (∑ i : Fin N, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - Kbar t)}
      ≤ μ.real ((fun ω i ↦ X i ω) ⁻¹' {x | lam < √(N : ℝ) * empiricalExcessSup Fbar x}) :=
        measureReal_mono hsub
    _ = (Measure.pi P).real {x | lam < √(N : ℝ) * empiricalExcessSup Fbar x} := by
        rw [← hmap, map_measureReal_apply (Measurable.of_eval hX) hmeas_S]
    _ ≤ c * Real.exp 1 * Real.exp (-2 * lam ^ 2) :=
        bretagnolle_pi_of_one_sided_dkw hN P hc hdkw hlam

/-! ### 5. Sharpness Witness Exceeding the Unit-Constant DKW Bound -/

/-- Sharpness witness for Bretagnolle's heterogeneous DKW reduction: for `N = 3`, independent
variables `X_k ~ Unif[k/3, (k+1)/3]` (`k = 0, 1, 2`), and `lam = √3 / 10`, the heterogeneous tail
probability equals `973 / 1000`, which strictly exceeds `exp (-2 * lam ^ 2) = exp (-3 / 50)`. -/
theorem exists_hetero_exceeding_dkw_without_e :
    ∃ (N : ℕ) (P : Fin N → Measure ℝ) (lam : ℝ),
      0 < N ∧ (∀ i, IsProbabilityMeasure (P i)) ∧ 0 ≤ lam ∧
        Real.exp (-2 * lam ^ 2) <
          (Measure.pi P).real
            {x | lam < √(N : ℝ) *
              empiricalExcessSup (fun t ↦ (N : ℝ)⁻¹ * ∑ i, cdf (P i) t) x} := by
  let P : Fin 3 → Measure ℝ :=
    fun k ↦ (3 : ℝ≥0∞) • volume.restrict (Set.Icc ((k : ℝ) / 3) (((k : ℝ) + 1) / 3))
  have hvol3 : ∀ k : Fin 3, (3 : ℝ≥0∞) * ENNReal.ofReal (((k : ℝ) + 1) / 3 - (k : ℝ) / 3) = 1 :=
    fun k ↦ by
      rw [show (((k : ℝ) + 1) / 3 - (k : ℝ) / 3) = (3 : ℝ)⁻¹ by ring,
        ENNReal.ofReal_inv_of_pos (by norm_num), show ENNReal.ofReal (3 : ℝ) = 3 by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hP_prob : ∀ k : Fin 3, IsProbabilityMeasure (P k) := fun k ↦
    ⟨by simpa [P, smul_apply, Real.volume_Icc, smul_eq_mul] using hvol3 k⟩
  refine ⟨3, P, √3 / 10, by norm_num, hP_prob, by positivity, ?_⟩
  set Fbar : ℝ → ℝ := fun t ↦ (3 : ℝ)⁻¹ * ∑ k : Fin 3, cdf (P k) t
  set Pbar : Measure ℝ := (3 : ℝ≥0∞)⁻¹ • ∑ k : Fin 3, P k
  have : IsProbabilityMeasure Pbar := isProbabilityMeasure_avg (by norm_num) P
  have hPbar_eq : Pbar = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    have hadd : ∀ a b c : ℝ, a ≤ b → b ≤ c →
        volume.restrict (Set.Icc a b) + volume.restrict (Set.Icc b c) =
          volume.restrict (Set.Icc a c) := fun a b c hab hbc ↦ by
      rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
        Measure.restrict_congr_set (s := Set.Icc b c) Ico_ae_eq_Icc.symm,
        Measure.restrict_congr_set (s := Set.Icc a c) Ico_ae_eq_Icc.symm,
        ← Measure.restrict_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
          measurableSet_Ico, Set.Ico_union_Ico_eq_Ico hab hbc]
    have hsum : ∑ k : Fin 3, P k = (3 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 1) := by
      rw [Fin.sum_univ_three]
      simp only [P, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_div, zero_add]
      rw [← smul_add, ← smul_add, show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num,
        show ((2 : ℝ) + 1) / 3 = 1 by norm_num, hadd 0 (1 / 3) (2 / 3) (by norm_num) (by norm_num),
        hadd 0 (2 / 3) 1 (by norm_num) (by norm_num)]
    dsimp only [Pbar]
    rw [hsum, smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hFbar_eq : Fbar = ⇑(cdf Pbar) := funext fun t ↦ (cdf_avg_measure (by norm_num) P t).symm
  have hFbar_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, Fbar t = t := fun t ht ↦ by
    rw [hFbar_eq, cdf_eq_real, hPbar_eq, Measure.real, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1]
  let B : Set (Fin 3 → ℝ) := Set.univ.pi fun k : Fin 3 ↦ Set.Ioo ((k : ℝ) / 3) (((k : ℝ) + 1) / 3)
  let A : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun k : Fin 3 ↦ Set.Ico (((k : ℝ) + 1) / 3 - 1 / 10) (((k : ℝ) + 1) / 3)
  have hB_full : (Measure.pi P) Bᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), Measure.pi_pi]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simpa [P, smul_apply, Measure.restrict_apply measurableSet_Ioo, smul_eq_mul,
      Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo] using hvol3 k
  have hAB : ∀ x ∈ B, empiricalExcessSup Fbar x ≤ 1 / 10 ↔ x ∈ A := by
    intro x hx
    have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa using hx 0 (Set.mem_univ 0)
    have hx1 : x 1 ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
      have := hx 1 (Set.mem_univ 1); norm_num at this; exact this
    have hx2 : x 2 ∈ Set.Ioo (2 / 3 : ℝ) 1 := by
      have := hx 2 (Set.mem_univ 2); norm_num at this; exact this
    have hD_eval : empiricalExcessSup Fbar x =
        max 0 (max (1 / 3 - x 0) (max (2 / 3 - x 1) (1 - x 2))) := by
      rw [hFbar_eq, empiricalExcessSup_eq_max_sup' (by norm_num) (monotone_cdf Pbar)
        (cdf_nonneg Pbar) (tendsto_cdf_atBot Pbar) x]
      congr 1
      set g : Fin 3 → ℝ := fun i ↦
        (3 : ℝ)⁻¹ * (∑ j : Fin 3, (Set.Iic (x i)).indicator (fun _ ↦ (1 : ℝ)) (x j)) - Fbar (x i)
      have hx01 := hx0.2.trans hx1.1; have hx12 := hx1.2.trans hx2.1; have hx02 := hx01.trans hx12
      have hg0 : g 0 = 1 / 3 - x 0 := by
        dsimp only [g]; rw [Fin.sum_univ_three, hFbar_on (x 0) ⟨hx0.1.le, by linarith [hx0.2]⟩]
        simp [Set.indicator, not_le.mpr hx01, not_le.mpr hx02]
      have hg1 : g 1 = 2 / 3 - x 1 := by
        dsimp only [g]
        rw [Fin.sum_univ_three, hFbar_on (x 1) ⟨by linarith [hx1.1], by linarith [hx1.2]⟩]
        simp [Set.indicator, hx01.le, not_le.mpr hx12]; ring
      have hg2 : g 2 = 1 - x 2 := by
        dsimp only [g]; rw [Fin.sum_univ_three, hFbar_on (x 2) ⟨by linarith [hx2.1], hx2.2.le⟩]
        simp [Set.indicator, hx02.le, hx12.le]; norm_num
      simp_rw [← hFbar_eq, Nat.cast_ofNat]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (max_le (hg0 ▸ Finset.le_sup' g (Finset.mem_univ 0))
          (max_le (hg1 ▸ Finset.le_sup' g (Finset.mem_univ 1))
            (hg2 ▸ Finset.le_sup' g (Finset.mem_univ 2))))
      fin_cases i
      · exact hg0 ▸ le_max_left _ _
      · exact hg1 ▸ (le_max_left _ _).trans (le_max_right _ _)
      · exact hg2 ▸ (le_max_right _ _).trans (le_max_right _ _)
    rw [hD_eval]; simp only [max_le_iff, A, Set.mem_univ_pi, Set.mem_Ico]
    refine ⟨fun ⟨_, h0, h1, h2⟩ k ↦ ?_, fun h ↦ ?_⟩
    · fin_cases k
      · exact ⟨by norm_num; linarith, by norm_num; exact hx0.2⟩
      · exact ⟨by norm_num; linarith, by norm_num; exact hx1.2⟩
      · exact ⟨by norm_num; linarith, by norm_num; exact hx2.2⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2; norm_num at h0 h1 h2
      exact ⟨by norm_num, by linarith, by linarith, by linarith⟩
  have hcompl_eq : (Measure.pi P).real {x | empiricalExcessSup Fbar x ≤ 1 / 10} = 27 / 1000 := by
    have hae_eq : {x : Fin 3 → ℝ | empiricalExcessSup Fbar x ≤ 1 / 10} =ᵐ[Measure.pi P] A := by
      filter_upwards [mem_ae_iff.mpr hB_full] with x hx using hAB x hx
    rw [Measure.real, measure_congr hae_eq, Measure.pi_pi, Fin.prod_univ_three]
    have hPk : ∀ k : Fin 3, P k (Set.Ico (((k : ℝ) + 1) / 3 - 1 / 10) (((k : ℝ) + 1) / 3)) =
        ENNReal.ofReal (3 / 10) := fun k ↦ by
      simp only [P, smul_apply, Measure.restrict_apply measurableSet_Ico, smul_eq_mul]
      have hsub : Set.Ico (((k : ℝ) + 1) / 3 - 1 / 10) (((k : ℝ) + 1) / 3) ⊆
          Set.Icc ((k : ℝ) / 3) (((k : ℝ) + 1) / 3) := fun _ hr ↦ ⟨by linarith [hr.1], hr.2.le⟩
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico,
        show (((k : ℝ) + 1) / 3 - (((k : ℝ) + 1) / 3 - 1 / 10)) = 1 / 10 by ring,
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hPk 0, hPk 1, hPk 2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have htail_eq :
      (Measure.pi P).real {x | √3 / 10 < √3 * empiricalExcessSup Fbar x} = 973 / 1000 := by
    have hset : {x : Fin 3 → ℝ | √3 / 10 < √3 * empiricalExcessSup Fbar x} =
        {x : Fin 3 → ℝ | empiricalExcessSup Fbar x ≤ 1 / 10}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      have hrt : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hmeas_le : MeasurableSet {x : Fin 3 → ℝ | empiricalExcessSup Fbar x ≤ 1 / 10} := by
      convert measurable_empiricalExcessSup_avg (by norm_num) P
        (measurableSet_Iic (a := (1 / 10 : ℝ))) using 1
      ext x; simp [Fbar]
    rw [hset, probReal_compl_eq_one_sub hmeas_le, hcompl_eq]; norm_num
  change Real.exp (-2 * (√3 / 10) ^ 2) <
    (Measure.pi P).real {x | √3 / 10 < √3 * empiricalExcessSup Fbar x}
  rw [htail_eq, show -2 * (√3 / 10) ^ 2 = -(3 / 50 : ℝ) by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.exp_neg]
  have h1 : (Real.exp (3 / 50))⁻¹ ≤ 50 / 53 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp (3 / 50 : ℝ)]
  linarith

end ProbabilityTheory

end
