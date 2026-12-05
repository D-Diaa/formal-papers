module

public import PaperLib.Probability.Distributions.Unimodal.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Vysochanskij–Petunin Inequalities and Unimodal Quantile Bounds

This module develops the mode–mean inequality, the one-sided and two-sided
Vysochanskij–Petunin tail inequalities, and the resulting sharp upper quantile bounds for
unimodal probability measures on `ℝ` with finite second moment, under standard Lean axioms.

Every unimodal probability density `f` with mode `m` decomposes into horizontal superlevel slices
`{x : ℝ | r ≤ f x}` (`0 < r < f m`), each of which is a bounded interval around `m` of left
width `u(r) ≥ 0` and right width `v(r) ≥ 0`. Applying Tonelli's theorem to these superlevel
slices expresses total mass, centered first and second moments, and tail probabilities directly in
terms of Lebesgue integrals of polynomials and positive parts of `u(r)` and `v(r)` over
`(0, f m)`. Pointwise cubic majorants on the slice widths then yield elementary self-contained
proofs of the mode–mean inequality and both the one-sided and two-sided Vysochanskij–Petunin
inequalities.

## Main declarations

- `PaperLib.ProbabilityTheory.oneSidedVPBound`, `oneSidedVPBound_def`:
  the sharp one-sided Vysochanskij–Petunin bound (`1` for `k < 0`,
  `(3 - k ^ 2) / (3 * (1 + k ^ 2))` for `0 ≤ k ≤ √(5 / 3)`, and `4 / (9 * (k ^ 2 + 1))` for
  `k > √(5 / 3)`), together with positivity, continuity, and strict antitonicity on `[0, ∞)`.
- `PaperLib.ProbabilityTheory.oneSidedVPQuantileBound`, `oneSidedVPQuantileBound_def`:
  the sharp standardized unimodal `(1 - γ)`-quantile upper bound (`√((4 - 9 * γ) / (9 * γ))` for
  `0 < γ ≤ 1 / 6` and `√((3 - 3 * γ) / (1 + 3 * γ))` for `1 / 6 < γ ≤ 1`), together with exact
  inversion `oneSidedVPBound_oneSidedVPQuantileBound` and strict antitonicity on `(0, 1]`.
- `PaperLib.ProbabilityTheory.IsUnimodalMeasure.variance_pos`,
  `PaperLib.ProbabilityTheory.sq_mode_sub_mean_le_three_mul_variance`,
  `PaperLib.ProbabilityTheory.abs_mode_sub_mean_le_sqrt_three_mul_variance`:
  strict positivity of the variance and the mode–mean inequality
  `(m - μ[id]) ^ 2 ≤ 3 * Var[id; μ]` for square-integrable unimodal measures.
- `PaperLib.ProbabilityTheory.vysochanskij_petunin_one_sided_ge`,
  `PaperLib.ProbabilityTheory.vysochanskij_petunin_one_sided_gt`,
  `PaperLib.ProbabilityTheory.one_sub_oneSidedVPBound_le_cdf`,
  `PaperLib.ProbabilityTheory.vysochanskij_petunin_one_sided_mul_stdDev`,
  `PaperLib.ProbabilityTheory.vysochanskij_petunin_one_sided_ge_of_memLp`:
  standardized and general one-sided Vysochanskij–Petunin inequalities (Mallows 1956;
  Sellke and Sellke 1997).
- `PaperLib.ProbabilityTheory.vysochanskij_petunin_two_sided_ge`,
  `PaperLib.ProbabilityTheory.vysochanskij_petunin_two_sided_mul_stdDev`:
  standardized and general two-sided Vysochanskij–Petunin inequalities
  `P(|X - μ| ≥ k σ) ≤ 4 / (9 k²)` for `k ≥ √(8 / 3)` (Vysochanskij and Petunin 1980;
  Pukelsheim 1994).
- `PaperLib.ProbabilityTheory.unimodal_quantile_le`,
  `PaperLib.ProbabilityTheory.unimodal_quantile_le_of_memLp`:
  standardized and general upper bounds on `μ.quantile (1 - γ)` for `γ ∈ (0, 1)`.
- `PaperLib.ProbabilityTheory.reflectedStdExpMeasure`,
  `isUnimodalMeasure_reflectedStdExpMeasure`,
  `memLp_id_two_reflectedStdExpMeasure`, `quantile_reflectedStdExpMeasure`,
  `median_reflectedStdExpMeasure_pos`:
  the reflected unit-rate exponential law `1 - Exp(1)`, a standardized skewed unimodal probability
  measure with mode `1`, mean `0`, variance `1`, quantile `1 + log u`, and positive median
  `1 - log 2 > 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### One-sided Vysochanskij–Petunin tail and quantile bound functions -/

/-- The **one-sided Vysochanskij–Petunin tail bound** for standardized unimodal real laws:
equals `1` for `k < 0`, `(3 - k ^ 2) / (3 * (1 + k ^ 2))` for `0 ≤ k ≤ √(5 / 3)`, and
`4 / (9 * (k ^ 2 + 1))` for `k > √(5 / 3)` (Mallows 1956; Sellke and Sellke 1997). -/
def oneSidedVPBound (k : ℝ) : ℝ :=
  if k < 0 then 1
  else if k ≤ √(5 / 3) then (3 - k ^ 2) / (3 * (1 + k ^ 2))
  else 4 / (9 * (k ^ 2 + 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.oneSidedVPBound`. -/
theorem oneSidedVPBound_def (k : ℝ) :
    oneSidedVPBound k = if k < 0 then 1
      else if k ≤ √(5 / 3) then (3 - k ^ 2) / (3 * (1 + k ^ 2)) else 4 / (9 * (k ^ 2 + 1)) := by
  rfl

/-- For `k < 0`, `oneSidedVPBound k = 1`. -/
theorem oneSidedVPBound_of_neg {k : ℝ} (hk : k < 0) : oneSidedVPBound k = 1 := by
  rw [oneSidedVPBound_def, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

/-- For `0 ≤ k ≤ √(5 / 3)`, `oneSidedVPBound k = (3 - k ^ 2) / (3 * (1 + k ^ 2))`. -/
theorem oneSidedVPBound_of_le_sqrt {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ √(5 / 3)) :
    oneSidedVPBound k = (3 - k ^ 2) / (3 * (1 + k ^ 2)) := by
  rw [oneSidedVPBound_def, ite_eq_right_iff.mpr fun h ↦ (hk0.not_gt h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

/-- For `√(5 / 3) < k`, `oneSidedVPBound k = 4 / (9 * (k ^ 2 + 1))`. -/
theorem oneSidedVPBound_of_sqrt_lt {k : ℝ} (hk : √(5 / 3) < k) :
    oneSidedVPBound k = 4 / (9 * (k ^ 2 + 1)) := by
  have hk0 : ¬ k < 0 := not_lt.mpr ((Real.sqrt_nonneg _).trans hk.le)
  rw [oneSidedVPBound_def, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hk.not_ge h).elim]

@[simp] theorem oneSidedVPBound_zero : oneSidedVPBound 0 = 1 := by
  rw [oneSidedVPBound_of_le_sqrt le_rfl (Real.sqrt_nonneg _)]; norm_num

theorem oneSidedVPBound_sqrt_five_div_three : oneSidedVPBound (√(5 / 3)) = 1 / 6 := by
  rw [oneSidedVPBound_of_le_sqrt (Real.sqrt_nonneg _) le_rfl,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)]; norm_num

/-- `oneSidedVPBound k` is strictly positive for all `k : ℝ`. -/
theorem oneSidedVPBound_pos (k : ℝ) : 0 < oneSidedVPBound k := by
  rw [oneSidedVPBound_def]; split_ifs with hk0 hk1
  · exact one_pos
  · have hsq : k ^ 2 ≤ 5 / 3 := by
      calc k ^ 2 ≤ (√(5 / 3)) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (5 / 3)]) hk1
        _ = 5 / 3 := Real.sq_sqrt (by norm_num)
    exact div_pos (by linarith) (by positivity)
  · positivity

/-- `oneSidedVPBound k` is nonnegative for all `k : ℝ`. -/
theorem oneSidedVPBound_nonneg (k : ℝ) : 0 ≤ oneSidedVPBound k := (oneSidedVPBound_pos k).le

/-- `oneSidedVPBound k ≤ 1` for all `k : ℝ`. -/
theorem oneSidedVPBound_le_one (k : ℝ) : oneSidedVPBound k ≤ 1 := by
  rw [oneSidedVPBound_def]; split_ifs with hk0 hk1
  · exact le_rfl
  · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg k]
  · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg k]

private lemma sub_sq_div_le_oneSidedVPBound {k : ℝ} (hk0 : 0 ≤ k) :
    (3 - k ^ 2) / (3 * (1 + k ^ 2)) ≤ oneSidedVPBound k := by
  rcases le_or_gt k (√(5 / 3)) with hk | hk
  · rw [oneSidedVPBound_of_le_sqrt hk0 hk]
  · rw [oneSidedVPBound_of_sqrt_lt hk, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 5 / 3 < k ^ 2 := by
      calc (5 / 3 : ℝ) = (√(5 / 3)) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ < k ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (5 / 3)]) hk
    nlinarith

/-- `oneSidedVPBound` is continuous on `ℝ`. -/
theorem continuous_oneSidedVPBound : Continuous oneSidedVPBound := by
  have h_mid : Continuous fun k : ℝ ↦ (3 - k ^ 2) / (3 * (1 + k ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).div
      (continuous_const.mul (continuous_const.add (continuous_pow 2))) fun x ↦ by positivity
  have h_hi : Continuous fun k : ℝ ↦ 4 / (9 * (k ^ 2 + 1)) :=
    continuous_const.div
      (continuous_const.mul ((continuous_pow 2).add continuous_const)) fun x ↦ by positivity
  have h_pos : Continuous fun k : ℝ ↦
      if k ≤ √(5 / 3) then (3 - k ^ 2) / (3 * (1 + k ^ 2)) else 4 / (9 * (k ^ 2 + 1)) :=
    continuous_if_le continuous_id continuous_const h_mid.continuousOn h_hi.continuousOn
      fun k hk ↦ by rw [hk, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 3)]; norm_num
  have h_all : Continuous fun k : ℝ ↦ if k ≤ 0 then (1 : ℝ)
      else if k ≤ √(5 / 3) then (3 - k ^ 2) / (3 * (1 + k ^ 2)) else 4 / (9 * (k ^ 2 + 1)) :=
    continuous_if_le continuous_id continuous_const continuousOn_const h_pos.continuousOn
      fun k hk ↦ by rw [hk, ite_eq_left_iff.mpr fun h ↦ (h (Real.sqrt_nonneg _)).elim]; norm_num
  refine h_all.congr fun k ↦ ?_
  rcases lt_or_ge k 0 with hk | hk
  · rw [oneSidedVPBound_of_neg hk, ite_eq_left_iff.mpr fun h ↦ (h hk.le).elim]
  · rcases eq_or_lt_of_le hk with rfl | hk_pos
    · simp
    · rw [oneSidedVPBound_def, ite_eq_right_iff.mpr fun h ↦ (hk_pos.not_ge h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hk_pos.not_gt h).elim]

/-- `oneSidedVPBound` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_oneSidedVPBound : StrictAntiOn oneSidedVPBound (Set.Ici 0) := by
  have h_left : StrictAntiOn (fun k : ℝ ↦ (3 - k ^ 2) / (3 * (1 + k ^ 2)))
      (Set.Icc 0 (√(5 / 3))) := fun a ha b _ hab ↦ by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_lt_sq' (by linarith [ha.1]) hab]
  have h_right : StrictAntiOn (fun k : ℝ ↦ 4 / (9 * (k ^ 2 + 1))) (Set.Ici (√(5 / 3))) :=
    fun a ha b _ hab ↦ div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by linarith [sq_lt_sq' (by linarith [(Real.sqrt_nonneg (5 / 3)).trans ha]) hab])
  intro a ha b hb hab
  rcases le_or_gt b (√(5 / 3)) with hb_le | hb_gt
  · rw [oneSidedVPBound_of_le_sqrt ha (hab.le.trans hb_le), oneSidedVPBound_of_le_sqrt hb hb_le]
    exact h_left ⟨ha, hab.le.trans hb_le⟩ ⟨hb, hb_le⟩ hab
  · rcases lt_or_ge (√(5 / 3)) a with ha_gt | ha_le
    · rw [oneSidedVPBound_of_sqrt_lt ha_gt, oneSidedVPBound_of_sqrt_lt hb_gt]
      exact h_right ha_gt.le hb_gt.le hab
    · have hmid2 : oneSidedVPBound b < oneSidedVPBound (√(5 / 3)) := by
        rw [oneSidedVPBound_of_sqrt_lt hb_gt, show oneSidedVPBound (√(5 / 3)) =
          4 / (9 * ((√(5 / 3)) ^ 2 + 1)) by
            rw [oneSidedVPBound_sqrt_five_div_three, Real.sq_sqrt (by norm_num)]; norm_num]
        exact h_right le_rfl hb_gt.le hb_gt
      rcases lt_or_eq_of_le ha_le with hlt | rfl
      · refine hmid2.trans ?_
        rw [oneSidedVPBound_of_le_sqrt ha ha_le,
          oneSidedVPBound_of_le_sqrt (Real.sqrt_nonneg _) le_rfl]
        exact h_left ⟨ha, ha_le⟩ ⟨Real.sqrt_nonneg _, le_rfl⟩ hlt
      · exact hmid2

/-- `oneSidedVPBound` is antitone on `ℝ`. -/
theorem antitone_oneSidedVPBound : Antitone oneSidedVPBound := fun a b hab ↦ by
  rcases lt_or_ge b 0 with hb0 | hb0
  · rw [oneSidedVPBound_of_neg (hab.trans_lt hb0), oneSidedVPBound_of_neg hb0]
  · rcases lt_or_ge a 0 with ha0 | ha0
    · rw [oneSidedVPBound_of_neg ha0]; exact oneSidedVPBound_le_one b
    · exact strictAntiOn_oneSidedVPBound.antitoneOn ha0 hb0 hab

/-- The **standardized unimodal `(1 - γ)`-quantile upper bound**:
equals `√((4 - 9 * γ) / (9 * γ))` for `0 < γ ≤ 1 / 6`, `√((3 - 3 * γ) / (1 + 3 * γ))` for
`1 / 6 < γ ≤ 1`, and `0` outside `(0, 1]`. -/
def oneSidedVPQuantileBound (γ : ℝ) : ℝ :=
  if γ ≤ 0 then 0 else if γ ≤ 1 / 6 then √((4 - 9 * γ) / (9 * γ))
  else if γ ≤ 1 then √((3 - 3 * γ) / (1 + 3 * γ)) else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.oneSidedVPQuantileBound`. -/
theorem oneSidedVPQuantileBound_def (γ : ℝ) :
    oneSidedVPQuantileBound γ = if γ ≤ 0 then 0 else if γ ≤ 1 / 6 then √((4 - 9 * γ) / (9 * γ))
      else if γ ≤ 1 then √((3 - 3 * γ) / (1 + 3 * γ)) else 0 := by rfl

/-- For `γ ≤ 0`, `oneSidedVPQuantileBound γ = 0`. -/
theorem oneSidedVPQuantileBound_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) : oneSidedVPQuantileBound γ = 0 := by
  rw [oneSidedVPQuantileBound_def, ite_eq_left_iff.mpr fun h ↦ (h hγ).elim]

/-- For `0 < γ ≤ 1 / 6`, `oneSidedVPQuantileBound γ = √((4 - 9 * γ) / (9 * γ))`. -/
theorem oneSidedVPQuantileBound_of_le_one_div_six {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 6) :
    oneSidedVPQuantileBound γ = √((4 - 9 * γ) / (9 * γ)) := by
  rw [oneSidedVPQuantileBound_def, ite_eq_right_iff.mpr fun h ↦ (hγ0.not_ge h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hγ).elim]

/-- For `1 / 6 < γ ≤ 1`, `oneSidedVPQuantileBound γ = √((3 - 3 * γ) / (1 + 3 * γ))`. -/
theorem oneSidedVPQuantileBound_of_one_div_six_lt {γ : ℝ} (hγ0 : 1 / 6 < γ) (hγ1 : γ ≤ 1) :
    oneSidedVPQuantileBound γ = √((3 - 3 * γ) / (1 + 3 * γ)) := by
  rw [oneSidedVPQuantileBound_def, ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr (by linarith)) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hγ0.not_ge h).elim, ite_eq_left_iff.mpr fun h ↦ (h hγ1).elim]

/-- For `1 < γ`, `oneSidedVPQuantileBound γ = 0`. -/
theorem oneSidedVPQuantileBound_of_one_lt {γ : ℝ} (hγ : 1 < γ) : oneSidedVPQuantileBound γ = 0 := by
  rw [oneSidedVPQuantileBound_def]; split_ifs <;> linarith

theorem oneSidedVPQuantileBound_one_div_six : oneSidedVPQuantileBound (1 / 6) = √(5 / 3) := by
  rw [oneSidedVPQuantileBound_of_le_one_div_six (by norm_num) le_rfl]; norm_num

@[simp] theorem oneSidedVPQuantileBound_one : oneSidedVPQuantileBound 1 = 0 := by
  rw [oneSidedVPQuantileBound_of_one_div_six_lt (by norm_num) le_rfl]; norm_num

/-- `oneSidedVPQuantileBound γ` is nonnegative for all `γ : ℝ`. -/
theorem oneSidedVPQuantileBound_nonneg (γ : ℝ) : 0 ≤ oneSidedVPQuantileBound γ := by
  rw [oneSidedVPQuantileBound_def]; split_ifs <;> positivity

/-- `oneSidedVPBound` is a left inverse of `oneSidedVPQuantileBound` on `(0, 1]`. -/
theorem oneSidedVPBound_oneSidedVPQuantileBound {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    oneSidedVPBound (oneSidedVPQuantileBound γ) = γ := by
  rcases hγ with ⟨hγ0, hγ1⟩
  rcases lt_or_ge γ (1 / 6) with hlt | hge
  · rw [oneSidedVPQuantileBound_of_le_one_div_six hγ0 hlt.le]
    have hrad_gt : 5 / 3 < (4 - 9 * γ) / (9 * γ) := by rw [lt_div_iff₀ (by positivity)]; linarith
    rw [oneSidedVPBound_of_sqrt_lt (Real.sqrt_lt_sqrt (by norm_num) hrad_gt),
      Real.sq_sqrt (by linarith)]; field_simp; ring
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [oneSidedVPQuantileBound_one_div_six, oneSidedVPBound_sqrt_five_div_three]
    · rw [oneSidedVPQuantileBound_of_one_div_six_lt hgt hγ1]
      have hrad_nn : 0 ≤ (3 - 3 * γ) / (1 + 3 * γ) := div_nonneg (by linarith) (by positivity)
      have hrad_le : (3 - 3 * γ) / (1 + 3 * γ) ≤ 5 / 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [oneSidedVPBound_of_le_sqrt (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hrad_le),
        Real.sq_sqrt hrad_nn]
      have hpos : (1 : ℝ) + 3 * γ ≠ 0 := by positivity
      field_simp; ring

/-- Galois equivalence between `oneSidedVPQuantileBound` and `oneSidedVPBound` for `γ ∈ (0, 1]`
and `k ≥ 0`. -/
theorem le_oneSidedVPQuantileBound_iff {γ k : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hk : 0 ≤ k) :
    k ≤ oneSidedVPQuantileBound γ ↔ γ ≤ oneSidedVPBound k := by
  have hq0 : 0 ≤ oneSidedVPQuantileBound γ := oneSidedVPQuantileBound_nonneg γ
  conv_rhs => rw [← oneSidedVPBound_oneSidedVPQuantileBound hγ]
  exact ⟨fun h ↦ strictAntiOn_oneSidedVPBound.antitoneOn hk hq0 h,
    fun h ↦ by_contra fun hnot ↦ (strictAntiOn_oneSidedVPBound hq0 hk (not_le.mp hnot)).not_ge h⟩

/-- `oneSidedVPQuantileBound` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_oneSidedVPQuantileBound :
    StrictAntiOn oneSidedVPQuantileBound (Set.Ioc 0 1) := by
  intro a ha b hb hab; by_contra hnot
  have hvp := strictAntiOn_oneSidedVPBound.antitoneOn (oneSidedVPQuantileBound_nonneg a)
    (oneSidedVPQuantileBound_nonneg b) (not_lt.mp hnot)
  rw [oneSidedVPBound_oneSidedVPQuantileBound ha, oneSidedVPBound_oneSidedVPQuantileBound hb] at hvp
  exact hab.not_ge hvp

/-- `oneSidedVPQuantileBound` is antitone on `(0, 1)`. -/
theorem antitoneOn_oneSidedVPQuantileBound : AntitoneOn oneSidedVPQuantileBound (Set.Ioo 0 1) :=
  (strictAntiOn_oneSidedVPQuantileBound.mono Set.Ioo_subset_Ioc_self).antitoneOn

/-! ### Superlevel-slice representation and the mode–mean inequality -/

section SliceRepresentation

private def sliceLeft (f : ℝ → ℝ) (m r : ℝ) : ℝ := m - sInf {x : ℝ | r ≤ f x}

private def sliceRight (f : ℝ → ℝ) (m r : ℝ) : ℝ := sSup {x : ℝ | r ≤ f x} - m

private lemma superlevel_interval_le {f : ℝ → ℝ} {m r a b : ℝ} (hf : IsUnimodalPDF f m)
    (hr : 0 < r) (hab : a ≤ b) (ha : r ≤ f a) (hb : r ≤ f b) : b - a ≤ 1 / r := by
  have hint1 : ∫ _ in Set.Icc a b, r ≤ ∫ y in Set.Icc a b, f y :=
    setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      hf.integrable.integrableOn measurableSet_Icc fun y hy ↦
        (hf.ordConnected_superlevel r).out ha hb hy
  have hint2 : ∫ y in Set.Icc a b, f y ≤ ∫ y, f y :=
    setIntegral_le_integral hf.integrable (Filter.Eventually.of_forall hf.nonneg)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul] at hint1
  rw [hf.integral_eq_one] at hint2
  exact (le_div_iff₀ hr).mpr (hint1.trans hint2)

private lemma superlevel_nonempty_bdd {f : ℝ → ℝ} {m r : ℝ} (hf : IsUnimodalPDF f m)
    (hr : r ∈ Set.Ioo 0 (f m)) :
    {x : ℝ | r ≤ f x}.Nonempty ∧ BddBelow {x : ℝ | r ≤ f x} ∧ BddAbove {x : ℝ | r ≤ f x} := by
  have hp := div_pos one_pos hr.1
  refine ⟨⟨m, hr.2.le⟩, ⟨m - 1 / r, fun x hx ↦ ?_⟩, ⟨m + 1 / r, fun x hx ↦ ?_⟩⟩
  · rcases le_or_gt m x with h | h <;>
      [linarith; linarith [superlevel_interval_le hf hr.1 h.le hx hr.2.le]]
  · rcases le_or_gt x m with h | h <;>
      [linarith; linarith [superlevel_interval_le hf hr.1 h.le hr.2.le hx]]

private lemma sliceLeft_nonneg {f : ℝ → ℝ} {m r : ℝ} (hf : IsUnimodalPDF f m)
    (hr : r ∈ Set.Ioo 0 (f m)) : 0 ≤ sliceLeft f m r := by
  have hle : sInf {x : ℝ | r ≤ f x} ≤ m := csInf_le (superlevel_nonempty_bdd hf hr).2.1 hr.2.le
  rw [sliceLeft]; linarith

private lemma sliceRight_nonneg {f : ℝ → ℝ} {m r : ℝ} (hf : IsUnimodalPDF f m)
    (hr : r ∈ Set.Ioo 0 (f m)) : 0 ≤ sliceRight f m r := by
  have hle : m ≤ sSup {x : ℝ | r ≤ f x} := le_csSup (superlevel_nonempty_bdd hf hr).2.2 hr.2.le
  rw [sliceRight]; linarith

private lemma superlevel_ae_eq_Ioo {f : ℝ → ℝ} {m r : ℝ} (hf : IsUnimodalPDF f m)
    (hr : r ∈ Set.Ioo 0 (f m)) : ({x : ℝ | r ≤ f x} : Set ℝ) =ᵐ[volume]
      Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r) := by
  obtain ⟨hne, hb_lo, hb_hi⟩ := superlevel_nonempty_bdd hf hr
  rw [show m - sliceLeft f m r = sInf {x : ℝ | r ≤ f x} by rw [sliceLeft]; ring,
    show m + sliceRight f m r = sSup {x : ℝ | r ≤ f x} by rw [sliceRight]; ring]
  have hIoo_sub : Set.Ioo (sInf {x : ℝ | r ≤ f x}) (sSup {x : ℝ | r ≤ f x}) ⊆
      {x : ℝ | r ≤ f x} := fun x ⟨hx1, hx2⟩ ↦ by
    obtain ⟨x₁, hx₁_mem, hx₁_lt⟩ := exists_lt_of_csInf_lt hne hx1
    obtain ⟨x₂, hx₂_mem, hx₂_gt⟩ := (lt_csSup_iff hb_hi hne).mp hx2
    exact (hf.ordConnected_superlevel r).out hx₁_mem hx₂_mem ⟨hx₁_lt.le, hx₂_gt.le⟩
  filter_upwards [Ioo_ae_eq_Icc (a := sInf {x : ℝ | r ≤ f x}) (b := sSup {x : ℝ | r ≤ f x})]
    with x hx
  exact ⟨fun h ↦ hx.mpr ⟨csInf_le hb_lo h, le_csSup hb_hi h⟩, fun h ↦ hIoo_sub h⟩

private lemma aemeasurable_sliceLeft {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m) :
    AEMeasurable (sliceLeft f m) (volume.restrict (Set.Ioo 0 (f m))) := by
  refine aemeasurable_restrict_of_antitoneOn measurableSet_Ioo fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_
  have hle := csInf_le_csInf (superlevel_nonempty_bdd hf hr₁).2.1
    (superlevel_nonempty_bdd hf hr₂).1 fun x hx ↦ hr₁₂.trans hx
  rw [sliceLeft, sliceLeft]; linarith

private lemma aemeasurable_sliceRight {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m) :
    AEMeasurable (sliceRight f m) (volume.restrict (Set.Ioo 0 (f m))) := by
  refine aemeasurable_restrict_of_antitoneOn measurableSet_Ioo fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_
  have hle := csSup_le_csSup (superlevel_nonempty_bdd hf hr₁).2.2
    (superlevel_nonempty_bdd hf hr₂).1 fun x hx ↦ hr₁₂.trans hx
  rw [sliceRight, sliceRight]; linarith

/-- Layer-cake / Tonelli representation for `volume.withDensity (ENNReal.ofReal ∘ f)`. -/
private lemma lintegral_unimodal_eq_slice {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ∫⁻ r in Set.Ioo 0 (f m),
        ∫⁻ x in Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r), g x := by
  rw [lintegral_withDensity_eq_lintegral_mul volume hf.measurable.ennreal_ofReal hg]
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 (f m))
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ f p.1}
  have hE : MeasurableSet E := measurableSet_le measurable_snd (hf.measurable.comp measurable_fst)
  let F : ℝ → ℝ → ℝ≥0∞ := fun x r ↦ E.indicator (fun p ↦ g p.1) (x, r)
  have hF_meas : Measurable (Function.uncurry F) := (hg.comp measurable_fst).indicator hE
  have h_lhs : ∀ x : ℝ, (ENNReal.ofReal (f x)) * g x = ∫⁻ r, F x r ∂ν := fun x ↦ by
    have hcongr : (fun r ↦ F x r) = fun r ↦ (Set.Iic (f x)).indicator (fun _ ↦ g x) r := by
      funext r; by_cases hr : r ≤ f x <;> simp [F, E, hr]
    dsimp only [ν]
    rw [hcongr, lintegral_indicator measurableSet_Iic, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iic]
    have hvol : volume (Set.Iic (f x) ∩ Set.Ioo 0 (f m)) = ENNReal.ofReal (f x) := by
      rcases lt_or_eq_of_le (hf.le_mode x) with hlt | heq
      · rw [show Set.Iic (f x) ∩ Set.Ioo 0 (f m) = Set.Ioc 0 (f x) by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hlt⟩⟩,
          Real.volume_Ioc, sub_zero]
      · rw [show Set.Iic (f x) ∩ Set.Ioo 0 (f m) = Set.Ioo 0 (f m) by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, heq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le, h⟩⟩, Real.volume_Ioo, sub_zero, heq]
    rw [hvol, mul_comm]
  simp_rw [Pi.mul_apply, h_lhs]; rw [lintegral_lintegral_swap hF_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [show (fun x ↦ F x r) = {x : ℝ | r ≤ f x}.indicator g by
    funext x; by_cases hx : r ≤ f x <;> simp [F, E, hx],
    lintegral_indicator (hf.ordConnected_superlevel r).measurableSet]
  exact setLIntegral_congr (superlevel_ae_eq_Ioo hf hr)

private lemma integrableOn_slice_widths {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m) :
    IntegrableOn (sliceLeft f m) (Set.Ioo 0 (f m)) ∧
      IntegrableOn (sliceRight f m) (Set.Ioo 0 (f m)) ∧
      ∫ r in Set.Ioo 0 (f m), (sliceLeft f m r + sliceRight f m r) = 1 := by
  have h1 := lintegral_unimodal_eq_slice hf measurable_const (g := fun _ ↦ 1)
  have hlhs : ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) = 1 := by
    have _ := hf.isProbabilityMeasure_withDensity; simp
  have hrhs : ∫⁻ r in Set.Ioo 0 (f m),
      ∫⁻ _ in Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r), (1 : ℝ≥0∞) =
      ∫⁻ r in Set.Ioo 0 (f m), ENNReal.ofReal (sliceLeft f m r + sliceRight f m r) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
      rw [setLIntegral_const, one_mul, Real.volume_Ioo]; congr 1; ring
  rw [hlhs, hrhs] at h1
  have hnn_u : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 (f m))), 0 ≤ sliceLeft f m r :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hr ↦
      sliceLeft_nonneg hf hr)
  have hnn_v : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 (f m))), 0 ≤ sliceRight f m r :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hr ↦
      sliceRight_nonneg hf hr)
  have hnn_sum : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 (f m))),
      0 ≤ sliceLeft f m r + sliceRight f m r := by
    filter_upwards [hnn_u, hnn_v] with r hu hv using add_nonneg hu hv
  have hae_sum := (aemeasurable_sliceLeft hf).aestronglyMeasurable.add
    (aemeasurable_sliceRight hf).aestronglyMeasurable
  have hint_sum : IntegrableOn (fun r ↦ sliceLeft f m r + sliceRight f m r) (Set.Ioo 0 (f m)) :=
    ⟨hae_sum, by rw [hasFiniteIntegral_iff_ofReal hnn_sum, ← h1]; exact ENNReal.one_lt_top⟩
  refine ⟨hint_sum.mono' (aemeasurable_sliceLeft hf).aestronglyMeasurable ?_,
    hint_sum.mono' (aemeasurable_sliceRight hf).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [hnn_u, hnn_v] with r hu hv; rw [Real.norm_of_nonneg hu]; linarith
  · filter_upwards [hnn_u, hnn_v] with r hu hv; rw [Real.norm_of_nonneg hv]; linarith
  · rw [integral_eq_lintegral_of_nonneg_ae hnn_sum hae_sum, ← h1, ENNReal.toReal_one]

private lemma lintegral_Ioo_sub_sq {m u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ x in Set.Ioo (m - u) (m + v), ENNReal.ofReal ((x - m) ^ 2) =
      ENNReal.ofReal ((u ^ 3 + v ^ 3) / 3) := by
  have hcont : Continuous fun x : ℝ ↦ (x - m) ^ 2 := by fun_prop
  have hint : IntegrableOn (fun x : ℝ ↦ (x - m) ^ 2) (Set.Ioo (m - u) (m + v)) :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (x - m)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ x ∈ Set.uIcc (m - u) (m + v),
      HasDerivAt (fun x : ℝ ↦ (x - m) ^ 3 / 3) ((x - m) ^ 2) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).sub_const m).pow 3).div_const 3 using 1
    · ext y; simp only [Pi.pow_apply, id_eq]
    · simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  congr 1; ring

private lemma lintegral_Ioo_pos_part_right {m u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ x in Set.Ioo (m - u) (m + v), ENNReal.ofReal (max (x - m) 0) =
      ENNReal.ofReal (v ^ 2 / 2) := by
  have hsplit : (Set.Ioo (m - u) (m + v) : Set ℝ) =ᵐ[volume]
      Set.Ioo (m - u) m ∪ Set.Ioo m (m + v) := by
    have hunion := Set.Icc_union_Icc_eq_Icc (a := m - u) (b := m) (c := m + v)
      (by linarith) (by linarith)
    exact Ioo_ae_eq_Icc.trans (hunion ▸ (Ioo_ae_eq_Icc.union Ioo_ae_eq_Icc).symm)
  have hdisj : Disjoint (Set.Ioo (m - u) m) (Set.Ioo m (m + v)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_gt hx2.1
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj,
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [max_eq_right (by linarith [hx.2]), ENNReal.ofReal_zero],
    lintegral_zero, zero_add,
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [max_eq_left (by linarith [hx.1])]]
  have hcont : Continuous fun x : ℝ ↦ x - m := by fun_prop
  have hint : IntegrableOn (fun x : ℝ ↦ x - m) (Set.Ioo m (m + v)) :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioo m (m + v))), 0 ≤ x - m :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hx ↦ by
      linarith [hx.1])
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ x ∈ Set.uIcc m (m + v), HasDerivAt (fun x : ℝ ↦ (x - m) ^ 2 / 2) (x - m) x :=
    fun x _ ↦ by
      convert (((hasDerivAt_id x).sub_const m).pow 2).div_const 2 using 1
      · ext y; simp only [Pi.pow_apply, id_eq]
      · simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  congr 1; ring

private lemma lintegral_Ioo_pos_part_left {m u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ x in Set.Ioo (m - u) (m + v), ENNReal.ofReal (max (m - x) 0) =
      ENNReal.ofReal (u ^ 2 / 2) := by
  have hmeas_ind : Measurable ((Set.Ioo (-m - v) (-m + u)).indicator fun y : ℝ ↦
      ENNReal.ofReal (max (y - (-m)) 0)) :=
    (by fun_prop : Measurable fun y : ℝ ↦ ENNReal.ofReal (max (y - (-m)) 0)).indicator
      measurableSet_Ioo
  rw [← lintegral_Ioo_pos_part_right (m := -m) hv hu,
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
    lintegral_map hmeas_ind measurable_neg]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.Ioo (m - u) (m + v)
  · have hnx : -x ∈ Set.Ioo (-m - v) (-m + u) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [indicator_of_mem hx, indicator_of_mem hnx]; congr 2; ring
  · have hnx : -x ∉ Set.Ioo (-m - v) (-m + u) := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [indicator_of_notMem hx, indicator_of_notMem hnx]

private lemma slice_moments_of_memLp {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m)
    (hL2 : MemLp id 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let I := Set.Ioo 0 (f m)
    IntegrableOn (fun r ↦ sliceLeft f m r ^ 2) I ∧ IntegrableOn (fun r ↦ sliceRight f m r ^ 2) I ∧
      IntegrableOn (fun r ↦ sliceLeft f m r ^ 3) I ∧
      IntegrableOn (fun r ↦ sliceRight f m r ^ 3) I ∧
      ∫ r in I, (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) = 2 * (μ[id] - m) ∧
      ∫ r in I, (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) = 3 * ∫ x, (x - m) ^ 2 ∂μ := by
  intro μ I
  have _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_withDensity
  obtain ⟨hint_u1, hint_v1, _⟩ := integrableOn_slice_widths hf
  have hint_sq_μ : Integrable (fun x ↦ (x - m) ^ 2) μ := (hL2.sub (memLp_const m)).integrable_sq
  have hL1_μ : Integrable (fun x ↦ x) μ :=
    memLp_one_iff_integrable.mp (hL2.mono_exponent one_le_two)
  have hlin_sq := lintegral_unimodal_eq_slice hf
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal ((x - m) ^ 2))
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      lintegral_Ioo_sub_sq (sliceLeft_nonneg hf hr) (sliceRight_nonneg hf hr),
    ← ofReal_integral_eq_lintegral_ofReal hint_sq_μ
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (x - m))] at hlin_sq
  have hnn_u : ∀ᵐ r ∂(volume.restrict I), 0 ≤ sliceLeft f m r :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hr ↦
      sliceLeft_nonneg hf hr)
  have hnn_v : ∀ᵐ r ∂(volume.restrict I), 0 ≤ sliceRight f m r :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hr ↦
      sliceRight_nonneg hf hr)
  have hnn_c : ∀ᵐ r ∂(volume.restrict I), 0 ≤ (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) / 3 :=
    by filter_upwards [hnn_u, hnn_v] with r hu hv using by positivity
  have hae_c : AEStronglyMeasurable
      (fun r ↦ (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) / 3) (volume.restrict I) :=
    ((((aemeasurable_sliceLeft hf).pow_const 3).add
      ((aemeasurable_sliceRight hf).pow_const 3)).div_const 3).aestronglyMeasurable
  have hint_c : IntegrableOn (fun r ↦ (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) / 3) I :=
    ⟨hae_c, by rw [hasFiniteIntegral_iff_ofReal hnn_c, ← hlin_sq]; exact ENNReal.ofReal_lt_top⟩
  have hint_sum3 : IntegrableOn (fun r ↦ sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) I :=
    (hint_c.mul_const 3).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hint_u3 : IntegrableOn (fun r ↦ sliceLeft f m r ^ 3) I :=
    hint_sum3.mono' ((aemeasurable_sliceLeft hf).pow_const 3).aestronglyMeasurable (by
      filter_upwards [hnn_u, hnn_v] with r hu hv
      rw [Real.norm_of_nonneg (by positivity)]; nlinarith [pow_nonneg hv 3])
  have hint_v3 : IntegrableOn (fun r ↦ sliceRight f m r ^ 3) I :=
    hint_sum3.mono' ((aemeasurable_sliceRight hf).pow_const 3).aestronglyMeasurable (by
      filter_upwards [hnn_u, hnn_v] with r hu hv
      rw [Real.norm_of_nonneg (by positivity)]; nlinarith [pow_nonneg hu 3])
  have hint_u2 : IntegrableOn (fun r ↦ sliceLeft f m r ^ 2) I :=
    (hint_u1.add hint_u3).mono' ((aemeasurable_sliceLeft hf).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hnn_u] with r _; simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (sliceLeft f m r - 1)])
  have hint_v2 : IntegrableOn (fun r ↦ sliceRight f m r ^ 2) I := (hint_v1.add hint_v3).mono'
    ((aemeasurable_sliceRight hf).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hnn_v] with r _; simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (sliceRight f m r - 1)])
  have heq_3 : ∫ r in I, (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) =
      3 * ∫ x, (x - m) ^ 2 ∂μ := by
    have hdiv : ∫ r in I, (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) / 3 =
        ∫ x, (x - m) ^ 2 ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae hnn_c hae_c, ← hlin_sq,
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg (x - m))]
    rw [integral_div] at hdiv; linarith
  have hint_pos_r : Integrable (fun x ↦ max (x - m) 0) μ :=
    (hL1_μ.sub (integrable_const m)).pos_part
  have hint_pos_l : Integrable (fun x ↦ max (m - x) 0) μ :=
    ((integrable_const m).sub hL1_μ).pos_part
  have hlin_r := lintegral_unimodal_eq_slice hf
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (x - m) 0))
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      lintegral_Ioo_pos_part_right (sliceLeft_nonneg hf hr) (sliceRight_nonneg hf hr),
    ← ofReal_integral_eq_lintegral_ofReal hint_pos_r
      (Filter.Eventually.of_forall fun x ↦ le_max_right (x - m) (0 : ℝ))] at hlin_r
  have heq_vr : ∫ r in I, sliceRight f m r ^ 2 / 2 = ∫ x, max (x - m) 0 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two)
      (((aemeasurable_sliceRight hf).pow_const 2).div_const 2).aestronglyMeasurable,
      ← hlin_r, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ le_max_right (x - m) (0 : ℝ))]
  have hlin_l := lintegral_unimodal_eq_slice hf
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (m - x) 0))
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      lintegral_Ioo_pos_part_left (sliceLeft_nonneg hf hr) (sliceRight_nonneg hf hr),
    ← ofReal_integral_eq_lintegral_ofReal hint_pos_l
      (Filter.Eventually.of_forall fun x ↦ le_max_right (m - x) (0 : ℝ))] at hlin_l
  have heq_ul : ∫ r in I, sliceLeft f m r ^ 2 / 2 = ∫ x, max (m - x) 0 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two)
      (((aemeasurable_sliceLeft hf).pow_const 2).div_const 2).aestronglyMeasurable,
      ← hlin_l, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ le_max_right (m - x) (0 : ℝ))]
  have heq_2 : ∫ r in I, (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) = 2 * (μ[id] - m) := by
    rw [integral_sub hint_v2 hint_u2]; rw [integral_div] at heq_vr heq_ul
    have hdiff : ∫ x, max (x - m) 0 ∂μ - ∫ x, max (m - x) 0 ∂μ = μ[id] - m := by
      rw [← integral_sub hint_pos_r hint_pos_l]
      have hpt : (fun x : ℝ ↦ max (x - m) 0 - max (m - x) 0) = fun x ↦ x - m := by
        funext x; rcases le_total m x with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hpt, integral_sub hL1_μ (integrable_const m), integral_const, probReal_univ, one_smul]
      rfl
    linarith
  exact ⟨hint_u2, hint_v2, hint_u3, hint_v3, heq_2, heq_3⟩

private lemma integral_sub_mode_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) (m : ℝ) :
    ∫ x, (x - m) ^ 2 ∂μ = Var[id; μ] + (μ[id] - m) ^ 2 := by
  have hL1 : Integrable (fun x ↦ x) μ :=
    memLp_one_iff_integrable.mp (hL2.mono_exponent one_le_two)
  have hsub : MemLp (fun x ↦ x - m) 2 μ := hL2.sub (memLp_const m)
  have hveq := variance_eq_sub hsub
  simp only [Pi.pow_apply] at hveq
  have hvar_sub : Var[fun x ↦ x - m; μ] = Var[id; μ] :=
    variance_sub_const aestronglyMeasurable_id m
  have hexp : ∫ x, (x - m) ∂μ = μ[id] - m := by
    rw [integral_sub hL1 (integrable_const m), integral_const, probReal_univ, one_smul]; rfl
  rw [hvar_sub, hexp] at hveq; linarith

private lemma integral_slice_lincomb {f : ℝ → ℝ} {m : ℝ} (hf : IsUnimodalPDF f m)
    (hL2 : MemLp id 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))) (a b c : ℝ) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let I := Set.Ioo 0 (f m)
    IntegrableOn (fun r ↦ a * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
        b * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
        c * (sliceLeft f m r + sliceRight f m r)) I ∧
      ∫ r in I, (a * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
        b * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
        c * (sliceLeft f m r + sliceRight f m r)) =
        a * (3 * (Var[id; μ] + (μ[id] - m) ^ 2)) + b * (2 * (μ[id] - m)) + c := by
  intro μ I
  have _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_withDensity
  obtain ⟨hu1, hv1, h1⟩ := integrableOn_slice_widths hf
  obtain ⟨hu2, hv2, hu3, hv3, h2, h3⟩ := slice_moments_of_memLp hf hL2
  have ha := (hu3.fun_add hv3).const_mul a
  have hb := (hv2.fun_sub hu2).const_mul b
  have hc := (hu1.fun_add hv1).const_mul c
  refine ⟨(ha.fun_add hb).fun_add hc, ?_⟩
  rw [integral_add (ha.fun_add hb) hc, integral_add ha hb, integral_const_mul, integral_const_mul,
    integral_const_mul, h3, h2, h1, integral_sub_mode_sq_eq hL2 m, mul_one]

/-- Every square-integrable unimodal probability measure on `ℝ` has strictly positive variance. -/
theorem IsUnimodalMeasure.variance_pos {μ : Measure ℝ} {m : ℝ} (hμ : IsUnimodalMeasure μ m)
    (hL2 : MemLp id 2 μ) : 0 < Var[id; μ] := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _ : NullSingletonClass μ := hμ.nullSingletonClass
  rcases lt_or_eq_of_le (variance_nonneg id μ) with hpos | hzero
  · exact hpos
  · exfalso
    have hae := ae_eq_integral_of_variance_eq_zero hL2 hzero.symm
    have hcompl : μ {μ[id]}ᶜ = 0 := by
      rw [show ({μ[id]}ᶜ : Set ℝ) = {x : ℝ | ¬ id x = μ[id]} by ext x; simp]
      exact ae_iff.mp hae
    have huniv : μ Set.univ = μ {μ[id]} + μ {μ[id]}ᶜ := by
      rw [← measure_union disjoint_compl_right (measurableSet_singleton _).compl,
        Set.union_compl_self]
    rw [measure_univ, measure_singleton, hcompl, add_zero] at huniv
    exact one_ne_zero huniv

/-- **Mode–mean inequality for unimodal probability measures** (Johnson and Rogers 1951):
for every unimodal measure `μ` with mode `m` and finite second moment,
`(m - μ[id]) ^ 2 ≤ 3 * Var[id; μ]`. -/
theorem sq_mode_sub_mean_le_three_mul_variance {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) :
    (m - μ[id]) ^ 2 ≤ 3 * Var[id; μ] := by
  rcases isUnimodalMeasure_iff.mp hμ with ⟨f, hf, rfl⟩
  set ν := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  set c := ν[id] - m
  have h_nn : 0 ≤ ∫ r in Set.Ioo 0 (f m),
      (sliceLeft f m r * (sliceLeft f m r + 2 * c) ^ 2 +
        sliceRight f m r * (sliceRight f m r - 2 * c) ^ 2) :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦ by
      have hu := sliceLeft_nonneg hf hr; have hv := sliceRight_nonneg hf hr; positivity
  have h_eq : (fun r ↦ sliceLeft f m r * (sliceLeft f m r + 2 * c) ^ 2 +
      sliceRight f m r * (sliceRight f m r - 2 * c) ^ 2) =
      fun r ↦ 1 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
        (-4 * c) * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
        (4 * c ^ 2) * (sliceLeft f m r + sliceRight f m r) := by funext r; ring
  rw [h_eq, (integral_slice_lincomb hf hL2 1 (-4 * c) (4 * c ^ 2)).2] at h_nn
  nlinarith [show c = ν[id] - m from rfl]

/-- Square-root form of the mode–mean inequality: `|m - μ[id]| ≤ √(3 * Var[id; μ])`. -/
theorem abs_mode_sub_mean_le_sqrt_three_mul_variance {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) :
    |m - μ[id]| ≤ √(3 * Var[id; μ]) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_mode_sub_mean_le_three_mul_variance hμ hL2)

end SliceRepresentation

/-! ### One-sided and two-sided Vysochanskij–Petunin inequalities -/

section VysochanskijPetunin

private lemma measureReal_Ici_eq_slice {f : ℝ → ℝ} {m k : ℝ} (hf : IsUnimodalPDF f m)
    (hmk : m ≤ k) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Ici k) =
      ∫ r in Set.Ioo 0 (f m), max (sliceRight f m r - (k - m)) 0 := by
  set I := Set.Ioo 0 (f m)
  have hlin := lintegral_unimodal_eq_slice hf (g := (Set.Ici k).indicator fun _ ↦ (1 : ℝ≥0∞))
    (measurable_const.indicator measurableSet_Ici)
  rw [lintegral_indicator measurableSet_Ici, setLIntegral_const, one_mul] at hlin
  have hrhs : ∫⁻ r in I, ∫⁻ x in Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r),
      (Set.Ici k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
      ∫⁻ r in I, ENNReal.ofReal (max (sliceRight f m r - (k - m)) 0) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      have hu := sliceLeft_nonneg hf hr
      rw [lintegral_indicator measurableSet_Ici, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Ici,
        measure_congr (Ioi_ae_eq_Ici.symm.inter EventuallyEqSet.rfl)]
      have hset : Set.Ioi k ∩ Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r) =
          Set.Ioo k (m + sliceRight f m r) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith, h.2⟩⟩
      rw [hset, Real.volume_Ioo]
      rcases le_or_gt (sliceRight f m r - (k - m)) 0 with hnp | hpos
      · rw [max_eq_right hnp, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]; linarith
      · rw [max_eq_left hpos.le]; congr 1; ring
  rw [hrhs] at hlin
  have hae :=
    ((aemeasurable_sliceRight hf).sub_const (k - m)).max (aemeasurable_const (b := (0 : ℝ)))
  rw [measureReal_def, hlin, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun r ↦ le_max_right _ (0 : ℝ)) hae.aestronglyMeasurable]

private lemma measureReal_Iio_eq_slice {f : ℝ → ℝ} {m k : ℝ} (hf : IsUnimodalPDF f m)
    (hkm : k ≤ m) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Iio k) =
      ∫ r in Set.Ioo 0 (f m), max (sliceLeft f m r - (m - k)) 0 := by
  set I := Set.Ioo 0 (f m)
  have hlin := lintegral_unimodal_eq_slice hf (g := (Set.Iio k).indicator fun _ ↦ (1 : ℝ≥0∞))
    (measurable_const.indicator measurableSet_Iio)
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul] at hlin
  have hrhs : ∫⁻ r in I, ∫⁻ x in Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r),
      (Set.Iio k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
      ∫⁻ r in I, ENNReal.ofReal (max (sliceLeft f m r - (m - k)) 0) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      have hv := sliceRight_nonneg hf hr
      rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Iio]
      have hset : Set.Iio k ∩ Set.Ioo (m - sliceLeft f m r) (m + sliceRight f m r) =
          Set.Ioo (m - sliceLeft f m r) k := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith⟩⟩
      rw [hset, Real.volume_Ioo]
      rcases le_or_gt (sliceLeft f m r - (m - k)) 0 with hnp | hpos
      · rw [max_eq_right hnp, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]; linarith
      · rw [max_eq_left hpos.le]; congr 1; ring
  rw [hrhs] at hlin
  have hae :=
    ((aemeasurable_sliceLeft hf).sub_const (m - k)).max (aemeasurable_const (b := (0 : ℝ)))
  rw [measureReal_def, hlin, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun r ↦ le_max_right _ (0 : ℝ)) hae.aestronglyMeasurable]

/-- Negation preserves standardization of a unimodal probability measure and flips its mode. -/
private lemma neg_unimodal_standardized {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) :
    IsUnimodalMeasure (μ.map Neg.neg) (-m) ∧ MemLp id 2 (μ.map Neg.neg) ∧
      (μ.map Neg.neg)[id] = 0 ∧ Var[id; μ.map Neg.neg] = 1 := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hneg_eq : μ.map (fun x ↦ 0 + (-1 : ℝ) * x) = μ.map Neg.neg := by congr 1; funext x; ring
  have hμ_neg : IsUnimodalMeasure (μ.map Neg.neg) (-m) := by
    simpa [hneg_eq] using hμ.map_affine 0 (by norm_num : (-1 : ℝ) ≠ 0)
  have hmeas : AEMeasurable (Neg.neg : ℝ → ℝ) μ := measurable_neg.aemeasurable
  refine ⟨hμ_neg, (memLp_map_measure_iff aestronglyMeasurable_id hmeas).mpr hL2.neg, ?_, ?_⟩
  · rw [integral_map hmeas aestronglyMeasurable_id]; change ∫ x, -x ∂μ = 0
    rw [integral_neg]; exact neg_eq_zero.mpr hmean
  · rw [variance_id_map hmeas, show Var[Neg.neg; μ] = Var[id; μ] from variance_fun_neg, hvar]

/-- Parametric cubic slice-width majorant governing both Vysochanskij–Petunin regimes. -/
private lemma vp_cubic_majorant_param {a K s y : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hs_lt : s ≤ K) (h4K : 0 < 4 * K - s ^ 2) (hy : 0 ≤ y)
    (hQ : 2 * a * s < √(a * (a * s ^ 2 + 3 * K * (4 * K - s ^ 2))) →
      0 ≤ 36 * K ^ 4 * a - 48 * K ^ 4 - 9 * K ^ 3 * a * s ^ 2 + 24 * K ^ 3 * s ^ 2 -
        12 * K ^ 2 * a * s ^ 2 - 3 * K ^ 2 * s ^ 4 - 2 * K * a ^ 2 * s ^ 3 +
        3 * K * a * s ^ 4 - a ^ 2 * s ^ 4) :
    9 * K * (4 * K - s ^ 2) * max (y - (K - s)) 0 ≤ a * y * (2 * y + 3 * s) ^ 2 := by
  rcases le_or_gt (y - (K - s)) 0 with hnp | hpos
  · rw [max_eq_right hnp, mul_zero]; positivity
  · rw [max_eq_left hpos.le]
    set rad := a * (a * s ^ 2 + 3 * K * (4 * K - s ^ 2))
    have hrad_pos : 0 < rad := by dsimp only [rad]; positivity
    set R := √rad
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = rad := Real.sq_sqrt hrad_pos.le
    rcases le_or_gt R (2 * a * s) with hR_le | hR_gt
    · have hs_nn : 0 ≤ s := nonneg_of_mul_nonneg_right (hR_nn.trans hR_le) (by positivity)
      have h9 : 9 * K * (4 * K - s ^ 2) ≤ 9 * a * s ^ 2 := by
        have hsq : R ^ 2 ≤ (2 * a * s) ^ 2 := sq_le_sq' (by linarith) hR_le
        have hid : (2 * a * s) ^ 2 - rad = a * (3 * a * s ^ 2 - 3 * K * (4 * K - s ^ 2)) := by
          dsimp only [rad]; ring
        have hmul : 0 ≤ a * (3 * a * s ^ 2 - 3 * K * (4 * K - s ^ 2)) := by linarith [hR_sq]
        linarith [nonneg_of_mul_nonneg_right hmul ha]
      have hexp : a * y * (2 * y + 3 * s) ^ 2 - 9 * K * (4 * K - s ^ 2) * (y - (K - s)) =
          4 * a * y ^ 3 + 12 * a * s * y ^ 2 + (9 * a * s ^ 2 - 9 * K * (4 * K - s ^ 2)) * y +
          9 * K * (4 * K - s ^ 2) * (K - s) := by ring
      linarith [show 0 ≤ 4 * a * y ^ 3 + 12 * a * s * y ^ 2 by positivity,
        mul_nonneg (by linarith : 0 ≤ 9 * a * s ^ 2 - 9 * K * (4 * K - s ^ 2)) hy,
        mul_nonneg (by positivity : 0 ≤ 9 * K * (4 * K - s ^ 2)) (sub_nonneg.mpr hs_lt)]
    · set A0 := a ^ 2 * (36 * K ^ 3 - 9 * K ^ 2 * s ^ 2 - a * s ^ 3)
      have hdecomp : a ^ 2 * (a * y * (2 * y + 3 * s) ^ 2 -
          9 * K * (4 * K - s ^ 2) * (y - (K - s))) =
          (2 * a * y + 2 * a * s - R) ^ 2 * (a * y + a * s + R) +
          (3 * a * (y + s) - R) * (R ^ 2 - rad) + (A0 - R * rad) := by
        dsimp only [rad, A0]; ring
      have hRas : 0 ≤ a * y + a * s + R := by
        have hsq : (a * (-s)) ^ 2 ≤ R ^ 2 := by
          have hid : rad - (a * (-s)) ^ 2 = 3 * K * a * (4 * K - s ^ 2) := by
            dsimp only [rad]; ring
          linarith [hR_sq, show 0 < 3 * K * a * (4 * K - s ^ 2) by positivity]
        nlinarith [sq_nonneg (R - a * (-s)), mul_nonneg ha.le hy]
      have hA0_pos : 0 < A0 := by
        dsimp only [A0]; refine mul_pos (sq_pos_of_pos ha) ?_
        rcases le_or_gt s 0 with hs_np | hs_pos
        · have hs3 : s ^ 3 ≤ 0 := by nlinarith [sq_nonneg s]
          nlinarith [show 0 < 9 * K ^ 2 * (4 * K - s ^ 2) by positivity,
            mul_nonpos_of_nonneg_of_nonpos ha.le hs3]
        · have hsq : (2 * a * s) ^ 2 < R ^ 2 :=
            sq_lt_sq' (by linarith [mul_pos (mul_pos zero_lt_two ha) hs_pos]) hR_gt
          have hid : rad - (2 * a * s) ^ 2 = 3 * a * (K * (4 * K - s ^ 2) - a * s ^ 2) := by
            dsimp only [rad]; ring
          have hgt : 0 < K * (4 * K - s ^ 2) - a * s ^ 2 := pos_of_mul_pos_right
            (by linarith [hR_sq] : 0 < 3 * a * (K * (4 * K - s ^ 2) - a * s ^ 2)) (by positivity)
          have h9 := mul_lt_mul_of_pos_left (by linarith : a * s ^ 2 < K * (4 * K - s ^ 2))
            (by positivity : 0 < 9 * K)
          have h9Ks : 0 < 9 * K - s := by linarith
          linarith [show 0 < a * s ^ 2 * (9 * K - s) by positivity]
      have hdiff_sq : (R * rad) ^ 2 ≤ A0 ^ 2 := by
        have hid_sq : A0 ^ 2 - rad ^ 3 = 9 * K * (4 * K - s ^ 2) * a ^ 3 *
            (36 * K ^ 4 * a - 48 * K ^ 4 - 9 * K ^ 3 * a * s ^ 2 + 24 * K ^ 3 * s ^ 2 -
              12 * K ^ 2 * a * s ^ 2 - 3 * K ^ 2 * s ^ 4 - 2 * K * a ^ 2 * s ^ 3 +
              3 * K * a * s ^ 4 - a ^ 2 * s ^ 4) := by dsimp only [A0, rad]; ring
        have hcube : (R * rad) ^ 2 = rad ^ 3 := by
          calc (R * rad) ^ 2 = R ^ 2 * rad ^ 2 := by ring
            _ = rad ^ 3 := by rw [hR_sq]; ring
        rw [hcube]
        linarith [mul_nonneg (by positivity : 0 ≤ 9 * K * (4 * K - s ^ 2) * a ^ 3) (hQ hR_gt)]
      have hval : 0 ≤ A0 - R * rad := by
        by_contra! hlt
        exact (sq_lt_sq' (by linarith) (by linarith : A0 < R * rad)).not_ge hdiff_sq
      have hmul_nn : 0 ≤ a ^ 2 * (a * y * (2 * y + 3 * s) ^ 2 -
          9 * K * (4 * K - s ^ 2) * (y - (K - s))) := by
        rw [hdecomp, hR_sq, sub_self, mul_zero, add_zero]
        linarith [mul_nonneg (sq_nonneg (2 * a * y + 2 * a * s - R)) hRas]
      linarith [nonneg_of_mul_nonneg_right hmul_nn (sq_pos_of_pos ha)]

/-- High-threshold specialization (`K ≥ 8 / 3`, `a = 4 / 3`) of `vp_cubic_majorant_param`. -/
private lemma vp_cubic_majorant_hi {K s y : ℝ} (hK : 8 / 3 ≤ K) (hs_lt : s ≤ K)
    (h4K : 0 < 4 * K - s ^ 2) (hy : 0 ≤ y) :
    27 * K * (4 * K - s ^ 2) * max (y - (K - s)) 0 ≤ 4 * y * (2 * y + 3 * s) ^ 2 := by
  have hmain := vp_cubic_majorant_param (a := 4 / 3) (by norm_num) (by linarith) hs_lt h4K hy ?_
  · linarith
  · intro hR_gt
    rw [show 36 * K ^ 4 * (4 / 3 : ℝ) - 48 * K ^ 4 - 9 * K ^ 3 * (4 / 3) * s ^ 2 +
        24 * K ^ 3 * s ^ 2 - 12 * K ^ 2 * (4 / 3) * s ^ 2 - 3 * K ^ 2 * s ^ 4 -
        2 * K * (4 / 3) ^ 2 * s ^ 3 + 3 * K * (4 / 3) * s ^ 4 - (4 / 3) ^ 2 * s ^ 4 =
        (s ^ 2 / 9) * (9 * K * (3 * K - 4) * (4 * K - s ^ 2) - 32 * K * s - 16 * s ^ 2) by ring]
    refine mul_nonneg (div_nonneg (sq_nonneg s) (by norm_num)) ?_
    rcases le_or_gt s 0 with hs_np | hs_pos
    · have h2Ks : 0 ≤ 2 * K + s := by nlinarith
      linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 9 * K) (by linarith : 0 ≤ 3 * K - 4))
        h4K.le, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (by linarith : 0 ≤ -s)) h2Ks]
    · have h12 : (3 * K + 4) * s ^ 2 ≤ 12 * K ^ 2 := by
        have hsq := sq_lt_sq'
          (by linarith [Real.sqrt_nonneg (4 / 3 * (4 / 3 * s ^ 2 + 3 * K * (4 * K - s ^ 2)))])
          hR_gt
        rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
      suffices hm_mul : 0 ≤ (3 * K + 4) *
          (9 * K * (3 * K - 4) * (4 * K - s ^ 2) - 16 * K ^ 2 - 32 * s ^ 2) by
        nlinarith [nonneg_of_mul_nonneg_right hm_mul (by positivity : 0 < 3 * K + 4),
          sq_nonneg (K - s)]
      rw [show (3 * K + 4) * (9 * K * (3 * K - 4) * (4 * K - s ^ 2) - 16 * K ^ 2 - 32 * s ^ 2) =
          128 * K ^ 2 * (3 * K - 8) +
          (9 * K * (3 * K - 4) + 32) * (12 * K ^ 2 - (3 * K + 4) * s ^ 2) by ring]
      exact add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by nlinarith) (by linarith))

/-- Low-threshold specialization (`1 ≤ K ≤ 8 / 3`, `a = 4 - K`) of `vp_cubic_majorant_param`. -/
private lemma vp_cubic_majorant_lo {K s y : ℝ} (hK1 : 1 ≤ K) (hK8 : K ≤ 8 / 3)
    (hs_lt : s ≤ K) (h4K : 0 < 4 * K - s ^ 2) (hy : 0 ≤ y) :
    9 * K * (4 * K - s ^ 2) * max (y - (K - s)) 0 ≤ (4 - K) * y * (2 * y + 3 * s) ^ 2 := by
  refine vp_cubic_majorant_param (a := 4 - K) (by linarith) (by linarith) hs_lt h4K hy fun _ ↦ ?_
  have hid_q : 36 * K ^ 4 * (4 - K) - 48 * K ^ 4 - 9 * K ^ 3 * (4 - K) * s ^ 2 +
      24 * K ^ 3 * s ^ 2 - 12 * K ^ 2 * (4 - K) * s ^ 2 - 3 * K ^ 2 * s ^ 4 -
      2 * K * (4 - K) ^ 2 * s ^ 3 + 3 * K * (4 - K) * s ^ 4 - (4 - K) ^ 2 * s ^ 4 =
      (K - s) * (-36 * K ^ 4 + 9 * K ^ 3 * s ^ 2 - 36 * K ^ 3 * s + 96 * K ^ 3 +
        7 * K ^ 2 * s ^ 3 - 36 * K ^ 2 * s ^ 2 + 96 * K ^ 2 * s -
        20 * K * s ^ 3 + 48 * K * s ^ 2 + 16 * s ^ 3) := by ring
  rw [hid_q]; refine mul_nonneg (sub_nonneg.mpr hs_lt) ?_
  rcases le_or_gt (-K) s with hs_ge | hs_lt_neg
  · have hid : -36 * K ^ 4 + 9 * K ^ 3 * s ^ 2 - 36 * K ^ 3 * s + 96 * K ^ 3 +
        7 * K ^ 2 * s ^ 3 - 36 * K ^ 2 * s ^ 2 + 96 * K ^ 2 * s -
        20 * K * s ^ 3 + 48 * K * s ^ 2 + 16 * s ^ 3 =
        12 * K ^ 2 * (8 - 3 * K) * (K + s) +
        s ^ 2 * ((7 * K ^ 2 - 20 * K + 16) * (s + K) + 2 * K * (K - 4) ^ 2) := by ring
    rw [hid]
    have hq : 0 ≤ 7 * K ^ 2 - 20 * K + 16 := by nlinarith [sq_nonneg (7 * K - 10)]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      (mul_nonneg (sq_nonneg s)
        (add_nonneg (mul_nonneg hq (by linarith)) (mul_nonneg (by linarith) (sq_nonneg _))))
  · set r := √K
    have hr_sq : r ^ 2 = K := Real.sq_sqrt (by linarith)
    have hr1 : 1 ≤ r := by nlinarith [Real.sqrt_nonneg K]
    have hr2 : r < 2 := by nlinarith [Real.sqrt_nonneg K]
    set u := s + 2 * r
    have hu_nn : 0 ≤ u := by nlinarith [Real.sqrt_nonneg K]
    have hu_le : u ≤ 2 * r - r ^ 2 := by dsimp only [u]; linarith [hr_sq]
    have h2r_pos : 0 < 2 * r - r ^ 2 := by nlinarith
    rw [← hr_sq, show s = u - 2 * r by dsimp only [u]; ring]
    set c0 := 16 * r ^ 3 * (2 - r) ^ 2 * (r - 1) * (r + 2)
    set c1 := 12 * r ^ 2 * (2 - r) * (3 * r ^ 4 + 2 * r ^ 3 - 8 * r ^ 2 - 4 * r + 8)
    set c2 := 3 * r * (3 * r ^ 5 - 14 * r ^ 4 - 12 * r ^ 3 + 40 * r ^ 2 + 16 * r - 32)
    set c3 := 7 * r ^ 4 - 20 * r ^ 2 + 16
    have hexp : -36 * (r ^ 2) ^ 4 + 9 * (r ^ 2) ^ 3 * (u - 2 * r) ^ 2 -
        36 * (r ^ 2) ^ 3 * (u - 2 * r) + 96 * (r ^ 2) ^ 3 +
        7 * (r ^ 2) ^ 2 * (u - 2 * r) ^ 3 - 36 * (r ^ 2) ^ 2 * (u - 2 * r) ^ 2 +
        96 * (r ^ 2) ^ 2 * (u - 2 * r) - 20 * r ^ 2 * (u - 2 * r) ^ 3 +
        48 * r ^ 2 * (u - 2 * r) ^ 2 + 16 * (u - 2 * r) ^ 3 =
        c0 + u * (c1 + c2 * u) + c3 * u ^ 3 := by dsimp only [c0, c1, c2, c3]; ring
    rw [hexp]
    have hr_pos : 0 < r := by linarith
    have hc0 : 0 ≤ c0 := mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)) (by linarith)
    have hc3 : 0 ≤ c3 := by dsimp only [c3]; nlinarith [sq_nonneg (7 * r ^ 2 - 10)]
    set d_r := r - 1
    have hdr : 0 ≤ d_r := sub_nonneg.mpr hr1
    have hp1 : 0 ≤ 3 * r ^ 4 + 2 * r ^ 3 - 8 * r ^ 2 - 4 * r + 8 := by
      rw [show 3 * r ^ 4 + 2 * r ^ 3 - 8 * r ^ 2 - 4 * r + 8 =
        3 * d_r ^ 4 + 14 * d_r ^ 3 + 15 * d_r ^ 2 + (d_r - 1) ^ 2 by dsimp only [d_r]; ring]
      positivity
    have hp2 : 0 ≤ 3 * r ^ 3 - 2 * r ^ 2 - 4 * r + 8 := by
      rw [show 3 * r ^ 3 - 2 * r ^ 2 - 4 * r + 8 = 3 * d_r ^ 3 + 7 * d_r ^ 2 + d_r + 5 by
        dsimp only [d_r]; ring]; positivity
    have hc1 : 0 ≤ c1 := mul_nonneg (mul_nonneg (by positivity) (by linarith)) hp1
    have hend : 0 ≤ 3 * r ^ 4 * (2 - r) * (3 * r ^ 3 - 2 * r ^ 2 - 4 * r + 8) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hp2
    have hlin : 0 ≤ c1 + c2 * u := by
      refine nonneg_of_mul_nonneg_right ?_ h2r_pos
      rw [show (2 * r - r ^ 2) * (c1 + c2 * u) = (2 * r - r ^ 2 - u) * c1 +
        u * (3 * r ^ 4 * (2 - r) * (3 * r ^ 3 - 2 * r ^ 2 - 4 * r + 8)) by
          dsimp only [c1, c2]; ring]
      exact add_nonneg (mul_nonneg (by linarith) hc1) (mul_nonneg hu_nn hend)
    exact add_nonneg (add_nonneg hc0 (mul_nonneg hu_nn hlin))
      (mul_nonneg hc3 (pow_nonneg hu_nn 3))

private lemma max_mul_zero {c z : ℝ} (hc : 0 ≤ c) : max (c * z) 0 = c * max z 0 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [max_eq_right hz, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hz)]
  · rw [max_eq_left hz.le, max_eq_left (mul_nonneg hc hz.le)]

private lemma integrableOn_max_sub {g : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hint : IntegrableOn g I) (hmeas : AEMeasurable g (volume.restrict I))
    (hnn : ∀ r ∈ I, 0 ≤ g r) (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun r ↦ max (g r - c) 0) I :=
  hint.mono' ((hmeas.sub_const c).max aemeasurable_const).aestronglyMeasurable
    (by filter_upwards [(ae_restrict_iff' hI).mpr (Filter.Eventually.of_forall hnn)] with r hg
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) hg)

/-- Standardized Case 2 (`0 < k ≤ m`): `μ.real (Ici k) ≤ (3 - k ^ 2) / (3 * (1 + k ^ 2))`. -/
private lemma vp_case2_standardized {f : ℝ → ℝ} {m k : ℝ} (hf : IsUnimodalPDF f m)
    (hL2 : MemLp id 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hmean : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))[id] = 0)
    (hvar : Var[id; volume.withDensity (fun x ↦ ENNReal.ofReal (f x))] = 1)
    (hk_pos : 0 < k) (hkm : k ≤ m) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Ici k) ≤
      (3 - k ^ 2) / (3 * (1 + k ^ 2)) := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_withDensity
  set I := Set.Ioo 0 (f m)
  obtain ⟨hint_u1, _, _⟩ := integrableOn_slice_widths hf
  have hm_pos : 0 < m := hk_pos.trans_le hkm
  set d := m - k
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hkm
  set ws := (m ^ 2 + 2 * m * k + 3) / (m + k)
  have hws_pos : 0 < ws := by dsimp only [ws]; positivity
  have hws_gt_d : d < ws := by
    dsimp only [d, ws]; rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg k]
  have hpt : ∀ r ∈ I, (ws ^ 2)⁻¹ * ((-1) * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
        (-(2 * ws + d)) * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
        (-2 * d * ws) * (sliceLeft f m r + sliceRight f m r)) ≤
      max (sliceLeft f m r - d) 0 := fun r hr ↦ by
    have hu := sliceLeft_nonneg hf hr; have hv := sliceRight_nonneg hf hr
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hws_pos),
      show (-1) * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
          (-(2 * ws + d)) * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
          (-2 * d * ws) * (sliceLeft f m r + sliceRight f m r) =
          sliceLeft f m r * (sliceLeft f m r - d) * (2 * ws - sliceLeft f m r) -
          sliceRight f m r * (sliceRight f m r + d) * (2 * ws + sliceRight f m r) by ring]
    have hv_nn : 0 ≤ sliceRight f m r * (sliceRight f m r + d) *
        (2 * ws + sliceRight f m r) := by positivity
    rcases le_or_gt (sliceLeft f m r) d with hle | hgt
    · rw [max_eq_right (by linarith), mul_zero]
      linarith [mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hu (by linarith : sliceLeft f m r - d ≤ 0))
        (by linarith : 0 ≤ 2 * ws - sliceLeft f m r)]
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (sliceLeft f m r - ws)]
  have hint_max := integrableOn_max_sub measurableSet_Ioo hint_u1 (aemeasurable_sliceLeft hf)
    (fun _ hr ↦ sliceLeft_nonneg hf hr) d hd_nn
  obtain ⟨hint_lin, heval_lin⟩ := integral_slice_lincomb hf hL2 (-1) (-(2 * ws + d)) (-2 * d * ws)
  have hmono := setIntegral_mono_on (hint_lin.const_mul (ws ^ 2)⁻¹) hint_max measurableSet_Ioo hpt
  rw [← measureReal_Iio_eq_slice hf hkm, integral_const_mul, heval_lin, hmean, hvar] at hmono
  have hmk_ne : m + k ≠ 0 := by positivity
  have hnum_ne : m ^ 2 + 2 * m * k + 3 ≠ 0 := by positivity
  rw [show (ws ^ 2)⁻¹ * ((-1) * (3 * (1 + (0 - m) ^ 2)) + (-(2 * ws + d)) * (2 * (0 - m)) +
      (-2 * d * ws)) = (m + k) ^ 2 / (m ^ 2 + 2 * m * k + 3) by
    dsimp only [ws, d]; field_simp; ring] at hmono
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  calc 1 - μ.real (Set.Iio k)
      ≤ 1 - (m + k) ^ 2 / (m ^ 2 + 2 * m * k + 3) := by linarith
    _ = (3 - k ^ 2) / (m ^ 2 + 2 * m * k + 3) := by field_simp; ring
    _ ≤ (3 - k ^ 2) / (3 * (1 + k ^ 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_sq : m ^ 2 ≤ 3 := by
          have h := sq_mode_sub_mean_le_three_mul_variance hf.isUnimodalMeasure hL2
          rw [hmean, hvar] at h; nlinarith
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)

/-- Standardized Case 1 (`0 < k`, `m < k`): integrated from the cubic slice majorants. -/
private lemma vp_case1_standardized {f : ℝ → ℝ} {m k : ℝ} (hf : IsUnimodalPDF f m)
    (hL2 : MemLp id 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hmean : (volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))[id] = 0)
    (hvar : Var[id; volume.withDensity (fun x ↦ ENNReal.ofReal (f x))] = 1)
    (hk_pos : 0 < k) (hmk : m < k) (hm_sq : m ^ 2 ≤ 3) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real (Set.Ici k) ≤
      oneSidedVPBound k := by
  set I := Set.Ioo 0 (f m)
  obtain ⟨_, hint_v1, _⟩ := integrableOn_slice_widths hf
  rw [measureReal_Ici_eq_slice hf hmk.le]
  have hint_max := integrableOn_max_sub measurableSet_Ioo hint_v1 (aemeasurable_sliceRight hf)
    (fun _ hr ↦ sliceRight_nonneg hf hr) (k - m) (sub_nonneg.mpr hmk.le)
  set K := k ^ 2 + 1
  set s := k * m + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
  have hs_lt : s ≤ K := by dsimp only [K, s]; nlinarith
  have h4K : 0 < 4 * K - s ^ 2 := by
    have hid : 4 * K - s ^ 2 = (3 - m ^ 2) * k ^ 2 + (k - m) ^ 2 + (3 - m ^ 2) := by
      dsimp only [K, s]; ring
    linarith [mul_nonneg (by linarith : 0 ≤ 3 - m ^ 2) (sq_nonneg k),
      sq_pos_of_pos (sub_pos.mpr hmk)]
  obtain ⟨hint_lin, heval_lin⟩ :=
    integral_slice_lincomb hf hL2 (4 * k ^ 2) (12 * k * s) (9 * s ^ 2)
  have heval_std : ∫ r in I, (4 * k ^ 2 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
      12 * k * s * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
      9 * s ^ 2 * (sliceLeft f m r + sliceRight f m r)) = 3 * (4 * K - s ^ 2) := by
    rw [heval_lin, hmean, hvar]; dsimp only [K, s]; ring
  set a := if K ≤ 8 / 3 then 4 - K else 4 / 3
  have ha_nn : 0 ≤ a := by dsimp only [a]; split_ifs <;> linarith
  have hpt : ∀ r ∈ I, 9 * K * (4 * K - s ^ 2) * max (sliceRight f m r - (k - m)) 0 ≤
      a * (4 * k ^ 2 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
        12 * k * s * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
        9 * s ^ 2 * (sliceLeft f m r + sliceRight f m r)) := fun r hr ↦ by
    have hu := sliceLeft_nonneg hf hr; have hv := sliceRight_nonneg hf hr
    have hmaj : 9 * K * (4 * K - s ^ 2) * max (k * sliceRight f m r - (K - s)) 0 ≤
        a * (k * sliceRight f m r) * (2 * (k * sliceRight f m r) + 3 * s) ^ 2 := by
      dsimp only [a]; split_ifs with hK_le
      · exact vp_cubic_majorant_lo hK1 hK_le hs_lt h4K (mul_nonneg hk_pos.le hv)
      · linarith [vp_cubic_majorant_hi (le_of_not_ge hK_le) hs_lt h4K (mul_nonneg hk_pos.le hv)]
    rw [show k * sliceRight f m r - (K - s) = k * (sliceRight f m r - (k - m)) by
      dsimp only [K, s]; ring, max_mul_zero hk_pos.le] at hmaj
    have hid : k * (4 * k ^ 2 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
        12 * k * s * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
        9 * s ^ 2 * (sliceLeft f m r + sliceRight f m r)) -
        (k * sliceRight f m r) * (2 * (k * sliceRight f m r) + 3 * s) ^ 2 =
        (k * sliceLeft f m r) * (2 * (k * sliceLeft f m r) - 3 * s) ^ 2 := by ring
    have hge : (k * sliceRight f m r) * (2 * (k * sliceRight f m r) + 3 * s) ^ 2 ≤
        k * (4 * k ^ 2 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
          12 * k * s * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
          9 * s ^ 2 * (sliceLeft f m r + sliceRight f m r)) := by
      linarith [mul_nonneg (mul_nonneg hk_pos.le hu)
        (sq_nonneg (2 * (k * sliceLeft f m r) - 3 * s))]
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hge ha_nn]) hk_pos
  have hmono := setIntegral_mono_on (hint_max.const_mul _) (hint_lin.const_mul _)
    measurableSet_Ioo hpt
  rw [integral_const_mul, integral_const_mul, heval_std] at hmono
  have ha_eq : a / (3 * K) = oneSidedVPBound k := by
    dsimp only [a]; split_ifs with hK_le
    · have hk_le : k ≤ √(5 / 3) := by
        rw [← Real.sqrt_sq hk_pos.le]
        exact Real.sqrt_le_sqrt (by dsimp only [K] at hK_le; linarith)
      rw [oneSidedVPBound_of_le_sqrt hk_pos.le hk_le]; dsimp only [K]; ring
    · have hk_gt : √(5 / 3) < k := by
        rw [← Real.sqrt_sq hk_pos.le]
        exact Real.sqrt_lt_sqrt (by norm_num) (by dsimp only [K] at hK_le; linarith)
      rw [oneSidedVPBound_of_sqrt_lt hk_gt]; dsimp only [K]
      have hpos : k ^ 2 + 1 ≠ 0 := by positivity
      field_simp; ring
  rw [← ha_eq, le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 3 * (4 * K - s ^ 2))

private lemma vp_one_sided_nonneg {μ : Measure ℝ} {m k : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) (hk : 0 ≤ k) :
    μ.real (Set.Ici k) ≤ oneSidedVPBound k := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rw [oneSidedVPBound_zero]; exact measureReal_le_one
  · have hm_sq : m ^ 2 ≤ 3 := by
      have h := sq_mode_sub_mean_le_three_mul_variance hμ hL2; rw [hmean, hvar] at h; nlinarith
    rcases isUnimodalMeasure_iff.mp hμ with ⟨f, hf, rfl⟩
    rcases le_or_gt k m with hkm | hmk
    · exact (vp_case2_standardized hf hL2 hmean hvar hk_pos hkm).trans
        (sub_sq_div_le_oneSidedVPBound hk_pos.le)
    · exact vp_case1_standardized hf hL2 hmean hvar hk_pos hmk hm_sq

/-- **Standardized one-sided Vysochanskij–Petunin inequality** (Mallows 1956; Sellke and Sellke
1997): for a unimodal probability measure `μ` with mode `m`, mean `0`, and variance `1`,
`μ.real (Set.Ici k) ≤ oneSidedVPBound k` for all `k : ℝ`. -/
theorem vysochanskij_petunin_one_sided_ge {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) (k : ℝ) :
    μ.real (Set.Ici k) ≤ oneSidedVPBound k := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases lt_or_ge k 0 with hk | hk
  · rw [oneSidedVPBound_of_neg hk]; exact measureReal_le_one
  · exact vp_one_sided_nonneg hμ hL2 hmean hvar hk

/-- Strict-tail standardized one-sided Vysochanskij–Petunin inequality:
`μ.real (Set.Ioi k) ≤ oneSidedVPBound k`. -/
theorem vysochanskij_petunin_one_sided_gt {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) (k : ℝ) :
    μ.real (Set.Ioi k) ≤ oneSidedVPBound k := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact (measureReal_mono Set.Ioi_subset_Ici_self).trans
    (vysochanskij_petunin_one_sided_ge hμ hL2 hmean hvar k)

/-- Cumulative distribution function lower bound for standardized unimodal probability measures:
`1 - oneSidedVPBound k ≤ cdf μ k`. -/
theorem one_sub_oneSidedVPBound_le_cdf {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) (k : ℝ) :
    1 - oneSidedVPBound k ≤ cdf μ k := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  linarith [vysochanskij_petunin_one_sided_gt hμ hL2 hmean hvar k,
    Measure.measureReal_Ioi_eq_one_sub_cdf μ k]

private lemma unimodal_standardize {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) :
    let σ := √(Var[id; μ])
    let ν := μ.map (fun x ↦ -μ[id] / σ + σ⁻¹ * x)
    0 < σ ∧ IsUnimodalMeasure ν (-μ[id] / σ + σ⁻¹ * m) ∧
      MemLp id 2 ν ∧ ν[id] = 0 ∧ Var[id; ν] = 1 := by
  intro σ ν
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hvar_pos : 0 < Var[id; μ] := hμ.variance_pos hL2
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_inv_ne : σ⁻¹ ≠ 0 := inv_ne_zero hσ.ne'
  have hL1 : Integrable id μ := memLp_one_iff_integrable.mp (hL2.mono_exponent one_le_two)
  refine ⟨hσ, hμ.map_affine (-μ[id] / σ) hσ_inv_ne,
    (TauCeti.Probability.memLp_id_map_affine_iff hσ_inv_ne).mpr hL2, ?_, ?_⟩
  · change ∫ x, x ∂ν = 0; rw [TauCeti.Probability.integral_id_map_affine hL1]
    change -μ[id] / σ + σ⁻¹ * μ[id] = 0; field_simp; ring
  · rw [TauCeti.Probability.variance_id_map_affine, inv_pow, Real.sq_sqrt hvar_pos.le,
      inv_mul_cancel₀ hvar_pos.ne']

/-- **General one-sided Vysochanskij–Petunin inequality** in standard-deviation units:
`μ.real {x | μ[id] + k * √(Var[id; μ]) ≤ x} ≤ oneSidedVPBound k`. -/
theorem vysochanskij_petunin_one_sided_mul_stdDev {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) (k : ℝ) :
    μ.real {x | μ[id] + k * √(Var[id; μ]) ≤ x} ≤ oneSidedVPBound k := by
  obtain ⟨hσ, hν, hL2_ν, hmean_ν, hvar_ν⟩ := unimodal_standardize hμ hL2
  set σ := √(Var[id; μ])
  have h := vysochanskij_petunin_one_sided_ge hν hL2_ν hmean_ν hvar_ν k
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici] at h
  refine le_of_eq_of_le (congrArg μ.real ?_) h
  ext x; simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_Ici]
  rw [show -μ[id] / σ + σ⁻¹ * x = (x - μ[id]) / σ by field_simp; ring, le_div_iff₀ hσ]
  exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩

/-- **General one-sided Vysochanskij–Petunin deviation inequality**: for every square-integrable
unimodal probability measure `μ` with mode `m` and every `t ≥ 0`,
`μ.real {x | μ[id] + t ≤ x} ≤ oneSidedVPBound (t / √(Var[id; μ]))`. -/
theorem vysochanskij_petunin_one_sided_ge_of_memLp {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | μ[id] + t ≤ x} ≤ oneSidedVPBound (t / √(Var[id; μ])) := by
  obtain ⟨hσ, hν, hL2_ν, hmean_ν, hvar_ν⟩ := unimodal_standardize hμ hL2
  set σ := √(Var[id; μ])
  have h := vp_one_sided_nonneg hν hL2_ν hmean_ν hvar_ν (div_nonneg ht hσ.le)
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici] at h
  refine le_of_eq_of_le (congrArg μ.real ?_) h
  ext x; simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_Ici]
  rw [show -μ[id] / σ + σ⁻¹ * x = (x - μ[id]) / σ by field_simp; ring,
    div_le_div_iff_of_pos_right hσ]
  exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩

private lemma vp_two_sided_nonneg_mode {μ : Measure ℝ} {m k : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) (hm0 : 0 ≤ m) (hk : √(8 / 3) ≤ k) :
    μ.real {x | k ≤ |x|} ≤ 4 / (9 * k ^ 2) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _ : NullSingletonClass μ := hμ.nullSingletonClass
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity : (0 : ℝ) < √(8 / 3)) hk
  have hk_sq : 8 / 3 ≤ k ^ 2 := by
    calc (8 / 3 : ℝ) = (√(8 / 3)) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ k ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (8 / 3)]) hk
  have hset : {x : ℝ | k ≤ |x|} = Set.Iic (-k) ∪ Set.Ici k := by
    ext x; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  rw [hset, measureReal_union
    (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [Set.mem_Iic.mp hx1, Set.mem_Ici.mp hx2])
    measurableSet_Ici]
  rcases le_or_gt k m with hkm | hmk
  · obtain ⟨hμ_neg, hL2_neg, hmean_neg, hvar_neg⟩ := neg_unimodal_standardized hμ hL2 hmean hvar
    have hleft : μ.real (Set.Iic (-k)) ≤ 4 / (9 * (k ^ 2 + 1)) := by
      have h := vysochanskij_petunin_one_sided_ge hμ_neg hL2_neg hmean_neg hvar_neg k
      rw [oneSidedVPBound_of_sqrt_lt
          (lt_of_lt_of_le (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hk),
        map_measureReal_apply measurable_neg measurableSet_Ici] at h
      have hpre : (Neg.neg ⁻¹' Set.Ici k : Set ℝ) = Set.Iic (-k) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
        exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
      rwa [hpre] at h
    rcases isUnimodalMeasure_iff.mp hμ with ⟨f, hf, rfl⟩
    refine (add_le_add hleft (vp_case2_standardized hf hL2 hmean hvar hk_pos hkm)).trans ?_
    have hsum : 4 / (9 * (k ^ 2 + 1)) + (3 - k ^ 2) / (3 * (1 + k ^ 2)) =
        (13 - 3 * k ^ 2) / (9 * (k ^ 2 + 1)) := by
      have h1 : k ^ 2 + 1 ≠ 0 := by positivity
      have h2 : 1 + k ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k ^ 2 - 8 / 3)]
  · have hIic : μ.real (Set.Iic (-k)) = μ.real (Set.Iio (-k)) := by
      rw [← Set.Iio_union_right,
        measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
          (measurableSet_singleton _),
        measureReal_def (μ := μ) (s := {-k}), measure_singleton, ENNReal.toReal_zero, add_zero]
    have hm_sq : m ^ 2 ≤ 3 := by
      have h := sq_mode_sub_mean_le_three_mul_variance hμ hL2; rw [hmean, hvar] at h; nlinarith
    rcases isUnimodalMeasure_iff.mp hμ with ⟨f, hf, rfl⟩
    set I := Set.Ioo 0 (f m)
    obtain ⟨hint_u1, hint_v1, _⟩ := integrableOn_slice_widths hf
    rw [hIic, measureReal_Iio_eq_slice hf (by linarith : -k ≤ m),
      measureReal_Ici_eq_slice hf hmk.le]
    have hint_l := integrableOn_max_sub measurableSet_Ioo hint_u1 (aemeasurable_sliceLeft hf)
      (fun _ hr ↦ sliceLeft_nonneg hf hr) (m - -k) (by linarith)
    have hint_r := integrableOn_max_sub measurableSet_Ioo hint_v1 (aemeasurable_sliceRight hf)
      (fun _ hr ↦ sliceRight_nonneg hf hr) (k - m) (by linarith)
    obtain ⟨hint_lin, heval_lin⟩ := integral_slice_lincomb hf hL2 16 (48 * m) (36 * m ^ 2)
    have h4m : 0 < 4 - m ^ 2 := by linarith
    have hpt : ∀ r ∈ I, 27 * k ^ 2 * (4 - m ^ 2) *
          (max (sliceLeft f m r - (m - -k)) 0 + max (sliceRight f m r - (k - m)) 0) ≤
        16 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
          48 * m * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
          36 * m ^ 2 * (sliceLeft f m r + sliceRight f m r) := fun r hr ↦ by
      have hu := sliceLeft_nonneg hf hr; have hv := sliceRight_nonneg hf hr
      have hmaj1 := vp_cubic_majorant_hi hk_sq (s := k * m) (y := k * sliceRight f m r)
        (by nlinarith) (by nlinarith [mul_pos (sq_pos_of_pos hk_pos) h4m])
        (mul_nonneg hk_pos.le hv)
      have hmaj2 := vp_cubic_majorant_hi hk_sq (s := -(k * m)) (y := k * sliceLeft f m r)
        (by nlinarith) (by nlinarith [mul_pos (sq_pos_of_pos hk_pos) h4m])
        (mul_nonneg hk_pos.le hu)
      rw [show k * sliceRight f m r - (k ^ 2 - k * m) = k * (sliceRight f m r - (k - m)) by ring,
        max_mul_zero hk_pos.le] at hmaj1
      rw [show k * sliceLeft f m r - (k ^ 2 - -(k * m)) =
        k * (sliceLeft f m r - (m - -k)) by ring, max_mul_zero hk_pos.le] at hmaj2
      refine le_of_mul_le_mul_left ?_ (pow_pos hk_pos 3)
      have hid_l : k ^ 3 * (27 * k ^ 2 * (4 - m ^ 2) *
          (max (sliceLeft f m r - (m - -k)) 0 + max (sliceRight f m r - (k - m)) 0)) =
          27 * k ^ 2 * (4 * k ^ 2 - (k * m) ^ 2) * (k * max (sliceRight f m r - (k - m)) 0) +
          27 * k ^ 2 * (4 * k ^ 2 - (-(k * m)) ^ 2) *
            (k * max (sliceLeft f m r - (m - -k)) 0) := by ring
      have hid_r : k ^ 3 * (16 * (sliceLeft f m r ^ 3 + sliceRight f m r ^ 3) +
          48 * m * (sliceRight f m r ^ 2 - sliceLeft f m r ^ 2) +
          36 * m ^ 2 * (sliceLeft f m r + sliceRight f m r)) =
          4 * (k * sliceRight f m r) * (2 * (k * sliceRight f m r) + 3 * (k * m)) ^ 2 +
          4 * (k * sliceLeft f m r) * (2 * (k * sliceLeft f m r) + 3 * -(k * m)) ^ 2 := by ring
      linarith
    have hmono := setIntegral_mono_on ((hint_l.fun_add hint_r).const_mul _) hint_lin
      measurableSet_Ioo hpt
    rw [integral_const_mul, integral_add hint_l hint_r, heval_lin, hmean, hvar] at hmono
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 3 * (4 - m ^ 2))

/-- **Standardized two-sided Vysochanskij–Petunin inequality** (Vysochanskij and Petunin 1980;
Pukelsheim 1994): for a unimodal probability measure `μ` with mode `m`, mean `0`, and variance
`1`, and every `k ≥ √(8 / 3)`, `μ.real {x | k ≤ |x|} ≤ 4 / (9 * k ^ 2)`. -/
theorem vysochanskij_petunin_two_sided_ge {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) {k : ℝ} (hk : √(8 / 3) ≤ k) :
    μ.real {x | k ≤ |x|} ≤ 4 / (9 * k ^ 2) := by
  rcases le_or_gt 0 m with hm0 | hm_neg
  · exact vp_two_sided_nonneg_mode hμ hL2 hmean hvar hm0 hk
  · obtain ⟨hμ_neg, hL2_neg, hmean_neg, hvar_neg⟩ := neg_unimodal_standardized hμ hL2 hmean hvar
    have h := vp_two_sided_nonneg_mode hμ_neg hL2_neg hmean_neg hvar_neg (by linarith) hk
    rw [map_measureReal_apply measurable_neg
      (measurableSet_le measurable_const continuous_abs.measurable)] at h
    have hpre : (Neg.neg ⁻¹' {x : ℝ | k ≤ |x|} : Set ℝ) = {x : ℝ | k ≤ |x|} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred, abs_neg]
    rwa [hpre] at h

/-- **General two-sided Vysochanskij–Petunin inequality** (`3σ` rule): for every square-integrable
unimodal probability measure `μ` with mode `m` and every `k ≥ √(8 / 3)`,
`μ.real {x | k * √(Var[id; μ]) ≤ |x - μ[id]|} ≤ 4 / (9 * k ^ 2)`. -/
theorem vysochanskij_petunin_two_sided_mul_stdDev {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) {k : ℝ} (hk : √(8 / 3) ≤ k) :
    μ.real {x | k * √(Var[id; μ]) ≤ |x - μ[id]|} ≤ 4 / (9 * k ^ 2) := by
  obtain ⟨hσ, hν, hL2_ν, hmean_ν, hvar_ν⟩ := unimodal_standardize hμ hL2
  set σ := √(Var[id; μ])
  have h := vysochanskij_petunin_two_sided_ge hν hL2_ν hmean_ν hvar_ν hk
  rw [map_measureReal_apply (by fun_prop)
    (measurableSet_le measurable_const continuous_abs.measurable)] at h
  refine le_of_eq_of_le (congrArg μ.real ?_) h
  ext x; simp only [Set.mem_ofPred, Set.mem_preimage]
  rw [show -μ[id] / σ + σ⁻¹ * x = (x - μ[id]) / σ by field_simp; ring,
    abs_div, abs_of_pos hσ, le_div_iff₀ hσ]

end VysochanskijPetunin

/-! ### Unimodal quantile bounds and the reflected unit-rate exponential benchmark -/

/-- **Standardized unimodal quantile upper bound**: for a unimodal probability measure `μ` with
mode `m`, mean `0`, and variance `1`, and every `γ ∈ (0, 1)`,
`μ.quantile (1 - γ) ≤ oneSidedVPQuantileBound γ`. -/
theorem unimodal_quantile_le {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ)
    (hmean : μ[id] = 0) (hvar : Var[id; μ] = 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    μ.quantile (1 - γ) ≤ oneSidedVPQuantileBound γ := by
  rw [Measure.quantile_le_iff μ (by linarith [hγ.2]) (by linarith [hγ.1])]
  have hcdf := one_sub_oneSidedVPBound_le_cdf hμ hL2 hmean hvar (oneSidedVPQuantileBound γ)
  rwa [oneSidedVPBound_oneSidedVPQuantileBound ⟨hγ.1, hγ.2.le⟩] at hcdf

/-- **General unimodal quantile upper bound**: for a square-integrable unimodal probability
measure `μ` with mode `m` and every `γ ∈ (0, 1)`,
`μ.quantile (1 - γ) ≤ μ[id] + oneSidedVPQuantileBound γ * √(Var[id; μ])`. -/
theorem unimodal_quantile_le_of_memLp {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hL2 : MemLp id 2 μ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    μ.quantile (1 - γ) ≤ μ[id] + oneSidedVPQuantileBound γ * √(Var[id; μ]) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨hσ, hν, hL2_ν, hmean_ν, hvar_ν⟩ := unimodal_standardize hμ hL2
  set σ := √(Var[id; μ])
  have hq := unimodal_quantile_le hν hL2_ν hmean_ν hvar_ν hγ
  rw [TauCeti.Probability.quantile_map_affine_pos (inv_pos.mpr hσ)
    (by linarith [hγ.2]) (by linarith [hγ.1])] at hq
  have hid : (-μ[id] / σ + σ⁻¹ * μ.quantile (1 - γ)) * σ = μ.quantile (1 - γ) - μ[id] := by
    field_simp; ring
  linarith [mul_le_mul_of_nonneg_right hq hσ.le]

/-- The **reflected unit-rate exponential law** `1 - Exp(1)`, a standardized skewed unimodal
probability measure on `ℝ` with mode `1`, mean `0`, variance `1`, and positive median
`1 - log 2`. -/
def reflectedStdExpMeasure : Measure ℝ := (expMeasure 1).map (fun x ↦ 1 - x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.reflectedStdExpMeasure`. -/
theorem reflectedStdExpMeasure_def :
    reflectedStdExpMeasure = (expMeasure 1).map (fun x ↦ 1 - x) := by rfl

/-- `reflectedStdExpMeasure` is a unimodal probability measure on `ℝ` with mode `1`. -/
theorem isUnimodalMeasure_reflectedStdExpMeasure :
    IsUnimodalMeasure reflectedStdExpMeasure 1 := by
  have h := isUnimodalMeasure_expMeasure_one.map_affine 1 (by norm_num : (-1 : ℝ) ≠ 0)
  rwa [show (fun x : ℝ ↦ 1 + (-1 : ℝ) * x) = fun x ↦ 1 - x by funext x; ring,
    mul_zero, add_zero] at h

/-- `reflectedStdExpMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureReflectedStdExpMeasure :
    IsProbabilityMeasure reflectedStdExpMeasure :=
  isUnimodalMeasure_reflectedStdExpMeasure.isProbabilityMeasure

private lemma reflectedStdExpMeasure_eq_map_affine :
    reflectedStdExpMeasure = (expMeasure 1).map (fun x ↦ 1 + (-1 : ℝ) * x) := by
  rw [reflectedStdExpMeasure_def]; congr 1; funext x; ring

/-- `reflectedStdExpMeasure` has finite second moment (`MemLp id 2`). -/
theorem memLp_id_two_reflectedStdExpMeasure : MemLp id 2 reflectedStdExpMeasure := by
  have _ := isUnimodalMeasure_expMeasure_one.isProbabilityMeasure
  rw [reflectedStdExpMeasure_eq_map_affine]
  exact (TauCeti.Probability.memLp_id_map_affine_iff (by norm_num)).mpr
    (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)

/-- `reflectedStdExpMeasure` has mean `0`. -/
theorem integral_id_reflectedStdExpMeasure : reflectedStdExpMeasure[id] = 0 := by
  have _ := isUnimodalMeasure_expMeasure_one.isProbabilityMeasure
  have hL1 : Integrable id (expMeasure 1) := memLp_one_iff_integrable.mp
    ((TauCeti.Probability.memLp_id_expMeasure zero_lt_one).mono_exponent one_le_two)
  change ∫ x, x ∂reflectedStdExpMeasure = 0
  rw [reflectedStdExpMeasure_eq_map_affine, TauCeti.Probability.integral_id_map_affine hL1,
    TauCeti.Probability.integral_id_expMeasure zero_lt_one]; norm_num

/-- `reflectedStdExpMeasure` has unit variance. -/
theorem variance_id_reflectedStdExpMeasure : Var[id; reflectedStdExpMeasure] = 1 := by
  have _ := isUnimodalMeasure_expMeasure_one.isProbabilityMeasure
  rw [reflectedStdExpMeasure_eq_map_affine, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_expMeasure zero_lt_one]; norm_num

private lemma cdf_reflectedStdExpMeasure (x : ℝ) :
    cdf reflectedStdExpMeasure x = if x ≤ 1 then Real.exp (x - 1) else 1 := by
  have _ := isUnimodalMeasure_expMeasure_one.isProbabilityMeasure
  rw [reflectedStdExpMeasure_def, Measure.cdf_map (expMeasure 1) (fun y ↦ 1 - y) (by fun_prop) x]
  have hpre : ((fun y : ℝ ↦ 1 - y) ⁻¹' Set.Iic x) = Set.Ici (1 - x) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
  have hIci : (expMeasure 1).real (Set.Ici (1 - x)) = (expMeasure 1).real (Set.Ioi (1 - x)) := by
    rw [← Set.Ioi_union_left,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton _),
      measureReal_def (μ := expMeasure 1) (s := {1 - x}), measure_singleton,
      ENNReal.toReal_zero, add_zero]
  rw [hpre, hIci, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (1 - x)]
  split_ifs with h1 h2 <;> [ (congr 1; ring); linarith; linarith; rfl ]

/-- Exact quantile function of `reflectedStdExpMeasure`: for `u ∈ (0, 1)`,
`reflectedStdExpMeasure.quantile u = 1 + Real.log u`. -/
theorem quantile_reflectedStdExpMeasure {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    reflectedStdExpMeasure.quantile u = 1 + Real.log u := by
  have hlog_neg : Real.log u < 0 := Real.log_neg hu.1 hu.2
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff reflectedStdExpMeasure hu.1 hu.2, cdf_reflectedStdExpMeasure,
      ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim,
      show 1 + Real.log u - 1 = Real.log u by ring, Real.exp_log hu.1]
  · set q := reflectedStdExpMeasure.quantile u
    have hle : u ≤ cdf reflectedStdExpMeasure q :=
      Measure.le_cdf_quantile reflectedStdExpMeasure hu.2
    rw [cdf_reflectedStdExpMeasure] at hle
    rcases le_or_gt q 1 with hq | hq
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim] at hle
      have hlog := Real.log_le_log hu.1 hle
      rw [Real.log_exp] at hlog; linarith
    · linarith

/-- The median of `reflectedStdExpMeasure` is strictly positive (`1 - log 2 > 0`). -/
theorem median_reflectedStdExpMeasure_pos : 0 < reflectedStdExpMeasure.quantile (1 / 2) := by
  rw [quantile_reflectedStdExpMeasure ⟨by norm_num, by norm_num⟩, one_div, Real.log_inv]
  linarith [(Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr
    (by linarith [Real.exp_one_gt_d9])]

end PaperLib.ProbabilityTheory

end
end
