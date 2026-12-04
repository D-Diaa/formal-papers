module

public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Quantile.Map

/-!
# Newsvendor Problem: Cost Functional, Integral Identity, Convexity, and Quantile Optimality

This module develops the one-period newsvendor expected cost model for a real-valued demand law
`μ : Measure ℝ`, unit shortage penalty `p`, and unit holding cost `h`:

`newsvendorCost μ p h S = ∫ x, (h * max (S - x) 0 + p * max (x - S) 0) ∂μ`.

1. **Cost functional and elementary properties**: integrability under finite measures with
   integrable identity (`PaperLib.ProbabilityTheory.integrable_newsvendorIntegrand`),
   nonnegativity, monotonicity in `p` and `h`, shift equivariance under `x ↦ x - c`, and
   shortage-reduction cost scaling.
2. **Interval-integral and regularity structure**: the Fubini representation
   `PaperLib.ProbabilityTheory.newsvendorCost_sub_eq_intervalIntegral`, convexity on `ℝ`, and
   global Lipschitz continuity (`PaperLib.ProbabilityTheory.lipschitzWith_newsvendorCost`,
   `PaperLib.ProbabilityTheory.continuous_newsvendorCost`).
3. **Critical-fractile quantile optimality**: the optimal base-stock level
   `PaperLib.ProbabilityTheory.newsvendorOptLevel μ p h = μ.quantile (p / (p + h))` and optimal
   cost `PaperLib.ProbabilityTheory.newsvendorOptCost`, global optimality, monotonicity, shift
   invariance, and shortage-discount stability
   (`PaperLib.ProbabilityTheory.le_newsvendorOptCost_sub`).
4. **Non-degeneracy characterization and witnesses**: equivalence between strictly positive optimal
   cost and non-Dirac demand (`PaperLib.ProbabilityTheory.newsvendorOptCost_pos_iff_not_dirac`),
   with explicit positive and Dirac-zero witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.newsvendorCost`,
  `PaperLib.ProbabilityTheory.integrable_newsvendorIntegrand`,
  `PaperLib.ProbabilityTheory.newsvendorCost_sub_eq_intervalIntegral`,
  `PaperLib.ProbabilityTheory.convexOn_newsvendorCost`,
  `PaperLib.ProbabilityTheory.lipschitzWith_newsvendorCost`,
  `PaperLib.ProbabilityTheory.continuous_newsvendorCost`
* `PaperLib.ProbabilityTheory.newsvendorOptLevel`,
  `PaperLib.ProbabilityTheory.newsvendorOptLevel_nonneg`,
  `PaperLib.ProbabilityTheory.newsvendorOptLevel_map_const_sub`,
  `PaperLib.ProbabilityTheory.newsvendorOptCost`,
  `PaperLib.ProbabilityTheory.isMinOn_newsvendorCost_newsvendorOptLevel`,
  `PaperLib.ProbabilityTheory.newsvendorOptCost_eq_sInf`,
  `PaperLib.ProbabilityTheory.le_newsvendorOptCost_sub`
* `PaperLib.ProbabilityTheory.newsvendorOptCost_dirac`,
  `PaperLib.ProbabilityTheory.newsvendorOptCost_pos_of_not_dirac`,
  `PaperLib.ProbabilityTheory.newsvendorOptCost_pos_iff_not_dirac`,
  `PaperLib.ProbabilityTheory.exists_newsvendorOptCost_pos`,
  `PaperLib.ProbabilityTheory.exists_newsvendorOptCost_dirac_zero`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Newsvendor Expected Cost Functional and Elementary Properties -/

section CostFunctional

/-- Expected newsvendor cost at base-stock level `S` under demand law `μ`, unit shortage
penalty `p`, and unit holding cost `h`. -/
noncomputable def newsvendorCost (μ : Measure ℝ) (p h S : ℝ) : ℝ :=
  ∫ x, (h * max (S - x) 0 + p * max (x - S) 0) ∂μ

/-- Function-level definitional unfolding of `PaperLib.ProbabilityTheory.newsvendorCost`. -/
theorem newsvendorCost_def (μ : Measure ℝ) (p h : ℝ) :
    newsvendorCost μ p h = fun S ↦ ∫ x, (h * max (S - x) 0 + p * max (x - S) 0) ∂μ := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.newsvendorCost`. -/
@[simp, grind =]
theorem newsvendorCost_apply (μ : Measure ℝ) (p h S : ℝ) :
    newsvendorCost μ p h S = ∫ x, (h * max (S - x) 0 + p * max (x - S) 0) ∂μ := (rfl)

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, the newsvendor cost
integrand `x ↦ h * max (S - x) 0 + p * max (x - S) 0` is `μ`-integrable for all `p, h, S`. -/
theorem integrable_newsvendorIntegrand {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable id μ) (p h S : ℝ) :
    Integrable (fun x ↦ h * max (S - x) 0 + p * max (x - S) 0) μ := by
  refine ((integrable_const ((|h| + |p|) * |S|)).add
    (hint.norm.const_mul (|h| + |p|))).mono' (by fun_prop) (ae_of_all μ fun x ↦ ?_)
  have hmax (a b : ℝ) : |max (a - b) 0| ≤ |a| + |b| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans ((abs_sub a b).trans (by linarith [abs_nonneg a])))
      (add_nonneg (abs_nonneg a) (abs_nonneg b))
  have h1 := hmax S x
  have h2 : |max (x - S) 0| ≤ |S| + |x| := by simpa only [add_comm |x| |S|] using hmax x S
  calc ‖h * max (S - x) 0 + p * max (x - S) 0‖
      = |h * max (S - x) 0 + p * max (x - S) 0| := Real.norm_eq_abs _
    _ ≤ |h| * |max (S - x) 0| + |p| * |max (x - S) 0| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |h| * (|S| + |x|) + |p| * (|S| + |x|) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg h))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg p))
    _ = (|h| + |p|) * |S| + (|h| + |p|) * ‖x‖ := by rw [Real.norm_eq_abs]; ring

/-- For nonnegative unit costs `0 ≤ p` and `0 ≤ h`, `newsvendorCost μ p h S` is nonnegative. -/
theorem newsvendorCost_nonneg (μ : Measure ℝ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (S : ℝ) :
    0 ≤ newsvendorCost μ p h S := by
  rw [newsvendorCost_apply]
  exact integral_nonneg fun x ↦
    add_nonneg (mul_nonneg hh (le_max_right _ _)) (mul_nonneg hp (le_max_right _ _))

/-- Monotonicity of `newsvendorCost` in the shortage penalty `p`. -/
theorem newsvendorCost_mono_left {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable id μ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) (h S : ℝ) :
    newsvendorCost μ p₁ h S ≤ newsvendorCost μ p₂ h S := by
  simp only [newsvendorCost_apply]
  exact integral_mono (integrable_newsvendorIntegrand hint p₁ h S)
    (integrable_newsvendorIntegrand hint p₂ h S) fun x ↦
      add_le_add_right (mul_le_mul_of_nonneg_right hp (le_max_right _ _)) _

/-- Monotonicity of `newsvendorCost` in the holding cost `h`. -/
theorem newsvendorCost_mono_right {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable id μ) (p : ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) (S : ℝ) :
    newsvendorCost μ p h₁ S ≤ newsvendorCost μ p h₂ S := by
  simp only [newsvendorCost_apply]
  exact integral_mono (integrable_newsvendorIntegrand hint p h₁ S)
    (integrable_newsvendorIntegrand hint p h₂ S) fun x ↦
      add_le_add_left (mul_le_mul_of_nonneg_right hh (le_max_right _ _)) _

/-- Shifting demand by `x ↦ x - c` translates the base-stock argument by `+c`. -/
theorem newsvendorCost_map_const_sub (μ : Measure ℝ) (c p h S : ℝ) :
    newsvendorCost (μ.map (fun x ↦ x - c)) p h S = newsvendorCost μ p h (S + c) := by
  simp only [newsvendorCost_apply]
  rw [integral_map (by fun_prop) (by fun_prop)]
  congr 1; ext x
  rw [show S - (x - c) = S + c - x by ring, show x - c - S = x - (S + c) by ring]

/-- Scaling property under shortage-penalty reduction: if `0 < p`, `0 ≤ δ ≤ p`, and `0 ≤ h`,
then `(1 - δ / p) * newsvendorCost μ p h S ≤ newsvendorCost μ (p - δ) h S`. -/
theorem newsvendorCost_le_const_mul (μ : Measure ℝ) {p δ : ℝ} (hp : 0 < p)
    (hδ0 : 0 ≤ δ) (hδp : δ ≤ p) {h : ℝ} (hh : 0 ≤ h) (S : ℝ) :
    (1 - δ / p) * newsvendorCost μ p h S ≤ newsvendorCost μ (p - δ) h S := by
  rcases eq_or_lt_of_le hδp with rfl | hlt
  · rw [div_self hp.ne', sub_self, zero_mul]
    exact newsvendorCost_nonneg μ (sub_nonneg.mpr le_rfl) hh S
  · let f₁ : ℝ → ℝ := fun x ↦ h * max (S - x) 0 + p * max (x - S) 0
    let f₂ : ℝ → ℝ := fun x ↦ h * max (S - x) 0 + (p - δ) * max (x - S) 0
    have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦
      add_nonneg (mul_nonneg hh (le_max_right _ _))
        (mul_nonneg (sub_nonneg.mpr hlt.le) (le_max_right _ _))
    have hpt : ∀ x, (1 - δ / p) * f₁ x ≤ f₂ x := fun x ↦ by
      have hhold : (1 - δ / p) * (h * max (S - x) 0) ≤ h * max (S - x) 0 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (sub_le_self 1 (div_nonneg hδ0 hp.le)) (mul_nonneg hh (le_max_right (S - x) 0))
      calc (1 - δ / p) * f₁ x
          = (1 - δ / p) * (h * max (S - x) 0) + ((1 - δ / p) * p) * max (x - S) 0 := by
            dsimp [f₁]; ring
        _ = (1 - δ / p) * (h * max (S - x) 0) + (p - δ) * max (x - S) 0 := by
            rw [show (1 - δ / p) * p = p - δ by field_simp]
        _ ≤ h * max (S - x) 0 + (p - δ) * max (x - S) 0 := add_le_add_left hhold _
    rw [newsvendorCost_apply, newsvendorCost_apply]
    change (1 - δ / p) * (∫ x, f₁ x ∂μ) ≤ ∫ x, f₂ x ∂μ
    by_cases hInt : Integrable f₁ μ
    · have hInt₂ : Integrable f₂ μ := hInt.mono' (by fun_prop) (ae_of_all μ fun x ↦ by
        rw [Real.norm_of_nonneg (hf₂_nn x)]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (sub_le_self p hδ0) (le_max_right _ _)) _)
      rw [← integral_const_mul]; exact integral_mono (hInt.const_mul _) hInt₂ hpt
    · rw [integral_undef hInt, mul_zero]; exact integral_nonneg hf₂_nn

end CostFunctional

/-! ### 2. Interval-Integral CDF Formula, Convexity, and Lipschitz Continuity -/

section IntegralFormulaAndRegularity

private lemma volume_real_Ioc_inter_Ici {S₁ S₂ x : ℝ} (hS : S₁ ≤ S₂) :
    (volume (Set.Ioc S₁ S₂ ∩ Set.Ici x)).toReal = max (S₂ - x) 0 - max (S₁ - x) 0 := by
  rcases le_or_gt x S₁ with hx₁ | hx₁
  · have heq : Set.Ioc S₁ S₂ ∩ Set.Ici x = Set.Ioc S₁ S₂ :=
      Set.inter_eq_left.mpr fun u hu ↦ hx₁.trans hu.1.le
    rw [heq, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hS),
      max_eq_left (sub_nonneg.mpr (hx₁.trans hS)), max_eq_left (sub_nonneg.mpr hx₁)]
    ring
  · rcases le_or_gt x S₂ with hx₂ | hx₂
    · have heq : Set.Ioc S₁ S₂ ∩ Set.Ici x = Set.Icc x S₂ := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hx₁.trans_le h1, h2⟩, h1⟩⟩
      rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx₂),
        max_eq_left (sub_nonneg.mpr hx₂), max_eq_right (sub_nonpos.mpr hx₁.le), sub_zero]
    · have hemp : Set.Ioc S₁ S₂ ∩ Set.Ici x = ∅ := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false, not_and]
        exact fun hu hxu ↦ hx₂.not_ge (hxu.trans hu.2)
      rw [hemp, measure_empty, ENNReal.toReal_zero, max_eq_right (sub_nonpos.mpr hx₂.le),
        max_eq_right (sub_nonpos.mpr (hS.trans hx₂.le)), sub_self]

private lemma isFiniteMeasure_restrict_Ioc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma newsvendorCost_sub_eq_intervalIntegral_of_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (p h : ℝ) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) :
    newsvendorCost μ p h S₂ - newsvendorCost μ p h S₁ =
      ∫ u in S₁..S₂, ((p + h) * cdf μ u - p) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc S₁ S₂)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict_Ioc S₁ S₂
  let R : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
  have hR : MeasurableSet R := measurableSet_le measurable_snd measurable_fst
  let H : ℝ × ℝ → ℝ := R.indicator (1 : ℝ × ℝ → ℝ)
  have hH : Integrable H (ν.prod μ) :=
    Integrable.of_bound (measurable_const.indicator hR).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ by by_cases hq : q ∈ R <;> simp [H, hq])
  have hfub : (∫ u, (∫ x, H (u, x) ∂μ) ∂ν) = ∫ x, (∫ u, H (u, x) ∂ν) ∂μ :=
    integral_integral_swap (f := fun u x ↦ H (u, x)) hH
  have hlhs_fub : (∫ u, (∫ x, H (u, x) ∂μ) ∂ν) = ∫ u in Set.Ioc S₁ S₂, cdf μ u := by
    refine integral_congr_ae (ae_of_all ν fun u ↦ ?_); dsimp only
    rw [show (fun x : ℝ ↦ H (u, x)) = (Set.Iic u).indicator (1 : ℝ → ℝ) from
      funext fun x ↦ by by_cases hxu : x ≤ u <;> simp [H, R, hxu],
      integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hrhs_fub :
      (∫ x, (∫ u, H (u, x) ∂ν) ∂μ) = ∫ x, (max (S₂ - x) 0 - max (S₁ - x) 0) ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_); dsimp only
    rw [show (fun u : ℝ ↦ H (u, x)) = (Set.Ici x).indicator (1 : ℝ → ℝ) from
      funext fun u ↦ by by_cases hxu : x ≤ u <;> simp [H, R, hxu],
      integral_indicator_one measurableSet_Ici, measureReal_def,
      Measure.restrict_apply measurableSet_Ici, Set.inter_comm, volume_real_Ioc_inter_Ici hS]
  have hint_pos₁ : Integrable (fun x : ℝ ↦ max (S₁ - x) 0) μ := by
    simpa only [zero_mul, one_mul, add_zero] using integrable_newsvendorIntegrand hint 0 1 S₁
  have hint_pos₂ : Integrable (fun x : ℝ ↦ max (S₂ - x) 0) μ := by
    simpa only [zero_mul, one_mul, add_zero] using integrable_newsvendorIntegrand hint 0 1 S₂
  have hdiff_pt : ∀ x : ℝ,
      (h * max (S₂ - x) 0 + p * max (x - S₂) 0) - (h * max (S₁ - x) 0 + p * max (x - S₁) 0) =
        (p + h) * (max (S₂ - x) 0 - max (S₁ - x) 0) - p * (S₂ - S₁) := fun x ↦ by
    have ha (S : ℝ) : max (x - S) 0 = max (S - x) 0 - (S - x) := by
      rcases le_total x S with hxs | hsx
      · rw [max_eq_right (sub_nonpos.mpr hxs), max_eq_left (sub_nonneg.mpr hxs)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hsx), max_eq_right (sub_nonpos.mpr hsx)]; ring
    rw [ha S₁, ha S₂]; ring
  have hdiff_int : Integrable (fun x : ℝ ↦ (p + h) * (max (S₂ - x) 0 - max (S₁ - x) 0)) μ :=
    (hint_pos₂.sub hint_pos₁).const_mul (p + h)
  have hdiff_eq :
      newsvendorCost μ p h S₂ - newsvendorCost μ p h S₁ =
        (p + h) * (∫ u in Set.Ioc S₁ S₂, cdf μ u) - p * (S₂ - S₁) := by
    rw [newsvendorCost_apply, newsvendorCost_apply,
      ← integral_sub (integrable_newsvendorIntegrand hint p h S₂)
        (integrable_newsvendorIntegrand hint p h S₁)]
    simp_rw [hdiff_pt]
    rw [integral_sub hdiff_int (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, ← hrhs_fub, ← hfub, hlhs_fub]
  have hcdf_int : Integrable (fun u ↦ cdf μ u) ν :=
    Integrable.of_bound (monotone_cdf μ).measurable.aestronglyMeasurable 1
      (ae_of_all ν fun u ↦ by rw [Real.norm_of_nonneg (cdf_nonneg μ u)]; exact cdf_le_one μ u)
  rw [hdiff_eq, intervalIntegral.integral_of_le hS]
  change _ = ∫ u, ((p + h) * cdf μ u - p) ∂ν
  rw [integral_sub (hcdf_int.const_mul (p + h)) (integrable_const p), integral_const_mul,
    integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hS), smul_eq_mul, mul_comm (S₂ - S₁) p]

/-- **Interval-integral representation of newsvendor cost increments**: for any Borel probability
measure `μ` on `ℝ` with integrable identity and any `p, h, S₁, S₂ : ℝ`,
`newsvendorCost μ p h S₂ - newsvendorCost μ p h S₁ = ∫ u in S₁..S₂, ((p + h) * cdf μ u - p)`. -/
theorem newsvendorCost_sub_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (p h S₁ S₂ : ℝ) :
    newsvendorCost μ p h S₂ - newsvendorCost μ p h S₁ =
      ∫ u in S₁..S₂, ((p + h) * cdf μ u - p) := by
  rcases le_or_gt S₁ S₂ with hS | hS
  · exact newsvendorCost_sub_eq_intervalIntegral_of_le hint p h hS
  · rw [intervalIntegral.integral_symm,
      ← newsvendorCost_sub_eq_intervalIntegral_of_le hint p h hS.le]
    ring

/-- Convexity of `newsvendorCost μ p h` on `ℝ` when `0 ≤ p` and `0 ≤ h`. -/
theorem convexOn_newsvendorCost {μ : Measure ℝ} [IsFiniteMeasure μ] (hint : Integrable id μ)
    {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) :
    ConvexOn ℝ Set.univ (newsvendorCost μ p h) := by
  have hpt (x : ℝ) :
      ConvexOn ℝ Set.univ (fun S ↦ h * max (S - x) 0 + p * max (x - S) 0) :=
    (((convexOn_id convex_univ).sub (concaveOn_const x convex_univ)).sup
        (convexOn_const 0 convex_univ) |>.smul hh).add
      (((convexOn_const x convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const 0 convex_univ) |>.smul hp)
  refine ⟨convex_univ, fun S₁ _ S₂ _ a b ha hb hab ↦ ?_⟩
  simp only [newsvendorCost_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_newsvendorIntegrand hint p h S₁).const_mul a)
      ((integrable_newsvendorIntegrand hint p h S₂).const_mul b)]
  exact integral_mono (integrable_newsvendorIntegrand hint p h (a * S₁ + b * S₂))
    (((integrable_newsvendorIntegrand hint p h S₁).const_mul a).add
      ((integrable_newsvendorIntegrand hint p h S₂).const_mul b))
    fun x ↦ (hpt x).2 (mem_univ S₁) (mem_univ S₂) ha hb hab

private lemma abs_newsvendorIntegrand_sub_le (p h S₁ S₂ x : ℝ) :
    |(h * max (S₁ - x) 0 + p * max (x - S₁) 0) -
        (h * max (S₂ - x) 0 + p * max (x - S₂) 0)| ≤
      max |p| |h| * |S₁ - S₂| := by
  wlog hle : S₂ ≤ S₁ generalizing S₁ S₂
  · rw [abs_sub_comm, abs_sub_comm S₁ S₂]; exact this S₂ S₁ (le_of_not_ge hle)
  have hmax :
      |(h * max (S₁ - x) 0 + p * max (x - S₁) 0) -
          (h * max (S₂ - x) 0 + p * max (x - S₂) 0)| ≤
        |h| * |max (S₁ - x) 0 - max (S₂ - x) 0| +
          |p| * |max (x - S₁) 0 - max (x - S₂) 0| := by
    rw [show (h * max (S₁ - x) 0 + p * max (x - S₁) 0) -
        (h * max (S₂ - x) 0 + p * max (x - S₂) 0) =
      h * (max (S₁ - x) 0 - max (S₂ - x) 0) +
        p * (max (x - S₁) 0 - max (x - S₂) 0) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  rcases le_or_gt x S₂ with hx₂ | hx₂
  · refine hmax.trans ?_
    rw [max_eq_right (sub_nonpos.mpr (hx₂.trans hle)), max_eq_right (sub_nonpos.mpr hx₂),
      max_eq_left (sub_nonneg.mpr (hx₂.trans hle)), max_eq_left (sub_nonneg.mpr hx₂),
      sub_self, abs_zero, mul_zero, add_zero, show S₁ - x - (S₂ - x) = S₁ - S₂ by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · rcases le_or_gt x S₁ with hx₁ | hx₁
    · refine hmax.trans ?_
      rw [max_eq_right (sub_nonpos.mpr hx₁), max_eq_left (sub_nonneg.mpr hx₂.le),
        max_eq_left (sub_nonneg.mpr hx₁), max_eq_right (sub_nonpos.mpr hx₂.le),
        sub_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hx₁),
        abs_of_nonneg (sub_nonneg.mpr hx₂.le), abs_of_nonneg (sub_nonneg.mpr hle)]
      calc |h| * (S₁ - x) + |p| * (x - S₂)
          ≤ max |p| |h| * (S₁ - x) + max |p| |h| * (x - S₂) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hx₁))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx₂.le))
        _ = max |p| |h| * (S₁ - S₂) := by ring
    · refine hmax.trans ?_
      rw [max_eq_left (sub_nonneg.mpr hx₁.le), max_eq_left (sub_nonneg.mpr (hle.trans hx₁.le)),
        max_eq_right (sub_nonpos.mpr hx₁.le), max_eq_right (sub_nonpos.mpr (hle.trans hx₁.le)),
        sub_self, abs_zero, mul_zero, zero_add,
        show x - S₁ - (x - S₂) = -(S₁ - S₂) by ring, abs_neg]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)

private lemma lipschitzWith_newsvendorCost_of_isFiniteMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable id μ) (p h : ℝ) :
    LipschitzWith (max ‖p‖₊ ‖h‖₊ * (μ.real Set.univ).toNNReal) (newsvendorCost μ p h) := by
  refine LipschitzWith.of_dist_le_mul fun S₁ S₂ ↦ ?_
  simp only [Real.dist_eq, newsvendorCost_apply]
  rw [NNReal.coe_mul, NNReal.coe_max, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.coe_toNNReal _ measureReal_nonneg,
    ← integral_sub (integrable_newsvendorIntegrand hint p h S₁)
      (integrable_newsvendorIntegrand hint p h S₂)]
  calc |∫ x, ((h * max (S₁ - x) 0 + p * max (x - S₁) 0) -
        (h * max (S₂ - x) 0 + p * max (x - S₂) 0)) ∂μ|
      = ‖∫ x, ((h * max (S₁ - x) 0 + p * max (x - S₁) 0) -
          (h * max (S₂ - x) 0 + p * max (x - S₂) 0)) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖(h * max (S₁ - x) 0 + p * max (x - S₁) 0) -
          (h * max (S₂ - x) 0 + p * max (x - S₂) 0)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, max |p| |h| * |S₁ - S₂| ∂μ :=
        integral_mono ((integrable_newsvendorIntegrand hint p h S₁).sub
          (integrable_newsvendorIntegrand hint p h S₂)).norm (integrable_const _) fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_newsvendorIntegrand_sub_le p h S₁ S₂ x
    _ = max |p| |h| * μ.real Set.univ * |S₁ - S₂| := by rw [integral_const, smul_eq_mul]; ring

/-- Global Lipschitz continuity of `newsvendorCost μ p h` with constant `max |p| |h|` under any
probability measure `μ` with integrable identity. -/
theorem lipschitzWith_newsvendorCost {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (p h : ℝ) :
    LipschitzWith (‖p‖₊ ⊔ ‖h‖₊) (newsvendorCost μ p h) := by
  have hlip := lipschitzWith_newsvendorCost_of_isFiniteMeasure hint p h
  have hK : max ‖p‖₊ ‖h‖₊ * (μ.real Set.univ).toNNReal = (‖p‖₊ ⊔ ‖h‖₊) := NNReal.eq (by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ measureReal_nonneg, probReal_univ, mul_one])
  rwa [hK] at hlip

/-- Continuity of `newsvendorCost μ p h` on `ℝ` under any finite measure `μ` with integrable
identity. -/
theorem continuous_newsvendorCost {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable id μ) (p h : ℝ) :
    Continuous (newsvendorCost μ p h) :=
  (lipschitzWith_newsvendorCost_of_isFiniteMeasure hint p h).continuous

end IntegralFormulaAndRegularity

/-! ### 3. Critical-Fractile Quantile Optimality and Optimal Cost -/

section Optimality

/-- Optimal base-stock level `μ.quantile (p / (p + h))` for the newsvendor problem with demand
law `μ`, shortage penalty `p`, and holding cost `h`. -/
noncomputable def newsvendorOptLevel (μ : Measure ℝ) (p h : ℝ) : ℝ :=
  μ.quantile (p / (p + h))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.newsvendorOptLevel`. -/
theorem newsvendorOptLevel_def (μ : Measure ℝ) (p h : ℝ) :
    newsvendorOptLevel μ p h = μ.quantile (p / (p + h)) := (rfl)

/-- If demand is supported almost surely on `[0, ∞)` and `0 < p`, `0 < h`, the optimal
base-stock level is nonnegative. -/
theorem newsvendorOptLevel_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    0 ≤ newsvendorOptLevel μ p h := by
  rw [newsvendorOptLevel_def]
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := ae_iff.mpr (by simpa [Set.Iio] using hμ)
  exact Set.ordConnected_Ici.quantile_mem hmem (div_pos hp (add_pos hp hh))
    ((div_lt_one (add_pos hp hh)).mpr (lt_add_of_pos_right p hh))

/-- Shifting demand by `x ↦ x - c` shifts the optimal base-stock level by `-c` when
`0 < p` and `0 < h`. -/
theorem newsvendorOptLevel_map_const_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    newsvendorOptLevel (μ.map (fun x ↦ x - c)) p h = newsvendorOptLevel μ p h - c := by
  rw [newsvendorOptLevel_def, newsvendorOptLevel_def]
  exact Measure.quantile_map_of_monotone (fun _ _ hxy ↦ sub_le_sub_right hxy c) (by fun_prop)
    (div_pos hp (add_pos hp hh)) ((div_lt_one (add_pos hp hh)).mpr (lt_add_of_pos_right p hh))

/-- Optimal expected newsvendor cost `newsvendorCost μ p h (newsvendorOptLevel μ p h)`. -/
noncomputable def newsvendorOptCost (μ : Measure ℝ) (p h : ℝ) : ℝ :=
  newsvendorCost μ p h (newsvendorOptLevel μ p h)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.newsvendorOptCost`. -/
theorem newsvendorOptCost_def (μ : Measure ℝ) (p h : ℝ) :
    newsvendorOptCost μ p h = newsvendorCost μ p h (newsvendorOptLevel μ p h) := (rfl)

/-- For nonnegative unit costs `0 ≤ p` and `0 ≤ h`, `newsvendorOptCost μ p h` is nonnegative. -/
theorem newsvendorOptCost_nonneg (μ : Measure ℝ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) :
    0 ≤ newsvendorOptCost μ p h :=
  newsvendorCost_nonneg μ hp hh (newsvendorOptLevel μ p h)

/-- **Newsvendor quantile optimality**: for any Borel probability measure `μ` on `ℝ` with
integrable identity and `0 < p`, `0 < h`, the critical-fractile quantile
`newsvendorOptLevel μ p h` minimizes `newsvendorCost μ p h` globally over `ℝ`. -/
theorem isMinOn_newsvendorCost_newsvendorOptLevel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    IsMinOn (newsvendorCost μ p h) Set.univ (newsvendorOptLevel μ p h) := by
  intro S _
  change newsvendorCost μ p h (newsvendorOptLevel μ p h) ≤ newsvendorCost μ p h S
  let q : ℝ := p / (p + h)
  have hph : 0 < p + h := add_pos hp hh
  have hq0 : 0 < q := div_pos hp hph
  have hq1 : q < 1 := (div_lt_one hph).mpr (lt_add_of_pos_right p hh)
  rw [← sub_nonneg, newsvendorCost_sub_eq_intervalIntegral hint p h (newsvendorOptLevel μ p h) S,
    newsvendorOptLevel_def]
  rcases le_or_gt (μ.quantile q) S with hle | hlt
  · refine intervalIntegral.integral_nonneg hle fun u hu ↦ ?_
    linarith [(div_le_iff₀ hph).mp ((Measure.quantile_le_iff μ hq0 hq1).mp hu.1)]
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
    linarith [(lt_div_iff₀ hph).mp ((Measure.lt_quantile_iff μ hq0 hq1).mp hu.2)]

/-- Global lower bound: `newsvendorOptCost μ p h ≤ newsvendorCost μ p h S` for every `S : ℝ`. -/
theorem newsvendorOptCost_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) (S : ℝ) :
    newsvendorOptCost μ p h ≤ newsvendorCost μ p h S :=
  isMinOn_newsvendorCost_newsvendorOptLevel hint hp hh (mem_univ S)

/-- Infimum characterization:
`newsvendorOptCost μ p h = sInf (Set.range (newsvendorCost μ p h))`. -/
theorem newsvendorOptCost_eq_sInf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    newsvendorOptCost μ p h = sInf (Set.range (newsvendorCost μ p h)) :=
  (IsLeast.csInf_eq (s := Set.range (newsvendorCost μ p h))
    ⟨⟨newsvendorOptLevel μ p h, rfl⟩, fun _ ⟨S, hS⟩ ↦ hS ▸ newsvendorOptCost_le hint hp hh S⟩).symm

/-- Monotonicity of `newsvendorOptCost` in the shortage penalty `p` when `0 < p₁` and `0 < h`. -/
theorem newsvendorOptCost_mono_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) {h : ℝ} (hh : 0 < h) :
    newsvendorOptCost μ p₁ h ≤ newsvendorOptCost μ p₂ h :=
  (newsvendorOptCost_le hint hp₁ hh (newsvendorOptLevel μ p₂ h)).trans
    (newsvendorCost_mono_left hint hp h (newsvendorOptLevel μ p₂ h))

/-- Monotonicity of `newsvendorOptCost` in the holding cost `h` when `0 < p` and `0 < h₁`. -/
theorem newsvendorOptCost_mono_right {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p : ℝ} (hp : 0 < p) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh : h₁ ≤ h₂) :
    newsvendorOptCost μ p h₁ ≤ newsvendorOptCost μ p h₂ :=
  (newsvendorOptCost_le hint hp hh₁ (newsvendorOptLevel μ p h₂)).trans
    (newsvendorCost_mono_right hint p hh (newsvendorOptLevel μ p h₂))

/-- Translation invariance of `newsvendorOptCost` under shifting demand by `x ↦ x - c` when
`0 < p` and `0 < h`. -/
theorem newsvendorOptCost_map_const_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    newsvendorOptCost (μ.map (fun x ↦ x - c)) p h = newsvendorOptCost μ p h := by
  rw [newsvendorOptCost_def, newsvendorOptLevel_map_const_sub μ c hp hh,
    newsvendorCost_map_const_sub, sub_add_cancel, newsvendorOptCost_def]

/-- Scaling stability of `newsvendorOptCost` under shortage-penalty discount `p ↦ p - δ` for
`0 ≤ δ < p`. -/
theorem le_newsvendorOptCost_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p h δ : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hδ0 : 0 ≤ δ) (hδp : δ < p) :
    (1 - δ / p) * newsvendorOptCost μ p h ≤ newsvendorOptCost μ (p - δ) h := by
  calc (1 - δ / p) * newsvendorOptCost μ p h
      ≤ (1 - δ / p) * newsvendorCost μ p h (newsvendorOptLevel μ (p - δ) h) :=
        mul_le_mul_of_nonneg_left (newsvendorOptCost_le hint hp hh _)
          (sub_nonneg.mpr ((div_le_one hp).mpr hδp.le))
    _ ≤ newsvendorCost μ (p - δ) h (newsvendorOptLevel μ (p - δ) h) :=
        newsvendorCost_le_const_mul μ hp hδ0 hδp.le hh.le _
    _ = newsvendorOptCost μ (p - δ) h := (newsvendorOptCost_def _ _ _).symm

end Optimality

/-! ### 4. Non-Degeneracy Characterization and Concrete Witnesses -/

section NonDegeneracyAndWitnesses

private lemma quantile_dirac_of_Ioo (c : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Measure.dirac c).quantile q = c := by
  have hcdf (x : ℝ) : cdf (Measure.dirac c) x = if c ≤ x then 1 else 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hx : c ≤ x <;> simp [hx]
  refine le_antisymm ?_ (not_lt.mp fun h ↦ ?_)
  · exact (Measure.quantile_le_iff (Measure.dirac c) hq0 hq1).mpr (by simp [hcdf, hq1.le])
  · have hle := Measure.le_cdf_quantile (Measure.dirac c) hq1
    rw [hcdf, ite_eq_right h.not_ge] at hle
    exact hq0.not_ge hle

/-- For any Dirac demand `Measure.dirac c` and `0 < p`, `0 < h`, the optimal newsvendor cost
vanishes. -/
theorem newsvendorOptCost_dirac (c : ℝ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    newsvendorOptCost (Measure.dirac c) p h = 0 := by
  have hph : 0 < p + h := add_pos hp hh
  rw [newsvendorOptCost_def, newsvendorOptLevel_def,
    quantile_dirac_of_Ioo c (div_pos hp hph) ((div_lt_one hph).mpr (lt_add_of_pos_right p hh)),
    newsvendorCost_apply, integral_dirac]
  simp

/-- Any non-Dirac probability demand law with integrable identity incurs strictly positive optimal
newsvendor cost when `0 < p` and `0 < h`. -/
theorem newsvendorOptCost_pos_of_not_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    0 < newsvendorOptCost μ p h := by
  refine lt_of_le_of_ne (newsvendorOptCost_nonneg μ hp.le hh.le) (Ne.symm fun hzero ↦ ?_)
  let S : ℝ := newsvendorOptLevel μ p h
  have hf_nn : (0 : ℝ → ℝ) ≤ fun x ↦ h * max (S - x) 0 + p * max (x - S) 0 := fun x ↦
    add_nonneg (mul_nonneg hh.le (le_max_right _ _)) (mul_nonneg hp.le (le_max_right _ _))
  have hae : ∀ᵐ x ∂μ, x = S := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hf_nn
      (integrable_newsvendorIntegrand hint p h S)).mp
      (by simpa only [newsvendorOptCost_def, newsvendorCost_apply] using hzero)] with x hx
    simp only [Pi.zero_apply] at hx
    have ha : 0 ≤ h * max (S - x) 0 := mul_nonneg hh.le (le_max_right _ _)
    have hb : 0 ≤ p * max (x - S) 0 := mul_nonneg hp.le (le_max_right _ _)
    have h1 : h * max (S - x) 0 = 0 := by linarith
    have h2 : p * max (x - S) 0 = 0 := by linarith
    exact le_antisymm
      (sub_nonpos.mp (max_eq_right_iff.mp ((mul_eq_zero.mp h2).resolve_left hp.ne')))
      (sub_nonpos.mp (max_eq_right_iff.mp ((mul_eq_zero.mp h1).resolve_left hh.ne')))
  have hdir : μ = Measure.dirac S := by
    have hnull : ∀ s : Set ℝ, MeasurableSet s → S ∉ s → μ s = 0 := fun s _ hs ↦
      measure_mono_null (fun x hxs ↦ by rintro rfl; exact hs hxs) (ae_iff.mp hae)
    simpa only [measure_univ, one_smul] using Measure.eq_smul_dirac_of_forall_notMem μ S hnull
  exact hnd S hdir

/-- Non-degeneracy characterization: for `0 < p`, `0 < h`, and a probability law `μ` with
integrable identity, `0 < newsvendorOptCost μ p h` holds if and only if `μ` is not a Dirac mass. -/
theorem newsvendorOptCost_pos_iff_not_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    0 < newsvendorOptCost μ p h ↔ ∀ c : ℝ, μ ≠ Measure.dirac c :=
  ⟨fun hpos c hμ ↦ by subst hμ; exact lt_irrefl 0 (newsvendorOptCost_dirac c hp hh ▸ hpos),
   newsvendorOptCost_pos_of_not_dirac hint hp hh⟩

/-- Non-vacuity witness: the fair Bernoulli law on `{0, 1}` with `p = h = 1` has strictly
positive optimal newsvendor cost. -/
theorem exists_newsvendorOptCost_pos :
    ∃ (μ : Measure ℝ) (p h : ℝ), IsProbabilityMeasure μ ∧ Integrable id μ ∧
      0 < p ∧ 0 < h ∧ 0 < newsvendorOptCost μ p h := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hint : Integrable id μ :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  refine ⟨μ, 1, 1, hprob, hint, zero_lt_one, zero_lt_one, ?_⟩
  refine newsvendorOptCost_pos_of_not_dirac hint zero_lt_one zero_lt_one fun c hc ↦ ?_
  by_cases hc0 : c = 0
  · subst hc0; have h1 := congrArg (fun ν : Measure ℝ ↦ ν {(1 : ℝ)}) hc; simp [μ] at h1
  · have h0 := congrArg (fun ν : Measure ℝ ↦ ν {(0 : ℝ)}) hc; simp [μ, Ne.symm hc0] at h0

/-- Negative non-tautology witness: the point mass `Measure.dirac 1` with `p = h = 1` achieves
optimal newsvendor cost `0`. -/
theorem exists_newsvendorOptCost_dirac_zero :
    ∃ (μ : Measure ℝ) (p h : ℝ), IsProbabilityMeasure μ ∧ Integrable id μ ∧
      0 < p ∧ 0 < h ∧ newsvendorOptCost μ p h = 0 :=
  ⟨Measure.dirac 1, 1, 1, inferInstance, integrable_dirac (by simp), zero_lt_one, zero_lt_one,
    newsvendorOptCost_dirac 1 zero_lt_one zero_lt_one⟩

end NonDegeneracyAndWitnesses

end PaperLib.ProbabilityTheory

end
