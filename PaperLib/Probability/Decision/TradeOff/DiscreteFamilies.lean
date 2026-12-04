module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.Decision.TradeOff.Tensor
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Hellinger Transforms, Poisson Thinning/Superposition, and Poisson Trade-Off Ordering

This module develops the Rényi / Hellinger transform data-processing inequalities for Csiszár
$f$-divergences and establishes exact Blackwell–trade-off domination characterizations for the
Poisson family (together with closed-form Hellinger transforms for Poisson and Binomial
experiments):

1. **Hellinger transform and data processing (`InformationTheory`)**:
   `InformationTheory.hellingerTransform`, `InformationTheory.hellingerTransform_comp_ge`
   (for $t \in [0, 1]$), `InformationTheory.hellingerTransform_comp_le` (for $t < 0$ or $t > 1$),
   closed-form evaluation on Poisson and Binomial experiments, and Hellinger-transform dominance
   from trade-off dominance via `exists_markovKernel_comp_eq_of_tradeOff_le`.
2. **Poisson thinning, superposition, endpoint slopes, and characterization (`ProbabilityTheory`)**:
   `ProbabilityTheory.poissonThinningKernel`, `ProbabilityTheory.poissonSuperpositionKernel`,
   their actions on `poissonMeasure`, exact linear tails near `0` and `1`, all four boundary slope
   limits, and the full equivalence between Poisson trade-off ordering, thinning-plus-superposition
   garbling, and the ratio/mean-gap characterization.

## Main declarations

- `InformationTheory.hellingerTransform`, `InformationTheory.hellingerTransform_comp_ge`,
  `InformationTheory.hellingerTransform_comp_le`,
  `InformationTheory.hellingerTransform_poissonMeasure`,
  `InformationTheory.hellingerTransform_poissonMeasure_le_of_tradeOff_le`,
  `InformationTheory.hellingerTransform_binomial`: Hellinger transform and DPI inequalities.
- `ProbabilityTheory.poissonThinningKernel`,
  `ProbabilityTheory.poissonThinningKernel_comp_poissonMeasure`,
  `ProbabilityTheory.poissonSuperpositionKernel`,
  `ProbabilityTheory.poissonSuperpositionKernel_comp_poissonMeasure`,
  `ProbabilityTheory.tradeOff_poissonMeasure_le_iff`,
  `ProbabilityTheory.tradeOff_poissonMeasure_le_iff_ratio`: Poisson kernels and ordering.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology unitInterval

namespace InformationTheory

/-! ### Hellinger transform and data-processing inequalities -/

section HellingerTransform

/-- The **Hellinger transform** of order `t : ℝ` of `(P, Q)`, defined as
`∫⁻ x, (Q.rnDeriv P x) ^ t ∂P` in `ℝ≥0∞`. -/
noncomputable def hellingerTransform {X : Type*} [MeasurableSpace X]
    (t : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, (Q.rnDeriv P x) ^ t ∂P

/-- Definitional unfolding of `InformationTheory.hellingerTransform`. -/
theorem hellingerTransform_def {X : Type*} [MeasurableSpace X]
    (t : ℝ) (P Q : Measure X) :
    hellingerTransform t P Q = ∫⁻ x, (Q.rnDeriv P x) ^ t ∂P := by rfl

/-- At order `t = 0`, `hellingerTransform 0 P Q = 1` for every probability measure `P`. -/
@[simp, grind =]
theorem hellingerTransform_zero {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] :
    hellingerTransform 0 P Q = 1 := by
  simp [hellingerTransform_def]

/-- At order `t = 1`, `hellingerTransform 1 P Q = 1` whenever `Q ≪ P` and `P, Q` are probability
measures. -/
theorem hellingerTransform_one {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    hellingerTransform 1 P Q = 1 := by
  simp [hellingerTransform_def, Measure.lintegral_rnDeriv hQP]

private lemma comp_absolutelyContinuous {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} (hQP : Q ≪ P) (R : Kernel X Y) :
    R ∘ₘ Q ≪ R ∘ₘ P := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable R)] at hPs ⊢
  have haeP : ∀ᵐ x ∂P, R x s = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe R hs)).mp hPs
  exact lintegral_eq_zero_of_ae_eq_zero (hQP.ae_le haeP)

private lemma convexOn_one_sub_rpow_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ 1 - u ^ t + t * (u - 1)) := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ -(u ^ t)) :=
    ((Real.concaveOn_rpow ht0 ht1).neg).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have haff : ConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ 1 + t * (u - 1)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h1 : 1 = a + b := hab.symm
    nlinarith
  convert hcvx.add haff using 1
  ext u
  simp only [Pi.add_apply]
  ring

private lemma nonneg_one_sub_rpow_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u : ℝ} (hu : 0 < u) : 0 ≤ 1 - u ^ t + t * (u - 1) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted ht0 (sub_nonneg.mpr ht1)
    hu.le zero_le_one (add_sub_cancel t 1)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  linarith

private lemma convexOn_rpow_Ioi_of_outside {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    ConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ u ^ t) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.ne'
  · rw [interior_Ioi]
    exact fun x hx ↦
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hev : deriv (fun u : ℝ ↦ u ^ t) =ᶠ[𝓝 x] fun u : ℝ ↦ t * u ^ (t - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦ t * u ^ (t - 1)) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt).const_mul t
    exact (hev.differentiableAt_iff.mpr hdiff).differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hev : deriv (fun u : ℝ ↦ u ^ t) =ᶠ[𝓝 x] fun u : ℝ ↦ t * u ^ (t - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    change 0 ≤ deriv (deriv (fun u : ℝ ↦ u ^ t)) x
    rw [hev.deriv_eq]
    have hder : HasDerivAt (fun u : ℝ ↦ t * u ^ (t - 1)) (t * ((t - 1) * x ^ (t - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul t
    rw [hder.deriv]
    have hcoeff : 0 ≤ t * (t - 1) := by rcases ht with ht | ht <;> nlinarith
    have hrpow : 0 ≤ x ^ (t - 1 - 1) := Real.rpow_nonneg hx.le _
    nlinarith

private lemma convexOn_rpow_sub_aff {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    ConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ u ^ t - t * (u - 1) - 1) := by
  have haff : ConcaveOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ t * (u - 1) + 1) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination (1 - t) * hab)
  convert (convexOn_rpow_Ioi_of_outside ht).sub haff using 1
  ext u
  simp only [Pi.sub_apply]
  ring

private lemma nonneg_rpow_sub_aff {t : ℝ} (ht : t < 0 ∨ 1 < t) {u : ℝ} (hu : 0 < u) :
    0 ≤ u ^ t - t * (u - 1) - 1 := by
  rcases ht with ht0 | ht1
  · set s : ℝ := -t
    have hs : 0 < s := neg_pos.mpr ht0
    have h1s : 0 < 1 + s := by linarith
    have hw1 : 0 ≤ 1 / (1 + s) := by positivity
    have hw2 : 0 ≤ s / (1 + s) := by positivity
    have hsum : 1 / (1 + s) + s / (1 + s) = 1 := by field_simp [h1s.ne']
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hu.le (-s)) hu.le hsum
    have hprod : (u ^ (-s)) ^ (1 / (1 + s)) * u ^ (s / (1 + s)) = 1 := by
      rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu]
      have hexp : (-s) * (1 / (1 + s)) + s / (1 + s) = 0 := by
        field_simp [h1s.ne']
        ring
      rw [hexp, Real.rpow_zero]
    rw [hprod] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm h1s.le
    have hlhs : (1 + s) * (1 / (1 + s) * u ^ (-s) + s / (1 + s) * u) = u ^ (-s) + s * u := by
      field_simp [h1s.ne']
    rw [mul_one, hlhs] at hmul
    dsimp [s] at hmul
    rw [neg_neg] at hmul
    linarith
  · have hw1 : 0 ≤ 1 / t := by positivity
    have hw2 : 0 ≤ 1 - 1 / t := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans ht1)).mpr ht1.le)
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hu.le t) zero_le_one (add_sub_cancel (1 / t) 1)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hu.le,
      mul_one_div_cancel (zero_lt_one.trans ht1).ne', Real.rpow_one] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm (zero_lt_one.trans ht1).le
    have hrhs : t * (1 / t * u ^ t + (1 - 1 / t)) = u ^ t + t - 1 := by
      field_simp [(zero_lt_one.trans ht1).ne']
      ring
    rw [hrhs] at hmul
    linarith

private lemma fDiv_add_hellingerTransform_eq_one {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let g : ℝ → ℝ := fun u ↦ 1 - u ^ t + t * (u - 1)
    fDiv g Q P + hellingerTransform t P Q = 1 := by
  intro g
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_one_sub_rpow_add ht0.le ht1.le
  have hg1 : g 1 = 0 := by simp [g]
  have hg0 : ∀ u > 0, (0 : ℝ) * (u - 1) ≤ g u := fun u hu ↦ by
    rw [zero_mul]
    exact nonneg_one_sub_rpow_add ht0.le ht1.le hu
  have hg_at0 : fDivShifted g 0 0 = ENNReal.ofReal (1 - t) := by
    have htend_sh := (continuousOn_fDivShifted hg_cvx hg1 hg0).continuousWithinAt
      (mem_Ici.mpr le_rfl)
    have htend_gt : Tendsto (fDivShifted g 0) (𝓝[>] 0) (𝓝 (fDivShifted g 0 0)) :=
      htend_sh.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hrhs : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (g u)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (1 - t))) := by
      have hc : Continuous (fun u : ℝ ↦ ENNReal.ofReal (g u)) := by
        refine ENNReal.continuous_ofReal.comp ?_
        exact ((continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr ht0.le)).add
          (continuous_const.mul (continuous_id.sub continuous_const)))
      have hg_zero : g 0 = 1 - t := by
        simp [g, Real.zero_rpow ht0.ne']
        ring
      simpa [hg_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : fDivShifted g 0 =ᶠ[𝓝[>] 0] fun u ↦ ENNReal.ofReal (g u) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [fDivShifted_of_pos g 0 hu, zero_mul, sub_zero]
    exact tendsto_nhds_unique (htend_gt.congr' hev) hrhs
  rw [fDiv_eq_lintegral_of_subgrad hg_cvx hg1 hg0 hQP, hellingerTransform_def]
  have hm1 : Measurable (fun x ↦ fDivShifted g 0 (Q.rnDeriv P x).toReal) :=
    (measurable_fDivShifted hg_cvx 0).comp ((Q.measurable_rnDeriv P).ennreal_toReal)
  rw [← lintegral_add_left hm1]
  have hpt : (fun x ↦ fDivShifted g 0 (Q.rnDeriv P x).toReal + (Q.rnDeriv P x) ^ t) =ᵐ[P]
      fun x ↦ ENNReal.ofReal (1 - t) + ENNReal.ofReal t * Q.rnDeriv P x := by
    filter_upwards [Q.rnDeriv_ne_top P] with x hx
    let r := Q.rnDeriv P x
    let u := r.toReal
    change fDivShifted g 0 u + r ^ t = ENNReal.ofReal (1 - t) + ENNReal.ofReal t * r
    have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
    have hu_eq : ENNReal.ofReal u = r := ENNReal.ofReal_toReal hx
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hu0' : u = 0 := hu0.symm
      have hr0 : r = 0 := by rw [← hu_eq, hu0', ENNReal.ofReal_zero]
      rw [hu0', hg_at0, hr0, ENNReal.zero_rpow_of_pos ht0, mul_zero, add_zero]
    · rw [fDivShifted_of_pos g 0 hu_pos, zero_mul, sub_zero]
      conv_rhs => rw [← hu_eq, ← ENNReal.ofReal_mul ht0.le]
      conv_lhs => rhs; rw [← hu_eq, ENNReal.ofReal_rpow_of_pos hu_pos]
      rw [← ENNReal.ofReal_add (nonneg_one_sub_rpow_add ht0.le ht1.le hu_pos)
          (Real.rpow_nonneg hu_pos.le t),
        ← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) (mul_nonneg ht0.le hu_pos.le)]
      congr 1
      change 1 - u ^ t + t * (u - 1) + u ^ t = 1 - t + t * u
      ring
  rw [lintegral_congr_ae hpt, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (Q.measurable_rnDeriv P), Measure.lintegral_rnDeriv hQP,
    measure_univ, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) ht0.le]
  simp

private lemma fDiv_add_one_eq_hellingerTransform {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    let h : ℝ → ℝ := fun u ↦ u ^ t - t * (u - 1) - 1
    fDiv h Q P + 1 = hellingerTransform t P Q := by
  intro h
  have hh_cvx : ConvexOn ℝ (Set.Ioi 0) h := convexOn_rpow_sub_aff ht
  have hh1 : h 1 = 0 := by simp [h]
  have hh0 : ∀ u > 0, (0 : ℝ) * (u - 1) ≤ h u := fun u hu ↦ by
    rw [zero_mul]
    exact nonneg_rpow_sub_aff ht hu
  rw [fDiv_eq_lintegral_of_subgrad hh_cvx hh1 hh0 hQP, hellingerTransform_def]
  have hm1 : Measurable (fun x ↦ fDivShifted h 0 (Q.rnDeriv P x).toReal) :=
    (measurable_fDivShifted hh_cvx 0).comp ((Q.measurable_rnDeriv P).ennreal_toReal)
  have hm2 : Measurable (fun x ↦ (Q.rnDeriv P x) ^ t) :=
    (Q.measurable_rnDeriv P).pow_const t
  rcases ht with ht0 | ht1
  · have hh_at0 : fDivShifted h 0 0 = ⊤ := by
      rw [fDivShifted_of_nonpos h 0 le_rfl]
      by_contra hne
      let S := ⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s - 0 * (s - 1))
      change S ≠ ⊤ at hne
      let M : ℝ := S.toReal
      have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
      have hM_ge : ∀ s : Set.Ioo (0 : ℝ) 1, h s ≤ M := fun s ↦ by
        have hle : ENNReal.ofReal (h s - 0 * (s - 1)) ≤ S :=
          le_iSup (fun r : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (h r - 0 * (r - 1))) s
        have hle' := ENNReal.toReal_mono hne hle
        rw [zero_mul, sub_zero, ENNReal.toReal_ofReal (nonneg_rpow_sub_aff (Or.inl ht0) s.2.1)]
          at hle'
        exact hle'
      have hs_pos : 0 < -t := neg_pos.mpr ht0
      have hnn : 0 ≤ M + 1 - t := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1 - t) ^ (1 / (-t)))
      have hn1 : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
      have hn_lt : (n + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hpow_gt : M + 1 - t < ((n + 2 : ℝ)⁻¹) ^ t := by
        have hn2 : (M + 1 - t) ^ (1 / (-t)) < (n + 2 : ℝ) := hn.trans (by linarith)
        have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hnn _) hn2 hs_pos
        rw [← Real.rpow_mul hnn, one_div_mul_cancel hs_pos.ne', Real.rpow_one] at hrpow
        have heq : ((n + 2 : ℝ)⁻¹) ^ t = (n + 2 : ℝ) ^ (-t) := by
          rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
        rwa [heq]
      have hval := hM_ge ⟨(n + 2 : ℝ)⁻¹, hn1, hn_lt⟩
      have hbound : h ((n + 2 : ℝ)⁻¹) ≥ ((n + 2 : ℝ)⁻¹) ^ t + t - 1 := by
        dsimp [h]
        nlinarith
      linarith
    have hpt : (fun x ↦ fDivShifted h 0 (Q.rnDeriv P x).toReal + ENNReal.ofReal (1 - t)) =ᵐ[P]
        fun x ↦ (Q.rnDeriv P x) ^ t + ENNReal.ofReal (-t) * Q.rnDeriv P x := by
      filter_upwards [Q.rnDeriv_ne_top P] with x hx
      let r := Q.rnDeriv P x
      let u := r.toReal
      change fDivShifted h 0 u + ENNReal.ofReal (1 - t) = r ^ t + ENNReal.ofReal (-t) * r
      have hu_eq : ENNReal.ofReal u = r := ENNReal.ofReal_toReal hx
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := r)) with hu0 | hu_pos
      · have hu0' : u = 0 := hu0.symm
        have hr0 : r = 0 := by rw [← hu_eq, hu0', ENNReal.ofReal_zero]
        rw [hu0', hh_at0, top_add, hr0, ENNReal.zero_rpow_of_neg ht0, mul_zero, add_zero]
      · rw [fDivShifted_of_pos h 0 hu_pos, zero_mul, sub_zero]
        conv_rhs => rw [← hu_eq, ENNReal.ofReal_rpow_of_pos hu_pos,
          ← ENNReal.ofReal_mul (neg_nonneg.mpr ht0.le)]
        rw [← ENNReal.ofReal_add (nonneg_rpow_sub_aff (Or.inl ht0) hu_pos) (by linarith),
          ← ENNReal.ofReal_add (Real.rpow_nonneg hu_pos.le t)
            (mul_nonneg (neg_nonneg.mpr ht0.le) hu_pos.le)]
        congr 1
        change u ^ t - t * (u - 1) - 1 + (1 - t) = u ^ t + -t * u
        ring
    have hint := lintegral_congr_ae hpt
    rw [lintegral_add_right _ measurable_const,
      lintegral_add_right _ ((Q.measurable_rnDeriv P).const_mul _),
      lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (Q.measurable_rnDeriv P), Measure.lintegral_rnDeriv hQP,
      measure_univ, mul_one] at hint
    have h1t : ENNReal.ofReal (1 - t) = 1 + ENNReal.ofReal (-t) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (neg_nonneg.mpr ht0.le),
        sub_eq_add_neg]
    rw [h1t, ← add_assoc] at hint
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hint
  · have hh_at0 : fDivShifted h 0 0 = ENNReal.ofReal (t - 1) := by
      have htend_sh := (continuousOn_fDivShifted hh_cvx hh1 hh0).continuousWithinAt
        (mem_Ici.mpr le_rfl)
      have htend_gt : Tendsto (fDivShifted h 0) (𝓝[>] 0) (𝓝 (fDivShifted h 0 0)) :=
        htend_sh.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hrhs : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (h u)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (t - 1))) := by
        have hc : Continuous (fun u : ℝ ↦ ENNReal.ofReal (h u)) := by
          refine ENNReal.continuous_ofReal.comp ?_
          exact (((continuous_id.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans ht1).le).sub
            (continuous_const.mul (continuous_id.sub continuous_const))).sub continuous_const)
        have hh_zero : h 0 = t - 1 := by
          simp [h, Real.zero_rpow (zero_lt_one.trans ht1).ne']
        simpa [hh_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hev : fDivShifted h 0 =ᶠ[𝓝[>] 0] fun u ↦ ENNReal.ofReal (h u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [fDivShifted_of_pos h 0 hu, zero_mul, sub_zero]
      exact tendsto_nhds_unique (htend_gt.congr' hev) hrhs
    have hpt : (fun x ↦ fDivShifted h 0 (Q.rnDeriv P x).toReal + ENNReal.ofReal t * Q.rnDeriv P x)
        =ᵐ[P] fun x ↦ (Q.rnDeriv P x) ^ t + ENNReal.ofReal (t - 1) := by
      filter_upwards [Q.rnDeriv_ne_top P] with x hx
      let r := Q.rnDeriv P x
      let u := r.toReal
      change fDivShifted h 0 u + ENNReal.ofReal t * r = r ^ t + ENNReal.ofReal (t - 1)
      have hu_eq : ENNReal.ofReal u = r := ENNReal.ofReal_toReal hx
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := r)) with hu0 | hu_pos
      · have hu0' : u = 0 := hu0.symm
        have hr0 : r = 0 := by rw [← hu_eq, hu0', ENNReal.ofReal_zero]
        rw [hu0', hh_at0, hr0, mul_zero, add_zero,
          ENNReal.zero_rpow_of_pos (zero_lt_one.trans ht1), zero_add]
      · rw [fDivShifted_of_pos h 0 hu_pos, zero_mul, sub_zero]
        conv_lhs => rhs; rw [← hu_eq, ← ENNReal.ofReal_mul (zero_lt_one.trans ht1).le]
        conv_rhs => lhs; rw [← hu_eq, ENNReal.ofReal_rpow_of_pos hu_pos]
        rw [← ENNReal.ofReal_add (nonneg_rpow_sub_aff (Or.inr ht1) hu_pos)
            (mul_nonneg (zero_lt_one.trans ht1).le hu_pos.le),
          ← ENNReal.ofReal_add (Real.rpow_nonneg hu_pos.le t) (sub_nonneg.mpr ht1.le)]
        congr 1
        change u ^ t - t * (u - 1) - 1 + t * u = u ^ t + (t - 1)
        ring
    have hint := lintegral_congr_ae hpt
    rw [lintegral_add_left hm1, lintegral_const_mul _ (Q.measurable_rnDeriv P),
      Measure.lintegral_rnDeriv hQP, measure_univ, mul_one,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hint
    have ht_eq : ENNReal.ofReal t = 1 + ENNReal.ofReal (t - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr ht1.le)]
      congr 1
      ring
    rw [ht_eq, ← add_assoc] at hint
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hint

/-- **Hellinger transform data-processing inequality for `t ∈ [0, 1]`**:
for probability measures `Q ≪ P` and any Markov kernel `R`, garbling increases
`hellingerTransform`. -/
theorem hellingerTransform_comp_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (R : Kernel X Y) [IsMarkovKernel R]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hellingerTransform t P Q ≤ hellingerTransform t (R ∘ₘ P) (R ∘ₘ Q) := by
  have hRQP : R ∘ₘ Q ≪ R ∘ₘ P := comp_absolutelyContinuous hQP R
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rw [hellingerTransform_zero, hellingerTransform_zero]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [hellingerTransform_one P Q hQP, hellingerTransform_one (R ∘ₘ P) (R ∘ₘ Q) hRQP]
  let g : ℝ → ℝ := fun u ↦ 1 - u ^ t + t * (u - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_one_sub_rpow_add ht0 ht1
  have hg1 : g 1 = 0 := by simp [g]
  have hdpi : fDiv g (R ∘ₘ Q) (R ∘ₘ P) ≤ fDiv g Q P := fDiv_comp_right_le hg_cvx hg1 Q P R
  have hsum1 := fDiv_add_hellingerTransform_eq_one P Q hQP ht0' ht1'
  have hsum2 := fDiv_add_hellingerTransform_eq_one (R ∘ₘ P) (R ∘ₘ Q) hRQP ht0' ht1'
  have hf1_ne_top : fDiv g Q P ≠ ⊤ := fun htop ↦ by
    change fDiv g Q P + hellingerTransform t P Q = 1 at hsum1
    rw [htop, top_add] at hsum1
    exact ENNReal.top_ne_one hsum1
  have hf2_ne_top : fDiv g (R ∘ₘ Q) (R ∘ₘ P) ≠ ⊤ := (hdpi.trans_lt hf1_ne_top.lt_top).ne
  have h1 : hellingerTransform t P Q = 1 - fDiv g Q P := by
    change fDiv g Q P + hellingerTransform t P Q = 1 at hsum1
    rw [← hsum1, add_comm, ENNReal.add_sub_cancel_right hf1_ne_top]
  have h2 : hellingerTransform t (R ∘ₘ P) (R ∘ₘ Q) = 1 - fDiv g (R ∘ₘ Q) (R ∘ₘ P) := by
    change fDiv g (R ∘ₘ Q) (R ∘ₘ P) + hellingerTransform t (R ∘ₘ P) (R ∘ₘ Q) = 1 at hsum2
    rw [← hsum2, add_comm, ENNReal.add_sub_cancel_right hf2_ne_top]
  rw [h1, h2]
  exact tsub_le_tsub_left hdpi 1

/-- **Reverse Hellinger transform data-processing inequality for `t < 0` or `t > 1`**:
for probability measures `Q ≪ P` and any Markov kernel `R`, garbling decreases
`hellingerTransform`. -/
theorem hellingerTransform_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (R : Kernel X Y) [IsMarkovKernel R]
    {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    hellingerTransform t (R ∘ₘ P) (R ∘ₘ Q) ≤ hellingerTransform t P Q := by
  have hRQP : R ∘ₘ Q ≪ R ∘ₘ P := comp_absolutelyContinuous hQP R
  let h : ℝ → ℝ := fun u ↦ u ^ t - t * (u - 1) - 1
  have hh_cvx : ConvexOn ℝ (Set.Ioi 0) h := convexOn_rpow_sub_aff ht
  have hh1 : h 1 = 0 := by simp [h]
  have hdpi : fDiv h (R ∘ₘ Q) (R ∘ₘ P) ≤ fDiv h Q P := fDiv_comp_right_le hh_cvx hh1 Q P R
  have h1 := fDiv_add_one_eq_hellingerTransform P Q hQP ht
  have h2 := fDiv_add_one_eq_hellingerTransform (R ∘ₘ P) (R ∘ₘ Q) hRQP ht
  change fDiv h Q P + 1 = hellingerTransform t P Q at h1
  change fDiv h (R ∘ₘ Q) (R ∘ₘ P) + 1 = hellingerTransform t (R ∘ₘ P) (R ∘ₘ Q) at h2
  rw [← h2, ← h1]
  gcongr

private lemma poissonMeasure_singleton_ne_zero {a : ℝ≥0} (ha : 0 < a) (k : ℕ) :
    poissonMeasure a {k} ≠ 0 := by
  rw [poissonMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
  positivity

private lemma poissonMeasure_ac {a b : ℝ≥0} (ha : 0 < a) :
    poissonMeasure b ≪ poissonMeasure a := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
  have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦
    poissonMeasure_singleton_ne_zero ha k
      (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hk)).trans_eq h0) bot_le)
  simp [hemp]

/-- Closed-form Hellinger transform of two Poisson laws with positive rates `a, b > 0`:
`hellingerTransform t (poissonMeasure a) (poissonMeasure b) =
  ENNReal.ofReal (exp (-(1 - t) * a - t * b + b ^ t * a ^ (1 - t)))`. -/
theorem hellingerTransform_poissonMeasure (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    hellingerTransform t (poissonMeasure a) (poissonMeasure b) =
      ENNReal.ofReal (Real.exp (-(1 - t) * a - t * b + (b : ℝ) ^ t * (a : ℝ) ^ (1 - t))) := by
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hrn : ∀ k : ℕ, ((poissonMeasure b).rnDeriv (poissonMeasure a) k) ^ t =
      ENNReal.ofReal ((Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) ^ t) := fun k ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (poissonMeasure_singleton_ne_zero ha k)
        (measure_ne_top _ _),
      poissonMeasure_singleton, poissonMeasure_singleton]
    have hpos_den : 0 < Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) := by positivity
    rw [← ENNReal.ofReal_div_of_pos hpos_den]
    have hdiv : (Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ)) /
        (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ)) =
        Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k := by
      have hk : (k ! : ℝ) ≠ 0 := by positivity
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (a : ℝ), div_pow]
      field_simp [hk, ha'.ne']
    rw [hdiv, ENNReal.ofReal_rpow_of_pos (by positivity)]
  rw [hellingerTransform_def]
  have hcongr : (fun k ↦ ((poissonMeasure b).rnDeriv (poissonMeasure a) k) ^ t) =
      fun k ↦ ENNReal.ofReal ((Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) ^ t) :=
    funext hrn
  rw [hcongr]
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / k ! *
      (Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) ^ t)
      (Real.exp (-(1 - t) * a - t * b + (b : ℝ) ^ t * (a : ℝ) ^ (1 - t))) := by
    have hterm : (fun k : ℕ ↦ Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / k ! *
        (Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) ^ t) =
        fun k : ℕ ↦ Real.exp (-(1 - t) * a - t * b) *
          (((b : ℝ) ^ t * (a : ℝ) ^ (1 - t)) ^ k / (k ! : ℝ)) := by
      ext k
      have hpow : (((b : ℝ) / a) ^ (k : ℝ)) ^ t = ((b : ℝ) ^ t / (a : ℝ) ^ t) ^ k := by
        rw [← Real.rpow_mul (by positivity), mul_comm (k : ℝ) t, Real.rpow_mul (by positivity),
          Real.rpow_natCast, Real.div_rpow hb'.le ha'.le]
      have ha_pow : (b : ℝ) ^ t / (a : ℝ) ^ t * (a : ℝ) = (b : ℝ) ^ t * (a : ℝ) ^ (1 - t) := by
        rw [Real.rpow_sub ha', Real.rpow_one]
        ring
      have hexp : Real.exp (-(a : ℝ)) * Real.exp (((a : ℝ) - b) * t) =
          Real.exp (-(1 - t) * a - t * b) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
        ← Real.rpow_natCast ((b : ℝ) / a) k, hpow]
      calc Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) *
            (Real.exp (((a : ℝ) - b) * t) * ((b : ℝ) ^ t / (a : ℝ) ^ t) ^ k)
          = (Real.exp (-(a : ℝ)) * Real.exp (((a : ℝ) - b) * t)) *
              ((((b : ℝ) ^ t / (a : ℝ) ^ t * (a : ℝ)) ^ k) / (k ! : ℝ)) := by
            rw [mul_pow]
            ring
        _ = Real.exp (-(1 - t) * a - t * b) *
              (((b : ℝ) ^ t * (a : ℝ) ^ (1 - t)) ^ k / (k ! : ℝ)) := by rw [hexp, ha_pow]
    rw [hterm]
    have hbase := (NormedSpace.expSeries_div_hasSum_exp ((b : ℝ) ^ t * (a : ℝ) ^ (1 - t))).mul_left
      (Real.exp (-(1 - t) * a - t * b))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hbase
    exact hbase
  exact TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (fun k ↦ Real.rpow_nonneg (by positivity) t) a hsum

/-- **Poisson Hellinger-transform dominance from trade-off dominance**: if
`tradeOff (poissonMeasure a) (poissonMeasure b) ≤ tradeOff (poissonMeasure c) (poissonMeasure d)`
on `[0, 1]` with `0 < a`, then `hellingerTransform` satisfies the data-processing inequalities
for all `t ∈ [0, 1]` and reverse inequalities for `t < 0 ∨ 1 < t`. -/
theorem hellingerTransform_poissonMeasure_le_of_tradeOff_le {a b c d : ℝ≥0} (ha : 0 < a)
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff (poissonMeasure a) (poissonMeasure b) α ≤
        tradeOff (poissonMeasure c) (poissonMeasure d) α) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      hellingerTransform t (poissonMeasure a) (poissonMeasure b) ≤
        hellingerTransform t (poissonMeasure c) (poissonMeasure d)) ∧
    (∀ t : ℝ, t < 0 ∨ 1 < t →
      hellingerTransform t (poissonMeasure c) (poissonMeasure d) ≤
        hellingerTransform t (poissonMeasure a) (poissonMeasure b)) := by
  obtain ⟨R, hR, hRa, hRb⟩ := (exists_markovKernel_comp_eq_of_tradeOff_le
    (poissonMeasure a) (poissonMeasure b) (poissonMeasure c) (poissonMeasure d)).mp hdom
  have hac : poissonMeasure b ≪ poissonMeasure a := poissonMeasure_ac ha
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hellingerTransform_comp_ge (poissonMeasure a) (poissonMeasure b) hac R ht.1 ht.2
    rwa [hRa, hRb] at h
  · have h := hellingerTransform_comp_le (poissonMeasure a) (poissonMeasure b) hac R ht
    rwa [hRa, hRb] at h

/-- Closed-form Hellinger transform of two Binomial laws `binomial n a` and `binomial n b`
with interior success probabilities `a, b ∈ (0, 1)`. -/
theorem hellingerTransform_binomial (n : ℕ) {a b : unitInterval}
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    hellingerTransform t (binomial n a) (binomial n b) =
      ENNReal.ofReal
        (((b : ℝ) ^ t * (a : ℝ) ^ (1 - t) + (1 - (b : ℝ)) ^ t * (1 - (a : ℝ)) ^ (1 - t)) ^ n) := by
  have ha0 : (0 : ℝ) < a := ha.1
  have ha1 : (0 : ℝ) < 1 - (a : ℝ) := sub_pos.mpr ha.2
  have hb0 : (0 : ℝ) < b := hb.1
  have hb1 : (0 : ℝ) < 1 - (b : ℝ) := sub_pos.mpr hb.2
  rw [hellingerTransform_def, lintegral_countable']
  have hterm : ∀ k : ℕ, ((binomial n b).rnDeriv (binomial n a) k) ^ t * (binomial n a) {k} =
      if k ∈ Finset.Iic n then ENNReal.ofReal
        ((n.choose k : ℝ) * ((b : ℝ) ^ t * (a : ℝ) ^ (1 - t)) ^ k *
          ((1 - (b : ℝ)) ^ t * (1 - (a : ℝ)) ^ (1 - t)) ^ (n - k)) else 0 := by
    intro k
    by_cases hk : k ∈ Finset.Iic n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      have hkn : k ≤ n := Finset.mem_Iic.mp hk
      have hch_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
      have ha_pos : (0 : ℝ) < (n.choose k : ℝ) * (a : ℝ) ^ k * (1 - (a : ℝ)) ^ (n - k) := by
        positivity
      have hb_pos : (0 : ℝ) < (n.choose k : ℝ) * (b : ℝ) ^ k * (1 - (b : ℝ)) ^ (n - k) := by
        positivity
      have ha_ne : binomial n a {k} ≠ 0 := by
        rw [binomial_singleton, ENNReal.ofReal_ne_zero_iff]
        exact ha_pos
      rw [Measure.rnDeriv_eq_measure_singleton_div ha_ne (measure_ne_top _ _),
        binomial_singleton, binomial_singleton, ← ENNReal.ofReal_div_of_pos ha_pos]
      have hdiv : ((n.choose k : ℝ) * (b : ℝ) ^ k * (1 - (b : ℝ)) ^ (n - k)) /
          ((n.choose k : ℝ) * (a : ℝ) ^ k * (1 - (a : ℝ)) ^ (n - k)) =
          ((b : ℝ) / a) ^ k * ((1 - (b : ℝ)) / (1 - (a : ℝ))) ^ (n - k) := by
        rw [div_pow, div_pow]
        field_simp [hch_pos.ne', ha0.ne', ha1.ne']
      rw [hdiv, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrp : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ),
          (((y / x) ^ m) ^ t) * x ^ m = (y ^ t * x ^ (1 - t)) ^ m := fun {x y} hx hy m ↦ by
        rw [← Real.rpow_natCast (y / x) m, ← Real.rpow_mul (by positivity), mul_comm (m : ℝ) t,
          Real.rpow_mul (by positivity), Real.rpow_natCast, Real.div_rpow hy.le hx.le,
          ← mul_pow, Real.rpow_sub hx, Real.rpow_one]
        congr 1
        ring
      rw [Real.mul_rpow (by positivity) (by positivity)]
      calc (((b : ℝ) / a) ^ k) ^ t * (((1 - (b : ℝ)) / (1 - a)) ^ (n - k)) ^ t *
            ((n.choose k : ℝ) * (a : ℝ) ^ k * (1 - (a : ℝ)) ^ (n - k))
          = (n.choose k : ℝ) * ((((b : ℝ) / a) ^ k) ^ t * (a : ℝ) ^ k) *
              ((((1 - (b : ℝ)) / (1 - a)) ^ (n - k)) ^ t * (1 - (a : ℝ)) ^ (n - k)) := by ring
        _ = (n.choose k : ℝ) * ((b : ℝ) ^ t * (a : ℝ) ^ (1 - t)) ^ k *
              ((1 - (b : ℝ)) ^ t * (1 - (a : ℝ)) ^ (1 - t)) ^ (n - k) := by
            rw [hrp ha0 hb0 k, hrp ha1 hb1 (n - k)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hgt : n < k := Nat.lt_of_not_ge (fun h ↦ hk (Finset.mem_Iic.mpr h))
      have ha0' : binomial n a {k} = 0 := by
        rw [binomial_singleton, Nat.choose_eq_zero_of_lt hgt]
        simp
      rw [ha0', mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Iic n) (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk),
    Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity),
    ← Nat.range_succ_eq_Iic]
  congr 1
  rw [add_pow ((b : ℝ) ^ t * (a : ℝ) ^ (1 - t)) ((1 - (b : ℝ)) ^ t * (1 - (a : ℝ)) ^ (1 - t)) n]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end HellingerTransform

end InformationTheory

namespace ProbabilityTheory

/-! ### Poisson thinning, superposition, endpoint slopes, and characterization -/

section PoissonKernels

/-- **Poisson thinning kernel**: sends `k : ℕ` to `binomial k s`. Composing with `poissonMeasure θ`
yields `poissonMeasure (s * θ)`. -/
@[expose]
noncomputable def poissonThinningKernel (s : unitInterval) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun k ↦ binomial k s

/-- Definitional unfolding of `ProbabilityTheory.poissonThinningKernel`. -/
lemma poissonThinningKernel_def (s : unitInterval) :
    poissonThinningKernel s = Kernel.ofFunOfCountable fun k ↦ binomial k s := by rfl

/-- Evaluation of `ProbabilityTheory.poissonThinningKernel` at `k : ℕ`. -/
@[simp, grind =]
lemma poissonThinningKernel_apply (s : unitInterval) (k : ℕ) :
    poissonThinningKernel s k = binomial k s := by rfl

instance (s : unitInterval) : IsMarkovKernel (poissonThinningKernel s) :=
  ⟨fun _ ↦ isProbabilityMeasure_binomial⟩

/-- **Poisson thinning identity**: passing `poissonMeasure θ` through `poissonThinningKernel s`
gives `poissonMeasure (⟨s, s.2.1⟩ * θ)`. -/
theorem poissonThinningKernel_comp_poissonMeasure (s : unitInterval) (θ : ℝ≥0) :
    poissonThinningKernel s ∘ₘ poissonMeasure θ = poissonMeasure (⟨s, s.2.1⟩ * θ) := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton m) (Kernel.aemeasurable _), lintegral_countable']
  let s' : ℝ≥0 := ⟨s, s.2.1⟩
  let t' : ℝ≥0 := ⟨1 - (s : ℝ), sub_nonneg.mpr s.2.2⟩
  let a : ℝ := Real.exp (-((s' * θ : ℝ≥0) : ℝ)) * ((s' * θ : ℝ≥0) : ℝ) ^ m / (m ! : ℝ)
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ k / (k ! : ℝ) *
      ((k.choose m : ℝ) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (k - m))) a := by
    rw [← hasSum_nat_add_iff' m]
    have hlow : ∑ k ∈ Finset.range m, Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ k / (k ! : ℝ) *
        ((k.choose m : ℝ) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (k - m)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
        simp
    rw [hlow, sub_zero]
    convert (hasSum_one_poissonMeasure (t' * θ)).mul_left a using 1
    · funext j
      have hfac : ((j + m)! : ℝ) = ((j + m).choose m : ℝ) * (j ! : ℝ) * (m ! : ℝ) := by
        exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial j m).symm
      have hch_ne : ((j + m).choose m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_left m j)).ne'
      have hs' : (s' : ℝ) = s := rfl
      have ht' : (t' : ℝ) = 1 - s := rfl
      have hexp : Real.exp (-(θ : ℝ)) =
          Real.exp (-((s' * θ : ℝ≥0) : ℝ)) * Real.exp (-((t' * θ : ℝ≥0) : ℝ)) := by
        rw [← Real.exp_add, NNReal.coe_mul, NNReal.coe_mul, hs', ht']
        congr 1
        ring
      have hpow : (θ : ℝ) ^ (j + m) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (j + m - m) =
          ((s' * θ : ℝ≥0) : ℝ) ^ m * ((t' * θ : ℝ≥0) : ℝ) ^ j := by
        rw [Nat.add_sub_cancel, pow_add, NNReal.coe_mul, NNReal.coe_mul, hs', ht', mul_pow,
          mul_pow]
        ring
      rw [hfac]
      simp only [a]
      rw [hexp]
      calc Real.exp (-((s' * θ : ℝ≥0) : ℝ)) * Real.exp (-((t' * θ : ℝ≥0) : ℝ)) *
              (θ : ℝ) ^ (j + m) / (((j + m).choose m : ℝ) * (j ! : ℝ) * (m ! : ℝ)) *
              (((j + m).choose m : ℝ) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (j + m - m))
          = (Real.exp (-((s' * θ : ℝ≥0) : ℝ)) * Real.exp (-((t' * θ : ℝ≥0) : ℝ))) *
              ((θ : ℝ) ^ (j + m) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (j + m - m)) /
              ((j ! : ℝ) * (m ! : ℝ)) *
              (((j + m).choose m : ℝ) / ((j + m).choose m : ℝ)) := by ring
        _ = (Real.exp (-((s' * θ : ℝ≥0) : ℝ)) * Real.exp (-((t' * θ : ℝ≥0) : ℝ))) *
              (((s' * θ : ℝ≥0) : ℝ) ^ m * ((t' * θ : ℝ≥0) : ℝ) ^ j) /
              ((j ! : ℝ) * (m ! : ℝ)) * 1 := by
            rw [hpow, div_self hch_ne]
        _ = (Real.exp (-((s' * θ : ℝ≥0) : ℝ)) * ((s' * θ : ℝ≥0) : ℝ) ^ m / (m ! : ℝ)) *
              (Real.exp (-((t' * θ : ℝ≥0) : ℝ)) * ((t' * θ : ℝ≥0) : ℝ) ^ j / (j ! : ℝ)) := by
            ring
    · rw [mul_one]
  have hlint : ∫⁻ k : ℕ, ENNReal.ofReal
      ((k.choose m : ℝ) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (k - m)) ∂poissonMeasure θ =
      ENNReal.ofReal a :=
    TauCeti.Probability.lintegral_ofReal_poissonMeasure
      (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (pow_nonneg s.2.1 _))
        (pow_nonneg (sub_nonneg.mpr s.2.2) _))
      θ hsum
  rw [lintegral_countable'] at hlint
  calc ∑' k : ℕ, (poissonThinningKernel s) k {m} * poissonMeasure θ {k}
      = ∑' k : ℕ, ENNReal.ofReal
          ((k.choose m : ℝ) * (s : ℝ) ^ m * (1 - (s : ℝ)) ^ (k - m)) * poissonMeasure θ {k} := by
        refine tsum_congr fun k ↦ ?_
        rw [poissonThinningKernel_apply, binomial_singleton]
    _ = ENNReal.ofReal a := hlint
    _ = poissonMeasure (s' * θ) {m} := (poissonMeasure_singleton (s' * θ) m).symm

/-- **Poisson superposition kernel**: sends `k : ℕ` to `(poissonMeasure r).map (k + ·)`.
Composing with `poissonMeasure θ` yields `poissonMeasure (θ + r)`. -/
@[expose]
noncomputable def poissonSuperpositionKernel (r : ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun k ↦ (poissonMeasure r).map (k + ·)

/-- Definitional unfolding of `ProbabilityTheory.poissonSuperpositionKernel`. -/
lemma poissonSuperpositionKernel_def (r : ℝ≥0) :
    poissonSuperpositionKernel r = Kernel.ofFunOfCountable fun k ↦ (poissonMeasure r).map (k + ·) :=
  by rfl

/-- Evaluation of `ProbabilityTheory.poissonSuperpositionKernel` at `k : ℕ`. -/
@[simp, grind =]
lemma poissonSuperpositionKernel_apply (r : ℝ≥0) (k : ℕ) :
    poissonSuperpositionKernel r k = (poissonMeasure r).map (k + ·) := by rfl

instance (r : ℝ≥0) : IsMarkovKernel (poissonSuperpositionKernel r) :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff .of_discrete).2 inferInstance⟩

/-- **Poisson superposition identity**: passing `poissonMeasure θ` through
`poissonSuperpositionKernel r` gives `poissonMeasure (θ + r)`. -/
theorem poissonSuperpositionKernel_comp_poissonMeasure (r θ : ℝ≥0) :
    poissonSuperpositionKernel r ∘ₘ poissonMeasure θ = poissonMeasure (θ + r) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← poissonMeasure_conv_poissonMeasure θ r]
  have hadd : Measurable (fun p : ℕ × ℕ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.conv, Measure.map_apply hadd hs, Measure.prod_apply (hadd hs)]
  refine lintegral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [poissonSuperpositionKernel_apply, Measure.map_apply .of_discrete hs]
  rfl

end PoissonKernels

section PoissonTailsAndLimits

private lemma testPower_ite_eq (r : ℝ≥0) (k : ℕ) (c : ℝ) :
    testPower (fun j ↦ if j = k then c else 0) (poissonMeasure r) =
      c * (poissonMeasure r).real {k} := by
  rw [testPower_def, integral_poissonMeasure]
  have hterm : (fun n : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) •
      (if n = k then c else 0)) =
      fun n : ℕ ↦ if n = k then c * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) else 0 := by
    ext n
    by_cases hn : n = k
    · subst hn; simp [smul_eq_mul, mul_comm]
    · simp [hn]
  rw [hterm, tsum_ite_eq, poissonMeasure_real_singleton]

private lemma testPower_one_sub_ite_eq (r : ℝ≥0) (k : ℕ) (c : ℝ) :
    testPower (fun j ↦ if j = k then 1 - c else 1) (poissonMeasure r) =
      1 - c * (poissonMeasure r).real {k} := by
  have hint : Integrable (fun j : ℕ ↦ if j = k then c else 0) (poissonMeasure r) := by
    have heq : (fun j ↦ if j = k then c else 0) = ({k} : Set ℕ).indicator (fun _ ↦ c) := by
      ext j; simp [Set.indicator_apply]
    rw [heq, integrable_indicator_iff (measurableSet_singleton k)]
    exact integrableOn_const
  have hfn : (fun j : ℕ ↦ if j = k then 1 - c else 1) =
      fun j : ℕ ↦ 1 - (if j = k then c else 0) := by ext j; split_ifs <;> ring
  rw [testPower_def, hfn, integral_sub (integrable_const 1) hint, integral_const, probReal_univ,
    smul_eq_mul, mul_one, ← testPower_def, testPower_ite_eq]

private lemma testPower_poisson_le_mul_of_lt {a b : ℝ≥0} (hba : b < a)
    {f : ℕ → ℝ} (hf : IsRandomizedTest f) :
    testPower f (poissonMeasure b) ≤ Real.exp ((a : ℝ) - b) * testPower f (poissonMeasure a) := by
  rw [testPower_def, testPower_def]
  have hsb := hasSum_integral_poissonMeasure (hf.integrable (poissonMeasure b))
  have hsa := (hasSum_integral_poissonMeasure (hf.integrable (poissonMeasure a))).mul_left
    (Real.exp ((a : ℝ) - b))
  refine hasSum_le (fun k ↦ ?_) hsb hsa
  simp only [smul_eq_mul]
  have hpow : (b : ℝ) ^ k ≤ (a : ℝ) ^ k := pow_le_pow_left₀ b.2 (NNReal.coe_le_coe.mpr hba.le) k
  have hexp : Real.exp ((a : ℝ) - b) * Real.exp (-(a : ℝ)) = Real.exp (-(b : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmass : Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ) ≤
      Real.exp ((a : ℝ) - b) * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ)) := by
    calc Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ)
        ≤ Real.exp (-(b : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) := by gcongr
      _ = Real.exp ((a : ℝ) - b) * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ)) := by
          rw [← hexp]; ring
  calc (Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ)) * f k
      ≤ (Real.exp ((a : ℝ) - b) * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ))) * f k :=
        mul_le_mul_of_nonneg_right hmass (hf.nonneg k)
    _ = Real.exp ((a : ℝ) - b) * ((Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ)) * f k) := by
        ring

private lemma one_sub_testPower_poisson_ge_of_lt {a b : ℝ≥0} (hab : a < b)
    {f : ℕ → ℝ} (hf : IsRandomizedTest f) :
    Real.exp (-((b : ℝ) - a)) * (1 - testPower f (poissonMeasure a)) ≤
      1 - testPower f (poissonMeasure b) := by
  let g : ℕ → ℝ := fun k ↦ 1 - f k
  have hg : IsRandomizedTest g := isRandomizedTest_iff.mpr ⟨measurable_const.sub hf.measurable,
    fun k ↦ ⟨sub_nonneg.mpr (hf.le_one k), sub_le_self 1 (hf.nonneg k)⟩⟩
  have hsub (r : ℝ≥0) : testPower g (poissonMeasure r) = 1 - testPower f (poissonMeasure r) := by
    rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hf.integrable _),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [← hsub a, ← hsub b, testPower_def, testPower_def]
  have hsb := (hasSum_integral_poissonMeasure (hg.integrable (poissonMeasure a))).mul_left
    (Real.exp (-((b : ℝ) - a)))
  have hsa := hasSum_integral_poissonMeasure (hg.integrable (poissonMeasure b))
  refine hasSum_le (fun k ↦ ?_) hsb hsa
  simp only [smul_eq_mul]
  have hpow : (a : ℝ) ^ k ≤ (b : ℝ) ^ k := pow_le_pow_left₀ a.2 (NNReal.coe_le_coe.mpr hab.le) k
  have hexp : Real.exp (-((b : ℝ) - a)) * Real.exp (-(a : ℝ)) = Real.exp (-(b : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmass : Real.exp (-((b : ℝ) - a)) * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ)) ≤
      Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ) := by
    calc Real.exp (-((b : ℝ) - a)) * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ))
        = Real.exp (-(b : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ) := by rw [← hexp]; ring
      _ ≤ Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ) := by gcongr
  calc Real.exp (-((b : ℝ) - a)) * ((Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ)) * g k)
      = (Real.exp (-((b : ℝ) - a)) * (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k ! : ℝ))) * g k := by
        ring
    _ ≤ (Real.exp (-(b : ℝ)) * (b : ℝ) ^ k / (k ! : ℝ)) * g k :=
        mul_le_mul_of_nonneg_right hmass (hg.nonneg k)

private lemma poisson_singleton_ratio {a b : ℝ≥0} (ha : 0 < a) (k : ℕ) :
    (poissonMeasure b).real {k} / (poissonMeasure a).real {k} =
      Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  have hfa : (k ! : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ha.ne'
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (a : ℝ), div_pow]
  field_simp [hfa, ha0]

/-- **Exact linear tail of `tradeOff (poissonMeasure a) (poissonMeasure b)` near `0`** when
`b < a`: on `0 ≤ α ≤ (poissonMeasure a).real {0}`, `tradeOff` equals
`1 - Real.exp ((a : ℝ) - b) * α`. -/
theorem tradeOff_poissonMeasure_eq_of_lt_right {a b : ℝ≥0} (ha : 0 < a) (hba : b < a)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ (poissonMeasure a).real {0}) :
    tradeOff (poissonMeasure a) (poissonMeasure b) α = 1 - Real.exp ((a : ℝ) - b) * α := by
  have hlow :
      1 - Real.exp ((a : ℝ) - b) * α ≤ tradeOff (poissonMeasure a) (poissonMeasure b) α := by
    rw [tradeOff_def]
    refine le_csInf ⟨1 - testPower (0 : ℕ → ℝ) (poissonMeasure b), (0 : ℕ → ℝ),
      ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα0⟩, rfl⟩ ?_
    rintro _ ⟨f, ⟨hf, hle⟩, rfl⟩
    have hmul := (testPower_poisson_le_mul_of_lt hba hf).trans
      (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)
    linarith
  have hm0 : 0 < (poissonMeasure a).real {0} := poissonMeasure_real_singleton_pos 0 ha
  let f : ℕ → ℝ := fun j ↦ if j = 0 then α / (poissonMeasure a).real {0} else 0
  have hf : IsRandomizedTest f := isRandomizedTest_iff.mpr ⟨.of_discrete, fun j ↦ by
    dsimp [f]
    split_ifs
    · exact ⟨div_nonneg hα0 hm0.le, (div_le_one hm0).mpr hα1⟩
    · exact ⟨le_rfl, zero_le_one⟩⟩
  have hP0 : testPower f (poissonMeasure a) ≤ α := by
    rw [testPower_ite_eq, div_mul_cancel₀ _ hm0.ne']
  have hP1 : 1 - testPower f (poissonMeasure b) = 1 - Real.exp ((a : ℝ) - b) * α := by
    rw [testPower_ite_eq, div_mul_eq_mul_div, mul_div_assoc, poisson_singleton_ratio ha 0,
      pow_zero, mul_one, mul_comm]
  exact le_antisymm
    ((tradeOff_le_one_sub_testPower (poissonMeasure a) (poissonMeasure b) hf hP0).trans_eq hP1)
    hlow

/-- **Exact linear tail of `tradeOff (poissonMeasure a) (poissonMeasure b)` near `1`** when
`a < b`: on `1 - (poissonMeasure a).real {0} ≤ α ≤ 1`, `tradeOff` equals
`Real.exp (-((b : ℝ) - a)) * (1 - α)`. -/
theorem tradeOff_poissonMeasure_eq_of_lt_left {a b : ℝ≥0} (ha : 0 < a) (hab : a < b)
    {α : ℝ} (hα0 : 1 - (poissonMeasure a).real {0} ≤ α) (hα1 : α ≤ 1) :
    tradeOff (poissonMeasure a) (poissonMeasure b) α = Real.exp (-((b : ℝ) - a)) * (1 - α) := by
  have hlow : Real.exp (-((b : ℝ) - a)) * (1 - α) ≤
      tradeOff (poissonMeasure a) (poissonMeasure b) α := by
    rw [tradeOff_def]
    refine le_csInf ⟨1 - testPower (0 : ℕ → ℝ) (poissonMeasure b), (0 : ℕ → ℝ),
      ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
        by
          have h0 : 0 ≤ α :=
            (sub_nonneg.mpr (measureReal_le_one : (poissonMeasure a).real {0} ≤ 1)).trans hα0
          simpa using h0⟩,
      rfl⟩ ?_
    rintro _ ⟨f, ⟨hf, hle⟩, rfl⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) (Real.exp_pos _).le).trans
      (one_sub_testPower_poisson_ge_of_lt hab hf)
  have hm0 : 0 < (poissonMeasure a).real {0} := poissonMeasure_real_singleton_pos 0 ha
  let f : ℕ → ℝ := fun j ↦ if j = 0 then 1 - (1 - α) / (poissonMeasure a).real {0} else 1
  have hf : IsRandomizedTest f := isRandomizedTest_iff.mpr ⟨.of_discrete, fun j ↦ by
    dsimp [f]
    split_ifs
    · have h01 : 0 ≤ (1 - α) / (poissonMeasure a).real {0} :=
        div_nonneg (sub_nonneg.mpr hα1) hm0.le
      have hle1 : (1 - α) / (poissonMeasure a).real {0} ≤ 1 :=
        (div_le_one hm0).mpr (by linarith)
      exact ⟨sub_nonneg.mpr hle1, sub_le_self 1 h01⟩
    · exact ⟨zero_le_one, le_rfl⟩⟩
  have hP0 : testPower f (poissonMeasure a) ≤ α := by
    rw [testPower_one_sub_ite_eq, div_mul_cancel₀ _ hm0.ne']
    linarith
  have hP1 : 1 - testPower f (poissonMeasure b) = Real.exp (-((b : ℝ) - a)) * (1 - α) := by
    rw [testPower_one_sub_ite_eq, sub_sub_cancel, div_mul_eq_mul_div, mul_div_assoc,
      poisson_singleton_ratio ha 0, pow_zero, mul_one, mul_comm, neg_sub]
  exact le_antisymm
    ((tradeOff_le_one_sub_testPower (poissonMeasure a) (poissonMeasure b) hf hP0).trans_eq hP1)
    hlow

/-- Right-endpoint slope of `tradeOff (poissonMeasure a) (poissonMeasure b)` as `u ↑ 1` when
`a < b`: `tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u) → exp (-(b - a))`. -/
theorem tendsto_tradeOff_poissonMeasure_div_one_sub_of_lt {a b : ℝ≥0} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun u ↦ tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u))
      (𝓝[<] 1) (𝓝 (Real.exp (-((b : ℝ) - a)))) := by
  have hm0 : 0 < (poissonMeasure a).real {0} := poissonMeasure_real_singleton_pos 0 ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (sub_lt_self (1 : ℝ) hm0)] with u hu
  rw [tradeOff_poissonMeasure_eq_of_lt_left ha hab hu.1 hu.2.le,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hu.2.ne')]

/-- Right-endpoint slope of `tradeOff (poissonMeasure a) (poissonMeasure b)` as `u ↑ 1` when
`b < a`: `tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u) → 0`. -/
theorem tendsto_tradeOff_poissonMeasure_div_one_sub_of_gt {a b : ℝ≥0}
    (ha : 0 < a) (hba : b < a) :
    Tendsto (fun u ↦ tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u))
      (𝓝[<] 1) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hba_lt : (b : ℝ) / a < 1 := (div_lt_one ha).mpr hba
  have htend : Tendsto (fun k : ℕ ↦ ((b : ℝ) / a) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hba_lt
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp htend (ε / Real.exp ((a : ℝ) - b))
    (div_pos hε (Real.exp_pos _))).exists
  have hmk : 0 < (poissonMeasure a).real {k} := poissonMeasure_real_singleton_pos k ha
  filter_upwards [Ico_mem_nhdsLT (sub_lt_self (1 : ℝ) hmk)] with u hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  let f : ℕ → ℝ := fun j ↦ if j = k then 1 - (1 - u) / (poissonMeasure a).real {k} else 1
  have hf : IsRandomizedTest f := isRandomizedTest_iff.mpr ⟨.of_discrete, fun j ↦ by
    dsimp [f]
    split_ifs
    · have h01 : 0 ≤ (1 - u) / (poissonMeasure a).real {k} := div_nonneg h1u.le hmk.le
      have hle1 : (1 - u) / (poissonMeasure a).real {k} ≤ 1 :=
        (div_le_one hmk).mpr (by linarith [hu.1])
      exact ⟨sub_nonneg.mpr hle1, sub_le_self 1 h01⟩
    · exact ⟨zero_le_one, le_rfl⟩⟩
  have hP0 : testPower f (poissonMeasure a) ≤ u := by
    rw [testPower_one_sub_ite_eq, div_mul_cancel₀ _ hmk.ne']
    linarith
  have hup : tradeOff (poissonMeasure a) (poissonMeasure b) u ≤
      (1 - u) * (Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) := by
    refine (tradeOff_le_one_sub_testPower (poissonMeasure a) (poissonMeasure b) hf hP0).trans_eq ?_
    rw [testPower_one_sub_ite_eq, sub_sub_cancel, div_mul_eq_mul_div, mul_div_assoc,
      poisson_singleton_ratio ha k]
  have hk_lt : Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    exact (lt_div_iff₀' (Real.exp_pos _)).mp hk
  have hdiv_nn : 0 ≤ tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u) :=
    div_nonneg (tradeOff_nonneg _ _ _) h1u.le
  have hdiv_lt : tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u) < ε :=
    (div_lt_iff₀ h1u).mpr (hup.trans_lt (by
      rw [mul_comm (1 - u)]
      exact mul_lt_mul_of_pos_right hk_lt h1u))
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]

/-- Left-endpoint slope of `tradeOff (poissonMeasure a) (poissonMeasure b)` as `u ↓ 0` when
`b < a`: `(1 - tradeOff (poissonMeasure a) (poissonMeasure b) u) / u → exp (a - b)`. -/
theorem tendsto_one_sub_tradeOff_poissonMeasure_div_of_gt {a b : ℝ≥0}
    (ha : 0 < a) (hba : b < a) :
    Tendsto (fun u ↦ (1 - tradeOff (poissonMeasure a) (poissonMeasure b) u) / u)
      (𝓝[>] 0) (𝓝 (Real.exp ((a : ℝ) - b))) := by
  have hm0 : 0 < (poissonMeasure a).real {0} := poissonMeasure_real_singleton_pos 0 ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hm0] with u hu
  rw [tradeOff_poissonMeasure_eq_of_lt_right ha hba hu.1.le hu.2, sub_sub_cancel,
    mul_div_cancel_right₀ _ hu.1.ne']

/-- Left-endpoint slope of `tradeOff (poissonMeasure a) (poissonMeasure b)` as `u ↓ 0` when
`a < b`: `(1 - tradeOff (poissonMeasure a) (poissonMeasure b) u) / u → ∞`. -/
theorem tendsto_one_sub_tradeOff_poissonMeasure_div_of_lt {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) :
    Tendsto (fun u ↦ (1 - tradeOff (poissonMeasure a) (poissonMeasure b) u) / u)
      (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  have h1lt : 1 < (b : ℝ) / a := (one_lt_div ha).mpr hab
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max M 0 / Real.exp ((a : ℝ) - b)) h1lt
  have hmk : 0 < (poissonMeasure a).real {k} := poissonMeasure_real_singleton_pos k ha
  filter_upwards [Ioc_mem_nhdsGT hmk] with u hu
  let f : ℕ → ℝ := fun j ↦ if j = k then u / (poissonMeasure a).real {k} else 0
  have hf : IsRandomizedTest f := isRandomizedTest_iff.mpr ⟨.of_discrete, fun j ↦ by
    dsimp [f]
    split_ifs
    · exact ⟨div_nonneg hu.1.le hmk.le, (div_le_one hmk).mpr hu.2⟩
    · exact ⟨le_rfl, zero_le_one⟩⟩
  have hP0 : testPower f (poissonMeasure a) ≤ u := by
    rw [testPower_ite_eq, div_mul_cancel₀ _ hmk.ne']
  have hup : tradeOff (poissonMeasure a) (poissonMeasure b) u ≤
      1 - u * (Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) := by
    refine (tradeOff_le_one_sub_testPower (poissonMeasure a) (poissonMeasure b) hf hP0).trans_eq ?_
    rw [testPower_ite_eq, div_mul_eq_mul_div, mul_div_assoc, poisson_singleton_ratio ha k]
  have hM : M ≤ Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k :=
    (le_max_left M 0).trans ((div_lt_iff₀' (Real.exp_pos ((a : ℝ) - b))).mp hk).le
  exact (le_div_iff₀ hu.1).mpr (by
    calc M * u ≤ (Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) * u :=
          mul_le_mul_of_nonneg_right hM hu.1.le
      _ = u * (Real.exp ((a : ℝ) - b) * ((b : ℝ) / a) ^ k) := mul_comm _ _
      _ ≤ 1 - tradeOff (poissonMeasure a) (poissonMeasure b) u := by linarith)

/-- Necessary order-alignment and mean-gap contraction from Poisson trade-off domination. -/
theorem poissonMeasure_order_and_abs_sub_le_of_tradeOff_le {a b c d : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff (poissonMeasure a) (poissonMeasure b) α ≤
        tradeOff (poissonMeasure c) (poissonMeasure d) α) :
    ((a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c)) ∧ |(c : ℝ) - d| ≤ |(a : ℝ) - b| := by
  by_cases hcd : c = d
  · subst hcd
    rcases le_total a b with hab | hba
    · exact ⟨Or.inl ⟨hab, le_rfl⟩, by simp [abs_nonneg]⟩
    · exact ⟨Or.inr ⟨hba, le_rfl⟩, by simp [abs_nonneg]⟩
  by_cases hab : a = b
  · subst hab
    exfalso
    have heq : ∀ α ∈ Icc (0 : ℝ) 1,
        tradeOff (poissonMeasure c) (poissonMeasure d) α = 1 - α := fun α hα ↦
      le_antisymm (tradeOff_le_one_sub _ _ hα)
        ((tradeOff_self (poissonMeasure a) hα).symm.le.trans (hdom α hα))
    rcases lt_or_gt_of_ne hcd with hlt | hgt
    · have ht1 : Tendsto (fun u : ℝ ↦
          tradeOff (poissonMeasure c) (poissonMeasure d) u / (1 - u)) (𝓝[<] 1) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        rw [heq u ⟨hu.1.le, hu.2.le⟩, div_self (sub_ne_zero.mpr hu.2.ne')]
      have h1e := tendsto_nhds_unique ht1 (tendsto_tradeOff_poissonMeasure_div_one_sub_of_lt hc hlt)
      have hexp : Real.exp (-((d : ℝ) - c)) < 1 := Real.exp_lt_one_iff.mpr (by
        have : (c : ℝ) < d := hlt; linarith)
      linarith
    · have ht0 : Tendsto (fun u : ℝ ↦
          (1 - tradeOff (poissonMeasure c) (poissonMeasure d) u) / u) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        rw [heq u ⟨hu.1.le, hu.2.le⟩, sub_sub_cancel, div_self hu.1.ne']
      have h1e := tendsto_nhds_unique ht0 (tendsto_one_sub_tradeOff_poissonMeasure_div_of_gt hc hgt)
      have hexp : 1 < Real.exp ((c : ℝ) - d) := Real.one_lt_exp_iff.mpr (by
        have : (d : ℝ) < c := hgt; linarith)
      linarith
  have hev_lt1 : ∀ᶠ u : ℝ in 𝓝[<] 1,
      tradeOff (poissonMeasure a) (poissonMeasure b) u / (1 - u) ≤
        tradeOff (poissonMeasure c) (poissonMeasure d) u / (1 - u) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact div_le_div_of_nonneg_right (hdom u ⟨hu.1.le, hu.2.le⟩) (sub_pos.mpr hu.2).le
  have hev_gt0 : ∀ᶠ u : ℝ in 𝓝[>] 0,
      (1 - tradeOff (poissonMeasure c) (poissonMeasure d) u) / u ≤
        (1 - tradeOff (poissonMeasure a) (poissonMeasure b) u) / u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hdom u ⟨hu.1.le, hu.2.le⟩) 1) hu.1.le
  rcases lt_or_gt_of_ne hab with hab_lt | hab_gt <;>
    rcases lt_or_gt_of_ne hcd with hcd_lt | hcd_gt
  · have hexp_le := le_of_tendsto_of_tendsto
      (tendsto_tradeOff_poissonMeasure_div_one_sub_of_lt ha hab_lt)
      (tendsto_tradeOff_poissonMeasure_div_one_sub_of_lt hc hcd_lt) hev_lt1
    have hgap : (d : ℝ) - c ≤ (b : ℝ) - a := by linarith [Real.exp_le_exp.mp hexp_le]
    have hab_r : (a : ℝ) < b := hab_lt
    have hcd_r : (c : ℝ) < d := hcd_lt
    rw [abs_of_neg (sub_neg.mpr hcd_r), abs_of_neg (sub_neg.mpr hab_r)]
    exact ⟨Or.inl ⟨hab_lt.le, hcd_lt.le⟩, by linarith⟩
  · exfalso
    exact (Real.exp_pos _).not_ge (le_of_tendsto_of_tendsto
      (tendsto_tradeOff_poissonMeasure_div_one_sub_of_lt ha hab_lt)
      (tendsto_tradeOff_poissonMeasure_div_one_sub_of_gt hc hcd_gt) hev_lt1)
  · exfalso
    exact not_tendsto_atTop_of_tendsto_nhds
      (tendsto_one_sub_tradeOff_poissonMeasure_div_of_gt ha hab_gt)
      (tendsto_atTop_mono' _ hev_gt0 (tendsto_one_sub_tradeOff_poissonMeasure_div_of_lt hc hcd_lt))
  · have hexp_le := le_of_tendsto_of_tendsto
      (tendsto_one_sub_tradeOff_poissonMeasure_div_of_gt hc hcd_gt)
      (tendsto_one_sub_tradeOff_poissonMeasure_div_of_gt ha hab_gt) hev_gt0
    have hgap : (c : ℝ) - d ≤ (a : ℝ) - b := Real.exp_le_exp.mp hexp_le
    have hab_r : (b : ℝ) < a := hab_gt
    have hcd_r : (d : ℝ) < c := hcd_gt
    rw [abs_of_pos (sub_pos.mpr hcd_r), abs_of_pos (sub_pos.mpr hab_r)]
    exact ⟨Or.inr ⟨hab_gt.le, hcd_gt.le⟩, by linarith⟩

end PoissonTailsAndLimits

section PoissonCharacterization

private lemma ratio_le_of_pow_growth {a c x y A B : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx1 : 1 ≤ x) (_hy0 : 0 < y)
    (hbound : ∀ k : ℕ, 2 ≤ k → c * y ^ k - a * x ^ k ≤ A + B * k) :
    y ≤ x := by
  by_contra! hlt
  let q : ℝ := y / x
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hq : 1 < q := (one_lt_div hx0).mpr hlt
  let δ : ℝ := q - 1
  have hδ : 0 < δ := sub_pos.mpr hq
  let A' : ℝ := max A 0 + a
  let B' : ℝ := max B 0
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 + 2 * (A' + B') / (c * δ ^ 2))
  let k : ℕ := max k₀ 2
  have hk2 : 2 ≤ k := le_max_right k₀ 2
  have hk_real : 1 + 2 * (A' + B') / (c * δ ^ 2) < (k : ℝ) :=
    hk₀.trans_le (Nat.cast_le.mpr (le_max_left k₀ 2))
  have hpos_cd : 0 < c * δ ^ 2 := by positivity
  have hnonneg_t : 0 ≤ 2 * (A' + B') / (c * δ ^ 2) := by positivity
  have hmul := mul_lt_mul_of_pos_right
    (show 2 * (A' + B') / (c * δ ^ 2) < (k : ℝ) - 1 by linarith [hk_real]) hpos_cd
  rw [div_mul_cancel₀ _ hpos_cd.ne'] at hmul
  have hk_pos : (0 : ℝ) < k := by positivity
  have hstep : 2 * (A' + B') * (k : ℝ) < (k : ℝ) * ((k : ℝ) - 1) * (c * δ ^ 2) := by nlinarith
  have hsum : (k.choose 2 : ℝ) * δ ^ 2 * 1 ^ (k - 2) ≤ q ^ k := by
    have hterm := Finset.single_le_sum (f := fun i ↦ δ ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < k + 1))
    rw [← add_pow δ 1 k, show δ + 1 = q by simp [δ]] at hterm
    linarith [hterm]
  have hch : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
    linarith
  have hquad : ((k : ℝ) * ((k : ℝ) - 1) / 2) * (c * δ ^ 2) ≤ c * q ^ k := by
    have hq1 : ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ q ^ k := by simpa [hch] using hsum
    calc ((k : ℝ) * ((k : ℝ) - 1) / 2) * (c * δ ^ 2)
        = c * (((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2) := by ring
      _ ≤ c * q ^ k := mul_le_mul_of_nonneg_left hq1 hc.le
  have hpow_ge1 : 1 ≤ x ^ k := one_le_pow₀ hx1
  have hk_bd := hbound k hk2
  have hmul_eq : x ^ k * (c * q ^ k - a) = c * y ^ k - a * x ^ k := by
    dsimp only [q]; rw [div_pow]; field_simp [hx0.ne']
  have hAB : c * q ^ k ≤ A' + B' * (k : ℝ) := by
    rcases le_total (c * q ^ k - a) 0 with hnp | hnn
    · have : (0 : ℝ) ≤ B' * k := by positivity
      dsimp [A']
      linarith [le_max_right A 0]
    · have h1 := (le_mul_of_one_le_left hnn hpow_ge1).trans (hmul_eq ▸ hk_bd)
      dsimp [A', B']
      nlinarith [le_max_left A 0, le_max_left B 0, Nat.cast_nonneg (α := ℝ) k]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlin : A' + B' * (k : ℝ) ≤ (A' + B') * (k : ℝ) := by
    have hA' : 0 ≤ A' := by dsimp [A']; linarith [le_max_right A 0]
    nlinarith
  linarith

private lemma ratio_le_of_hellingerTransform_poisson_le {a b c d : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hord : (a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c))
    (hht : ∀ t : ℝ, t < 0 ∨ 1 < t →
      InformationTheory.hellingerTransform t (poissonMeasure c) (poissonMeasure d) ≤
        InformationTheory.hellingerTransform t (poissonMeasure a) (poissonMeasure b)) :
    max (c : ℝ) d / min (c : ℝ) d ≤ max (a : ℝ) b / min (a : ℝ) b := by
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hc' : (0 : ℝ) < c := hc
  have hd' : (0 : ℝ) < d := hd
  have hineq : ∀ t : ℝ, t < 0 ∨ 1 < t →
      (c : ℝ) * ((d : ℝ) / c) ^ t - (a : ℝ) * ((b : ℝ) / a) ^ t ≤
        (1 - t) * ((c : ℝ) - a) + t * ((d : ℝ) - b) := fun t ht ↦ by
    have h := hht t ht
    rw [InformationTheory.hellingerTransform_poissonMeasure c d hc hd t,
      InformationTheory.hellingerTransform_poissonMeasure a b ha hb t,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h
    have hrew (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        y ^ t * x ^ (1 - t) = x * (y / x) ^ t := by
      rw [Real.div_rpow hy.le hx.le, Real.rpow_sub hx, Real.rpow_one]; ring
    rw [hrew c d hc' hd', hrew a b ha' hb'] at h
    linarith
  have hlin (t : ℝ) : (1 - t) * ((c : ℝ) - a) + t * ((d : ℝ) - b) ≤
      |(c : ℝ) - a| + (|(c : ℝ) - a| + |(d : ℝ) - b|) * |t| := by
    have h1t : |1 - t| ≤ 1 + |t| := (abs_sub _ _).trans (by rw [abs_one])
    calc (1 - t) * ((c : ℝ) - a) + t * ((d : ℝ) - b)
        ≤ |1 - t| * |(c : ℝ) - a| + |t| * |(d : ℝ) - b| := by
          rw [← abs_mul, ← abs_mul]; exact add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ (1 + |t|) * |(c : ℝ) - a| + |t| * |(d : ℝ) - b| := by gcongr
      _ = |(c : ℝ) - a| + (|(c : ℝ) - a| + |(d : ℝ) - b|) * |t| := by ring
  rcases hord with ⟨hab, hcd⟩ | ⟨hba, hdc⟩
  · rw [max_eq_right (NNReal.coe_le_coe.mpr hcd), min_eq_left (NNReal.coe_le_coe.mpr hcd),
      max_eq_right (NNReal.coe_le_coe.mpr hab), min_eq_left (NNReal.coe_le_coe.mpr hab)]
    refine ratio_le_of_pow_growth (A := |(c : ℝ) - a|) (B := |(c : ℝ) - a| + |(d : ℝ) - b|)
      ha' hc' ((one_le_div ha').mpr hab) (div_pos hd' hc') fun k hk2 ↦ ?_
    have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hi := (hineq k (Or.inr hk_gt1)).trans (hlin k)
    have habs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    rw [Real.rpow_natCast, Real.rpow_natCast, habs] at hi
    exact hi
  · rw [max_eq_left (NNReal.coe_le_coe.mpr hdc), min_eq_right (NNReal.coe_le_coe.mpr hdc),
      max_eq_left (NNReal.coe_le_coe.mpr hba), min_eq_right (NNReal.coe_le_coe.mpr hba)]
    refine ratio_le_of_pow_growth (A := |(c : ℝ) - a|) (B := |(c : ℝ) - a| + |(d : ℝ) - b|)
      ha' hc' ((one_le_div hb').mpr hba) (div_pos hc' hd') fun k hk2 ↦ ?_
    have hk_lt0 : -(k : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast (by omega : 0 < k))
    have hi := (hineq (-(k : ℝ)) (Or.inl hk_lt0)).trans (hlin (-(k : ℝ)))
    have hinv (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (y / x) ^ (-(k : ℝ)) = (x / y) ^ k := by
      rw [Real.rpow_neg (div_pos hy hx).le, Real.rpow_natCast, ← inv_pow, inv_div]
    have habs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    rw [hinv c d hc' hd', hinv a b ha' hb', abs_neg, habs] at hi
    exact hi

private lemma thinning_witness_of_lt {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hab : a < b) (hcd : c ≤ d) (hgap : d - c ≤ b - a) (hratio : d / c ≤ b / a) :
    ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ c = s * a + r ∧ d = s * b + r := by
  let s : ℝ := (d - c) / (b - a)
  let r : ℝ := c - s * a
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hcd) hba_pos.le
  have hs1 : s ≤ 1 := (div_le_one hba_pos).mpr hgap
  have hr0 : 0 ≤ r := by
    have hcb_da : d * a ≤ c * b := by
      have hmul := mul_le_mul_of_nonneg_right hratio (mul_pos hc ha).le
      have h1 : d / c * (c * a) = d * a := by field_simp [hc.ne']
      have h2 : b / a * (c * a) = c * b := by field_simp [ha.ne']
      linarith
    dsimp [r, s]
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hba_pos]
    linarith
  refine ⟨s, ⟨hs0, hs1⟩, r, hr0, by dsimp [r]; ring, ?_⟩
  dsimp [r, s]; field_simp [hba_pos.ne']; ring

private lemma exists_thinning_superposition_of_ratio {a b c d : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hord : (a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c))
    (habs : |(c : ℝ) - d| ≤ |(a : ℝ) - b|)
    (hratio : max (c : ℝ) d / min (c : ℝ) d ≤ max (a : ℝ) b / min (a : ℝ) b) :
    ∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℝ, 0 ≤ r ∧
      (c : ℝ) = s * a + r ∧ (d : ℝ) = s * b + r := by
  by_cases hab : a = b
  · subst hab
    have hcd0 : (c : ℝ) - d = 0 := abs_nonpos_iff.mp (by simpa using habs)
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, (c : ℝ), c.2, by ring, by linarith⟩
  rcases hord with ⟨hab_le, hcd_le⟩ | ⟨hba_le, hdc_le⟩
  · have hab_lt : (a : ℝ) < b := lt_of_le_of_ne hab_le (by exact_mod_cast hab)
    rw [max_eq_right (NNReal.coe_le_coe.mpr hcd_le), min_eq_left (NNReal.coe_le_coe.mpr hcd_le),
      max_eq_right hab_lt.le, min_eq_left hab_lt.le] at hratio
    rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hcd_le)),
      abs_of_neg (sub_neg.mpr hab_lt)] at habs
    exact thinning_witness_of_lt ha hc hab_lt hcd_le (by linarith) hratio
  · have hba_lt : (b : ℝ) < a := lt_of_le_of_ne hba_le (by exact_mod_cast Ne.symm hab)
    rw [max_eq_left (NNReal.coe_le_coe.mpr hdc_le), min_eq_right (NNReal.coe_le_coe.mpr hdc_le),
      max_eq_left hba_lt.le, min_eq_right hba_lt.le] at hratio
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hdc_le)),
      abs_of_pos (sub_pos.mpr hba_lt)] at habs
    obtain ⟨s, hs, r, hr, hds, hcs⟩ :=
      thinning_witness_of_lt hb hd hba_lt hdc_le habs hratio
    exact ⟨s, hs, r, hr, hcs, hds⟩

/-- **Blackwell–trade-off characterization for Poisson experiments (thinning + superposition)**:
for positive rates `a, b, c, d > 0`, `tradeOff (poissonMeasure a) (poissonMeasure b) ≤
tradeOff (poissonMeasure c) (poissonMeasure d)` on `[0, 1]` if and only if `(c, d)` arises from
`(a, b)` by thinning with `s ∈ [0, 1]` followed by adding independent Poisson noise `r ≥ 0`. -/
theorem tradeOff_poissonMeasure_le_iff {a b c d : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff (poissonMeasure a) (poissonMeasure b) α ≤
        tradeOff (poissonMeasure c) (poissonMeasure d) α) ↔
      (∃ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℝ, 0 ≤ r ∧
        (c : ℝ) = s * a + r ∧ (d : ℝ) = s * b + r) := by
  constructor
  · intro hdom
    obtain ⟨hord, habs⟩ := poissonMeasure_order_and_abs_sub_le_of_tradeOff_le ha hb hc hd hdom
    have hht := (InformationTheory.hellingerTransform_poissonMeasure_le_of_tradeOff_le ha hdom).2
    have hratio := ratio_le_of_hellingerTransform_poisson_le ha hb hc hd hord hht
    exact exists_thinning_superposition_of_ratio ha hb hc hd hord habs hratio
  · rintro ⟨s, hs, r, hr, hcs, hds⟩ α _
    let s₀ : unitInterval := ⟨s, hs⟩
    let r₀ : ℝ≥0 := NNReal.mk r hr
    have hc_nn : NNReal.mk s₀ s₀.2.1 * a + r₀ = c := by
      ext; simpa [s₀, r₀] using hcs.symm
    have hd_nn : NNReal.mk s₀ s₀.2.1 * b + r₀ = d := by
      ext; simpa [s₀, r₀] using hds.symm
    calc tradeOff (poissonMeasure a) (poissonMeasure b) α
        ≤ tradeOff (poissonThinningKernel s₀ ∘ₘ poissonMeasure a)
            (poissonThinningKernel s₀ ∘ₘ poissonMeasure b) α :=
          tradeOff_le_tradeOff_comp _ _ (poissonThinningKernel s₀) α
      _ ≤ tradeOff (poissonSuperpositionKernel r₀ ∘ₘ (poissonThinningKernel s₀ ∘ₘ poissonMeasure a))
            (poissonSuperpositionKernel r₀ ∘ₘ (poissonThinningKernel s₀ ∘ₘ poissonMeasure b)) α :=
          tradeOff_le_tradeOff_comp _ _ (poissonSuperpositionKernel r₀) α
      _ = tradeOff (poissonMeasure c) (poissonMeasure d) α := by
          rw [poissonThinningKernel_comp_poissonMeasure, poissonThinningKernel_comp_poissonMeasure,
            poissonSuperpositionKernel_comp_poissonMeasure,
            poissonSuperpositionKernel_comp_poissonMeasure]
          erw [hc_nn, hd_nn]

/-- **Algebraic characterization of Poisson trade-off ordering**:
for positive rates `a, b, c, d > 0`, `tradeOff (poissonMeasure a) (poissonMeasure b) ≤
tradeOff (poissonMeasure c) (poissonMeasure d)` on `[0, 1]` holds if and only if `(a, b)` and
`(c, d)` are similarly ordered, `|c - d| ≤ |a - b|`, and `max c d / min c d ≤ max a b / min a b`.
-/
theorem tradeOff_poissonMeasure_le_iff_ratio {a b c d : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff (poissonMeasure a) (poissonMeasure b) α ≤
        tradeOff (poissonMeasure c) (poissonMeasure d) α) ↔
      ((a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c)) ∧ |(c : ℝ) - d| ≤ |(a : ℝ) - b| ∧
        max (c : ℝ) d / min (c : ℝ) d ≤ max (a : ℝ) b / min (a : ℝ) b := by
  constructor
  · intro hdom
    obtain ⟨hord, habs⟩ := poissonMeasure_order_and_abs_sub_le_of_tradeOff_le ha hb hc hd hdom
    have hht := (InformationTheory.hellingerTransform_poissonMeasure_le_of_tradeOff_le ha hdom).2
    exact ⟨hord, habs, ratio_le_of_hellingerTransform_poisson_le ha hb hc hd hord hht⟩
  · rintro ⟨hord, habs, hratio⟩
    exact (tradeOff_poissonMeasure_le_iff ha hb hc hd).mpr
      (exists_thinning_superposition_of_ratio ha hb hc hd hord habs hratio)

end PoissonCharacterization

end ProbabilityTheory

