module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import TauCeti.Probability.Moments.Bernstein

/-!
# Exact-Constant Quantile Concentration and Distribution-Free DKW Bounds

This module establishes two finite-sample concentration pillars for empirical distributions on `ℝ`:

1. **Exact-Constant Finite-Sample Quantile Concentration (Hoeffding)**: for any Borel probability
   measure `Q` on `ℝ`, `β ∈ (0, 1)`, and two-sided quantile-slope bound `p_low > 0` around
   `q := Q.quantile β`, the empirical quantile deviates from `q` by more than `ε > 0` with
   probability at most `2 * exp (-2 * |κ| * ε ^ 2 * p_low ^ 2)` on `Measure.pi` and for i.i.d.
   samples, with mean-value slope helpers and confidence-level inversion.
2. **Distribution-Free Dvoretzky–Kiefer–Wolfowitz (DKW) Exponential Concentration**: universal
   constants `ProbabilityTheory.dkwConst` and `ProbabilityTheory.dkwRate` bounding
   `P {ε ≤ D_KS(P̂, Q)} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)` via dyadic chaining and
   Bernstein's inequality on `Uniform(0, 1)`, transferred to arbitrary `Q` via
   `Measure.measurePreserving_quantile` and `Measure.quantile_le_iff`.
3. **Concrete `[Nontrivial]` Uniform `[0, 1]` Witnesses**: specialization of both bounds on
   `volume.restrict (Set.Icc (0 : ℝ) 1)` (`p_low = 1`) and a non-vacuous `Fin 2` witness.

## Main declarations

- `ProbabilityTheory.cdf_sub_ge_of_deriv_ge`, `ProbabilityTheory.quantile_separation_of_cdf_sub_ge`,
  `ProbabilityTheory.quantile_separation_of_deriv_ge`,
  `ProbabilityTheory.mem_interior_of_cdf_pos_of_cdf_lt_one`,
  `ProbabilityTheory.quantile_separation_of_hasDerivAt_support`
- `ProbabilityTheory.measurable_empiricalQuantileOfFintype`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_sub_gt_le`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_iid_sub_gt_le`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_iid_sub_gt_sqrt_log_le`
- `ProbabilityTheory.dkwConst`, `ProbabilityTheory.dkwConst_def`,
  `ProbabilityTheory.dkwConst_pos`, `ProbabilityTheory.one_le_dkwConst`,
  `ProbabilityTheory.dkwRate`, `ProbabilityTheory.dkwRate_def`, `ProbabilityTheory.dkwRate_pos`
- `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_uniform_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_iid_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_iid_ge_sqrt_log_le`
- `ProbabilityTheory.isProbabilityMeasure_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.cdf_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.continuous_cdf_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.hasDerivAt_cdf_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.quantile_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.quantile_separation_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_uniform_sub_gt_le`,
  `ProbabilityTheory.exists_nontrivial_dkw_quantile_witness`

## References

- J. Shao, *Mathematical Statistics*, Springer (1999), §5.3 (finite-sample quantile concentration).
- A. Dvoretzky, J. Kiefer, and J. Wolfowitz, *Asymptotic minimax character of the sample
  distribution function and of the classical multinomial estimator*, Ann. Math. Statist. 27
  (1956), 642–669.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exact-Constant Finite-Sample Quantile Concentration via Hoeffding -/

section QuantileSlopeHelpers

/-- Mean-value increment lower bound for a continuous CDF: if `cdf Q` is continuous and has
derivative at least `p_low` everywhere on `{y | 0 < cdf Q y ∧ cdf Q y < 1}`, then
`p_low * (y - x) ≤ cdf Q y - cdf Q x` whenever `x ≤ y`, `0 < cdf Q x`, and `cdf Q y < 1`. -/
theorem cdf_sub_ge_of_deriv_ge (Q : Measure ℝ) (hcont : Continuous (cdf Q)) {p_low : ℝ}
    (hderiv : ∀ y : ℝ, 0 < cdf Q y → cdf Q y < 1 →
      DifferentiableAt ℝ (cdf Q) y ∧ p_low ≤ deriv (cdf Q) y)
    {x y : ℝ} (hxy : x ≤ y) (hx : 0 < cdf Q x) (hy : cdf Q y < 1) :
    p_low * (y - x) ≤ cdf Q y - cdf Q x := by
  let D : Set ℝ := {z : ℝ | 0 < cdf Q z ∧ cdf Q z < 1}
  have hD_ord : D.OrdConnected := ⟨fun a ha b hb z hz ↦
    ⟨ha.1.trans_le (monotone_cdf Q hz.1), (monotone_cdf Q hz.2).trans_lt hb.2⟩⟩
  have hD_int : interior D = D := (isOpen_Ioo.preimage hcont).interior_eq
  exact hD_ord.convex.mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
    (hD_int.symm ▸ fun z hz ↦ (hderiv z hz.1 hz.2).1.differentiableWithinAt)
    (hD_int.symm ▸ fun z hz ↦ (hderiv z hz.1 hz.2).2)
    x ⟨hx, (monotone_cdf Q hxy).trans_lt hy⟩ y ⟨hx.trans_le (monotone_cdf Q hxy), hy⟩ hxy

/-- Two-sided quantile separation from a pairwise CDF increment lower bound on
`{y | 0 < cdf Q y ∧ cdf Q y < 1}` when `cdf Q` is continuous. -/
theorem quantile_separation_of_cdf_sub_ge (Q : Measure ℝ) (hcont : Continuous (cdf Q))
    {β p_low : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hsep : ∀ x y : ℝ, x ≤ y → 0 < cdf Q x → cdf Q y < 1 → p_low * (y - x) ≤ cdf Q y - cdf Q x) :
    (∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) ∧
      (∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y →
        p_low * (Q.quantile β - y) ≤ β - cdf Q y) := by
  have hq : cdf Q (Q.quantile β) = β := Measure.cdf_quantile Q hcont hβ.1 hβ.2
  refine ⟨fun y hqy hy1 ↦ ?_, fun y hyq hy0 ↦ ?_⟩
  · have h := hsep (Q.quantile β) y hqy.le (by rw [hq]; exact hβ.1) hy1; rwa [hq] at h
  · have h := hsep y (Q.quantile β) hyq.le hy0 (by rw [hq]; exact hβ.2); rwa [hq] at h

/-- Two-sided quantile separation around `Q.quantile β` for a continuous CDF whose derivative is
bounded below by `p_low` wherever `0 < cdf Q y < 1`. -/
theorem quantile_separation_of_deriv_ge (Q : Measure ℝ) (hcont : Continuous (cdf Q))
    {β p_low : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hderiv : ∀ y : ℝ, 0 < cdf Q y → cdf Q y < 1 →
      DifferentiableAt ℝ (cdf Q) y ∧ p_low ≤ deriv (cdf Q) y) :
    (∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) ∧
      (∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y →
        p_low * (Q.quantile β - y) ≤ β - cdf Q y) :=
  quantile_separation_of_cdf_sub_ge Q hcont hβ fun _ _ hxy hx hy ↦
    cdf_sub_ge_of_deriv_ge Q hcont hderiv hxy hx hy

/-- Any point where a continuous probability CDF lies strictly between `0` and `1` lies in the
interior of any preconnected set carrying the full measure. -/
theorem mem_interior_of_cdf_pos_of_cdf_lt_one (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hcont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsPreconnected s) (hQs : Q sᶜ = 0)
    {y : ℝ} (hy0 : 0 < cdf Q y) (hy1 : cdf Q y < 1) :
    y ∈ interior s := by
  have ha : ∃ a ∈ s, a < y := by
    by_contra! hle
    have hIic : Q (Set.Iic y) = 0 := (measure_congr
      (Iio_ae_eq_Iic' ((Measure.continuousAt_cdf_iff Q y).mp hcont.continuousAt))).symm.trans
      (measure_mono_null (t := sᶜ) (fun z hz hzs ↦ (hle z hzs).not_gt hz) hQs)
    have hcdf0 : cdf Q y = 0 := by simp [cdf_eq_real, Measure.real, hIic]
    linarith
  have hb : ∃ b ∈ s, y < b := by
    by_contra! hle
    have hIoi : Q (Set.Ioi y) = 0 :=
      measure_mono_null (t := sᶜ) (fun z hz hzs ↦ (hle z hzs).not_gt hz) hQs
    have hreal : Q.real (Set.Ioi y) = 0 := by simp [Measure.real, hIoi]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hreal; linarith
  obtain ⟨a, ha_mem, hay⟩ := ha; obtain ⟨b, hb_mem, hyb⟩ := hb
  exact interior_mono (Set.Ioo_subset_Icc_self.trans (hs.ordConnected.out ha_mem hb_mem))
    (by rw [isOpen_Ioo.interior_eq]; exact ⟨hay, hyb⟩)

/-- Two-sided quantile separation around `Q.quantile β` from a derivative lower bound `p_low ≤ f y`
on the interior of a preconnected full-measure support `s`. -/
theorem quantile_separation_of_hasDerivAt_support (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hcont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsPreconnected s) (hQs : Q sᶜ = 0)
    {β p_low : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ → ℝ)
    (hf : ∀ y ∈ interior s, HasDerivAt (cdf Q) (f y) y ∧ p_low ≤ f y) :
    (∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) ∧
      (∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y →
        p_low * (Q.quantile β - y) ≤ β - cdf Q y) := by
  refine quantile_separation_of_deriv_ge Q hcont hβ fun y hy0 hy1 ↦ ?_
  obtain ⟨hderiv, hlow⟩ := hf y (mem_interior_of_cdf_pos_of_cdf_lt_one Q hcont hs hQs hy0 hy1)
  exact ⟨hderiv.differentiableAt, hderiv.deriv.symm ▸ hlow⟩

end QuantileSlopeHelpers

section HoeffdingQuantileConcentration

/-- For any nonempty finite index type `κ` and interior level `β ∈ (0, 1)`, the empirical quantile
`x ↦ (empiricalMeasureOfFintype x : Measure ℝ).quantile β` is Borel measurable on `κ → ℝ`. -/
theorem measurable_empiricalQuantileOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable fun x : κ → ℝ ↦
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β :=
  (Measure.measurable_quantile_probabilityMeasure.comp
    (measurable_id.prodMk measurable_const :
      Measurable fun P : ProbabilityMeasure ℝ ↦ (P, (⟨β, hβ⟩ : Set.Ioo (0 : ℝ) 1)))).comp
    TauCeti.Probability.measurable_empiricalMeasureOfFintype

private lemma measureReal_pi_sum_indicator_sub_cdf_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (y sgn δ : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | (Fintype.card κ : ℝ) * δ ≤
      ∑ i : κ, sgn * ((Set.Iic y).indicator (1 : ℝ → ℝ) (x i) - cdf Q y)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  let μ : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ Q)
  let φ : ℝ → ℝ := fun z ↦ sgn * ((Set.Iic y).indicator (1 : ℝ → ℝ) z - cdf Q y)
  have hφ_meas : Measurable φ :=
    measurable_const.mul ((measurable_const.indicator measurableSet_Iic).sub_const _)
  let Z : κ → (κ → ℝ) → ℝ := fun i x ↦ φ (x i)
  let a : ℝ := if sgn = 1 then -cdf Q y else cdf Q y - 1
  let cSub : ℝ≥0 := (‖(a + 1) - a‖₊ / 2) ^ 2
  have hcSub_val : (cSub : ℝ) = 1 / 4 := by dsimp only [cSub]; rw [add_sub_cancel_left]; norm_num
  have hZ_mem : ∀ i : κ, ∀ x : κ → ℝ, Z i x ∈ Set.Icc a (a + 1) := fun i x ↦ by
    have hind : (Set.Iic y).indicator (1 : ℝ → ℝ) (x i) ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hxi : x i ≤ y <;> simp [hxi]
    rcases hsgn with rfl | rfl
    · simp only [Z, φ, one_mul, a, ↓reduceIte, Set.mem_Icc]
      exact ⟨by linarith [hind.1], by linarith [hind.2]⟩
    · simp only [Z, φ, neg_mul, one_mul, a, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
        Set.mem_Icc]
      exact ⟨by linarith [hind.2], by linarith [hind.1]⟩
  have hZ_mean : ∀ i : κ, μ[Z i] = 0 := fun i ↦ by
    rw [show μ[Z i] = ∫ z, φ z ∂Q by rw [← (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable]]
    have hind_int : Integrable (fun z ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) Q :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    dsimp only [φ]; rw [integral_const_mul, integral_sub hind_int (integrable_const _),
      integral_indicator_one measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← cdf_eq_real]; simp
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (iIndepFun_pi fun _ ↦
    hφ_meas.aemeasurable) (s := Finset.univ) (fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hφ_meas.comp
        (measurable_pi_apply i)).aemeasurable (ae_of_all μ (hZ_mem i)) (hZ_mean i))
    (ε := (Fintype.card κ : ℝ) * δ) (mul_nonneg hcard_pos.le hδ)).trans_eq ?_
  congr 1; rw [show (↑(∑ _i : κ, cSub) : ℝ) = (Fintype.card κ : ℝ) / 4 by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      hcSub_val]; ring]
  field_simp [hcard_pos.ne']; ring

private lemma ae_pi_eval_mem {κ : Type*} [Fintype κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {s : Set ℝ} (hs : MeasurableSet s) (hQ : Q s = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : κ ↦ Q), ∀ i : κ, x i ∉ s := by
  rw [ae_all_iff]; intro i
  have hnull : (Measure.pi fun _ : κ ↦ Q) ((fun x : κ → ℝ ↦ x i) ⁻¹' s) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply i) hs,
      (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq, hQ]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx using hx

private lemma sum_sgn_indicator_sub_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (y c sgn : ℝ) :
    ∑ i : κ, sgn * ((Set.Iic y).indicator (1 : ℝ → ℝ) (x i) - c) =
      (Fintype.card κ : ℝ) * (sgn * (empiricalCdfOfFintype x y - c)) := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [empiricalCdfOfFintype_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; field_simp [hne]

private lemma measureReal_empiricalQuantile_upper_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | Q.quantile β + ε <
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  let q : ℝ := Q.quantile β
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h1 : cdf Q (q + ε) < 1
  · have hsep := hup (q + ε) (by linarith) h1
    have hsub : {x : κ → ℝ | q + ε < (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure ℝ).quantile β} ⊆ {x : κ → ℝ | (Fintype.card κ : ℝ) * (p_low * ε) ≤ ∑ i : κ,
        (-1 : ℝ) * ((Set.Iic (q + ε)).indicator (1 : ℝ → ℝ) (x i) - cdf Q (q + ε))} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [Measure.lt_quantile_iff _ hβ.1 hβ.2, ← empiricalCdfOfFintype_def] at hx
      rw [sum_sgn_indicator_sub_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hcard_pos.le
    refine (measureReal_mono hsub).trans ((measureReal_pi_sum_indicator_sub_cdf_ge_le (κ := κ) Q
      (q + ε) (-1) (p_low * ε) (Or.inr rfl) (mul_nonneg hp.le hε.le)).trans_eq ?_); congr 1; ring
  · have hIoi : Q (Set.Ioi (q + ε)) = 0 := (measureReal_eq_zero_iff).mp (by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
        le_antisymm (cdf_le_one Q _) (not_lt.mp h1), sub_self])
    suffices (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | q + ε <
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β} = 0 by
      rw [this]; exact (Real.exp_pos _).le
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_pi_eval_mem Q measurableSet_Ioi hIoi))
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_forall, not_lt] at hx ⊢
    rw [Measure.lt_quantile_iff _ hβ.1 hβ.2, ← empiricalCdfOfFintype_def,
      empiricalCdfOfFintype_apply] at hx
    by_contra! hall
    rw [(Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (Set.mem_Iic.mpr (hall i)) _).trans
      (by simp : ∑ _i : κ, (1 : ℝ) = Fintype.card κ), inv_mul_cancel₀ hcard_pos.ne'] at hx
    linarith [hβ.2]

private lemma measureReal_empiricalQuantile_lower_lt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ |
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β <
        Q.quantile β - ε} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  let q : ℝ := Q.quantile β
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h0 : 0 < cdf Q (q - ε)
  · have hsep := hlo (q - ε) (by linarith) h0
    have hsub : {x : κ → ℝ | (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure ℝ).quantile β < q - ε} ⊆ {x : κ → ℝ | (Fintype.card κ : ℝ) * (p_low * ε) ≤
        ∑ i : κ, (1 : ℝ) * ((Set.Iic (q - ε)).indicator (1 : ℝ → ℝ) (x i) - cdf Q (q - ε))} := by
      intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
      have hxle := (Measure.quantile_le_iff _ hβ.1 hβ.2).mp hx.le
      rw [← empiricalCdfOfFintype_def] at hxle
      rw [sum_sgn_indicator_sub_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hcard_pos.le
    refine (measureReal_mono hsub).trans ((measureReal_pi_sum_indicator_sub_cdf_ge_le (κ := κ) Q
      (q - ε) 1 (p_low * ε) (Or.inl rfl) (mul_nonneg hp.le hε.le)).trans_eq ?_); congr 1; ring
  · have hIic : Q (Set.Iic (q - ε)) = 0 := (measureReal_eq_zero_iff).mp (by
      rw [← cdf_eq_real, le_antisymm (not_lt.mp h0) (cdf_nonneg Q _)])
    suffices (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ |
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β < q - ε} = 0 by
      rw [this]; exact (Real.exp_pos _).le
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_pi_eval_mem Q measurableSet_Iic hIic))
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_forall, not_not] at hx ⊢
    have hxle := (Measure.quantile_le_iff _ hβ.1 hβ.2).mp hx.le
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply] at hxle
    by_contra! hall
    have hsum0 : ∑ i : κ, (Set.Iic (q - ε)).indicator (1 : ℝ → ℝ) (x i) = 0 :=
      (Finset.sum_congr rfl fun i _ ↦
        Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr (hall i))) _).trans (by simp)
    rw [hsum0, mul_zero] at hxle; linarith [hβ.1]

/-- **Exact-constant finite-sample quantile (VaR) concentration via Hoeffding (product form)**:
for any probability measure `Q` on `ℝ`, level `β ∈ (0, 1)`, positive slope lower bound `p_low > 0`
satisfying the two-sided quantile-separation conditions around `q := Q.quantile β`, and `ε > 0`,
`Q^κ {x | ε < |(empiricalMeasureOfFintype x).quantile β - Q.quantile β|} ≤
  2 * exp (-2 * |κ| * ε² * p_low²)`. -/
theorem measureReal_abs_empiricalQuantile_sub_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | ε <
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β -
        Q.quantile β|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  let μ : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ Q)
  have hunion : {x : κ → ℝ | ε < |(TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure ℝ).quantile β - Q.quantile β|} ⊆ {x : κ → ℝ | Q.quantile β + ε <
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β} ∪ {x : κ → ℝ |
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β <
        Q.quantile β - ε} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    exact (lt_abs.mp hx).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  have h_up := measureReal_empiricalQuantile_upper_gt_le (κ := κ) Q hβ hp hε hup
  have h_lo := measureReal_empiricalQuantile_lower_lt_le (κ := κ) Q hβ hp hε hlo
  exact ((measureReal_mono hunion).trans (measureReal_union_le _ _)).trans (by linarith)

private lemma iid_map_pi_eq {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q) :
    IsProbabilityMeasure Q ∧ P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : κ ↦ Q := by
  refine ⟨?_, ?_⟩
  · rw [← hmap (Classical.arbitrary κ)]
    exact (Measure.isProbabilityMeasure_map_iff (hX _).aemeasurable).mpr inferInstance
  · rw [h_indep.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable]
    exact congrArg Measure.pi (funext hmap)

/-- **Exact-constant finite-sample quantile concentration for i.i.d. random variables**:
for mutually independent measurable random variables `X : κ → Ω → ℝ` with common law `Q`,
`P {ω | ε < |(empiricalMeasureOfFintype (fun i ↦ X i ω)).quantile β - Q.quantile β|} ≤
  2 * exp (-2 * |κ| * ε ^ 2 * p_low ^ 2)`. -/
theorem measureReal_abs_empiricalQuantile_iid_sub_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    P.real {ω | ε <
      |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).quantile β -
        Q.quantile β|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  obtain ⟨hQ_prob, hpi⟩ := iid_map_pi_eq h_indep hX hmap
  have hmeas_S : MeasurableSet {x : κ → ℝ | ε < |(TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure ℝ).quantile β - Q.quantile β|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_empiricalQuantileOfFintype hβ).sub_const (Q.quantile β)))
  rw [← show (fun ω (i : κ) ↦ X i ω) ⁻¹' {x : κ → ℝ | ε <
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β - Q.quantile β|} =
      {ω | ε < |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) :
        Measure ℝ).quantile β - Q.quantile β|} from rfl,
    ← map_measureReal_apply (measurable_pi_iff.mpr hX) hmeas_S, hpi]
  exact measureReal_abs_empiricalQuantile_sub_gt_le Q hβ hp hε hup hlo

/-- **Confidence-level Hoeffding quantile concentration**: for any `0 < γ ≤ 2`, setting
`ε = √(log (2 / γ)) / (p_low * √(2 * |κ|))` gives quantile deviation exceeding `ε` with
probability at most `γ`. -/
theorem measureReal_abs_empiricalQuantile_iid_sub_gt_sqrt_log_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {β p_low γ : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low)
    (hγ0 : 0 < γ) (hγ2 : γ ≤ 2)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    P.real {ω | Real.sqrt (Real.log (2 / γ)) / (p_low * Real.sqrt (2 * (Fintype.card κ : ℝ))) <
      |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).quantile β -
        Q.quantile β|} ≤ γ := by
  rcases eq_or_lt_of_le hγ2 with rfl | hγ_lt
  · exact measureReal_le_one.trans (by norm_num)
  · have hlog_pos : 0 < Real.log (2 / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγ_lt)
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    let ε : ℝ := Real.sqrt (Real.log (2 / γ)) / (p_low * Real.sqrt (2 * (Fintype.card κ : ℝ)))
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    refine (measureReal_abs_empiricalQuantile_iid_sub_gt_le
      h_indep hX hmap hβ hp hε_pos hup hlo).trans_eq ?_
    have hsq : ε ^ 2 = Real.log (2 / γ) / (p_low ^ 2 * (2 * (Fintype.card κ : ℝ))) := by
      dsimp only [ε]; rw [div_pow, mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (by positivity)]
    rw [show -2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2 = Real.log (γ / 2) by
      rw [hsq, show -2 * (Fintype.card κ : ℝ) * (Real.log (2 / γ) /
          (p_low ^ 2 * (2 * (Fintype.card κ : ℝ)))) * p_low ^ 2 = -Real.log (2 / γ) by
        field_simp [hcard_pos.ne', hp.ne'], ← Real.log_inv, inv_div],
      Real.exp_log (div_pos hγ0 zero_lt_two)]; ring

end HoeffdingQuantileConcentration

/-! ### 2. Distribution-Free DKW Exponential Concentration -/

section DkwConstants

/-- Universal prefactor `exp 16` in the finite-sample Dvoretzky–Kiefer–Wolfowitz bound proved via
dyadic chaining and Bernstein's inequality. -/
def dkwConst : ℝ := Real.exp 16

/-- Unfolding identity for `ProbabilityTheory.dkwConst`. -/
lemma dkwConst_def : dkwConst = Real.exp 16 := rfl

/-- Positivity of `ProbabilityTheory.dkwConst`. -/
theorem dkwConst_pos : 0 < dkwConst := by rw [dkwConst_def]; exact Real.exp_pos 16

/-- `ProbabilityTheory.dkwConst` is at least `1`. -/
theorem one_le_dkwConst : 1 ≤ dkwConst := by rw [dkwConst_def]; exact Real.one_le_exp (by norm_num)

/-- Universal exponential rate `3 / 128` in the finite-sample Dvoretzky–Kiefer–Wolfowitz bound
proved via dyadic chaining and Bernstein's inequality. -/
def dkwRate : ℝ := 3 / 128

/-- Unfolding identity for `ProbabilityTheory.dkwRate`. -/
lemma dkwRate_def : dkwRate = 3 / 128 := rfl

/-- Positivity of `ProbabilityTheory.dkwRate`. -/
theorem dkwRate_pos : 0 < dkwRate := by rw [dkwRate_def]; norm_num

end DkwConstants

section DkwUniformAndGeneral

/-- The uniform measure on `[0, 1]`, `volume.restrict (Set.Icc (0 : ℝ) 1)`, is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Exact CDF formula for `volume.restrict (Set.Icc (0 : ℝ) 1)`: `cdf U t = max 0 (min t 1)`. -/
theorem cdf_volume_restrict_Icc_zero_one (t : ℝ) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t = max 0 (min t 1) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min t 1) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto,
    Real.volume_Icc, sub_zero]
  rcases le_total 0 (min t 1) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

private lemma ae_pi_mem_Ioo_zero_one {κ : Type*} [Fintype κ] :
    ∀ᵐ u ∂(Measure.pi fun _ : κ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hnull : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    refine measure_mono_null (fun x ⟨hx_not, hx0, hx1⟩ ↦ ?_)
      ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
    rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
    exact hx_not.imp (fun h ↦ le_antisymm h hx0) (fun h ↦ le_antisymm hx1 h)
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  filter_upwards [ae_pi_eval_mem _ measurableSet_Ioo.compl hnull] with u hu i; simpa using hu i

private lemma dyadic_chaining_le (f : ℝ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) :
    ∀ K : ℕ, (∀ k < K, ∀ q < 2 ^ k,
      |f (((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) - f ((q : ℝ) / (2 : ℝ) ^ k)| ≤ δ k) →
      ∀ (j : ℕ), j ≤ 2 ^ K → |f ((j : ℝ) / (2 : ℝ) ^ K)| ≤ ∑ k ∈ Finset.range K, δ k := by
  intro K; induction K with
  | zero =>
    intro _ j hj
    rcases (by simp only [pow_zero] at hj; omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [hf0, hf1]
  | succ K ih =>
    intro h j hj
    let q : ℕ := j / 2
    have hih := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) q
      (by dsimp only [q]; rw [pow_succ'] at hj; omega)
    rw [Finset.sum_range_succ]
    rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
    · have harg : (j : ℝ) / (2 : ℝ) ^ (K + 1) = (q : ℝ) / (2 : ℝ) ^ K := by
        rw [show j = 2 * q by dsimp only [q]; omega, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
        field_simp [pow_ne_zero K (two_ne_zero : (2 : ℝ) ≠ 0)]
      rw [harg]; exact hih.trans (le_add_of_nonneg_right (hδ K))
    · have hstep := h K (Nat.lt_succ_self K) q (by dsimp only [q]; rw [pow_succ'] at hj; omega)
      have h_ab := abs_sub_le (f (((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1)))
        (f ((q : ℝ) / (2 : ℝ) ^ K)) 0
      simp only [sub_zero] at h_ab; rw [show j = 2 * q + 1 by dsimp only [q]; omega]; linarith

private lemma uniform_ks_le_of_dyadic_grid
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {u : κ → ℝ} (hu : ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1) (K : ℕ) (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hgrid : ∀ k < K, ∀ q < 2 ^ k,
      |(empiricalCdfOfFintype u (((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) -
          cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
            (((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) -
        (empiricalCdfOfFintype u ((q : ℝ) / (2 : ℝ) ^ k) -
          cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) ((q : ℝ) / (2 : ℝ) ^ k))| ≤ δ k) :
    kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      ∑ k ∈ Finset.range K, δ k + (2 : ℝ)⁻¹ ^ K := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let D : ℝ → ℝ := fun t ↦ empiricalCdfOfFintype u t - cdf U t
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hD_left : ∀ t : ℝ, t ≤ 0 → D t = 0 := fun t ht ↦ by
    have hsum0 : ∑ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = 0 :=
      (Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_notMem
        (Set.mem_Iic.not.mpr (not_le.mpr (ht.trans_lt (hu i).1))) _).trans (by simp)
    dsimp only [D]; rw [empiricalCdfOfFintype_apply, hsum0, mul_zero,
      cdf_volume_restrict_Icc_zero_one, min_eq_left (ht.trans zero_le_one), max_eq_left ht,
      sub_zero]
  have hD_right : ∀ t : ℝ, 1 ≤ t → D t = 0 := fun t ht ↦ by
    have hsum1 : ∑ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = (Fintype.card κ : ℝ) :=
      (Finset.sum_congr rfl fun i _ ↦
        Set.indicator_of_mem (Set.mem_Iic.mpr ((hu i).2.le.trans ht)) _).trans (by simp)
    dsimp only [D]; rw [empiricalCdfOfFintype_apply, hsum1, inv_mul_cancel₀ hcard_ne,
      cdf_volume_restrict_Icc_zero_one, min_eq_right ht, max_eq_right zero_le_one, sub_self]
  have hchain := dyadic_chaining_le D (hD_left 0 le_rfl) (hD_right 1 le_rfl) δ hδ K hgrid
  rw [kolmogorovSmirnovDist_le_iff]; intro t
  change |D t| ≤ ∑ k ∈ Finset.range K, δ k + (2 : ℝ)⁻¹ ^ K
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [hD_left t ht0, abs_zero]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hδ k) (by positivity)
  · rcases le_or_gt 1 t with ht1 | ht1
    · rw [hD_right t ht1, abs_zero]
      exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hδ k) (by positivity)
    · let m : ℕ := Nat.floor (t * (2 : ℝ) ^ K)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos zero_lt_two K
      have hm_le : (m : ℝ) ≤ t * (2 : ℝ) ^ K := Nat.floor_le (by positivity)
      have hm_lt_pow : m < 2 ^ K := Nat.cast_lt (α := ℝ).mp <| hm_le.trans_lt (by
        have hmul := mul_lt_of_lt_one_left hpow_pos ht1; exact_mod_cast hmul)
      let a : ℝ := (m : ℝ) / (2 : ℝ) ^ K; let b : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K
      have hat : a ≤ t := (div_le_iff₀ hpow_pos).mpr hm_le
      have htb : t ≤ b := by
        dsimp only [b]; push_cast; exact (le_div_iff₀ hpow_pos).mpr (Nat.lt_floor_add_one _).le
      have hb1 : b ≤ 1 := by
        dsimp only [b]; rw [div_le_one hpow_pos]; exact_mod_cast (by omega : m + 1 ≤ 2 ^ K)
      have hba : cdf U b - cdf U a = (2 : ℝ)⁻¹ ^ K := by
        have ha0 : 0 ≤ a := by dsimp only [a]; positivity
        rw [cdf_volume_restrict_Icc_zero_one, min_eq_left hb1,
          max_eq_right (ha0.trans (hat.trans htb)), cdf_volume_restrict_Icc_zero_one,
          min_eq_left (hat.trans (htb.trans hb1)), max_eq_right ha0]
        dsimp only [a, b]; push_cast; rw [inv_pow]; field_simp [hpow_pos.ne']; ring
      have h1 := monotone_empiricalCdfOfFintype u htb; have h2 := monotone_cdf U hat
      have h3 := monotone_empiricalCdfOfFintype u hat; have h4 := monotone_cdf U htb
      have hDa := abs_le.mp (hchain m hm_lt_pow.le)
      have hDb := abs_le.mp (hchain (m + 1) (by omega))
      dsimp only [D] at hba hDa hDb ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bernstein_dyadic_interval_tail_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {ε : ℝ} (hε : 0 < ε) {K k q : ℕ} (hk : k < K) (hq : q < 2 ^ k)
    (hK_low : ε / 8 ≤ (2 : ℝ)⁻¹ ^ K) :
    let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μ₀ : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ U)
    let l : ℝ := (q : ℝ) / (2 : ℝ) ^ k
    let r : ℝ := ((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
    let δk : ℝ := (3 / 16) * ε * (3 / 4 : ℝ) ^ k
    μ₀.real {u : κ → ℝ | δk ≤ |(empiricalCdfOfFintype u r - cdf U r) -
      (empiricalCdfOfFintype u l - cdf U l)|} ≤
      2 * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 * (9 / 8 : ℝ) ^ k) := by
  intro U μ₀ l r δk
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hl0 : 0 ≤ l := by dsimp only [l]; positivity
  have hr_sub_l : r - l = (2 : ℝ)⁻¹ ^ (k + 1) := by
    dsimp only [r, l]; push_cast; rw [pow_succ', inv_pow]
    field_simp [pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one (pow_pos zero_lt_two _)]
    exact_mod_cast (by rw [pow_succ']; omega : (2 * q + 1 : ℕ) ≤ 2 ^ (k + 1))
  have hlr : l ≤ r := by rw [← sub_nonneg, hr_sub_l]; positivity
  let p : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
  have hp_pos : 0 < p := pow_pos (by norm_num) _
  have hp_le1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcdf_l : cdf U l = l := by
    rw [cdf_volume_restrict_Icc_zero_one, min_eq_left (hlr.trans hr_le1), max_eq_right hl0]
  have hcdf_r : cdf U r = r := by
    rw [cdf_volume_restrict_Icc_zero_one, min_eq_left hr_le1, max_eq_right (hl0.trans hlr)]
  let φ : ℝ → ℝ := fun z ↦ (Set.Ioc l r).indicator (1 : ℝ → ℝ) z - p
  have hφ_meas : Measurable φ := (measurable_const.indicator measurableSet_Ioc).sub_const p
  let W : κ → (κ → ℝ) → ℝ := fun i u ↦ φ (u i)
  have hU_Ioc : U.real (Set.Ioc l r) = p := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hl0 hr_le1)),
      Real.volume_Ioc, ENNReal.toReal_ofReal (hr_sub_l ▸ hp_pos.le), hr_sub_l]
  have hind_int : Integrable (fun z ↦ (Set.Ioc l r).indicator (1 : ℝ → ℝ) z) U :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hW_mean : ∀ i ∈ (Finset.univ : Finset κ), μ₀[W i] = 0 := fun i _ ↦ by
    rw [show μ₀[W i] = ∫ z, φ z ∂U by rw [← (measurePreserving_eval (fun _ : κ ↦ U) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable]]
    dsimp only [φ]; rw [integral_sub hind_int (integrable_const p),
      integral_indicator_one measurableSet_Ioc, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hU_Ioc, sub_self]
  have hW_bdd : ∀ i ∈ (Finset.univ : Finset κ), ∀ᵐ u ∂μ₀, |W i u| ≤ 1 := fun i _ ↦
    ae_of_all μ₀ fun u ↦ by
      dsimp only [W, φ]; by_cases hu : u i ∈ Set.Ioc l r
      · simp only [Set.indicator_of_mem hu, Pi.one_apply]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [Set.indicator_of_notMem hu, zero_sub, abs_neg, abs_of_pos hp_pos]; exact hp_le1
  have hW_var : ∀ i : κ, ∫ u, W i u ^ 2 ∂μ₀ ≤ p := fun i ↦ by
    rw [show (∫ u, W i u ^ 2 ∂μ₀) = ∫ z, φ z ^ 2 ∂U by
      rw [← (measurePreserving_eval (fun _ : κ ↦ U) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable
          (hφ_meas.pow_const 2).aestronglyMeasurable]]
    have hsq : (fun z : ℝ ↦ φ z ^ 2) =
        fun z ↦ (1 - 2 * p) * (Set.Ioc l r).indicator (1 : ℝ → ℝ) z + p ^ 2 := by
      ext z; dsimp only [φ]; by_cases hz : z ∈ Set.Ioc l r
      · simp [hz]; ring
      · simp [hz]
    rw [hsq, integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one measurableSet_Ioc, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hU_Ioc]; nlinarith [sq_nonneg p]
  have hδk_nn : 0 ≤ δk := by dsimp only [δk]; positivity
  have hbern := (iIndepFun_pi (fun _ ↦ hφ_meas.aemeasurable)).measureReal_abs_sum_ge_le_of_abs_le
    (s := Finset.univ) (b := 1) (ε := (Fintype.card κ : ℝ) * δk)
    (fun i _ ↦ (hφ_meas.comp (measurable_pi_apply i)).aemeasurable) hW_mean hW_bdd
    (mul_nonneg hn_pos.le hδk_nn)
  have hset_eq : {u : κ → ℝ | δk ≤ |(empiricalCdfOfFintype u r - cdf U r) -
      (empiricalCdfOfFintype u l - cdf U l)|} =
      {u : κ → ℝ | (Fintype.card κ : ℝ) * δk ≤ |∑ i : κ, W i u|} := by
    ext u; simp only [Set.mem_ofPred_eq]
    have hdiff : (empiricalCdfOfFintype u r - cdf U r) - (empiricalCdfOfFintype u l - cdf U l) =
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, W i u := by
      rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, hcdf_r, hcdf_l]
      have hind_sub : ∀ i : κ, (Set.Iic r).indicator (1 : ℝ → ℝ) (u i) -
          (Set.Iic l).indicator (1 : ℝ → ℝ) (u i) = (Set.Ioc l r).indicator (1 : ℝ → ℝ) (u i) := by
        intro i; by_cases h1 : u i ≤ l
        · simp [h1, h1.trans hlr]
        · by_cases h2 : u i ≤ r <;> simp [h1, h2, lt_of_not_ge h1]
      simp_rw [W, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← hind_sub, Finset.sum_sub_distrib]
      rw [show p = r - l from hr_sub_l.symm]; field_simp [hn_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]; exact le_inv_mul_iff₀ hn_pos
  rw [hset_eq]; refine hbern.trans ?_; gcongr
  have hv_le : ∑ i : κ, ∫ u, W i u ^ 2 ∂μ₀ ≤ (Fintype.card κ : ℝ) * p :=
    (Finset.sum_le_sum fun i _ ↦ hW_var i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hp_low : ε / 8 ≤ p :=
    hK_low.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hδk_le : δk ≤ (3 / 16) * ε :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hδ_div3 : 1 * ((Fintype.card κ : ℝ) * δk) / 3 ≤ (Fintype.card κ : ℝ) * (p / 2) :=
    (show 1 * ((Fintype.card κ : ℝ) * δk) / 3 = (Fintype.card κ : ℝ) * (δk / 3) by ring).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
  have hdenom_pos : 0 < 2 * ((∑ i : κ, ∫ u, W i u ^ 2 ∂μ₀) +
      1 * ((Fintype.card κ : ℝ) * δk) / 3) := by
    have hsum_nn : 0 ≤ ∑ i : κ, ∫ u, W i u ^ 2 ∂μ₀ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hδk_pos : 0 < δk := by dsimp only [δk]; positivity
    positivity
  refine (show -((Fintype.card κ : ℝ) * δk) ^ 2 / (2 * ((∑ i : κ, ∫ u, W i u ^ 2 ∂μ₀) +
      1 * ((Fintype.card κ : ℝ) * δk) / 3)) ≤
      -((Fintype.card κ : ℝ) * δk) ^ 2 / (3 * (Fintype.card κ : ℝ) * p) by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos (by linarith)).trans_eq ?_
  rw [dkwRate_def]; dsimp only [δk, p]; rw [pow_succ', inv_pow]
  field_simp [hn_pos.ne', pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [show ((3 / 4 : ℝ) ^ k) ^ 2 * 2 ^ (k + 1) = (9 / 8 : ℝ) ^ k * 2 by
    rw [sq, pow_succ]; calc (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ k * (2 ^ k * 2)
        = ((3 / 4 : ℝ) * (3 / 4) * 2) ^ k * 2 := by simp only [mul_pow]; ring
      _ = (9 / 8 : ℝ) ^ k * 2 := by norm_num]; ring

private lemma uniform_dkw_large_regime {κ : Type*} [Fintype κ] [Nonempty κ]
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hx : 16 ≤ dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) :
    (Measure.pi fun _ : κ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1))} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ₀ : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ U)
  have hε_pos : 0 < ε := hε.lt_of_ne' fun h0 ↦ by rw [h0] at hx; norm_num at hx
  have hexists_K : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k < ε / 4 :=
    exists_pow_lt_of_lt_one (div_pos hε_pos (by norm_num)) (by norm_num)
  classical
  let K : ℕ := Nat.find hexists_K
  have hK_lt : (2 : ℝ)⁻¹ ^ K < ε / 4 := Nat.find_spec hexists_K
  have hK_pos : 0 < K := by
    by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, pow_zero] at hK_lt; linarith
  have hK_low : ε / 8 ≤ (2 : ℝ)⁻¹ ^ K := by
    have hprev : ε / 4 ≤ (2 : ℝ)⁻¹ ^ (K - 1) := by
      simpa [K] using Nat.find_min hexists_K (Nat.sub_lt hK_pos zero_lt_one)
    calc ε / 8 = (2 : ℝ)⁻¹ * (ε / 4) := by ring
      _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (K - 1) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ K := by rw [← pow_succ', Nat.sub_add_cancel hK_pos]
  let δ : ℕ → ℝ := fun k ↦ (3 / 16) * ε * (3 / 4 : ℝ) ^ k
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_sum : ∑ k ∈ Finset.range K, δ k < (3 / 4) * ε := by
    have hgeom : ∑ k ∈ Finset.range K, (3 / 4 : ℝ) ^ k = 4 * (1 - (3 / 4 : ℝ) ^ K) := by
      rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]; ring
    rw [show ∑ k ∈ Finset.range K, δ k = (3 / 16) * ε * ∑ k ∈ Finset.range K, (3 / 4 : ℝ) ^ k by
      dsimp only [δ]; rw [← Finset.mul_sum], hgeom]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 4) K]
  let badIoo : Set (κ → ℝ) := {u : κ → ℝ | ¬ ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1}
  let badGrid (k q : ℕ) : Set (κ → ℝ) := {u : κ → ℝ |
    δ k ≤ |(empiricalCdfOfFintype u (((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) -
        cdf U (((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) -
      (empiricalCdfOfFintype u ((q : ℝ) / (2 : ℝ) ^ k) - cdf U ((q : ℝ) / (2 : ℝ) ^ k))|}
  have hsubset : {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) U} ⊆
      badIoo ∪ ⋃ k ∈ Finset.range K, ⋃ q ∈ Finset.range (2 ^ k), badGrid k q := by
    intro u hu; by_cases hu_mem : ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1
    · right; by_contra hu_good
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and] at hu_good
      exact not_lt.mpr (hu.trans (uniform_ks_le_of_dyadic_grid hu_mem K δ hδ_nn fun k hk q hq ↦
        (not_le.mp (hu_good k hk q hq)).le)) (by linarith)
    · exact Or.inl hu_mem
  let x : ℝ := dkwRate * (Fintype.card κ : ℝ) * ε ^ 2
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlevel : ∀ k ∈ Finset.range K,
      ∑ q ∈ Finset.range (2 ^ k), μ₀.real (badGrid k q) ≤ 2 * Real.exp (-x) * (2 / 3 : ℝ) ^ k := by
    intro k hk
    have hterm : ∀ q ∈ Finset.range (2 ^ k),
        μ₀.real (badGrid k q) ≤ 2 * Real.exp (-x) * (Real.exp (-2)) ^ k := fun q hq ↦ by
      have hb := bernstein_dyadic_interval_tail_le (κ := κ) hε_pos (Finset.mem_range.mp hk)
        (Finset.mem_range.mp hq) hK_low
      have h98 : 1 + (k : ℝ) * (1 / 8 : ℝ) ≤ (9 / 8 : ℝ) ^ k := by
        convert one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) k using 2; norm_num
      have hbern_exp : -x * (9 / 8 : ℝ) ^ k ≤ -x - 2 * (k : ℝ) := by
        have hx_nn : 0 ≤ x := by positivity
        nlinarith
      refine hb.trans ?_
      calc 2 * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 * (9 / 8 : ℝ) ^ k)
          = 2 * Real.exp (-x * (9 / 8 : ℝ) ^ k) := by dsimp only [x]; ring_nf
        _ ≤ 2 * Real.exp (-x - 2 * (k : ℝ)) := by gcongr
        _ = 2 * Real.exp (-x) * (Real.exp (-2)) ^ k := by
            rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    have h2exp : 2 * Real.exp (-2) ≤ 2 / 3 := by
      rw [Real.exp_neg]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3) hexp2]
    calc ∑ q ∈ Finset.range (2 ^ k), μ₀.real (badGrid k q)
        ≤ ∑ _q ∈ Finset.range (2 ^ k), 2 * Real.exp (-x) * (Real.exp (-2)) ^ k :=
            Finset.sum_le_sum hterm
      _ = 2 * Real.exp (-x) * (2 * Real.exp (-2)) ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              mul_pow]; ring
      _ ≤ 2 * Real.exp (-x) * (2 / 3 : ℝ) ^ k := by gcongr
  have hgeom_sum : ∑ k ∈ Finset.range K, (2 / 3 : ℝ) ^ k ≤ 3 := by
    rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1),
      show ((2 / 3 : ℝ) ^ K - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ K) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) K]
  have hconst6 : (6 : ℝ) ≤ dkwConst := by
    rw [dkwConst_def]; linarith [(pow_le_pow_left₀ (by norm_num) hexp2 8).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num : (Real.exp 2) ^ 8 = Real.exp 16)]
  have hbadIoo_null : μ₀.real badIoo = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp ae_pi_mem_Ioo_zero_one
  calc μ₀.real {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) U}
      ≤ 0 + ∑ k ∈ Finset.range K, μ₀.real (⋃ q ∈ Finset.range (2 ^ k), badGrid k q) := by
          refine ((measureReal_mono hsubset).trans (measureReal_union_le _ _)).trans ?_
          rw [hbadIoo_null]; gcongr; exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range K, 2 * Real.exp (-x) * (2 / 3 : ℝ) ^ k := by
          rw [zero_add]; exact Finset.sum_le_sum fun k hk ↦
            (measureReal_biUnion_finset_le _ _).trans (hlevel k hk)
    _ ≤ 6 * Real.exp (-x) := by
          rw [← Finset.mul_sum]; nlinarith [Real.exp_pos (-x)]
    _ ≤ dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
          dsimp only [x]; rw [show -dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 =
            -(dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) by ring]; gcongr

/-- **Uniform `(0, 1)` DKW inequality**: for any nonempty finite index type `κ` and `ε ≥ 0`,
under the product uniform measure on `[0, 1]^κ`,
`P {u | ε ≤ D_KS(P̂_u, U_{[0,1]})} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_uniform_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1))} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  by_cases hsmall : dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 < 16
  · exact measureReal_le_one.trans (by
      rw [dkwConst_def, ← Real.exp_add]; exact Real.one_le_exp (by linarith))
  · by_cases hbig : 1 < ε
    · have hempty : {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
          (volume.restrict (Set.Icc (0 : ℝ) 1))} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact (kolmogorovSmirnovDist_le_one _ _).trans_lt hbig
      rw [hempty, measureReal_empty]; positivity [dkwConst_pos]
    · exact uniform_dkw_large_regime hε (not_lt.mp hbig) (not_lt.mp hsmall)

private lemma kolmogorovSmirnovDist_quantile_le_uniform
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ)
    {u : κ → ℝ} (hu : ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1) :
    kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Q.quantile (u i)) : Measure ℝ) Q ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [kolmogorovSmirnovDist_le_iff]; intro t
  have hcdf_eq : cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Q.quantile (u i)) :
      Measure ℝ) t =
      cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) (cdf Q t) := by
    rw [← empiricalCdfOfFintype_def, ← empiricalCdfOfFintype_def,
      empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : Q.quantile (u i) ≤ t ↔ u i ≤ cdf Q t := Measure.quantile_le_iff Q (hu i).1 (hu i).2
    by_cases h1 : Q.quantile (u i) ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr h1) _,
        Set.indicator_of_mem (Set.mem_Iic.mpr (hiff.mp h1)) _]; rfl
    · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr h1) _,
        Set.indicator_of_notMem (Set.mem_Iic.not.mpr (mt hiff.mpr h1)) _]
  have hcdf_U : cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) (cdf Q t) = cdf Q t := by
    rw [cdf_volume_restrict_Icc_zero_one, min_eq_left (cdf_le_one Q t),
      max_eq_right (cdf_nonneg Q t)]
  calc |cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Q.quantile (u i)) :
        Measure ℝ) t - cdf Q t|
      = |cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) (cdf Q t) -
          cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) (cdf Q t)| := by rw [hcdf_eq, hcdf_U]
    _ ≤ kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _

/-- **Distribution-free Dvoretzky–Kiefer–Wolfowitz (DKW) inequality on `Measure.pi`**:
for ANY Borel probability measure `Q` on `ℝ`, any nonempty finite index type `κ`, and any `ε ≥ 0`,
`Q^κ {x | ε ≤ D_KS(P̂_x, Q)} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
  let U_Ioo : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let U_Icc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmp_pi := measurePreserving_pi (fun _ : κ ↦ U_Ioo) (fun _ : κ ↦ Q)
    (fun _ ↦ Q.measurePreserving_quantile)
  have hmeas_S : MeasurableSet {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} :=
    measurableSet_le measurable_const (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)
  rw [← hmp_pi.map_eq, map_measureReal_apply hmp_pi.measurable hmeas_S]
  dsimp only [U_Ioo]; rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hprob : IsProbabilityMeasure U_Icc := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hsub : (Measure.pi fun _ : κ ↦ U_Icc).real ((fun u (i : κ) ↦ Q.quantile (u i)) ⁻¹'
      {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure ℝ) Q}) ≤ (Measure.pi fun _ : κ ↦ U_Icc).real ({u : κ → ℝ | ¬ ∀ i : κ,
      u i ∈ Set.Ioo (0 : ℝ) 1} ∪ {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) U_Icc}) := by
    refine measureReal_mono fun u hu ↦ ?_
    by_cases hmem : ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1
    · right; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
      exact hu.trans (kolmogorovSmirnovDist_quantile_le_uniform Q hmem)
    · exact Or.inl hmem
  have hnull : (Measure.pi fun _ : κ ↦ U_Icc).real
      {u : κ → ℝ | ¬ ∀ i : κ, u i ∈ Set.Ioo (0 : ℝ) 1} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp ae_pi_mem_Ioo_zero_one
  exact (hsub.trans (measureReal_union_le _ _)).trans (by
    rw [hnull, zero_add]; exact measureReal_kolmogorovSmirnovDist_uniform_ge_le hε)

/-- **Distribution-free DKW inequality for general i.i.d. random variables**:
for mutually independent measurable real random variables `X : κ → Ω → ℝ` with common law `Q` on
`(Ω, P)` and any `ε ≥ 0`,
`P {ω | ε ≤ D_KS(P̂_{X(ω)}, Q)} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_iid_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
  obtain ⟨hQ_prob, hpi⟩ := iid_map_pi_eq h_indep hX hmap
  have hmeas_S : MeasurableSet {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} :=
    measurableSet_le measurable_const (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)
  rw [← show (fun ω (i : κ) ↦ X i ω) ⁻¹' {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} = {ω | ε ≤
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) :
        Measure ℝ) Q} from rfl, ← map_measureReal_apply (measurable_pi_iff.mpr hX) hmeas_S, hpi]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le Q hε

/-- **Confidence-level DKW inequality for i.i.d. random variables**:
for `0 < γ ≤ dkwConst`, setting `ε = √(log (dkwConst / γ) / (dkwRate * |κ|))` yields
`P {ω | ε ≤ D_KS(P̂_{X(ω)}, Q)} ≤ γ`. -/
theorem measureReal_kolmogorovSmirnovDist_iid_ge_sqrt_log_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {γ : ℝ} (hγ0 : 0 < γ) (hγc : γ ≤ dkwConst) :
    P.real {ω | Real.sqrt (Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ))) ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤ γ := by
  have hlog_nn : 0 ≤ Real.log (dkwConst / γ) := Real.log_nonneg ((one_le_div hγ0).mpr hγc)
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hrad_nn : 0 ≤ Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ)) :=
    div_nonneg hlog_nn (mul_nonneg dkwRate_pos.le hcard_pos.le)
  let ε : ℝ := Real.sqrt (Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ)))
  refine (measureReal_kolmogorovSmirnovDist_iid_ge_le h_indep hX hmap (ε := ε)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [show -dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 = Real.log (γ / dkwConst) by
    rw [show -dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 =
        -(dkwRate * (Fintype.card κ : ℝ)) * ε ^ 2 by ring, Real.sq_sqrt hrad_nn,
      show -(dkwRate * (Fintype.card κ : ℝ)) *
        (Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ))) =
        -Real.log (dkwConst / γ) by field_simp [dkwRate_pos.ne', hcard_pos.ne'],
      ← Real.log_inv, inv_div], Real.exp_log (div_pos hγ0 dkwConst_pos)]
  field_simp [dkwConst_pos.ne']

end DkwUniformAndGeneral

/-! ### 3. Concrete `[Nontrivial]` Uniform `[0, 1]` Instantiation and Witness -/

section UniformWitness

/-- The CDF of `volume.restrict (Set.Icc (0 : ℝ) 1)` is continuous on `ℝ`. -/
theorem continuous_cdf_volume_restrict_Icc_zero_one :
    Continuous (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  rw [show cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) = fun t : ℝ ↦ max 0 (min t 1) from
    funext cdf_volume_restrict_Icc_zero_one]
  exact continuous_const.max (continuous_id.min continuous_const)

/-- On the open unit interval `(0, 1)`, the CDF of `volume.restrict (Set.Icc (0 : ℝ) 1)` has
derivative `1`. -/
theorem hasDerivAt_cdf_volume_restrict_Icc_zero_one {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) 1 y := by
  refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  rw [cdf_volume_restrict_Icc_zero_one, min_eq_left hz.2.le, max_eq_right hz.1.le, id_eq]

/-- For every interior level `β ∈ (0, 1)`, the quantile of `volume.restrict (Set.Icc (0 : ℝ) 1)`
equals `β`. -/
theorem quantile_volume_restrict_Icc_zero_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β = β := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ hβ.1 hβ.2, cdf_volume_restrict_Icc_zero_one]
  exact ⟨fun h ↦ (le_max_iff.mp h).elim (fun h0 ↦ absurd h0 hβ.1.not_ge)
    (fun h1 ↦ (le_min_iff.mp h1).1), fun h ↦ le_max_of_le_right (le_min h hβ.2.le)⟩

/-- The uniform distribution `volume.restrict (Set.Icc (0 : ℝ) 1)` satisfies the two-sided
quantile separation condition with optimal slope lower bound `p_low = 1`. -/
theorem quantile_separation_volume_restrict_Icc_zero_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ y : ℝ, (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β < y →
        cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y < 1 →
        1 * (y - (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β) ≤
          cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y - β) ∧
      (∀ y : ℝ, y < (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β →
        0 < cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y →
        1 * ((volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β - y) ≤
          β - cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hsupp : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  exact quantile_separation_of_hasDerivAt_support (volume.restrict (Set.Icc (0 : ℝ) 1))
    continuous_cdf_volume_restrict_Icc_zero_one isPreconnected_Icc hsupp hβ (fun _ ↦ 1)
    fun y hy ↦ ⟨hasDerivAt_cdf_volume_restrict_Icc_zero_one (by rwa [interior_Icc] at hy), le_rfl⟩

/-- Exact-constant Hoeffding quantile concentration instantiated on the uniform `[0, 1]` law
with `p_low = 1`. -/
theorem measureReal_abs_empiricalQuantile_uniform_sub_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] {β ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    (Measure.pi fun _ : κ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {x : κ → ℝ | ε <
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β - β|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hsep := quantile_separation_volume_restrict_Icc_zero_one hβ
  simpa only [quantile_volume_restrict_Icc_zero_one hβ, one_pow, mul_one] using
    measureReal_abs_empiricalQuantile_sub_gt_le
      (κ := κ) (volume.restrict (Set.Icc (0 : ℝ) 1)) hβ zero_lt_one hε hsep.1 hsep.2

/-- **Concrete `[Nontrivial]` witness for both quantile Hoeffding concentration and DKW**:
on the nontrivial space `Fin 2 → ℝ` with product uniform `[0, 1]` law (`p_low = 1`, `β = 1 / 2`,
`ε = 1 / 4`), both tail events have strictly positive probability (`≥ 1 / 64 > 0`) and satisfy
the exact Hoeffding quantile concentration bound `2 * exp (-1 / 4)` and the distribution-free
DKW bound `dkwConst * exp (-dkwRate / 8)`. -/
theorem exists_nontrivial_dkw_quantile_witness :
    Nontrivial ℝ ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) <
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile (1 / 2) -
            1 / 2|} ∧
      (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) <
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile (1 / 2) -
            1 / 2|} ≤
        2 * Real.exp (-2 * (Fintype.card (Fin 2) : ℝ) * (1 / 4 : ℝ) ^ 2) ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          (volume.restrict (Set.Icc (0 : ℝ) 1))} ∧
      (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          (volume.restrict (Set.Icc (0 : ℝ) 1))} ≤
        dkwConst * Real.exp (-dkwRate * (Fintype.card (Fin 2) : ℝ) * (1 / 4 : ℝ) ^ 2) := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) (1 / 8)
  have hbox_pos : 0 < (Measure.pi fun _ : Fin 2 ↦ U).real box := by
    have hU_Ioo : U (Set.Ioo (0 : ℝ) (1 / 8)) = ENNReal.ofReal (1 / 8) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num))),
        Real.volume_Ioo, sub_zero]
    rw [measureReal_def, Measure.pi_pi]; simp only [hU_Ioo, Finset.prod_const, Finset.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hcdf_one : ∀ x : Fin 2 → ℝ, x ∈ box →
      cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (1 / 8) = 1 := by
    intro x hx; simp only [box, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo] at hx
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply,
      show ∑ i : Fin 2, (Set.Iic (1 / 8 : ℝ)).indicator (1 : ℝ → ℝ) (x i) = 2 from
        (Finset.sum_congr rfl fun i _ ↦
          Set.indicator_of_mem (Set.mem_Iic.mpr (hx i).2.le) _).trans (by simp),
      Fintype.card_fin]; norm_num
  refine ⟨inferInstance, hbox_pos.trans_le (measureReal_mono fun x hx ↦ ?_),
    measureReal_abs_empiricalQuantile_uniform_sub_gt_le ⟨by norm_num, by norm_num⟩ (by norm_num),
    hbox_pos.trans_le (measureReal_mono fun x hx ↦ ?_),
    measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le U (by norm_num)⟩
  · simp only [Set.mem_ofPred_eq]
    have hq_le : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile (1 / 2) ≤
        1 / 8 :=
      (Measure.quantile_le_iff _ (t := 1 / 2) (by norm_num) (by norm_num)).mpr
        (by rw [hcdf_one x hx]; norm_num)
    exact lt_abs.mpr (Or.inr (by linarith))
  · simp only [Set.mem_ofPred_eq]
    have hU : cdf U (1 / 8) = 1 / 8 := by rw [cdf_volume_restrict_Icc_zero_one]; norm_num
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) U (1 / 8)
    rw [hcdf_one x hx, hU] at hle
    exact (by norm_num : (1 / 4 : ℝ) ≤ |1 - 1 / 8|).trans hle

end UniformWitness

end ProbabilityTheory
