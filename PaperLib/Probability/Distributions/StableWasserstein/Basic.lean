module

public import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails

import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Moments.Tail

/-!
# Quantile Couplings, Moment and Tail Transfer, and Stable Wasserstein Obstructions

This module develops one-dimensional Wasserstein transport identities via the monotone quantile
coupling `MeasureTheory.Measure.quantileCoupling` and establishes moment transfer, power-law tail
preservation, and half-line support obstructions relative to scalar $\alpha$-stable laws
`TauCeti.Probability.stableMeasure`:

1. **Sublevel quadrant mass and optimal transport integral**:
   `(μ.quantileCoupling ν) (Iic x ×ˢ Iic y) = ENNReal.ofReal (min (cdf μ x) (cdf ν y))`, together
   with $L^r$ integrability of the coupled displacement and the exact Bochner integral identity
   `(wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r =`
   `∫ z, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν)` for `1 ≤ r` and finite `r`-Wasserstein distance.
2. **Moment transfer and stable-anchor integrability**:
   transfer of absolute `r`-th moments across finite `r`-Wasserstein distance (`0 < r`), deduction
   of `Integrable id μ` (and every fractional moment of order `q ∈ (0, α)`) from
   `wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) < ⊤` for `α ∈ (1, 2]` and
   `|β| ≤ 1`, and deduction of `MemLp id 2 μ` at the Gaussian boundary `α = 2`.
3. **Power-law tail transfer and half-line impossibility**:
   preservation of right and left Pareto tail constants `x ^ r * μ.real (Ioi x) → C` and
   `x ^ r * μ.real (Iio (-x)) → C` across finite `W_r` distance (`1 ≤ r`) via the monotone quantile
   coupling, and the resulting impossibility theorem
   `wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) = ⊤` whenever `α ∈ (1, 2)`,
   `0 < s`, `|β| < 1`, and `μ` vanishes on `(-∞, 0)` (or any left or right open ray).

## Main declarations

* `PaperLib.MeasureTheory.Measure.quantileCoupling_real_Iic_prod_Iic`: real-valued sublevel quadrant
  mass of the monotone quantile coupling.
* `PaperLib.ProbabilityTheory.memLp_sub_quantileCoupling_of_wassersteinEDist_lt_top`,
  `PaperLib.ProbabilityTheory.integrable_abs_sub_rpow_quantileCoupling_iff`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_rpow_eq_integral_quantileCoupling`: $L^r$
  displacement integrability and exact Bochner integral formula under `quantileCoupling`.
* `PaperLib.ProbabilityTheory.integrable_abs_rpow_of_wassersteinEDist_lt_top`,
  `PaperLib.ProbabilityTheory.integrable_abs_rpow_iff_of_wassersteinEDist_lt_top`,
  `PaperLib.ProbabilityTheory.integrable_id_of_wassersteinEDist_stableMeasure_lt_top`,
  `PaperLib.ProbabilityTheory.integrable_abs_rpow_of_wassersteinEDist_stableMeasure_lt_top`,
  `PaperLib.ProbabilityTheory.memLp_two_id_of_wassersteinEDist_stableMeasure_two_lt_top`: moment
  transfer and first/second-moment inheritance from stable anchors.
* `PaperLib.ProbabilityTheory.tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_lt_top`,
  `PaperLib.ProbabilityTheory.tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_lt_top`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_stableMeasure_eq_top_of_Iio_eq_zero`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_stableMeasure_eq_top_of_nonneg`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_stableMeasure_eq_top_of_Ioi_eq_zero`: power-law tail
  transfer and infinite Wasserstein distance from two-sided stable laws to half-line-supported
  measures.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Monotone Quantile Coupling Quadrant Mass and Optimal Transport Integral -/

namespace PaperLib.MeasureTheory.Measure

/-- Real-valued sublevel quadrant mass of `μ.quantileCoupling ν`:
`(μ.quantileCoupling ν).real (Iic x ×ˢ Iic y) = min (cdf μ x) (cdf ν y)`. -/
theorem quantileCoupling_real_Iic_prod_Iic (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x y : ℝ) :
    (μ.quantileCoupling ν).real (Iic x ×ˢ Iic y) = min (cdf μ x) (cdf ν y) := by
  rw [measureReal_def, Measure.quantileCoupling_Iic_prod_Iic,
    ENNReal.toReal_min (measure_ne_top μ _) (measure_ne_top ν _), cdf_eq_real, cdf_eq_real,
    measureReal_def, measureReal_def]

end PaperLib.MeasureTheory.Measure

namespace PaperLib.ProbabilityTheory

/-- For `1 ≤ r` and probability measures `μ, ν` on `ℝ` with
`wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`, the displacement `(x, y) ↦ x - y` belongs to
`L^r(μ.quantileCoupling ν)`. -/
theorem memLp_sub_quantileCoupling_of_wassersteinEDist_lt_top {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤) :
    MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal r) (μ.quantileCoupling ν) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hopt : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (ENNReal.ofReal r).toReal)
      (μ.quantileCoupling ν) μ ν := by
    rw [ENNReal.toReal_ofReal hr0.le]
    exact Measure.isOptimalCoupling_quantileCoupling μ ν hr
  convert (hopt.memLp_sub hp0 hp_top hW.ne).neg using 1
  ext z
  simp

/-- For `1 ≤ r` and probability measures `μ, ν` on `ℝ`, `|z.1 - z.2| ^ r` is integrable under
`μ.quantileCoupling ν` if and only if `wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`. -/
theorem integrable_abs_sub_rpow_quantileCoupling_iff {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r) (μ.quantileCoupling ν) ↔
      TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  constructor
  · intro hint
    have hmem : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal r) (μ.quantileCoupling ν) := by
      rw [← integrable_norm_rpow_iff (by fun_prop) hp0 hp_top, ENNReal.toReal_ofReal hr0.le]
      simpa only [Real.norm_eq_abs] using hint
    have hW_eq : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν =
        eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal r) (μ.quantileCoupling ν) := by
      rw [TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub hp1,
        TauCeti.eLpNorm_edist_quantileCoupling]
    rw [hW_eq]
    have hcongr : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal r)
        (μ.quantileCoupling ν) =
        eLpNorm (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal r) (μ.quantileCoupling ν) :=
      eLpNorm_congr_eNorm_ae measurable_edist.aestronglyMeasurable (by fun_prop)
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
    rw [hcongr]
    exact hmem.eLpNorm_lt_top
  · intro hW
    have hmem := memLp_sub_quantileCoupling_of_wassersteinEDist_lt_top hr hW
    have hint := hmem.integrable_norm_rpow hp0 hp_top
    rw [ENNReal.toReal_ofReal hr0.le] at hint
    simpa only [Real.norm_eq_abs] using hint

/-- For `1 ≤ r` and probability measures `μ, ν` on `ℝ` with
`wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`, the `r`-th power of the real `r`-Wasserstein
distance equals the Bochner integral `∫ z, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν)`. -/
theorem wassersteinEDist_rpow_eq_integral_quantileCoupling {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r =
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hopt : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (ENNReal.ofReal r).toReal)
      (μ.quantileCoupling ν) μ ν := by
    rw [ENNReal.toReal_ofReal hr0.le]
    exact Measure.isOptimalCoupling_quantileCoupling μ ν hr
  have hlint := hopt.lintegral_edist_rpow_eq measurable_edist hp0 hp_top
  rw [ENNReal.toReal_ofReal hr0.le] at hlint
  have hint := (integrable_abs_sub_rpow_quantileCoupling_iff hr).mpr hW
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) r)
  have hlhs : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|z.1 - z.2| ^ r) ∂(μ.quantileCoupling ν) =
      TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r := by
    rw [← hlint]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  rw [ENNReal.toReal_rpow, ← hlhs, ← hofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) r)]

/-! ### 2. Moment Transfer and Stable-Anchor Integrability -/

/-- Any measure at finite Wasserstein distance from a probability measure is itself a probability
measure. -/
theorem isProbabilityMeasure_of_wassersteinEDist_lt_top {X : Type*} [MeasurableSpace X] [EDist X]
    {p : ℝ≥0∞} {μ ν : Measure X} [IsProbabilityMeasure ν]
    (hW : TauCeti.wassersteinEDist p μ ν < ⊤) : IsProbabilityMeasure μ := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hW.ne
  exact ⟨by rw [hγ.measure_univ_eq, measure_univ]⟩

/-- **Moment transfer across finite Wasserstein distance**: for `0 < r` and Borel measures `μ, ν`
on `ℝ` with `wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`, integrability of `x ↦ |x| ^ r` under
`ν` transfers to `μ`. -/
theorem integrable_abs_rpow_of_wassersteinEDist_lt_top {r : ℝ} {μ ν : Measure ℝ} (hr : 0 < r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤)
    (hν : Integrable (fun x : ℝ ↦ |x| ^ r) ν) :
    Integrable (fun x : ℝ ↦ |x| ^ r) μ := by
  obtain ⟨γ, hγ, hγ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hW
  have hmem_ν : MemLp id (ENNReal.ofReal r) ν :=
    (TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow hr ν).mpr hν
  have hmem_snd : MemLp (Prod.snd : ℝ × ℝ → ℝ) (ENNReal.ofReal r) γ := by
    rw [← hγ.snd_eq, Measure.snd] at hmem_ν
    exact hmem_ν.comp_of_map measurable_snd.aemeasurable
  have hmem_edist : MemLp (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal r) γ :=
    memLp_iff.mpr hγ_lt
  have hmem_sub : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal r) γ :=
    (memLp_congr_eNorm (by fun_prop) measurable_edist.aestronglyMeasurable
      (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mpr hmem_edist
  have hmem_fst : MemLp (Prod.fst : ℝ × ℝ → ℝ) (ENNReal.ofReal r) γ := by
    convert hmem_sub.add hmem_snd using 1
    ext z
    simp
  have hmem_μ : MemLp id (ENNReal.ofReal r) μ := by
    rw [← hγ.fst_eq, Measure.fst]
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hmem_fst
  exact (TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow hr μ).mp hmem_μ

/-- Symmetric equivalence form of moment transfer: when `0 < r` and
`wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`, `x ↦ |x| ^ r` is `μ`-integrable if and only if it
is `ν`-integrable. -/
theorem integrable_abs_rpow_iff_of_wassersteinEDist_lt_top {r : ℝ} {μ ν : Measure ℝ} (hr : 0 < r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤) :
    Integrable (fun x : ℝ ↦ |x| ^ r) μ ↔ Integrable (fun x : ℝ ↦ |x| ^ r) ν :=
  ⟨integrable_abs_rpow_of_wassersteinEDist_lt_top hr
      (by rwa [TauCeti.wassersteinEDist_comm measurable_edist]),
    integrable_abs_rpow_of_wassersteinEDist_lt_top hr hW⟩

/-- If `1 < α ≤ 2`, `|β| ≤ 1`, and
`wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) < ⊤`, then `μ` has finite first
moment (`Integrable id μ`). -/
theorem integrable_id_of_wassersteinEDist_stableMeasure_lt_top {α β : ℝ} {s : ℝ≥0} {m : ℝ}
    {μ : Measure ℝ} (hα : α ∈ Ioc 1 2) (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤) :
    Integrable id μ := by
  have hα0 : α ∈ Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α β s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top hW
  have hW1 : TauCeti.wassersteinEDist (ENNReal.ofReal 1) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤ :=
    (TauCeti.wassersteinEDist_mono_exponent (ENNReal.ofReal_le_ofReal hα.1.le) μ _).trans_lt hW
  have hν1 : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ))
      (TauCeti.Probability.stableMeasure α β s m) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, id_eq] using
      ((TauCeti.Probability.integrable_id_stableMeasure_iff hα0 hβ s m).mpr (Or.inr hα.1)).norm
  have hμ1 := integrable_abs_rpow_of_wassersteinEDist_lt_top zero_lt_one hW1 hν1
  rw [← integrable_norm_iff aestronglyMeasurable_id]
  simpa only [Real.rpow_one, Real.norm_eq_abs, id_eq] using hμ1

/-- If `1 < α ≤ 2`, `|β| ≤ 1`, `q ∈ (0, α)`, and
`wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) < ⊤`, then `x ↦ |x| ^ q` is
`μ`-integrable. -/
theorem integrable_abs_rpow_of_wassersteinEDist_stableMeasure_lt_top {α β q : ℝ} {s : ℝ≥0} {m : ℝ}
    {μ : Measure ℝ} (hα : α ∈ Ioc 1 2) (hβ : |β| ≤ 1) (hq : q ∈ Ioo 0 α)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤) :
    Integrable (fun x : ℝ ↦ |x| ^ q) μ := by
  have hα0 : α ∈ Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α β s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top hW
  have hWq : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤ :=
    (TauCeti.wassersteinEDist_mono_exponent (ENNReal.ofReal_le_ofReal hq.2.le) μ _).trans_lt hW
  have hνq : Integrable (fun x : ℝ ↦ |x| ^ q) (TauCeti.Probability.stableMeasure α β s m) :=
    (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα0 hβ hq.1).mpr
      (Or.inr (Or.inr hq.2))
  exact integrable_abs_rpow_of_wassersteinEDist_lt_top hq.1 hWq hνq

/-- At the Gaussian boundary `α = 2`, if `|β| ≤ 1` and
`wassersteinEDist 2 μ (stableMeasure 2 β s m) < ⊤`, then `MemLp id 2 μ`. -/
theorem memLp_two_id_of_wassersteinEDist_stableMeasure_two_lt_top {β : ℝ} {s : ℝ≥0} {m : ℝ}
    {μ : Measure ℝ} (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist 2 μ (TauCeti.Probability.stableMeasure 2 β s m) < ⊤) :
    MemLp id 2 μ := by
  have hW' : TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ
      (TauCeti.Probability.stableMeasure 2 β s m) < ⊤ := by
    simpa only [ENNReal.ofReal_ofNat] using hW
  have hν2 : Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ))
      (TauCeti.Probability.stableMeasure 2 β s m) :=
    (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff ⟨two_pos, le_rfl⟩ hβ two_pos).mpr
      (Or.inr (Or.inl rfl))
  have hμ2 := integrable_abs_rpow_of_wassersteinEDist_lt_top two_pos hW' hν2
  simpa only [ENNReal.ofReal_ofNat] using
    (TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow two_pos μ).mpr hμ2

/-! ### 3. Power-Law Tail Transfer and Half-Line Support Impossibility -/

/-- **Right-tail transfer across finite Wasserstein distance**: for `1 ≤ r` and probability
measures `μ, ν` on `ℝ` with `wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`, if
`x ^ r * ν.real (Ioi x) → C` as `x → ∞`, then `x ^ r * μ.real (Ioi x) → C` as `x → ∞`. -/
theorem tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_lt_top {r C : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤)
    (hν : Tendsto (fun x : ℝ ↦ x ^ r * ν.real (Ioi x)) atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦ x ^ r * μ.real (Ioi x)) atTop (𝓝 C) := by
  let γ := μ.quantileCoupling ν
  have hγ : TauCeti.IsCoupling γ μ ν := μ.isCoupling_quantileCoupling ν
  have hint : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r) γ :=
    (integrable_abs_sub_rpow_quantileCoupling_iff hr).mpr hW
  have hX : Tendsto (fun x : ℝ ↦ x ^ r * γ.real {z : ℝ × ℝ | x < z.2}) atTop (𝓝 C) := by
    refine hν.congr fun x ↦ ?_
    congr 1
    rw [← hγ.snd_eq, Measure.snd, map_measureReal_apply measurable_snd measurableSet_Ioi]
    rfl
  have hsum := TauCeti.tendsto_rpow_mul_measureReal_add_gt (zero_lt_one.trans_le hr) hX hint
  refine hsum.congr fun x ↦ ?_
  congr 1
  rw [← hγ.fst_eq, Measure.fst, map_measureReal_apply measurable_fst measurableSet_Ioi]
  congr 1
  ext z
  simp [add_sub_cancel]

/-- **Left-tail transfer across finite Wasserstein distance**: for `1 ≤ r` and probability
measures `μ, ν` on `ℝ` with `wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤`, if
`x ^ r * ν.real (Iio (-x)) → C` as `x → ∞`, then `x ^ r * μ.real (Iio (-x)) → C` as `x → ∞`. -/
theorem tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_lt_top {r C : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤)
    (hν : Tendsto (fun x : ℝ ↦ x ^ r * ν.real (Iio (-x))) atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦ x ^ r * μ.real (Iio (-x))) atTop (𝓝 C) := by
  let γ := μ.quantileCoupling ν
  have hγ : TauCeti.IsCoupling γ μ ν := μ.isCoupling_quantileCoupling ν
  have hint : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r) γ :=
    (integrable_abs_sub_rpow_quantileCoupling_iff hr).mpr hW
  have hX : Tendsto (fun x : ℝ ↦ x ^ r * γ.real {z : ℝ × ℝ | z.2 < -x}) atTop (𝓝 C) := by
    refine hν.congr fun x ↦ ?_
    congr 1
    rw [← hγ.snd_eq, Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iio]
    rfl
  have hsum := TauCeti.tendsto_rpow_mul_measureReal_add_lt_neg (zero_lt_one.trans_le hr) hX hint
  refine hsum.congr fun x ↦ ?_
  congr 1
  rw [← hγ.fst_eq, Measure.fst, map_measureReal_apply measurable_fst measurableSet_Iio]
  congr 1
  ext z
  simp [add_sub_cancel]

/-- Any Borel measure `μ` at finite `W_α` distance from `stableMeasure α β s m` (`1 ≤ α < 2`,
`|β| ≤ 1`) inherits the exact stable right-tail constant
`stableTailConstant α * s ^ α * (1 + β)`. -/
theorem tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_stableMeasure_lt_top {α β : ℝ} {s : ℝ≥0}
    {m : ℝ} {μ : Measure ℝ} (hα : α ∈ Ico 1 2) (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop
      (𝓝 (TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 + β))) := by
  have hα0 : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans_le hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α β s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0.1, hα0.2.le⟩ hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top hW
  exact tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_lt_top hα.1 hW
    (TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi hα0 hβ)

/-- Any Borel measure `μ` at finite `W_α` distance from `stableMeasure α β s m` (`1 ≤ α < 2`,
`|β| ≤ 1`) inherits the exact stable left-tail constant
`stableTailConstant α * s ^ α * (1 - β)`. -/
theorem tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_stableMeasure_lt_top {α β : ℝ} {s : ℝ≥0}
    {m : ℝ} {μ : Measure ℝ} (hα : α ∈ Ico 1 2) (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop
      (𝓝 (TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 - β))) := by
  have hα0 : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans_le hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α β s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0.1, hα0.2.le⟩ hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top hW
  exact tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_lt_top hα.1 hW
    (TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg hα0 hβ)

/-- **Left-half-line Wasserstein impossibility**: for `1 < α < 2`, `0 < s`, and `|β| < 1`, any
Borel measure `μ` on `ℝ` with `μ (Iio a) = 0` has infinite `α`-Wasserstein distance to
`stableMeasure α β s m`. -/
theorem wassersteinEDist_stableMeasure_eq_top_of_Iio_eq_zero {α β a : ℝ} {s : ℝ≥0} {m : ℝ}
    {μ : Measure ℝ} (hα : α ∈ Ioo 1 2) (hs : 0 < s) (hβ : |β| < 1) (hμ : μ (Iio a) = 0) :
    TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) = ⊤ := by
  by_contra hne
  have hlt : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hlim := tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_stableMeasure_lt_top
    ⟨hα.1.le, hα.2⟩ hβ.le hlt
  have hzero : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop (-a)] with x hx
    have hsub : Iio (-x) ⊆ Iio a := fun y hy ↦ hy.trans (by linarith)
    have h0 : μ (Iio (-x)) = 0 := measure_mono_null hsub hμ
    simp [measureReal_def, h0]
  have heq := tendsto_nhds_unique hlim hzero
  have hc_pos : 0 < TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 - β) := by
    have hstc := TauCeti.Probability.stableTailConstant_pos ⟨zero_lt_one.trans hα.1, hα.2⟩
    have hs_pos : 0 < (s : ℝ) ^ α := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hs) α
    have hβ_pos : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
    positivity
  exact hc_pos.ne' heq

/-- **Nonnegative support Wasserstein impossibility**: for `1 < α < 2`, `0 < s`, and `|β| < 1`,
every Borel measure `μ` supported on `[0, ∞)` (`μ (Iio 0) = 0`) satisfies
`wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) = ⊤`. -/
theorem wassersteinEDist_stableMeasure_eq_top_of_nonneg {α β : ℝ} {s : ℝ≥0} {m : ℝ}
    {μ : Measure ℝ} (hα : α ∈ Ioo 1 2) (hs : 0 < s) (hβ : |β| < 1) (hμ : μ (Iio 0) = 0) :
    TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) = ⊤ :=
  wassersteinEDist_stableMeasure_eq_top_of_Iio_eq_zero hα hs hβ hμ

/-- **Right-half-line Wasserstein impossibility**: for `1 < α < 2`, `0 < s`, and `|β| < 1`, any
Borel measure `μ` on `ℝ` with `μ (Ioi a) = 0` has infinite `α`-Wasserstein distance to
`stableMeasure α β s m`. -/
theorem wassersteinEDist_stableMeasure_eq_top_of_Ioi_eq_zero {α β a : ℝ} {s : ℝ≥0} {m : ℝ}
    {μ : Measure ℝ} (hα : α ∈ Ioo 1 2) (hs : 0 < s) (hβ : |β| < 1) (hμ : μ (Ioi a) = 0) :
    TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) = ⊤ := by
  by_contra hne
  have hlt : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (TauCeti.Probability.stableMeasure α β s m) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hlim := tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_stableMeasure_lt_top
    ⟨hα.1.le, hα.2⟩ hβ.le hlt
  have hzero : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop a] with x hx
    have hsub : Ioi x ⊆ Ioi a := fun y hy ↦ hx.trans hy
    have h0 : μ (Ioi x) = 0 := measure_mono_null hsub hμ
    simp [measureReal_def, h0]
  have heq := tendsto_nhds_unique hlim hzero
  have hc_pos : 0 < TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 + β) := by
    have hstc := TauCeti.Probability.stableTailConstant_pos ⟨zero_lt_one.trans hα.1, hα.2⟩
    have hs_pos : 0 < (s : ℝ) ^ α := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hs) α
    have hβ_pos : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
    positivity
  exact hc_pos.ne' heq

end PaperLib.ProbabilityTheory
