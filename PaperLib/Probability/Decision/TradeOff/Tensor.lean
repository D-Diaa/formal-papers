module

public import PaperLib.Probability.Decision.TradeOff.BlackwellDichotomy
public import Mathlib.Probability.Kernel.Composition.ParallelComp

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# Tensor Product of Hypothesis-Testing Trade-Off Functions and Gaussian Composition

This module develops the canonical tensor product `ProbabilityTheory.tradeOffTensor` ($f \otimes g$)
of hypothesis-testing trade-off functions on `[0, 1]`, universal product-experiment monotonicity on
arbitrary measurable spaces without standard Borel assumptions, the algebraic and order laws of
`tradeOffTensor`, and Euclidean $\ell_2$ composition for Gaussian trade-off curves and finite
product Gaussian experiments:

1. **Neyman–Fisher density factorization & universal product monotonicity**:
   `ProbabilityTheory.tradeOff_map_eq_of_withDensity_factor`,
   `ProbabilityTheory.tradeOff_map_lrRatio_prod_eq`,
   `ProbabilityTheory.tradeOff_le_tradeOff_parallelComp_prod`,
   `ProbabilityTheory.tradeOff_prod_mono`, `ProbabilityTheory.tradeOff_prod_eq_of_tradeOff_eq`,
   `ProbabilityTheory.tradeOff_prod_comm`, `ProbabilityTheory.tradeOff_prod_self_right`, and
   `ProbabilityTheory.tradeOff_prod_self_left`.
2. **Canonical tensor product (`tradeOffTensor`)**:
   `ProbabilityTheory.tradeOffTensor`, `ProbabilityTheory.isTradeOffFun_tradeOffTensor`,
   `ProbabilityTheory.tradeOff_prod_eq_tradeOffTensor`, `ProbabilityTheory.IsTradeOffFun.congr`,
   `ProbabilityTheory.isTradeOffFun_tradeOffInv`, `ProbabilityTheory.tradeOffTensor_congr_on`,
   `ProbabilityTheory.tradeOffTensor_comm`, `ProbabilityTheory.tradeOffTensor_assoc`,
   `ProbabilityTheory.tradeOffTensor_id_right`, `ProbabilityTheory.tradeOffTensor_id_left`,
   `ProbabilityTheory.tradeOffInv_tradeOffTensor`, `ProbabilityTheory.tradeOffTensor_mono`, and
   `ProbabilityTheory.IsTradeOffPrivate.prod`.
3. **Gaussian tensor law & finite-product `Measure.pi` evaluation**:
   `ProbabilityTheory.isTradeOffFun_gaussianTradeOff`,
   `ProbabilityTheory.tradeOff_prod_gaussianReal_zero_one`,
   `ProbabilityTheory.tradeOffTensor_gaussianTradeOff`, `ProbabilityTheory.IsGaussianDP.prod`,
   `ProbabilityTheory.tradeOff_pi_succ`,
   `ProbabilityTheory.tradeOff_pi_gaussianReal_eq_gaussianTradeOff`, and
   `ProbabilityTheory.tradeOff_pi_gaussianReal_one_eq_gaussianTradeOff`.

## Main declarations

- `ProbabilityTheory.tradeOff_map_eq_of_withDensity_factor`: Neyman–Fisher factorization
  sufficiency.
- `ProbabilityTheory.tradeOff_prod_mono`, `ProbabilityTheory.tradeOff_prod_eq_of_tradeOff_eq`:
  universal product monotonicity and equivalence invariance on arbitrary measurable spaces.
- `ProbabilityTheory.tradeOffTensor`, `ProbabilityTheory.tradeOff_prod_eq_tradeOffTensor`:
  canonical tensor product $f \otimes g$ and product experiment evaluation.
- `ProbabilityTheory.tradeOffTensor_gaussianTradeOff`,
  `ProbabilityTheory.tradeOff_pi_gaussianReal_eq_gaussianTradeOff`: Euclidean $\ell_2$ composition
  of Gaussian trade-off curves and finite-product Gaussian experiments.
-/

@[expose] public section

open MeasureTheory Set Filter Function TauCeti.Probability
open scoped ENNReal NNReal Real Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Density factorization sufficiency and universal product-experiment monotonicity -/

section ProductExperiments

private lemma tradeOff_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (e : X ≃ᵐ Y) (α : ℝ) :
    tradeOff (P₀.map e) (P₁.map e) α = tradeOff P₀ P₁ α := by
  have : IsProbabilityMeasure (P₀.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  refine le_antisymm ?_ (tradeOff_le_tradeOff_map P₀ P₁ e.measurable α)
  have h := tradeOff_le_tradeOff_map (P₀.map e) (P₁.map e) e.symm.measurable α
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

private lemma map_prodMap_eq_prod_map {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (μ : Measure X₁) (ν : Measure X₂) [SFinite μ] [SFinite ν]
    {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  rw [← Measure.deterministic_comp_eq_map (hf.prodMap hg),
    ← Kernel.deterministic_parallelComp_deterministic hf hg, Measure.parallelComp_comp_prod,
    Measure.deterministic_comp_eq_map hf, Measure.deterministic_comp_eq_map hg]

private lemma prod_eq_withDensity_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ P : Measure X} {ν Q : Measure Y} [SFinite ν] [SigmaFinite P] [SigmaFinite Q]
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hP : P = μ.withDensity f) (hQ : Q = ν.withDensity g) :
    P.prod Q = (μ.prod ν).withDensity (fun p ↦ f p.1 * g p.2) := by
  refine Measure.prod_eq (μ := P) (ν := Q) fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), hP, hQ, withDensity_apply _ hs, withDensity_apply _ ht,
    ← lintegral_indicator (hs.prod ht)]
  have hcongr : (s ×ˢ t).indicator (fun p : X × Y ↦ f p.1 * g p.2) =
      fun p : X × Y ↦ s.indicator f p.1 * t.indicator g p.2 := by
    ext ⟨x, y⟩
    by_cases hp : (x, y) ∈ s ×ˢ t
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2]
    · rw [Set.indicator_of_notMem hp]
      rcases not_and_or.mp (show ¬ (x ∈ s ∧ y ∈ t) from hp) with hxs | hyt
      · simp [Set.indicator_of_notMem hxs]
      · simp [Set.indicator_of_notMem hyt]
  rw [hcongr, lintegral_prod_mul (hf.indicator hs).aemeasurable (hg.indicator ht).aemeasurable,
    lintegral_indicator hs, lintegral_indicator ht]

private lemma eq_withDensity_add_lrRatio {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    P₀ = (P₀ + P₁).withDensity (fun x ↦ ENNReal.ofReal (1 - (lrRatio P₀ P₁ x : ℝ))) ∧
      P₁ = (P₀ + P₁).withDensity (fun x ↦ ENNReal.ofReal (lrRatio P₀ P₁ x : ℝ)) := by
  have hac0 : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
  have hac1 : P₁ ≪ P₀ + P₁ := add_comm P₀ P₁ ▸ Measure.AbsolutelyContinuous.rfl.add_right P₀
  exact ⟨(Measure.withDensity_rnDeriv_eq P₀ (P₀ + P₁) hac0).symm.trans
      (withDensity_congr_ae ((lrRatio_ae_eq_rnDeriv P₀ P₁).mono fun _ hx ↦ hx.1)),
    (Measure.withDensity_rnDeriv_eq P₁ (P₀ + P₁) hac1).symm.trans
      (withDensity_congr_ae ((lrRatio_ae_eq_rnDeriv P₀ P₁).mono fun _ hx ↦ hx.2))⟩

/-- **Neyman–Fisher density factorization sufficiency for trade-off curves**: if `P₀` and `P₁` admit
densities `x ↦ w x * a (T x)` and `x ↦ w x * b (T x)` with respect to a reference measure `ν`, for
a measurable statistic `T : X → Z` and nonnegative measurable factors `w, a, b`, then pushing
`(P₀, P₁)` forward along `T` preserves `tradeOff P₀ P₁` identically at all levels. -/
theorem tradeOff_map_eq_of_withDensity_factor {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    (ν P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : X → Z} (hT : Measurable T) {w : X → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {a b : Z → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z)
    (hP₀ : P₀ = ν.withDensity (fun x ↦ ENNReal.ofReal (w x * a (T x))))
    (hP₁ : P₁ = ν.withDensity (fun x ↦ ENNReal.ofReal (w x * b (T x)))) (α : ℝ) :
    tradeOff (P₀.map T) (P₁.map T) α = tradeOff P₀ P₁ α := by
  have : IsProbabilityMeasure (P₀.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P₁.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  rcases lt_or_ge α 0 with hα0 | hα0
  · rw [tradeOff_of_neg _ _ hα0, tradeOff_of_neg _ _ hα0]
  rcases le_or_gt 1 α with hα1 | hα1
  · rw [tradeOff_of_one_le _ _ hα1, tradeOff_of_one_le _ _ hα1]
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0, hα1.le⟩
  let r : Z → unitInterval := fun z ↦ ⟨b z / (a z + b z),
    div_nonneg (hb0 z) (add_nonneg (ha0 z) (hb0 z)), by
      rcases eq_or_lt_of_le (add_nonneg (ha0 z) (hb0 z)) with hs | hp
      · simp [← hs]
      · exact (div_le_one hp).mpr (le_add_of_nonneg_left (ha0 z))⟩
  have hr_meas : Measurable r := (hb.div (ha.add hb)).subtype_mk
  have hr_mul : ∀ z, (a z + b z) * (r z : ℝ) = b z := fun z ↦ by
    dsimp [r]
    by_cases hsum : a z + b z = 0
    · have hb_zero : b z = 0 := by linarith [ha0 z, hb0 z]
      simp [hb_zero]
    · exact mul_div_cancel₀ (b z) hsum
  have hsum_meas : Measurable (fun x ↦ ENNReal.ofReal (w x * (a (T x) + b (T x)))) :=
    ENNReal.measurable_ofReal.comp (hw.mul ((ha.add hb).comp hT))
  have hrT_meas : Measurable (fun x ↦ ENNReal.ofReal (r (T x) : ℝ)) :=
    ENNReal.measurable_ofReal.comp (continuous_subtype_val.measurable.comp (hr_meas.comp hT))
  have hP_sum : P₀ + P₁ = ν.withDensity (fun x ↦ ENNReal.ofReal (w x * (a (T x) + b (T x)))) := by
    have hf0 : Measurable (fun x ↦ ENNReal.ofReal (w x * a (T x))) :=
      ENNReal.measurable_ofReal.comp (hw.mul (ha.comp hT))
    rw [hP₀, hP₁, ← withDensity_add_left (f := fun x ↦ ENNReal.ofReal (w x * a (T x))) hf0]
    refine withDensity_congr_ae (Filter.EventuallyEq.of_eq (funext fun x ↦ ?_))
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (mul_nonneg (hw0 x) (ha0 (T x))) (mul_nonneg (hw0 x) (hb0 (T x))),
      ← mul_add]
  have hr_wd : (P₀ + P₁).withDensity (fun x ↦ ENNReal.ofReal (r (T x) : ℝ)) = P₁ := by
    rw [hP_sum, ← withDensity_mul ν hsum_meas hrT_meas, hP₁]
    refine withDensity_congr_ae (Filter.EventuallyEq.of_eq (funext fun x ↦ ?_))
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw0 x) (add_nonneg (ha0 (T x)) (hb0 (T x)))),
      mul_assoc, hr_mul (T x)]
  have hlr : lrRatio P₀ P₁ =ᵐ[P₀ + P₁] r ∘ T := by
    have hrn : P₁.rnDeriv (P₀ + P₁) =ᵐ[P₀ + P₁] fun x ↦ ENNReal.ofReal (r (T x) : ℝ) := by
      simpa only [hr_wd] using Measure.rnDeriv_withDensity (P₀ + P₁) hrT_meas
    filter_upwards [hrn] with x hx
    rw [lrRatio_def, hx, ENNReal.toReal_ofReal (r (T x)).2.1]
    exact Set.projIcc_val zero_le_one (r (T x))
  have hmap0 : P₀.map (lrRatio P₀ P₁) = (P₀.map T).map r := by
    rw [Measure.map_congr ((Measure.AbsolutelyContinuous.rfl.add_right P₁).ae_eq hlr),
      ← Measure.map_map hr_meas hT]
  have hmap1 : P₁.map (lrRatio P₀ P₁) = (P₁.map T).map r := by
    have hac1 : P₁ ≪ P₀ + P₁ := add_comm P₀ P₁ ▸ Measure.AbsolutelyContinuous.rfl.add_right P₀
    rw [Measure.map_congr (hac1.ae_eq hlr), ← Measure.map_map hr_meas hT]
  refine le_antisymm ?_ (tradeOff_le_tradeOff_map P₀ P₁ hT α)
  calc tradeOff (P₀.map T) (P₁.map T) α
      ≤ tradeOff ((P₀.map T).map r) ((P₁.map T).map r) α :=
        tradeOff_le_tradeOff_map (P₀.map T) (P₁.map T) hr_meas α
    _ = tradeOff (P₀.map (lrRatio P₀ P₁)) (P₁.map (lrRatio P₀ P₁)) α := by rw [hmap0, hmap1]
    _ = tradeOff P₀ P₁ α := tradeOff_map_lrRatio_eq P₀ P₁ hα

/-- **Coordinatewise likelihood-ratio sufficiency for product experiments**: pushing `(P₀, P₁)` to
`unitInterval` via `lrRatio P₀ P₁` and `(Q₀, Q₁)` via `lrRatio Q₀ Q₁` preserves the product
trade-off curve `tradeOff (P₀.prod Q₀) (P₁.prod Q₁)` identically on any measurable spaces `X, Y`. -/
theorem tradeOff_map_lrRatio_prod_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] (α : ℝ) :
    tradeOff ((P₀.map (lrRatio P₀ P₁)).prod (Q₀.map (lrRatio Q₀ Q₁)))
      ((P₁.map (lrRatio P₀ P₁)).prod (Q₁.map (lrRatio Q₀ Q₁))) α =
      tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α := by
  let ℓP := lrRatio P₀ P₁; let ℓQ := lrRatio Q₀ Q₁
  have hℓP : Measurable ℓP := measurable_lrRatio P₀ P₁
  have hℓQ : Measurable ℓQ := measurable_lrRatio Q₀ Q₁
  rw [← map_prodMap_eq_prod_map P₀ Q₀ hℓP hℓQ, ← map_prodMap_eq_prod_map P₁ Q₁ hℓP hℓQ]
  obtain ⟨hP₀, hP₁⟩ := eq_withDensity_add_lrRatio P₀ P₁
  obtain ⟨hQ₀, hQ₁⟩ := eq_withDensity_add_lrRatio Q₀ Q₁
  have hprod0 := prod_eq_withDensity_mul
    (f := fun x ↦ ENNReal.ofReal (1 - (ℓP x : ℝ))) (g := fun y ↦ ENNReal.ofReal (1 - (ℓQ y : ℝ)))
    (by fun_prop) (by fun_prop) hP₀ hQ₀
  have hprod1 := prod_eq_withDensity_mul
    (f := fun x ↦ ENNReal.ofReal (ℓP x : ℝ)) (g := fun y ↦ ENNReal.ofReal (ℓQ y : ℝ))
    (by fun_prop) (by fun_prop) hP₁ hQ₁
  refine tradeOff_map_eq_of_withDensity_factor ((P₀ + P₁).prod (Q₀ + Q₁))
    (P₀.prod Q₀) (P₁.prod Q₁) (hℓP.prodMap hℓQ) (w := fun _ ↦ 1) measurable_const
    (fun _ ↦ zero_le_one)
    (a := fun uv : unitInterval × unitInterval ↦ (1 - (uv.1 : ℝ)) * (1 - (uv.2 : ℝ)))
    (b := fun uv : unitInterval × unitInterval ↦ (uv.1 : ℝ) * (uv.2 : ℝ))
    (by fun_prop) (by fun_prop)
    (fun uv ↦ mul_nonneg (sub_nonneg.mpr uv.1.2.2) (sub_nonneg.mpr uv.2.2.2))
    (fun uv ↦ mul_nonneg uv.1.2.1 uv.2.2.1) ?_ ?_ α
  · refine hprod0.trans (withDensity_congr_ae (Filter.EventuallyEq.of_eq (funext fun p ↦ ?_)))
    rw [Prod.map_apply, one_mul, ENNReal.ofReal_mul (sub_nonneg.mpr (ℓP p.1).2.2)]
  · refine hprod1.trans (withDensity_congr_ae (Filter.EventuallyEq.of_eq (funext fun p ↦ ?_)))
    rw [Prod.map_apply, one_mul, ENNReal.ofReal_mul (ℓP p.1).2.1]

/-- **Data-processing inequality for parallel Markov garbling (`R₁ ∥ₖ R₂`)**: independent Markov
kernels acting coordinatewise on product experiments can only increase the trade-off curve. -/
theorem tradeOff_le_tradeOff_parallelComp_prod {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P₀ P₁ : Measure X₁) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure X₂) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (R₁ : Kernel X₁ Y₁) [IsMarkovKernel R₁] (R₂ : Kernel X₂ Y₂) [IsMarkovKernel R₂] (α : ℝ) :
    tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α ≤
      tradeOff ((R₁ ∘ₘ P₀).prod (R₂ ∘ₘ Q₀)) ((R₁ ∘ₘ P₁).prod (R₂ ∘ₘ Q₁)) α := by
  rw [← Measure.parallelComp_comp_prod P₀ Q₀ R₁ R₂, ← Measure.parallelComp_comp_prod P₁ Q₁ R₁ R₂]
  exact tradeOff_le_tradeOff_comp (P₀.prod Q₀) (P₁.prod Q₁) (R₁ ∥ₖ R₂) α

private lemma isProb_map_lrRatio {X : Type*} [MeasurableSpace X]
    (P P₀ P₁ : Measure X) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (lrRatio P₀ P₁)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_lrRatio P₀ P₁).aemeasurable).2 inferInstance

/-- **Universal product monotonicity of trade-off curves**: on arbitrary measurable spaces
`X₁, X₂, Y₁, Y₂` (requiring no topological or standard Borel structure), if
`tradeOff P₀ P₁ ≤ tradeOff P₀' P₁'` and `tradeOff Q₀ Q₁ ≤ tradeOff Q₀' Q₁'` on `[0, 1]`, then
`tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α ≤ tradeOff (P₀'.prod Q₀') (P₁'.prod Q₁') α` for all `α`. -/
theorem tradeOff_prod_mono {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {P₀ P₁ : Measure X₁} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {P₀' P₁' : Measure Y₁} [IsProbabilityMeasure P₀'] [IsProbabilityMeasure P₁']
    {Q₀ Q₁ : Measure X₂} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {Q₀' Q₁' : Measure Y₂} [IsProbabilityMeasure Q₀'] [IsProbabilityMeasure Q₁']
    (hP : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff P₀' P₁' α)
    (hQ : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff Q₀ Q₁ α ≤ tradeOff Q₀' Q₁' α) (α : ℝ) :
    tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α ≤ tradeOff (P₀'.prod Q₀') (P₁'.prod Q₁') α := by
  let μ₀ := P₀.map (lrRatio P₀ P₁); let μ₁ := P₁.map (lrRatio P₀ P₁)
  let μ₀' := P₀'.map (lrRatio P₀' P₁'); let μ₁' := P₁'.map (lrRatio P₀' P₁')
  let ν₀ := Q₀.map (lrRatio Q₀ Q₁); let ν₁ := Q₁.map (lrRatio Q₀ Q₁)
  let ν₀' := Q₀'.map (lrRatio Q₀' Q₁'); let ν₁' := Q₁'.map (lrRatio Q₀' Q₁')
  have : IsProbabilityMeasure μ₀ := isProb_map_lrRatio P₀ P₀ P₁
  have : IsProbabilityMeasure μ₁ := isProb_map_lrRatio P₁ P₀ P₁
  have : IsProbabilityMeasure μ₀' := isProb_map_lrRatio P₀' P₀' P₁'
  have : IsProbabilityMeasure μ₁' := isProb_map_lrRatio P₁' P₀' P₁'
  have : IsProbabilityMeasure ν₀ := isProb_map_lrRatio Q₀ Q₀ Q₁
  have : IsProbabilityMeasure ν₁ := isProb_map_lrRatio Q₁ Q₀ Q₁
  have : IsProbabilityMeasure ν₀' := isProb_map_lrRatio Q₀' Q₀' Q₁'
  have : IsProbabilityMeasure ν₁' := isProb_map_lrRatio Q₁' Q₀' Q₁'
  obtain ⟨R₁, _, hR₁0, hR₁1⟩ :=
    (exists_markovKernel_comp_eq_of_tradeOff_le μ₀ μ₁ μ₀' μ₁').mp fun β hβ ↦ by
      rw [tradeOff_map_lrRatio_eq P₀ P₁ hβ, tradeOff_map_lrRatio_eq P₀' P₁' hβ]; exact hP β hβ
  obtain ⟨R₂, _, hR₂0, hR₂1⟩ :=
    (exists_markovKernel_comp_eq_of_tradeOff_le ν₀ ν₁ ν₀' ν₁').mp fun β hβ ↦ by
      rw [tradeOff_map_lrRatio_eq Q₀ Q₁ hβ, tradeOff_map_lrRatio_eq Q₀' Q₁' hβ]; exact hQ β hβ
  rw [← tradeOff_map_lrRatio_prod_eq P₀ P₁ Q₀ Q₁ α,
    ← tradeOff_map_lrRatio_prod_eq P₀' P₁' Q₀' Q₁' α]
  change tradeOff (μ₀.prod ν₀) (μ₁.prod ν₁) α ≤ tradeOff (μ₀'.prod ν₀') (μ₁'.prod ν₁') α
  rw [← hR₁0, ← hR₁1, ← hR₂0, ← hR₂1]
  exact tradeOff_le_tradeOff_parallelComp_prod μ₀ μ₁ ν₀ ν₁ R₁ R₂ α

/-- **Universal product invariance of trade-off curves**: on arbitrary measurable spaces,
experiments with equal coordinatewise trade-off curves on `[0, 1]` have identical product trade-off
curves. -/
theorem tradeOff_prod_eq_of_tradeOff_eq {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {P₀ P₁ : Measure X₁} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {P₀' P₁' : Measure Y₁} [IsProbabilityMeasure P₀'] [IsProbabilityMeasure P₁']
    {Q₀ Q₁ : Measure X₂} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {Q₀' Q₁' : Measure Y₂} [IsProbabilityMeasure Q₀'] [IsProbabilityMeasure Q₁']
    (hP : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α = tradeOff P₀' P₁' α)
    (hQ : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff Q₀ Q₁ α = tradeOff Q₀' Q₁' α) (α : ℝ) :
    tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α = tradeOff (P₀'.prod Q₀') (P₁'.prod Q₁') α :=
  le_antisymm
    (tradeOff_prod_mono (fun β hβ ↦ (hP β hβ).le) (fun β hβ ↦ (hQ β hβ).le) α)
    (tradeOff_prod_mono (fun β hβ ↦ (hP β hβ).ge) (fun β hβ ↦ (hQ β hβ).ge) α)

/-- Swapping coordinates in a product experiment preserves `tradeOff` identically. -/
theorem tradeOff_prod_comm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] (α : ℝ) :
    tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α = tradeOff (Q₀.prod P₀) (Q₁.prod P₁) α := by
  have h0 : (P₀.prod Q₀).map (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) = Q₀.prod P₀ :=
    Measure.prod_swap
  have h1 : (P₁.prod Q₁).map (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) = Q₁.prod P₁ :=
    Measure.prod_swap
  rw [← h0, ← h1, tradeOff_map_measurableEquiv]

private lemma id_prod_const_comp_eq_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    (Kernel.id ×ₖ Kernel.const X Q) ∘ₘ P = P.prod Q := by
  refine (Measure.prod_eq (μ := P) (ν := Q) fun s t hs ht ↦ ?_).symm
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  simp_rw [Kernel.prod_apply_prod, Kernel.id_apply, Kernel.const_apply, Measure.dirac_apply' _ hs]
  rw [lintegral_mul_const _ (measurable_one.indicator hs), lintegral_indicator_one hs]

/-- Tensoring a binary experiment on the right with an identical independent marginal `(Q, Q)`
leaves `tradeOff` unchanged. -/
@[simp] theorem tradeOff_prod_self_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q : Measure Y) [IsProbabilityMeasure Q] (α : ℝ) :
    tradeOff (P₀.prod Q) (P₁.prod Q) α = tradeOff P₀ P₁ α := by
  refine le_antisymm ?_ ?_
  · have h := tradeOff_le_tradeOff_map (P₀.prod Q) (P₁.prod Q) measurable_fst α
    rwa [show (P₀.prod Q).map Prod.fst = P₀ from Measure.fst_prod,
      show (P₁.prod Q).map Prod.fst = P₁ from Measure.fst_prod] at h
  · have h := tradeOff_le_tradeOff_comp P₀ P₁ (Kernel.id ×ₖ Kernel.const X Q) α
    rwa [id_prod_const_comp_eq_prod P₀ Q, id_prod_const_comp_eq_prod P₁ Q] at h

/-- Tensoring a binary experiment on the left with an identical independent marginal `(Q, Q)`
leaves `tradeOff` unchanged. -/
@[simp] theorem tradeOff_prod_self_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (P₀ P₁ : Measure Y) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (α : ℝ) :
    tradeOff (Q.prod P₀) (Q.prod P₁) α = tradeOff P₀ P₁ α := by
  rw [tradeOff_prod_comm, tradeOff_prod_self_right]

end ProductExperiments

/-! ### Canonical tensor product of trade-off functions (`tradeOffTensor`) -/

section TradeOffTensor

local instance instIsProbUniformZeroOne_tensor : IsProbabilityMeasure (uniformMeasure 0 1) :=
  isProbabilityMeasure_uniformMeasure zero_lt_one

/-- **Canonical tensor product of trade-off functions** $f \otimes g$, defined as the trade-off
curve of the independent product of the canonical unit-interval experiments realizing $f, g$. -/
noncomputable def tradeOffTensor (f g : ℝ → ℝ) (α : ℝ) : ℝ :=
  tradeOff ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
    ((canonicalTradeOffMeasure f).prod (canonicalTradeOffMeasure g)) α

/-- Definitional unfolding of `ProbabilityTheory.tradeOffTensor`. -/
lemma tradeOffTensor_def (f g : ℝ → ℝ) (α : ℝ) :
    tradeOffTensor f g α =
      tradeOff ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
        ((canonicalTradeOffMeasure f).prod (canonicalTradeOffMeasure g)) α := rfl

/-- `tradeOffTensor f g` always belongs to the abstract trade-off class `IsTradeOffFun`. -/
theorem isTradeOffFun_tradeOffTensor (f g : ℝ → ℝ) : IsTradeOffFun (tradeOffTensor f g) :=
  isTradeOffFun_tradeOff _ _

/-- **Product experiment formula (`tradeOff_prod_eq_tradeOffTensor`)**: for any probability measures
`P₀, P₁` on `X` and `Q₀, Q₁` on `Y` (on arbitrary measurable spaces `X, Y`), the product trade-off
curve equals `tradeOffTensor (tradeOff P₀ P₁) (tradeOff Q₀ Q₁)`. -/
theorem tradeOff_prod_eq_tradeOffTensor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] (α : ℝ) :
    tradeOff (P₀.prod Q₀) (P₁.prod Q₁) α =
      tradeOffTensor (tradeOff P₀ P₁) (tradeOff Q₀ Q₁) α :=
  tradeOff_prod_eq_of_tradeOff_eq
    (fun _ hβ ↦ (tradeOff_uniformMeasure_canonicalTradeOffMeasure
      (isTradeOffFun_tradeOff P₀ P₁) hβ).symm)
    (fun _ hβ ↦ (tradeOff_uniformMeasure_canonicalTradeOffMeasure
      (isTradeOffFun_tradeOff Q₀ Q₁) hβ).symm) α

/-- `IsTradeOffFun` depends only on the values of a function on `[0, 1]`. -/
lemma IsTradeOffFun.congr {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTradeOffFun f₁)
    (h : EqOn f₁ f₂ (Icc (0 : ℝ) 1)) : IsTradeOffFun f₂ :=
  ⟨hf₁.convexOn.congr h,
    fun x hx y hy hxy ↦ by rw [← h hx, ← h hy]; exact hf₁.antitoneOn hx hy hxy,
    hf₁.continuousOn.congr h.symm,
    fun α hα ↦ by rw [← h hα]; exact ⟨hf₁.nonneg hα, hf₁.le_one_sub hα⟩⟩

/-- For every abstract trade-off function `f`, its generalized inverse `tradeOffInv f` is also an
abstract trade-off function. -/
theorem isTradeOffFun_tradeOffInv {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    IsTradeOffFun (tradeOffInv f) := by
  refine (isTradeOffFun_tradeOff (canonicalTradeOffMeasure f) (uniformMeasure 0 1)).congr
    fun β hβ ↦ ?_
  rw [← tradeOffInv_tradeOff_eq_tradeOff_swap (uniformMeasure 0 1) (canonicalTradeOffMeasure f) hβ]
  have hset : {x ∈ Icc (0 : ℝ) 1 | tradeOff (uniformMeasure 0 1) (canonicalTradeOffMeasure f) x ≤ β}
      = {x ∈ Icc (0 : ℝ) 1 | f x ≤ β} := by
    ext x; exact and_congr_right fun hx ↦ by
      rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hf hx]
  simp only [tradeOffInv_def, hset]

/-- **Congruence of `tradeOffTensor` on `[0, 1]`**: if `f₁, g₁` satisfy `IsTradeOffFun` and agree
with `f₂, g₂` on `[0, 1]`, then `tradeOffTensor f₁ g₁ = tradeOffTensor f₂ g₂` everywhere. -/
theorem tradeOffTensor_congr_on {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : IsTradeOffFun f₁) (hg₁ : IsTradeOffFun g₁)
    (hf : EqOn f₁ f₂ (Icc (0 : ℝ) 1)) (hg : EqOn g₁ g₂ (Icc (0 : ℝ) 1)) (α : ℝ) :
    tradeOffTensor f₁ g₁ α = tradeOffTensor f₂ g₂ α := by
  have hf₂ : IsTradeOffFun f₂ := hf₁.congr hf
  have hg₂ : IsTradeOffFun g₂ := hg₁.congr hg
  refine tradeOff_prod_eq_of_tradeOff_eq (fun β hβ ↦ ?_) (fun β hβ ↦ ?_) α
  · rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hf₁ hβ,
      tradeOff_uniformMeasure_canonicalTradeOffMeasure hf₂ hβ, hf hβ]
  · rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hg₁ hβ,
      tradeOff_uniformMeasure_canonicalTradeOffMeasure hg₂ hβ, hg hβ]

/-- **Commutativity of `tradeOffTensor`**: `(f ⊗ g)(α) = (g ⊗ f)(α)` for all `f, g : ℝ → ℝ` and
`α : ℝ`. -/
theorem tradeOffTensor_comm (f g : ℝ → ℝ) (α : ℝ) :
    tradeOffTensor f g α = tradeOffTensor g f α :=
  tradeOff_prod_comm (uniformMeasure 0 1) (canonicalTradeOffMeasure f)
    (uniformMeasure 0 1) (canonicalTradeOffMeasure g) α

/-- **Associativity of `tradeOffTensor`**: `((f ⊗ g) ⊗ h)(α) = (f ⊗ (g ⊗ h))(α)` for all
`f, g, h : ℝ → ℝ` and `α : ℝ`. -/
theorem tradeOffTensor_assoc (f g h : ℝ → ℝ) (α : ℝ) :
    tradeOffTensor (tradeOffTensor f g) h α = tradeOffTensor f (tradeOffTensor g h) α := by
  let U := uniformMeasure 0 1
  let Qf := canonicalTradeOffMeasure f
  let Qg := canonicalTradeOffMeasure g
  let Qh := canonicalTradeOffMeasure h
  have hL : tradeOffTensor (tradeOffTensor f g) h α =
      tradeOff ((U.prod U).prod U) ((Qf.prod Qg).prod Qh) α :=
    tradeOff_prod_eq_of_tradeOff_eq
      (fun _ hβ ↦ tradeOff_uniformMeasure_canonicalTradeOffMeasure
        (isTradeOffFun_tradeOffTensor f g) hβ) (fun _ _ ↦ rfl) α
  have hR : tradeOffTensor f (tradeOffTensor g h) α =
      tradeOff (U.prod (U.prod U)) (Qf.prod (Qg.prod Qh)) α :=
    tradeOff_prod_eq_of_tradeOff_eq (fun _ _ ↦ rfl)
      (fun _ hβ ↦ tradeOff_uniformMeasure_canonicalTradeOffMeasure
        (isTradeOffFun_tradeOffTensor g h) hβ) α
  have ha0 : ((U.prod U).prod U).map (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) =
      U.prod (U.prod U) := Measure.prodAssoc_prod
  have ha1 : ((Qf.prod Qg).prod Qh).map (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) =
      Qf.prod (Qg.prod Qh) := Measure.prodAssoc_prod
  rw [hL, hR, ← ha0, ← ha1, tradeOff_map_measurableEquiv]

/-- **Right identity law for `tradeOffTensor`**: tensoring any trade-off function `f` with the
uninformative trade-off curve `u ↦ 1 - u` returns `f α` for all `α ∈ [0, 1]`. -/
theorem tradeOffTensor_id_right {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffTensor f (fun u ↦ 1 - u) α = f α := by
  let U := uniformMeasure 0 1
  have heq : tradeOffTensor f (fun u ↦ 1 - u) α =
      tradeOff (U.prod U) ((canonicalTradeOffMeasure f).prod U) α :=
    tradeOff_prod_eq_of_tradeOff_eq (fun _ _ ↦ rfl) (fun β hβ ↦ by
      rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure_one_sub hβ, tradeOff_self U hβ]) α
  rw [heq, tradeOff_prod_self_right, tradeOff_uniformMeasure_canonicalTradeOffMeasure hf hα]

/-- **Left identity law for `tradeOffTensor`**: tensoring `(u ↦ 1 - u)` on the left with any
trade-off function `f` returns `f α` for all `α ∈ [0, 1]`. -/
theorem tradeOffTensor_id_left {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffTensor (fun u ↦ 1 - u) f α = f α := by
  rw [tradeOffTensor_comm, tradeOffTensor_id_right hf hα]

/-- **Inversion compatibility of `tradeOffTensor`**: for trade-off functions `f, g` and
`α ∈ [0, 1]`, `tradeOffInv (tradeOffTensor f g) α` equals
`tradeOffTensor (tradeOffInv f) (tradeOffInv g) α`. -/
theorem tradeOffInv_tradeOffTensor {f g : ℝ → ℝ} (hf : IsTradeOffFun f) (hg : IsTradeOffFun g)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffInv (tradeOffTensor f g) α = tradeOffTensor (tradeOffInv f) (tradeOffInv g) α := by
  let U := uniformMeasure 0 1
  let Qf := canonicalTradeOffMeasure f; let Qg := canonicalTradeOffMeasure g
  have hinv_eq : ∀ {h : ℝ → ℝ}, IsTradeOffFun h →
      EqOn (tradeOff (canonicalTradeOffMeasure h) U) (tradeOffInv h) (Icc (0 : ℝ) 1) := by
    intro h hh β hβ
    rw [← tradeOffInv_tradeOff_eq_tradeOff_swap U (canonicalTradeOffMeasure h) hβ]
    have hset : {x ∈ Icc (0 : ℝ) 1 | tradeOff U (canonicalTradeOffMeasure h) x ≤ β} =
        {x ∈ Icc (0 : ℝ) 1 | h x ≤ β} := by
      ext x; exact and_congr_right fun hx ↦ by
        rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hh hx]
    simp only [tradeOffInv_def, hset]
  calc tradeOffInv (tradeOffTensor f g) α
      = tradeOff (Qf.prod Qg) (U.prod U) α :=
        tradeOffInv_tradeOff_eq_tradeOff_swap (U.prod U) (Qf.prod Qg) hα
    _ = tradeOffTensor (tradeOff Qf U) (tradeOff Qg U) α :=
        tradeOff_prod_eq_tradeOffTensor Qf U Qg U α
    _ = tradeOffTensor (tradeOffInv f) (tradeOffInv g) α :=
        tradeOffTensor_congr_on (isTradeOffFun_tradeOff Qf U) (isTradeOffFun_tradeOff Qg U)
          (hinv_eq hf) (hinv_eq hg) α

/-- **Pointwise monotonicity of `tradeOffTensor`**: for trade-off functions ordered coordinatewise
on `[0, 1]`, `tradeOffTensor f₁ g₁ α ≤ tradeOffTensor f₂ g₂ α` for all `α : ℝ`. -/
theorem tradeOffTensor_mono {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂)
    (hg₁ : IsTradeOffFun g₁) (hg₂ : IsTradeOffFun g₂)
    (hf : ∀ α ∈ Icc (0 : ℝ) 1, f₁ α ≤ f₂ α) (hg : ∀ α ∈ Icc (0 : ℝ) 1, g₁ α ≤ g₂ α) (α : ℝ) :
    tradeOffTensor f₁ g₁ α ≤ tradeOffTensor f₂ g₂ α := by
  refine tradeOff_prod_mono (fun β hβ ↦ ?_) (fun β hβ ↦ ?_) α
  · rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hf₁ hβ,
      tradeOff_uniformMeasure_canonicalTradeOffMeasure hf₂ hβ]; exact hf β hβ
  · rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hg₁ hβ,
      tradeOff_uniformMeasure_canonicalTradeOffMeasure hg₂ hβ]; exact hg β hβ

/-- **Independent product composition for $f$-differential privacy**: if `M₁` is `f₁`-DP and `M₂` is
`f₂`-DP for trade-off functions `f₁, f₂`, then the independent product mechanism
`d ↦ (M₁ d).prod (M₂ d)` is `(tradeOffTensor f₁ f₂)`-DP. -/
theorem IsTradeOffPrivate.prod {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {Adj : D → D → Prop} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂)
    {M₁ : D → Measure Y₁} {M₂ : D → Measure Y₂}
    [∀ d, IsProbabilityMeasure (M₁ d)] [∀ d, IsProbabilityMeasure (M₂ d)]
    (hM₁ : IsTradeOffPrivate Adj f₁ M₁) (hM₂ : IsTradeOffPrivate Adj f₂ M₂) :
    IsTradeOffPrivate Adj (tradeOffTensor f₁ f₂) (fun d ↦ (M₁ d).prod (M₂ d)) := by
  intro d d' hAdj α _
  rw [tradeOff_prod_eq_tradeOffTensor]
  exact tradeOffTensor_mono hf₁ (isTradeOffFun_tradeOff (M₁ d) (M₁ d'))
    hf₂ (isTradeOffFun_tradeOff (M₂ d) (M₂ d')) (hM₁ d d' hAdj) (hM₂ d d' hAdj) α

end TradeOffTensor

/-! ### Gaussian tensor law and finite-product `Measure.pi` evaluation -/

section GaussianTensor

/-- For every nonnegative privacy parameter `μ ≥ 0`, `gaussianTradeOff μ` belongs to
`IsTradeOffFun`. -/
theorem isTradeOffFun_gaussianTradeOff {μ : ℝ} (hμ : 0 ≤ μ) :
    IsTradeOffFun (gaussianTradeOff μ) :=
  (isTradeOffFun_tradeOff (gaussianReal 0 1) (gaussianReal μ 1)).congr fun _ hα ↦
    tradeOff_gaussianReal_zero_one hμ hα

private lemma map_linearComb_prod_gaussianReal {m₁ m₂ c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) :
    ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)).map (fun p : ℝ × ℝ ↦ c * p.1 + d * p.2) =
      gaussianReal (c * m₁ + d * m₂) 1 := by
  let M := (gaussianReal m₁ 1).prod (gaussianReal m₂ 1)
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[M] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change M.map id = M.fst.prod M.snd
    rw [Measure.map_id, Measure.fst_prod, Measure.snd_prod]
  have hX : HasLaw (fun p : ℝ × ℝ ↦ c * p.1)
      (gaussianReal (c * m₁) (NNReal.mk (c ^ 2) (sq_nonneg c) * 1)) M :=
    gaussianReal_const_mul ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ c
  have hY : HasLaw (fun p : ℝ × ℝ ↦ d * p.2)
      (gaussianReal (d * m₂) (NNReal.mk (d ^ 2) (sq_nonneg d) * 1)) M :=
    gaussianReal_const_mul ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩ d
  have hXY : (fun p : ℝ × ℝ ↦ c * p.1) ⟂ᵢ[M] (fun p : ℝ × ℝ ↦ d * p.2) :=
    hind.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hXY hX hY
  have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * 1 + NNReal.mk (d ^ 2) (sq_nonneg d) * 1 = 1 := by
    ext; simp [hcd]
  rwa [hv] at hsum

/-- **Product trade-off of two standard-variance Gaussian shifts**: for all `μ₁, μ₂ : ℝ` and
`α ∈ [0, 1]`, `tradeOff ((gaussianReal 0 1).prod (gaussianReal 0 1))
  ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) α = gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α`. -/
theorem tradeOff_prod_gaussianReal_zero_one (μ₁ μ₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) α =
      gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α := by
  let s := √(μ₁ ^ 2 + μ₂ ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (μ₁ ^ 2 + μ₂ ^ 2)) with hs0 | hs_pos
  · have hsq0 : μ₁ ^ 2 + μ₂ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (add_nonneg (sq_nonneg μ₁) (sq_nonneg μ₂))).mp hs0.symm
    have hμ1 : μ₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg μ₁, sq_nonneg μ₂])
    have hμ2 : μ₂ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg μ₁, sq_nonneg μ₂])
    simp [hμ1, hμ2, tradeOff_self _ hα, gaussianTradeOff_zero hα]
  · let c := μ₁ / s; let d := μ₂ / s
    have hs_sq : s ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg μ₁) (sq_nonneg μ₂))
    have hcd : c ^ 2 + d ^ 2 = 1 := by
      dsimp [c, d]; rw [div_pow, div_pow, ← add_div, ← hs_sq, div_self (pow_ne_zero 2 hs_pos.ne')]
    let T : ℝ × ℝ → ℝ := fun p ↦ c * p.1 + d * p.2
    have hT : Measurable T := by fun_prop
    have hwd (m₁ m₂ : ℝ) : (gaussianReal m₁ 1).prod (gaussianReal m₂ 1) =
        (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal m₁ 1 p.1 * gaussianPDFReal m₂ 1 p.2)) := by
      refine (prod_eq_withDensity_mul (measurable_gaussianPDF m₁ 1) (measurable_gaussianPDF m₂ 1)
        (gaussianReal_of_var_ne_zero m₁ one_ne_zero)
        (gaussianReal_of_var_ne_zero m₂ one_ne_zero)).trans ?_
      refine withDensity_congr_ae (Filter.EventuallyEq.of_eq (funext fun p ↦ ?_))
      rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₁ 1 p.1)]
    have hfactor : ∀ p : ℝ × ℝ, gaussianPDFReal μ₁ 1 p.1 * gaussianPDFReal μ₂ 1 p.2 =
        (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) *
          Real.exp (s * T p - s ^ 2 / 2) := fun ⟨x, y⟩ ↦ by
      have hsT : s * T (x, y) = μ₁ * x + μ₂ * y := by
        dsimp [T, c, d]
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hs_pos.ne',
          mul_div_cancel₀ _ hs_pos.ne']
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, hsT, hs_sq]
      have hexp : -(x - μ₁) ^ 2 / 2 + -(y - μ₂) ^ 2 / 2 =
          (-x ^ 2 / 2 + -y ^ 2 / 2) + (μ₁ * x + μ₂ * y - (μ₁ ^ 2 + μ₂ ^ 2) / 2) := by ring
      calc (√(2 * π))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / 2) *
              ((√(2 * π))⁻¹ * Real.exp (-(y - μ₂) ^ 2 / 2))
          = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
              Real.exp (-(x - μ₁) ^ 2 / 2 + -(y - μ₂) ^ 2 / 2) := by rw [Real.exp_add]; ring
        _ = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2)) *
              Real.exp (μ₁ * x + μ₂ * y - (μ₁ ^ 2 + μ₂ ^ 2) / 2) := by
              rw [hexp, Real.exp_add, Real.exp_add]; ring
    have hsuff := tradeOff_map_eq_of_withDensity_factor (volume.prod volume)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) hT
      (w := fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
      ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
        ((measurable_gaussianPDFReal 0 1).comp measurable_snd))
      (fun p ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1) (gaussianPDFReal_nonneg 0 1 p.2))
      (a := fun _ : ℝ ↦ 1) (b := fun z : ℝ ↦ Real.exp (s * z - s ^ 2 / 2))
      measurable_const (by fun_prop) (fun _ ↦ zero_le_one) (fun _ ↦ (Real.exp_pos _).le)
      (by simpa only [mul_one] using hwd 0 0) (by simpa only [hfactor] using hwd μ₁ μ₂) α
    have hmap0 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map T = gaussianReal 0 1 := by
      simpa using map_linearComb_prod_gaussianReal (m₁ := 0) (m₂ := 0) hcd
    have hmap1 : ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)).map T = gaussianReal s 1 := by
      have hmean : c * μ₁ + d * μ₂ = s := by
        dsimp [c, d]
        calc μ₁ / s * μ₁ + μ₂ / s * μ₂ = (μ₁ ^ 2 + μ₂ ^ 2) / s := by ring
          _ = s := by rw [← hs_sq]; field_simp [hs_pos.ne']
      simpa [hmean] using map_linearComb_prod_gaussianReal (m₁ := μ₁) (m₂ := μ₂) hcd
    rw [← hsuff, hmap0, hmap1, tradeOff_gaussianReal_zero_one hs_pos.le hα]

/-- **Gaussian tensor law (`tradeOffTensor_gaussianTradeOff`)**: for `μ₁, μ₂ ≥ 0` and `α ∈ [0, 1]`,
`(G_{μ₁} ⊗ G_{μ₂})(α) = G_{√(μ₁² + μ₂²)}(α)`. -/
theorem tradeOffTensor_gaussianTradeOff {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOffTensor (gaussianTradeOff μ₁) (gaussianTradeOff μ₂) α =
      gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) α := by
  rw [← tradeOff_prod_gaussianReal_zero_one μ₁ μ₂ hα, tradeOff_prod_eq_tradeOffTensor]
  exact (tradeOffTensor_congr_on
    (isTradeOffFun_tradeOff (gaussianReal 0 1) (gaussianReal μ₁ 1))
    (isTradeOffFun_tradeOff (gaussianReal 0 1) (gaussianReal μ₂ 1))
    (fun _ hβ ↦ tradeOff_gaussianReal_zero_one h₁ hβ)
    (fun _ hβ ↦ tradeOff_gaussianReal_zero_one h₂ hβ) α).symm

/-- **Euclidean composition of Gaussian differential privacy (`IsGaussianDP.prod`)**: if `M₁` is
`μ₁`-GDP (`μ₁ ≥ 0`) and `M₂` is `μ₂`-GDP (`μ₂ ≥ 0`), then `d ↦ (M₁ d).prod (M₂ d)` is
`√(μ₁ ^ 2 + μ₂ ^ 2)`-GDP. -/
theorem IsGaussianDP.prod {D Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {Adj : D → D → Prop} {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂)
    {M₁ : D → Measure Y₁} {M₂ : D → Measure Y₂}
    [∀ d, IsProbabilityMeasure (M₁ d)] [∀ d, IsProbabilityMeasure (M₂ d)]
    (hM₁ : IsGaussianDP Adj μ₁ M₁) (hM₂ : IsGaussianDP Adj μ₂ M₂) :
    IsGaussianDP Adj √(μ₁ ^ 2 + μ₂ ^ 2) (fun d ↦ (M₁ d).prod (M₂ d)) := by
  rw [isGaussianDP_iff] at hM₁ hM₂ ⊢
  exact (hM₁.prod (isTradeOffFun_gaussianTradeOff h₁) (isTradeOffFun_gaussianTradeOff h₂) hM₂).mono
    fun α hα ↦ (tradeOffTensor_gaussianTradeOff h₁ h₂ hα).ge

/-- Inductive tensor decomposition of `tradeOff (Measure.pi P₀) (Measure.pi P₁)` on
`Fin (n + 1) → X` along coordinate `0` and the tail `Fin.succ`. -/
theorem tradeOff_pi_succ {n : ℕ} {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (P₀ i)]
    [∀ i, IsProbabilityMeasure (P₁ i)] (α : ℝ) :
    tradeOff (Measure.pi P₀) (Measure.pi P₁) α =
      tradeOffTensor (tradeOff (P₀ 0) (P₁ 0))
        (tradeOff (Measure.pi fun j : Fin n ↦ P₀ j.succ)
          (Measure.pi fun j : Fin n ↦ P₁ j.succ)) α := by
  let e : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) 0
  have h0 : (Measure.pi P₀).map e = (P₀ 0).prod (Measure.pi fun j : Fin n ↦ P₀ j.succ) := by
    simpa [e] using (measurePreserving_piFinSuccAbove P₀ 0).map_eq
  have h1 : (Measure.pi P₁).map e = (P₁ 0).prod (Measure.pi fun j : Fin n ↦ P₁ j.succ) := by
    simpa [e] using (measurePreserving_piFinSuccAbove P₁ 0).map_eq
  rw [← tradeOff_map_measurableEquiv (Measure.pi P₀) (Measure.pi P₁) e α, h0, h1,
    tradeOff_prod_eq_tradeOffTensor]

/-- **Exact trade-off curve of finite-product Gaussian experiments (`Measure.pi`)**: for any
`n : ℕ`, coordinate means `μ₀, μ₁ : Fin n → ℝ`, positive standard deviations `σ : Fin n → ℝ`, and
`α ∈ [0, 1]`, the product Gaussian experiment has trade-off curve
`gaussianTradeOff √(∑ i, ((μ₀ i - μ₁ i) / σ i) ^ 2) α`. -/
theorem tradeOff_pi_gaussianReal_eq_gaussianTradeOff {n : ℕ} {μ₀ μ₁ σ : Fin n → ℝ}
    (hσ : ∀ i, 0 < σ i) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff
      (Measure.pi fun i : Fin n ↦ gaussianReal (μ₀ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i))))
      (Measure.pi fun i : Fin n ↦ gaussianReal (μ₁ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i)))) α =
      gaussianTradeOff √(∑ i : Fin n, ((μ₀ i - μ₁ i) / σ i) ^ 2) α := by
  induction n generalizing α with
  | zero =>
    have hpi : Measure.pi (fun i : Fin 0 ↦
          gaussianReal (μ₀ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i)))) =
        Measure.pi (fun i : Fin 0 ↦
          gaussianReal (μ₁ i) (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i)))) := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [hpi, tradeOff_self _ hα]
    simpa using (gaussianTradeOff_zero hα).symm
  | succ n ih =>
    rw [tradeOff_pi_succ]
    let d₀ : ℝ := |μ₀ 0 - μ₁ 0| / σ 0
    let d_tail : ℝ := √(∑ j : Fin n, ((μ₀ j.succ - μ₁ j.succ) / σ j.succ) ^ 2)
    have hd₀ : 0 ≤ d₀ := div_nonneg (abs_nonneg _) (hσ 0).le
    have hd_tail : 0 ≤ d_tail := Real.sqrt_nonneg _
    rw [tradeOffTensor_congr_on (f₂ := gaussianTradeOff d₀) (g₂ := gaussianTradeOff d_tail)
      (isTradeOffFun_tradeOff _ _) (isTradeOffFun_tradeOff _ _)
      (fun _ hβ ↦ tradeOff_gaussianReal_eq_gaussianTradeOff (hσ 0) hβ)
      (fun _ hβ ↦ ih (fun j ↦ hσ j.succ) hβ) α,
      tradeOffTensor_gaussianTradeOff hd₀ hd_tail hα]
    congr 2
    have hsq0 : d₀ ^ 2 = ((μ₀ 0 - μ₁ 0) / σ 0) ^ 2 := by
      dsimp [d₀]; rw [div_pow, div_pow, sq_abs]
    have hsq_tail : d_tail ^ 2 = ∑ j : Fin n, ((μ₀ j.succ - μ₁ j.succ) / σ j.succ) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    rw [hsq0, hsq_tail]
    exact (Fin.sum_univ_succ fun i : Fin (n + 1) ↦ ((μ₀ i - μ₁ i) / σ i) ^ 2).symm

/-- **Unit-variance finite-product Gaussian trade-off formula**: on `Fin n → ℝ` with unit variance
in each coordinate, `tradeOff` equals `gaussianTradeOff √(∑ i, (μ₀ i - μ₁ i) ^ 2) α` on `[0, 1]`. -/
theorem tradeOff_pi_gaussianReal_one_eq_gaussianTradeOff {n : ℕ} (μ₀ μ₁ : Fin n → ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (Measure.pi fun i : Fin n ↦ gaussianReal (μ₀ i) 1)
      (Measure.pi fun i : Fin n ↦ gaussianReal (μ₁ i) 1) α =
      gaussianTradeOff √(∑ i : Fin n, (μ₀ i - μ₁ i) ^ 2) α := by
  have h := tradeOff_pi_gaussianReal_eq_gaussianTradeOff
    (μ₀ := μ₀) (μ₁ := μ₁) (σ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hα
  have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) = 1 := by ext; simp
  simpa [hv] using h

end GaussianTensor

end ProbabilityTheory
