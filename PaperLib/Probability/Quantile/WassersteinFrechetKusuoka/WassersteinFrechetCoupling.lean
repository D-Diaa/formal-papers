module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# One-Dimensional Wasserstein Quantile Formula and Fréchet–Hoeffding Couplings

This module develops one-dimensional optimal transport, quantile and antithetic couplings,
and Fréchet–Hoeffding extremal bounds on canonical `Mathlib` and `TauCeti` carriers under
standard Lean axioms:

1. **Dall'Aglio–Vallender exact 1D Wasserstein quantile formula**
   (`wassersteinLp_oneDim_eq_quantileLp`, `wassersteinOne_eq_integral_abs_cdf_sub`): for
   probability measures `μ, ν` on `ℝ` and `1 ≤ p < ∞`, the `Lᵖ`-Wasserstein distance equals the
   `Lᵖ(0, 1)` norm of `μ.quantile - ν.quantile`, is attained by `μ.quantileCoupling ν`, embeds
   `WassersteinSpace` isometrically into `Lp ℝ p (volume.restrict (Ioo 0 1))`, and reduces for
   `p = 1` to the `L¹` distance between cumulative distribution functions.
2. **Fréchet–Hoeffding bounds and Lorentz–Hardy–Littlewood supermodular maximization**
   (`comonotonicCoupling_frechetHoeffding_upper`): exact lower and upper joint-distribution and
   upper-tail bounds for arbitrary couplings attained by the antithetic quantile pushforward and
   `Measure.quantileCoupling`, together with nonnegative layer-cake, `L²` product, pushforward,
   and `Lᵖ` convex-difference extremality.
3. **Concrete positive and negative Rademacher witness**: strict separation of antithetic,
   independent, and quantile couplings together with comonotonicity and non-comonotonicity on the
   symmetric Rademacher distribution.

## Source correspondence

* G. Dall'Aglio, *Sugli estremi dei momenti delle funzioni di ripartizione doppia*, Ann. Sc.
  Norm. Super. Pisa (1956); S. S. Vallender, *Calculation of the Wasserstein distance between
  probability distributions on the line*, Theory Probab. Appl. 18 (1974), 784–786.
* M. Fréchet (1951), W. Hoeffding (1940), G. G. Lorentz (1953), and C. Villani, *Optimal
  Transport: Old and New*, Springer 2009.
-/

public section

namespace PaperLib.Probability.Quantile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private theorem isProbabilityMeasure_map_of_aemeasurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → α} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem toReal_ofReal_eq_max_zero (x : ℝ) : (ENNReal.ofReal x).toReal = max 0 x := by
  rcases le_or_gt 0 x with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero, max_eq_left h.le]

/-! ## Section 1: Dall'Aglio–Vallender Exact 1D Wasserstein Quantile Formula -/

/-- Under finite `p`-th moments (`1 ≤ p`), the real `p`-th power of the 1D Wasserstein distance
equals the Bochner integral of `|μ.quantile u - ν.quantile u| ^ p` over `(0, 1)`. -/
theorem wassersteinEDist_toReal_rpow_eq_integral_quantile_sub
    {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (_hμ : TauCeti.HasFiniteMoment (.ofReal p) μ)
    (_hν : TauCeti.HasFiniteMoment (.ofReal p) ν) :
    (TauCeti.wassersteinEDist (.ofReal p) μ ν).toReal ^ p =
      ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| ^ p := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hEq := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub hq1 μ ν
  rw [ENNReal.toReal_ofReal (by linarith)] at hEq
  have h_ae : (fun u ↦ ENNReal.ofReal (|μ.quantile u - ν.quantile u| ^ p)) =
      fun u ↦ ‖μ.quantile u - ν.quantile u‖ₑ ^ p := by
    ext u
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  have hint_eq : ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| ^ p =
      (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|μ.quantile u - ν.quantile u| ^ p)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      ((continuous_abs.measurable.comp
        (μ.measurable_quantile.sub ν.measurable_quantile)).pow_const p).aestronglyMeasurable
  rw [hint_eq, h_ae, ← hEq, ENNReal.toReal_rpow]

/-- Vallender's `W₁` identity: `wassersteinEDist 1 μ ν = ∫⁻ s, ‖cdf μ s - cdf ν s‖ₑ`, and
under finite first moments `(wassersteinEDist 1 μ ν).toReal = ∫ s, |cdf μ s - cdf ν s|`. -/
theorem wassersteinOne_eq_integral_abs_cdf_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν = ∫⁻ s, ‖cdf μ s - cdf ν s‖ₑ ∧
      (TauCeti.HasFiniteMoment 1 μ → TauCeti.HasFiniteMoment 1 ν →
        (TauCeti.wassersteinEDist 1 μ ν).toReal = ∫ s, |cdf μ s - cdf ν s|) := by
  have h1 := TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν
  refine ⟨h1, fun _ _ ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun s ↦ |cdf μ s - cdf ν s|) volume :=
    (continuous_abs.measurable.comp
      ((cdf μ).mono.measurable.sub (cdf ν).mono.measurable)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _) hmeas, h1]
  congr 1; exact lintegral_congr fun s ↦ Real.eNorm_eq_ofReal_abs _

/-- **Dall'Aglio–Vallender exact 1D Wasserstein quantile theorem**: collects the `ℝ≥0∞` `Lᵖ`
quantile formula, the `eLpNorm` identity, optimality of `μ.quantileCoupling ν`, the Bochner
integral identity under finite `p`-th moments, the `WassersteinSpace.quantileLp` isometry, and
Vallender's `p = 1` CDF formula. -/
theorem wassersteinLp_oneDim_eq_quantileLp
    {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist (.ofReal p) μ ν ^ p =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ p) ∧
    (TauCeti.wassersteinEDist (.ofReal p) μ ν =
      eLpNorm (fun u ↦ μ.quantile u - ν.quantile u) (.ofReal p)
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (μ.quantileCoupling ν) μ ν ∧
    (TauCeti.HasFiniteMoment (.ofReal p) μ → TauCeti.HasFiniteMoment (.ofReal p) ν →
      (TauCeti.wassersteinEDist (.ofReal p) μ ν).toReal ^ p =
        ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| ^ p) ∧
    (∀ μ₀ ν₀ : TauCeti.WassersteinSpace (.ofReal p) ℝ,
      have : Fact (1 ≤ ENNReal.ofReal p) :=
        ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
      dist (TauCeti.WassersteinSpace.quantileLp μ₀) (TauCeti.WassersteinSpace.quantileLp ν₀) =
        dist μ₀ ν₀) ∧
    (TauCeti.wassersteinEDist 1 μ ν = ∫⁻ s, ‖cdf μ s - cdf ν s‖ₑ) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine ⟨?_, TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub hq1 μ ν,
    Measure.isOptimalCoupling_quantileCoupling μ ν hp,
    fun hμ hν ↦ wassersteinEDist_toReal_rpow_eq_integral_quantile_sub hp μ ν hμ hν,
    fun μ₀ ν₀ ↦ ?_, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν⟩
  · simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p)] using
      TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub hq1 μ ν
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq1⟩
    exact TauCeti.WassersteinSpace.dist_quantileLp μ₀ ν₀

/-! ## Section 2: Fréchet–Hoeffding Bounds & Lorentz–Hardy–Littlewood Extremality -/

/-- The antithetic (countermonotonic) quantile coupling of `μ` and `ν` on `ℝ`. -/
noncomputable def antitheticCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun u ↦ (μ.quantile u, ν.quantile (1 - u))

/-- Defining equation for `antitheticCoupling`. -/
theorem antitheticCoupling_def (μ ν : Measure ℝ) :
    antitheticCoupling μ ν =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun u ↦ (μ.quantile u, ν.quantile (1 - u)) := by
  rfl

/-- Evaluation of `antitheticCoupling` on a measurable set. -/
@[simp, grind =]
theorem antitheticCoupling_apply (μ ν : Measure ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    antitheticCoupling μ ν s =
      volume.restrict (Set.Ioo (0 : ℝ) 1)
        ((fun u ↦ (μ.quantile u, ν.quantile (1 - u))) ⁻¹' s) :=
  Measure.map_apply
    (μ.measurable_quantile.prodMk (ν.measurable_quantile.comp (measurable_const.sub measurable_id)))
    hs

private theorem measurePreserving_one_sub_Ioo :
    MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have h1 : MeasurePreserving (fun u : ℝ ↦ (-1 : ℝ) * u + 1) volume volume := by
    refine ⟨(measurable_const.mul measurable_id).add measurable_const, ?_⟩
    rw [TauCeti.map_volume_mul_add (c := -1) (by norm_num) 1]; simp
  rw [show (fun u : ℝ ↦ (-1 : ℝ) * u + 1) = fun u : ℝ ↦ 1 - u by ext u; ring] at h1
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h3 := h1.restrict_preimage (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
  rwa [hpre] at h3

/-- `antitheticCoupling μ ν` is a coupling of `μ` and `ν`. -/
theorem isCoupling_antitheticCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.IsCoupling (antitheticCoupling μ ν) μ ν :=
  TauCeti.isCoupling_map_prodMk_of_measurePreserving μ.measurePreserving_quantile
    (ν.measurePreserving_quantile.comp measurePreserving_one_sub_Ioo)

/-- `antitheticCoupling μ ν` is a probability measure. -/
instance isProbabilityMeasure_antitheticCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (antitheticCoupling μ ν) :=
  (isCoupling_antitheticCoupling μ ν).isProbabilityMeasure

/-- Two real-valued random variables `X, Y` on `(Ω, P)` form a comonotonic pair if
`(X ω₁ - X ω₂) * (Y ω₁ - Y ω₂) ≥ 0` holds `P × P`-almost surely. -/
def AreComonotonicPair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ᵐ p ∂(P.prod P), 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2)

/-- Defining equivalence for `AreComonotonicPair`. -/
theorem areComonotonicPair_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    AreComonotonicPair P X Y ↔ ∀ᵐ p ∂(P.prod P), 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2) := by
  rfl

/-- Grind characterization of `AreComonotonicPair`. -/
@[grind =]
theorem areComonotonicPair_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    AreComonotonicPair P X Y ↔ ∀ᵐ p ∂(P.prod P), 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2) := by
  rfl

/-- Every random variable is comonotonic with itself. -/
theorem areComonotonicPair_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    AreComonotonicPair P X X :=
  Eventually.of_forall fun p ↦ mul_self_nonneg (X p.1 - X p.2)

/-- Comonotonicity is symmetric. -/
theorem AreComonotonicPair.symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (h : AreComonotonicPair P X Y) : AreComonotonicPair P Y X :=
  h.mono fun _ hp ↦ by simpa [mul_comm] using hp

/-- For a comonotonic pair `(X, Y)`, either `{X ≤ s} \ {Y ≤ t}` or `{Y ≤ t} \ {X ≤ s}` is null. -/
theorem AreComonotonicPair.measure_sdiff_eq_zero_or {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hcom : AreComonotonicPair P X Y) (s t : ℝ) :
    P ({ω | X ω ≤ s} \ {ω | Y ω ≤ t}) = 0 ∨ P ({ω | Y ω ≤ t} \ {ω | X ω ≤ s}) = 0 := by
  have hsub : ({ω | X ω ≤ s} \ {ω | Y ω ≤ t}) ×ˢ ({ω | Y ω ≤ t} \ {ω | X ω ≤ s}) ⊆
      {p : Ω × Ω | ¬ 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2)} := by
    rintro ⟨ω₁, ω₂⟩ ⟨⟨h1x, h1y⟩, ⟨h2y, h2x⟩⟩
    simp only [mem_ofPred_eq, not_le] at h1x h1y h2y h2x ⊢
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hzero := measure_mono_null hsub (ae_iff.mp hcom)
  rw [Measure.prod_prod] at hzero
  exact mul_eq_zero.mp hzero

private theorem measureReal_inter_union_of_sdiff_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω} (h0 : P (A \ B) = 0) :
    P.real (A ∩ B) = min (P.real A) (P.real B) ∧ P.real (A ∪ B) = max (P.real A) (P.real B) := by
  classical
  have hAi : P.real (A ∩ B) = P.real A := le_antisymm (measureReal_mono inter_subset_left) <|
    ENNReal.toReal_mono (measure_ne_top _ _) <| by
      calc P A ≤ P ((A ∩ B) ∪ (A \ B)) := measure_mono fun ω hω ↦
              if h : ω ∈ B then Or.inl ⟨hω, h⟩ else Or.inr ⟨hω, h⟩
        _ ≤ P (A ∩ B) + P (A \ B) := measure_union_le _ _
        _ = P (A ∩ B) := by rw [h0, add_zero]
  have hAB : P.real A ≤ P.real B := hAi ▸ measureReal_mono inter_subset_right
  have hAu : P.real (A ∪ B) = P.real B := le_antisymm
    (ENNReal.toReal_mono (measure_ne_top _ _) <| by
      calc P (A ∪ B) ≤ P ((A \ B) ∪ B) := measure_mono fun ω hω ↦ by
              rcases hω with h | h
              · exact if h' : ω ∈ B then Or.inr h' else Or.inl ⟨h, h'⟩
              · exact Or.inr h
        _ ≤ P (A \ B) + P B := measure_union_le _ _
        _ = P B := by rw [h0, zero_add])
    (measureReal_mono subset_union_right)
  exact ⟨by rw [hAi, min_eq_left hAB], by rw [hAu, max_eq_right hAB]⟩

/-- Exact quantile additivity for a comonotonic pair `(X, Y)`: for every `u ∈ (0, 1)`,
`(P.map (X + Y)).quantile u = (P.map X).quantile u + (P.map Y).quantile u`. -/
theorem AreComonotonicPair.quantile_map_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hcom : AreComonotonicPair P X Y) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (P.map (fun ω ↦ X ω + Y ω)).quantile u = (P.map X).quantile u + (P.map Y).quantile u := by
  have hXY : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable hX
  have : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_aemeasurable hY
  have : IsProbabilityMeasure (P.map (fun ω ↦ X ω + Y ω)) :=
    isProbabilityMeasure_map_of_aemeasurable hXY
  have hcdf : ∀ {Z : Ω → ℝ} (_hZ : AEMeasurable Z P) (r : ℝ),
      cdf (P.map Z) r = P.real {ω | Z ω ≤ r} := fun {Z} hZ r ↦ by
    have : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_aemeasurable hZ
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply_of_aemeasurable hZ measurableSet_Iic,
      Measure.real_def]; rfl
  have hinter_eq : ∀ s t : ℝ,
      P.real ({ω | X ω ≤ s} ∩ {ω | Y ω ≤ t}) = min (P.real {ω | X ω ≤ s}) (P.real {ω | Y ω ≤ t}) ∧
      P.real ({ω | X ω ≤ s} ∪ {ω | Y ω ≤ t}) =
        max (P.real {ω | X ω ≤ s}) (P.real {ω | Y ω ≤ t}) := fun s t ↦ by
    rcases hcom.measure_sdiff_eq_zero_or s t with h0 | h0
    · exact measureReal_inter_union_of_sdiff_zero h0
    · simpa [Set.inter_comm, Set.union_comm, min_comm, max_comm] using
        measureReal_inter_union_of_sdiff_zero h0
  set x := (P.map X).quantile u; set y := (P.map Y).quantile u
  apply le_antisymm
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf hXY]
    have hux : u ≤ P.real {ω | X ω ≤ x} := by rw [← hcdf hX]; exact Measure.le_cdf_quantile _ hu.2
    have huy : u ≤ P.real {ω | Y ω ≤ y} := by rw [← hcdf hY]; exact Measure.le_cdf_quantile _ hu.2
    calc u ≤ min (P.real {ω | X ω ≤ x}) (P.real {ω | Y ω ≤ y}) := le_min hux huy
      _ = P.real ({ω | X ω ≤ x} ∩ {ω | Y ω ≤ y}) := (hinter_eq x y).1.symm
      _ ≤ P.real {ω | X ω + Y ω ≤ x + y} := measureReal_mono fun _ ⟨hx, hy⟩ ↦ by
          simp only [mem_ofPred_eq] at hx hy ⊢; linarith
  · by_contra hlt; push Not at hlt
    set δ := (x + y - (P.map (fun ω ↦ X ω + Y ω)).quantile u) / 2 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    have hx_lt : x - δ < (P.map X).quantile u := by change x - δ < x; linarith
    have hy_lt : y - δ < (P.map Y).quantile u := by change y - δ < y; linarith
    have h1 : P.real {ω | X ω ≤ x - δ} < u := by
      rw [← hcdf hX]; exact (Measure.lt_quantile_iff (P.map X) hu.1 hu.2).mp hx_lt
    have h2 : P.real {ω | Y ω ≤ y - δ} < u := by
      rw [← hcdf hY]; exact (Measure.lt_quantile_iff (P.map Y) hu.1 hu.2).mp hy_lt
    have hcdf_lt : cdf (P.map (fun ω ↦ X ω + Y ω)) ((x - δ) + (y - δ)) < u := by
      rw [hcdf hXY]
      calc P.real {ω | X ω + Y ω ≤ (x - δ) + (y - δ)}
          ≤ P.real ({ω | X ω ≤ x - δ} ∪ {ω | Y ω ≤ y - δ}) :=
            measureReal_mono fun ω hω ↦ by
              by_contra hnot
              simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hω hnot
              linarith
        _ = max (P.real {ω | X ω ≤ x - δ}) (P.real {ω | Y ω ≤ y - δ}) := (hinter_eq _ _).2
        _ < u := max_lt h1 h2
    have hq_gt := (Measure.lt_quantile_iff (P.map (fun ω ↦ X ω + Y ω)) hu.1 hu.2).mpr hcdf_lt
    rw [hδ_def] at hq_gt; linarith

private theorem frechetHoeffding_prod_bounds {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    max 0 (μ.real A + ν.real B - 1) ≤ π.real (A ×ˢ B) ∧
      π.real (A ×ˢ B) ≤ min (μ.real A) (ν.real B) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h1 : π.real (A ×ˢ Set.univ) = μ.real A := by
    rw [Measure.real_def, Measure.real_def, hπ.measure_prod_univ hA]
  have h2 : π.real (Set.univ ×ˢ B) = ν.real B := by
    rw [Measure.real_def, Measure.real_def, hπ.measure_univ_prod hB]
  constructor
  · refine max_le measureReal_nonneg ?_
    have hunion := measureReal_union_add_inter (μ := π) (s := A ×ˢ Set.univ) (t := Set.univ ×ˢ B)
      (MeasurableSet.univ.prod hB)
    rw [show (A ×ˢ Set.univ) ∩ (Set.univ ×ˢ B) = A ×ˢ B by ext ⟨a, b⟩; simp, h1, h2] at hunion
    have hle1 : π.real ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B)) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real_def])
    linarith
  · exact le_min (h1 ▸ measureReal_mono (prod_mono Subset.rfl (subset_univ _)))
      (h2 ▸ measureReal_mono (prod_mono (subset_univ _) Subset.rfl))

/-- Fréchet–Hoeffding lower and upper joint-CDF bounds for any coupling `π` of `μ` and `ν`. -/
theorem frechetHoeffding_Iic_bounds {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) (s t : ℝ) :
    max 0 (cdf μ s + cdf ν t - 1) ≤ π.real (Set.Iic s ×ˢ Set.Iic t) ∧
      π.real (Set.Iic s ×ˢ Set.Iic t) ≤ min (cdf μ s) (cdf ν t) := by
  simpa [cdf_eq_real] using frechetHoeffding_prod_bounds hπ measurableSet_Iic measurableSet_Iic

/-- Fréchet–Hoeffding lower and upper tail-probability bounds for any coupling `π` of `μ`
and `ν`. -/
theorem frechetHoeffding_Ioi_bounds {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) (s t : ℝ) :
    max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1) ≤ π.real (Set.Ioi s ×ˢ Set.Ioi t) ∧
      π.real (Set.Ioi s ×ˢ Set.Ioi t) ≤ min (μ.real (Set.Ioi s)) (ν.real (Set.Ioi t)) :=
  frechetHoeffding_prod_bounds hπ measurableSet_Ioi measurableSet_Ioi

private theorem measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    μ.real (Set.Ioi s) = 1 - cdf μ s := by
  rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic]; simp [Measure.real_def]

/-- Exact Fréchet–Hoeffding upper attainment for `μ.quantileCoupling ν` on lower rectangles. -/
theorem quantileCoupling_real_Iic (μ ν : Measure ℝ) (s t : ℝ) :
    (μ.quantileCoupling ν).real (Set.Iic s ×ˢ Set.Iic t) = min (cdf μ s) (cdf ν t) := by
  have hm : Measurable (fun u : ℝ ↦ (μ.quantile u, ν.quantile u)) :=
    μ.measurable_quantile.prodMk ν.measurable_quantile
  rw [Measure.real_def, Measure.quantileCoupling_def,
    Measure.map_apply hm (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (hm (measurableSet_Iic.prod measurableSet_Iic))]
  have hpre : ((fun u ↦ (μ.quantile u, ν.quantile u)) ⁻¹' (Set.Iic s ×ˢ Set.Iic t)) ∩
      Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (min (cdf μ s) (cdf ν t)) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_Ioo, le_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, hu0, hu1⟩ ↦ ⟨⟨hu0, hu1⟩, (Measure.quantile_le_iff μ hu0 hu1).mp h1,
        (Measure.quantile_le_iff ν hu0 hu1).mp h2⟩,
      fun ⟨⟨hu0, hu1⟩, h1, h2⟩ ↦ ⟨⟨(Measure.quantile_le_iff μ hu0 hu1).mpr h1,
        (Measure.quantile_le_iff ν hu0 hu1).mpr h2⟩, hu0, hu1⟩⟩
  rw [hpre]; set m := min (cdf μ s) (cdf ν t)
  have hm0 : 0 ≤ m := le_min (cdf_nonneg μ s) (cdf_nonneg ν t)
  have hm1 : m ≤ 1 := min_le_of_left_le (cdf_le_one μ s)
  have hsup : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic m ⊆ Set.Icc (0 : ℝ) m := fun _ ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0.le, h1⟩
  have hsub : Set.Ioo (0 : ℝ) m ⊆ Set.Ioo (0 : ℝ) 1 ∩ Set.Iic m :=
    fun _ ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.trans_le hm1⟩, h1.le⟩
  have hvol : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic m) = ENNReal.ofReal m := le_antisymm
    ((measure_mono hsup).trans (by rw [Real.volume_Icc, sub_zero]))
    ((by rw [Real.volume_Ioo, sub_zero] : ENNReal.ofReal m = volume (Set.Ioo (0 : ℝ) m)).trans_le
      (measure_mono hsub))
  rw [hvol, ENNReal.toReal_ofReal hm0]

/-- Exact Fréchet–Hoeffding upper attainment for `μ.quantileCoupling ν` on upper tails. -/
theorem quantileCoupling_real_Ioi (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    (μ.quantileCoupling ν).real (Set.Ioi s ×ˢ Set.Ioi t) =
      min (μ.real (Set.Ioi s)) (ν.real (Set.Ioi t)) := by
  have hm : Measurable (fun u : ℝ ↦ (μ.quantile u, ν.quantile u)) :=
    μ.measurable_quantile.prodMk ν.measurable_quantile
  rw [Measure.real_def, Measure.quantileCoupling_def,
    Measure.map_apply hm (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.restrict_apply (hm (measurableSet_Ioi.prod measurableSet_Ioi))]
  have hpre : ((fun u ↦ (μ.quantile u, ν.quantile u)) ⁻¹' (Set.Ioi s ×ˢ Set.Ioi t)) ∩
      Set.Ioo (0 : ℝ) 1 = Set.Ioo (max (cdf μ s) (cdf ν t)) 1 := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioi, mem_Ioo, max_lt_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, hu0, hu1⟩ ↦ ⟨⟨(Measure.lt_quantile_iff μ hu0 hu1).mp h1,
        (Measure.lt_quantile_iff ν hu0 hu1).mp h2⟩, hu1⟩,
      fun ⟨⟨h1, h2⟩, hu1⟩ ↦ by
        have hu0 : 0 < u := lt_of_le_of_lt (cdf_nonneg μ s) h1
        exact ⟨⟨(Measure.lt_quantile_iff μ hu0 hu1).mpr h1,
          (Measure.lt_quantile_iff ν hu0 hu1).mpr h2⟩, hu0, hu1⟩⟩
  rw [hpre, Real.volume_Ioo, measureReal_Ioi_eq_one_sub_cdf, measureReal_Ioi_eq_one_sub_cdf,
    ENNReal.toReal_ofReal (by linarith [max_le (cdf_le_one μ s) (cdf_le_one ν t)])]
  rcases le_total (cdf μ s) (cdf ν t) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- Exact Fréchet–Hoeffding lower attainment for the antithetic quantile coupling on lower
rectangles. -/
theorem antitheticCoupling_real_Iic (μ ν : Measure ℝ) (s t : ℝ) :
    (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ (μ.quantile u, ν.quantile (1 - u))).real (Set.Iic s ×ˢ Set.Iic t) =
      max 0 (cdf μ s + cdf ν t - 1) := by
  change (antitheticCoupling μ ν).real (Set.Iic s ×ˢ Set.Iic t) = _
  have hm : Measurable (fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u))) :=
    μ.measurable_quantile.prodMk (ν.measurable_quantile.comp (measurable_const.sub measurable_id))
  rw [Measure.real_def, antitheticCoupling_apply _ _ (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (hm (measurableSet_Iic.prod measurableSet_Iic))]
  have hpre : ((fun u ↦ (μ.quantile u, ν.quantile (1 - u))) ⁻¹' (Set.Iic s ×ˢ Set.Iic t)) ∩
      Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 ∩ Set.Icc (1 - cdf ν t) (cdf μ s) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_Ioo, mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hu0, hu1⟩ ↦ ⟨⟨hu0, hu1⟩,
        by linarith [(Measure.quantile_le_iff ν (by linarith) (by linarith)).mp h2],
        (Measure.quantile_le_iff μ hu0 hu1).mp h1⟩,
      fun ⟨⟨hu0, hu1⟩, _h2, h1⟩ ↦ ⟨⟨(Measure.quantile_le_iff μ hu0 hu1).mpr h1,
        (Measure.quantile_le_iff ν (by linarith) (by linarith)).mpr (by linarith)⟩, hu0, hu1⟩⟩
  rw [hpre]; set a := 1 - cdf ν t; set b := cdf μ s
  have ha0 : 0 ≤ a := by linarith [cdf_le_one ν t]
  have hb1 : b ≤ 1 := cdf_le_one μ s
  have hvol : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Icc a b) = ENNReal.ofReal (b - a) := le_antisymm
    ((measure_mono inter_subset_right).trans Real.volume_Icc.le)
    (Real.volume_Ioo.symm.trans_le (measure_mono fun _ ⟨h1, h2⟩ ↦
      ⟨⟨lt_of_le_of_lt ha0 h1, lt_of_lt_of_le h2 hb1⟩, h1.le, h2.le⟩))
  rw [hvol, toReal_ofReal_eq_max_zero]; congr 1; simp only [a, b]; ring

/-- Exact Fréchet–Hoeffding lower attainment for the antithetic quantile coupling on upper tails. -/
theorem antitheticCoupling_real_Ioi (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ) :
    (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ (μ.quantile u, ν.quantile (1 - u))).real (Set.Ioi s ×ˢ Set.Ioi t) =
      max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1) := by
  change (antitheticCoupling μ ν).real (Set.Ioi s ×ˢ Set.Ioi t) = _
  have hm : Measurable (fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u))) :=
    μ.measurable_quantile.prodMk (ν.measurable_quantile.comp (measurable_const.sub measurable_id))
  rw [Measure.real_def, antitheticCoupling_apply _ _ (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.restrict_apply (hm (measurableSet_Ioi.prod measurableSet_Ioi))]
  have hpre : ((fun u ↦ (μ.quantile u, ν.quantile (1 - u))) ⁻¹' (Set.Ioi s ×ˢ Set.Ioi t)) ∩
      Set.Ioo (0 : ℝ) 1 = Set.Ioo (cdf μ s) (1 - cdf ν t) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, hu0, hu1⟩ ↦ ⟨(Measure.lt_quantile_iff μ hu0 hu1).mp h1,
        by linarith [(Measure.lt_quantile_iff ν (by linarith) (by linarith)).mp h2]⟩,
      fun ⟨h1, h2⟩ ↦ by
        have hu0 : 0 < u := lt_of_le_of_lt (cdf_nonneg μ s) h1
        have hu1 : u < 1 := lt_of_lt_of_le h2 (by linarith [cdf_nonneg ν t])
        exact ⟨⟨(Measure.lt_quantile_iff μ hu0 hu1).mpr h1,
          (Measure.lt_quantile_iff ν (by linarith) (by linarith)).mpr (by linarith)⟩, hu0, hu1⟩⟩
  rw [hpre, Real.volume_Ioo, toReal_ofReal_eq_max_zero,
    measureReal_Ioi_eq_one_sub_cdf, measureReal_Ioi_eq_one_sub_cdf]; congr 1; ring

/-- Nonnegative `ℝ≥0∞` layer-cake Lorentz–Hardy–Littlewood extremality. -/
theorem lintegral_mul_ofReal_antithetic_le_le_quantile {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂
        (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).map
          fun u ↦ (μ.quantile u, ν.quantile (1 - u)))) ≤
      (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂π) ∧
    (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂π) ≤
      (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂(μ.quantileCoupling ν)) := by
  change (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂(antitheticCoupling μ ν)) ≤ _ ∧ _
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure (antitheticCoupling μ ν) :=
    isProbabilityMeasure_antitheticCoupling μ ν
  have hlc : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ],
      ∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂ρ =
        ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), ρ (Set.Ioi t ×ˢ Set.Ioi s) := by
    intro ρ _
    have hm1 : AEMeasurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal z.1) ρ :=
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable
    have hm2 : AEMeasurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal z.2) ρ :=
      (ENNReal.measurable_ofReal.comp measurable_snd).aemeasurable
    rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter ρ hm1 hm2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1; ext ⟨x, y⟩; simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioi]
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]
  have hle_enn : ∀ (ρ₁ ρ₂ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
      (s t : ℝ), ρ₁.real (Set.Ioi t ×ˢ Set.Ioi s) ≤ ρ₂.real (Set.Ioi t ×ˢ Set.Ioi s) →
      ρ₁ (Set.Ioi t ×ˢ Set.Ioi s) ≤ ρ₂ (Set.Ioi t ×ˢ Set.Ioi s) := fun _ _ _ _ _ _ h ↦
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  have hanti_ioi : ∀ s t : ℝ, (antitheticCoupling μ ν).real (Set.Ioi s ×ˢ Set.Ioi t) =
      max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1) := antitheticCoupling_real_Ioi μ ν
  rw [hlc (antitheticCoupling μ ν), hlc π, hlc (μ.quantileCoupling ν)]
  exact ⟨lintegral_mono fun s ↦ lintegral_mono fun t ↦ hle_enn _ _ s t
      (by rw [hanti_ioi]; exact (frechetHoeffding_Ioi_bounds hπ t s).1),
    lintegral_mono fun s ↦ lintegral_mono fun t ↦ hle_enn _ _ s t
      (by rw [quantileCoupling_real_Ioi]; exact (frechetHoeffding_Ioi_bounds hπ t s).2)⟩

/-- Convex-difference minimization: `μ.quantileCoupling ν` minimizes `∫ |z.1 - z.2| ^ p ∂π`. -/
theorem integral_abs_sub_rpow_quantileCoupling_le {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (.ofReal p) μ) (hν : TauCeti.HasFiniteMoment (.ofReal p) ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ z, |z.1 - z.2| ^ p ∂(μ.quantileCoupling ν) ≤ ∫ z, |z.1 - z.2| ^ p ∂π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hrew : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ],
      ∫ z, |z.1 - z.2| ^ p ∂ρ = (∫⁻ z, edist z.1 z.2 ^ p ∂ρ).toReal := fun ρ _ ↦ by
    have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ p) ρ :=
      ((continuous_abs.measurable.comp
        (measurable_fst.sub measurable_snd)).pow_const p).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hmeas]
    congr 1; exact lintegral_congr fun z ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  rw [hrew (μ.quantileCoupling ν), hrew π]
  have hfin : ∫⁻ z, edist z.1 z.2 ^ p ∂π ≠ ∞ := by
    have hsub : MemLp (fun z : ℝ × ℝ ↦ z.2 - z.1) (.ofReal p) π :=
      TauCeti.memLp_sub_of_hasFiniteMoment (by rwa [hπ.fst_eq]) (by rwa [hπ.snd_eq])
    have hint : Integrable (fun z : ℝ × ℝ ↦ ‖z.2 - z.1‖ ^ p) π := by
      simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p)] using
        hsub.integrable_norm_rpow (by simp [ENNReal.ofReal_eq_zero]; linarith) ENNReal.ofReal_ne_top
    have hlt := hint.hasFiniteIntegral; rw [HasFiniteIntegral] at hlt
    have heq : ∫⁻ z, edist z.1 z.2 ^ p ∂π = ∫⁻ z, ‖‖z.2 - z.1‖ ^ p‖ₑ ∂π :=
      lintegral_congr fun z ↦ by
        rw [edist_dist, Real.dist_eq, abs_sub_comm, Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
    rw [heq]; exact hlt.ne
  exact ENNReal.toReal_mono hfin (TauCeti.lintegral_edist_rpow_quantileCoupling_le hπ hp)

private theorem quantile_neg_ae_eq_neg_quantile_one_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (ν.map (fun y : ℝ ↦ -y)).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ -ν.quantile (1 - u) := by
  have hmono : MonotoneOn (fun u : ℝ ↦ -ν.quantile (1 - u)) (Set.Ioo (0 : ℝ) 1) := fun _ ha _ hb h ↦
    neg_le_neg (ν.monotoneOn_quantile ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith))
  have hmap : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ -ν.quantile (1 - u)) =
      ν.map (fun y : ℝ ↦ -y) := by
    have hm : Measurable (fun u : ℝ ↦ ν.quantile (1 - u)) :=
      ν.measurable_quantile.comp (measurable_const.sub measurable_id)
    have hmp : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ ν.quantile (1 - u)) = ν :=
      (ν.measurePreserving_quantile.comp measurePreserving_one_sub_Ioo).map_eq
    rw [show (fun u : ℝ ↦ -ν.quantile (1 - u)) = (fun y : ℝ ↦ -y) ∘ fun u ↦ ν.quantile (1 - u)
      from rfl, ← Measure.map_map measurable_neg hm, hmp]
  rw [← hmap]; exact Measure.quantile_map_volume_Ioo_ae hmono

/-- **Lorentz–Hardy–Littlewood `L²` product extremality** between the antithetic quantile coupling
and `Measure.quantileCoupling`. -/
theorem integral_mul_antithetic_le_le_quantile {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    (∫ z, z.1 * z.2 ∂(((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ (μ.quantile u, ν.quantile (1 - u))) ≤ ∫ z, z.1 * z.2 ∂π) ∧
    (∫ z, z.1 * z.2 ∂π ≤ ∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν)) ∧
    (∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν) =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile u) := by
  change (∫ z, z.1 * z.2 ∂(antitheticCoupling μ ν) ≤ _) ∧ _
  have hfm : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ],
      MemLp id 2 ρ → TauCeti.HasFiniteMoment (.ofReal (2 : ℝ)) ρ := fun {ρ} _ hρ ↦ by
    rw [show (ENNReal.ofReal (2 : ℝ)) = 2 by norm_num,
      TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0 ρ]
    have hlt := hρ.integrable_sq.hasFiniteIntegral; rw [HasFiniteIntegral] at hlt
    have heq : (∫⁻ y, edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal ∂ρ) = ∫⁻ y, ‖y ^ 2‖ₑ ∂ρ :=
      lintegral_congr fun y ↦ by
        rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, ENNReal.toReal_ofNat,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg y),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (abs_nonneg y), sq_abs]
    rw [heq]; exact hlt.ne
  have hmul : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := measurable_fst.mul measurable_snd
  have hupper : ∀ {μ' ν' : Measure ℝ} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
      (_hμ' : MemLp id 2 μ') (_hν' : MemLp id 2 ν') {ρ : Measure (ℝ × ℝ)},
      TauCeti.IsCoupling ρ μ' ν' →
        ∫ z, z.1 * z.2 ∂ρ ≤ ∫ z, z.1 * z.2 ∂(μ'.quantileCoupling ν') := by
    intro μ' ν' _ _ hμ' hν' ρ hρ
    have hdiff := integral_abs_sub_rpow_quantileCoupling_le (p := 2) (by norm_num)
      (hfm hμ') (hfm hν') hρ
    have hsq : ∀ (σ : Measure (ℝ × ℝ)) (hσ : TauCeti.IsCoupling σ μ' ν'),
        2 * ∫ z, z.1 * z.2 ∂σ =
          (∫ x, x ^ 2 ∂μ') + (∫ y, y ^ 2 ∂ν') - ∫ z, |z.1 - z.2| ^ (2 : ℝ) ∂σ := fun σ hσ ↦ by
      have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
      have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) σ := hσ.integrable_comp_fst hμ'.integrable_sq
      have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) σ := hσ.integrable_comp_snd hν'.integrable_sq
      have h12 : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) σ :=
        (hμ'.comp_measurePreserving hσ.measurePreserving_fst).integrable_mul
          (hν'.comp_measurePreserving hσ.measurePreserving_snd)
      have h12s : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) σ := h1.add h2
      have h2m : Integrable (fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2)) σ := h12.const_mul 2
      have h1int : ∫ z, z.1 ^ 2 ∂σ = ∫ x, x ^ 2 ∂μ' :=
        hσ.integral_comp_fst (measurable_id.pow_const 2).aestronglyMeasurable
      have h2int : ∫ z, z.2 ^ 2 ∂σ = ∫ y, y ^ 2 ∂ν' :=
        hσ.integral_comp_snd (measurable_id.pow_const 2).aestronglyMeasurable
      have hpt : (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ (2 : ℝ)) =
          fun z : ℝ × ℝ ↦ (z.1 ^ 2 + z.2 ^ 2) - 2 * (z.1 * z.2) := by
        ext z; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
      rw [hpt, integral_sub h12s h2m, integral_add h1 h2, integral_const_mul, h1int, h2int]; ring
    linarith [hsq ρ hρ, hsq (μ'.quantileCoupling ν') (Measure.isCoupling_quantileCoupling μ' ν')]
  refine ⟨?_, hupper hμ hν hπ, by rw [Measure.quantileCoupling_def, integral_map
    (μ.measurable_quantile.prodMk ν.measurable_quantile).aemeasurable hmul.aestronglyMeasurable]⟩
  set ν' := ν.map (fun y : ℝ ↦ -y)
  have : IsProbabilityMeasure ν' :=
    isProbabilityMeasure_map_of_aemeasurable measurable_neg.aemeasurable
  have hν' : MemLp id 2 ν' :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hν.neg
  have hup' := hupper hμ hν' (hπ.map_right measurable_neg)
  have hleft : ∫ z, z.1 * z.2 ∂(π.map (Prod.map id (fun y : ℝ ↦ -y))) = -∫ z, z.1 * z.2 ∂π := by
    rw [integral_map (measurable_id.prodMap measurable_neg).aemeasurable hmul.aestronglyMeasurable]
    change ∫ z, z.1 * (-z.2) ∂π = -∫ z, z.1 * z.2 ∂π
    simp_rw [mul_neg]; exact integral_neg _
  have hright : ∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν') =
      -∫ z, z.1 * z.2 ∂(antitheticCoupling μ ν) := by
    have hm_anti : Measurable (fun u : ℝ ↦ (μ.quantile u, ν.quantile (1 - u))) :=
      μ.measurable_quantile.prodMk (ν.measurable_quantile.comp (measurable_const.sub measurable_id))
    rw [Measure.quantileCoupling_def, integral_map
      (μ.measurable_quantile.prodMk ν'.measurable_quantile).aemeasurable hmul.aestronglyMeasurable,
      antitheticCoupling_def, integral_map hm_anti.aemeasurable hmul.aestronglyMeasurable,
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [quantile_neg_ae_eq_neg_quantile_one_sub ν] with u hu; rw [hu, mul_neg]
  linarith

/-- Pushforward Lorentz–Hardy–Littlewood product inequality for measurable `L²` transforms. -/
theorem integral_comp_mul_le_quantile {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ z, f z.1 * g z.2 ∂π ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, (μ.map f).quantile u * (ν.map g).quantile u := by
  have : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map_of_aemeasurable hf.aemeasurable
  have : IsProbabilityMeasure (ν.map g) := isProbabilityMeasure_map_of_aemeasurable hg.aemeasurable
  have h := integral_mul_antithetic_le_le_quantile
    ((memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).mpr hf2)
    ((memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).mpr hg2) (hπ.map hf hg)
  have hmul : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := measurable_fst.mul measurable_snd
  have hmap : ∫ z, z.1 * z.2 ∂(π.map (Prod.map f g)) = ∫ z, f z.1 * g z.2 ∂π := by
    rw [integral_map (hf.prodMap hg).aemeasurable hmul.aestronglyMeasurable]; rfl
  linarith [h.2.1, h.2.2, hmap]

/-- **Fréchet–Hoeffding bounds and Lorentz–Hardy–Littlewood supermodular maximization**. -/
theorem comonotonicCoupling_frechetHoeffding_upper {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    let πMinus : Measure (ℝ × ℝ) :=
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ (μ.quantile u, ν.quantile (1 - u))
    (∀ s t : ℝ,
      max 0 (cdf μ s + cdf ν t - 1) ≤ π.real (Set.Iic s ×ˢ Set.Iic t) ∧
      π.real (Set.Iic s ×ˢ Set.Iic t) ≤ min (cdf μ s) (cdf ν t) ∧
      (μ.quantileCoupling ν).real (Set.Iic s ×ˢ Set.Iic t) = min (cdf μ s) (cdf ν t) ∧
      πMinus.real (Set.Iic s ×ˢ Set.Iic t) = max 0 (cdf μ s + cdf ν t - 1)) ∧
    (∀ s t : ℝ,
      max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1) ≤ π.real (Set.Ioi s ×ˢ Set.Ioi t) ∧
      π.real (Set.Ioi s ×ˢ Set.Ioi t) ≤ min (μ.real (Set.Ioi s)) (ν.real (Set.Ioi t)) ∧
      (μ.quantileCoupling ν).real (Set.Ioi s ×ˢ Set.Ioi t) =
        min (μ.real (Set.Ioi s)) (ν.real (Set.Ioi t)) ∧
      πMinus.real (Set.Ioi s ×ˢ Set.Ioi t) =
        max 0 (μ.real (Set.Ioi s) + ν.real (Set.Ioi t) - 1)) ∧
    ((∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂πMinus) ≤
      (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂π) ∧
     (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂π) ≤
      (∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂(μ.quantileCoupling ν))) ∧
    (MemLp id 2 μ → MemLp id 2 ν →
      ∫ z, z.1 * z.2 ∂πMinus ≤ ∫ z, z.1 * z.2 ∂π ∧
      ∫ z, z.1 * z.2 ∂π ≤ ∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν) ∧
      ∫ z, z.1 * z.2 ∂(μ.quantileCoupling ν) =
        ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * ν.quantile u) ∧
    (∀ {p : ℝ}, 1 ≤ p → TauCeti.HasFiniteMoment (.ofReal p) μ →
      TauCeti.HasFiniteMoment (.ofReal p) ν →
      ∫ z, |z.1 - z.2| ^ p ∂(μ.quantileCoupling ν) ≤ ∫ z, |z.1 - z.2| ^ p ∂π) := by
  exact ⟨fun s t ↦ ⟨(frechetHoeffding_Iic_bounds hπ s t).1, (frechetHoeffding_Iic_bounds hπ s t).2,
      quantileCoupling_real_Iic μ ν s t, antitheticCoupling_real_Iic μ ν s t⟩,
    fun s t ↦ ⟨(frechetHoeffding_Ioi_bounds hπ s t).1, (frechetHoeffding_Ioi_bounds hπ s t).2,
      quantileCoupling_real_Ioi μ ν s t, antitheticCoupling_real_Ioi μ ν s t⟩,
    lintegral_mul_ofReal_antithetic_le_le_quantile hπ,
    fun hμ hν ↦ integral_mul_antithetic_le_le_quantile hμ hν hπ,
    fun hp hμ hν ↦ integral_abs_sub_rpow_quantileCoupling_le hp hμ hν hπ⟩

/-! ## Section 3: Concrete Positive & Negative Rademacher Witness -/

/- Concrete non-degenerate positive and negative witness on
`TauCeti.Probability.rademacherMeasure`: `(id, id)` is comonotonic, `(id, -id)` is not comonotonic,
and the product expectation strictly separates the antithetic, independent, and quantile
couplings. -/
example :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let πMinus : Measure (ℝ × ℝ) :=
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ (P.quantile u, P.quantile (1 - u))
    (∀ᵐ p ∂(P.prod P), 0 ≤ (id p.1 - id p.2) * (id p.1 - id p.2)) ∧
    ¬ (∀ᵐ p ∂(P.prod P), 0 ≤ (id p.1 - id p.2) * ((-id) p.1 - (-id) p.2)) ∧
    (∫ z, z.1 * z.2 ∂πMinus < ∫ z, z.1 * z.2 ∂(P.prod P) ∧
     ∫ z, z.1 * z.2 ∂(P.prod P) < ∫ z, z.1 * z.2 ∂(P.quantileCoupling P)) := by
  intro P πMinus
  have hnot : ¬ (∀ᵐ p ∂(P.prod P), 0 ≤ (id p.1 - id p.2) * ((-id) p.1 - (-id) p.2)) := by
    intro hcom
    have hsub : ({(-1 : ℝ)} ×ˢ {(1 : ℝ)} : Set (ℝ × ℝ)) ⊆
        {p : ℝ × ℝ | ¬ 0 ≤ (id p.1 - id p.2) * ((-id) p.1 - (-id) p.2)} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_singleton_iff] at hx hy
      simp only [mem_ofPred_eq, Pi.neg_apply, id_eq, hx, hy, not_le]
      norm_num
    have hzero : (P.prod P) ({(-1 : ℝ)} ×ˢ {(1 : ℝ)}) = 0 :=
      measure_mono_null hsub (ae_iff.mp hcom)
    rw [Measure.prod_prod, TauCeti.Probability.rademacherMeasure_singleton,
      TauCeti.Probability.rademacherMeasure_singleton] at hzero
    norm_num at hzero
  have hmul : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := measurable_fst.mul measurable_snd
  have hnull : volume.restrict (Set.Ioo (0 : ℝ) 1) ({(1 / 2 : ℝ)} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  have hanti : ∫ z, z.1 * z.2 ∂πMinus = -1 := by
    have hm : Measurable (fun u : ℝ ↦ (P.quantile u, P.quantile (1 - u))) :=
      P.measurable_quantile.prodMk (P.measurable_quantile.comp (measurable_const.sub measurable_id))
    rw [show πMinus = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
          (fun u ↦ (P.quantile u, P.quantile (1 - u))) from rfl,
      integral_map hm.aemeasurable hmul.aestronglyMeasurable,
      integral_congr_ae (g := fun _ ↦ (-1 : ℝ)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with u hu hne
        have hne' : u ≠ 1 / 2 := hne
        rw [TauCeti.Probability.quantile_rademacherMeasure hu,
          TauCeti.Probability.quantile_rademacherMeasure ⟨by linarith [hu.2], by linarith [hu.1]⟩]
        split_ifs
        · exact absurd (by linarith : u = 1 / 2) hne'
        · norm_num
        · norm_num
        · exfalso; linarith),
      setIntegral_const, Measure.real_def, Real.volume_Ioo]; norm_num
  have hindep : ∫ z, z.1 * z.2 ∂(P.prod P) = 0 := by
    rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      TauCeti.Probability.integral_id_rademacherMeasure]; ring
  have hcomo : ∫ z, z.1 * z.2 ∂(P.quantileCoupling P) = 1 := by
    rw [Measure.quantileCoupling_def,
      integral_map (P.measurable_quantile.prodMk P.measurable_quantile).aemeasurable
        hmul.aestronglyMeasurable,
      integral_congr_ae (g :=
        fun _ ↦ (1 : ℝ)) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        dsimp only; rw [TauCeti.Probability.quantile_rademacherMeasure hu]; split_ifs <;> norm_num),
      setIntegral_const, Measure.real_def, Real.volume_Ioo]; norm_num
  exact ⟨Eventually.of_forall fun p ↦ mul_self_nonneg (id p.1 - id p.2), hnot,
    by linarith, by linarith⟩

end PaperLib.Probability.Quantile
