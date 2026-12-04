module

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Coupling.QuasiCopula.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Borel Signed Measures Induced by Bivariate Quasi-Copulas and Total-Variation Banach Calculus

This module develops the measure-theoretic bridge between bivariate quasi-copulas on
`unitInterval × unitInterval` (`[0, 1]²`), canonical unit-square copula probability measures
`PaperLib.ProbabilityTheory.Copula.unitMeasure`, finite signed Borel measures
`SignedMeasure (unitInterval × unitInterval)`, and the total-variation Banach space
`VectorMeasure.boundedVariationSubmodule`:

1. **Canonical unit-square copula probability measures**: pulls back `C.measure : Measure (ℝ × ℝ)`
   along the measurable embedding `unitProdVal : unitInterval × unitInterval → ℝ × ℝ` to obtain
   `Copula.unitMeasure C : Measure (unitInterval × unitInterval)` with uniform `volume` marginals
   and cumulative values `(Copula.unitMeasure C).real (Set.Iic u ×ˢ Set.Iic v) = C u v`.
2. **Total-variation norm, Jordan positivity, and product bounds**: defines
   `PaperLib.MeasureTheory.SignedMeasure.tvNorm` and the Banach embedding
   `PaperLib.MeasureTheory.SignedMeasure.toBV`, establishes Jordan decomposition inequalities
   under sums, restrictions, series in total variation norm, and products with probability
   measures.
3. **Measure-inducing quasi-copulas (`PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure`)**:
   proves uniqueness via the generating `π`-system `{[0, u] × [0, v]}`, total-variation nullity of
   all horizontal and vertical line slices `|μ|({u₀} × [0, 1]) = |μ|([0, 1] × {v₀}) = 0`, rectangle
   volume equality `μ(I × J) = V_Q(R)` across open, half-open, and closed rectangles, doubly
   stochasticity, and `1 ≤ μ⁺([0, 1]²)`.

## Main declarations

* `PaperLib.ProbabilityTheory.unitProdVal`,
  `PaperLib.ProbabilityTheory.measurableEmbedding_unitProdVal`,
  `PaperLib.ProbabilityTheory.Copula.unitMeasure`,
  `PaperLib.ProbabilityTheory.Copula.fst_unitMeasure`,
  `PaperLib.ProbabilityTheory.Copula.snd_unitMeasure`,
  `PaperLib.ProbabilityTheory.Copula.tvNorm_unitMeasure`: canonical unit-square embedding and copula
  measures.
* `PaperLib.MeasureTheory.SignedMeasure.tvNorm`,
  `PaperLib.MeasureTheory.SignedMeasure.toBV`,
  `PaperLib.MeasureTheory.SignedMeasure.posPart_add_le`,
  `PaperLib.MeasureTheory.SignedMeasure.posPart_restrict_le`,
  `PaperLib.MeasureTheory.SignedMeasure.prod_posPart_le_of_prob`,
  `PaperLib.MeasureTheory.SignedMeasure.tvNorm_prod_le_of_prob`: total-variation Banach bridge,
  Jordan positivity inequalities, and product variation estimates.
* `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.eq`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.map_swap`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.variation_singleton_prod_univ_eq_zero`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.variation_univ_prod_singleton_eq_zero`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.apply_prod_eq_of_Ioo_Icc`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.apply_prod_univ`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.apply_univ_prod`,
  `PaperLib.ProbabilityTheory.QuasiCopula.InducesMeasure.one_le_posPart_univ`: measure-inducing
  quasi-copulas, uniqueness, swap symmetry, slice nullity, stochasticity, and positive-mass bound.

## References

* R. B. Nelsen, *An Introduction to Copulas*, Springer, 1999.
  DOI: `10.1007/978-1-4757-3076-0`.
* C. Genest, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, C. Sempi,
  *A Characterization of Quasi-copulas*, Journal of Multivariate Analysis 69(2) (1999), 193–205.
  DOI: `10.1006/jmva.1998.1809`.
* R. B. Nelsen, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, M. Úbeda-Flores,
  *Quasi-copulas and signed measures*, Fuzzy Sets and Systems 161(17) (2010), 2328–2336.
  DOI: `10.1016/j.fss.2010.03.020`.
* J. Fernández Sánchez, J. A. Rodríguez-Lallena, M. Úbeda-Flores,
  *Bivariate quasi-copulas and doubly stochastic signed measures*,
  Fuzzy Sets and Systems 168(1) (2010), 81–88.
  DOI: `10.1016/j.fss.2010.12.015`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Unit-Square Embedding and Copula Probability Measures -/

/-- Canonical inclusion `unitInterval × unitInterval → ℝ × ℝ`. -/
def unitProdVal (p : unitInterval × unitInterval) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.unitProdVal`. -/
theorem unitProdVal_def (p : unitInterval × unitInterval) :
    unitProdVal p = ((p.1 : ℝ), (p.2 : ℝ)) := (rfl)

/-- Componentwise evaluation of `PaperLib.ProbabilityTheory.unitProdVal`. -/
@[simp, grind =] theorem unitProdVal_apply (u v : unitInterval) :
    unitProdVal (u, v) = ((u : ℝ), (v : ℝ)) := (rfl)

/-- `unitProdVal` equals `Prod.map Subtype.val Subtype.val`. -/
theorem unitProdVal_eq_prodMap :
    unitProdVal = Prod.map (Subtype.val : unitInterval → ℝ) Subtype.val := (rfl)

/-- `unitProdVal` is continuous. -/
@[fun_prop] theorem continuous_unitProdVal : Continuous unitProdVal :=
  continuous_subtype_val.prodMap continuous_subtype_val

/-- `unitProdVal` is a measurable embedding of `unitInterval × unitInterval` into `ℝ × ℝ`. -/
theorem measurableEmbedding_unitProdVal : MeasurableEmbedding unitProdVal :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)

private lemma range_unitProdVal : Set.range unitProdVal = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1 := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, Prod.exists, unitProdVal_apply, Prod.mk.injEq, Set.mem_prod,
    Set.mem_Icc]
  exact ⟨fun ⟨u, v, hu, hv⟩ ↦ ⟨hu ▸ u.2, hv ▸ v.2⟩,
    fun ⟨hx, hy⟩ ↦ ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩⟩

private lemma ae_mem_prod_Icc_measure (C : Copula) :
    ∀ᵐ p ∂C.measure, p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1 :=
  C.ae_mem_Icc_measure.mono fun _ hp ↦ ⟨hp.1, hp.2⟩

namespace Copula

/-- The canonical Borel probability measure `unitMeasure C` on `unitInterval × unitInterval`
associated with a bivariate copula `C`, defined by pulling back `C.measure` along
`unitProdVal`. -/
def unitMeasure (C : Copula) : Measure (unitInterval × unitInterval) :=
  C.measure.comap unitProdVal

/-- Definitional unfolding of `Copula.unitMeasure`. -/
theorem unitMeasure_def (C : Copula) : unitMeasure C = C.measure.comap unitProdVal := (rfl)

/-- Evaluation `unitMeasure C s = C.measure (unitProdVal '' s)` for any set `s`. -/
theorem unitMeasure_apply (C : Copula) (s : Set (unitInterval × unitInterval)) :
    unitMeasure C s = C.measure (unitProdVal '' s) :=
  measurableEmbedding_unitProdVal.comap_apply C.measure s

/-- Pushing `unitMeasure C` forward along `unitProdVal` recovers `C.measure`. -/
@[simp] theorem map_unitProdVal_unitMeasure (C : Copula) :
    (unitMeasure C).map unitProdVal = C.measure := by
  rw [unitMeasure_def, measurableEmbedding_unitProdVal.map_comap,
    Measure.restrict_eq_self_of_ae_mem]
  rw [range_unitProdVal]
  exact ae_mem_prod_Icc_measure C

/-- Every `unitMeasure C` is a Borel probability measure on `unitInterval × unitInterval`. -/
instance instIsProbabilityMeasureUnitMeasure (C : Copula) :
    IsProbabilityMeasure (unitMeasure C) where
  measure_univ := by
    rw [unitMeasure_apply C Set.univ, Set.image_univ, range_unitProdVal]
    have hae : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ)) =ᵐ[C.measure] Set.univ := by
      filter_upwards [ae_mem_prod_Icc_measure C] with p hp
      exact ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
    rw [measure_congr hae, measure_univ]

/-- Cumulative evaluation `(unitMeasure C).real (Set.Iic (u, v)) = C u v`. -/
@[simp] theorem unitMeasure_real_Iic (C : Copula) (p : unitInterval × unitInterval) :
    (unitMeasure C).real (Set.Iic p) = C p.1 p.2 := by
  have heq : Set.Iic p = Set.Iic p.1 ×ˢ Set.Iic p.2 := (Set.Iic_prod_Iic p.1 p.2).symm
  rw [heq, measureReal_def, unitMeasure_apply C (Set.Iic p.1 ×ˢ Set.Iic p.2)]
  have him : unitProdVal '' (Set.Iic p.1 ×ˢ Set.Iic p.2) =
      (Set.Iic (p.1 : ℝ) ×ˢ Set.Iic (p.2 : ℝ)) ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Iic, Prod.exists, unitProdVal_apply,
      Prod.mk.injEq, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hax, hby⟩ ↦ ⟨⟨hax ▸ ha, hby ▸ hb⟩, hax ▸ a.2, hby ▸ b.2⟩,
      fun ⟨⟨hxu, hyv⟩, hx, hy⟩ ↦ ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨hxu, hyv⟩, rfl, rfl⟩⟩
  have hae : (Set.Iic (p.1 : ℝ) ×ˢ Set.Iic (p.2 : ℝ)) ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1) =ᵐ[
      C.measure] Set.Iic (p.1 : ℝ) ×ˢ Set.Iic (p.2 : ℝ) := by
    filter_upwards [ae_mem_prod_Icc_measure C] with q hq
    exact ⟨And.left, fun h ↦ ⟨h, hq⟩⟩
  rw [him, measure_congr hae, ← measureReal_def, ← jointCdf_def, C.jointCdf_measure, C.cdf_coe]

/-- Cumulative evaluation `(unitMeasure C).real (Set.Iic u ×ˢ Set.Iic v) = C u v`. -/
theorem unitMeasure_real_Iic_prod_Iic (C : Copula) (u v : unitInterval) :
    (unitMeasure C).real (Set.Iic u ×ˢ Set.Iic v) = C u v := by
  simp [Set.Iic_prod_Iic]

/-- The first marginal of `unitMeasure C` is `volume` on `unitInterval`. -/
@[simp] theorem fst_unitMeasure (C : Copula) : (unitMeasure C).fst = volume := by
  have h1 : ((unitMeasure C).fst).map (Subtype.val : unitInterval → ℝ) = unitUniformMeasure := by
    rw [Measure.fst, Measure.map_map measurable_subtype_coe measurable_fst]
    have hcomp : (Subtype.val : unitInterval → ℝ) ∘ Prod.fst = Prod.fst ∘ unitProdVal := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurableEmbedding_unitProdVal.measurable,
      map_unitProdVal_unitMeasure C]
    exact C.fst_measure
  have h2 : (volume : Measure unitInterval).map (Subtype.val : unitInterval → ℝ) =
      unitUniformMeasure :=
    unitInterval.measurePreserving_coe.map_eq.trans unitUniformMeasure_def.symm
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective (h1.trans h2.symm)

/-- The second marginal of `unitMeasure C` is `volume` on `unitInterval`. -/
@[simp] theorem snd_unitMeasure (C : Copula) : (unitMeasure C).snd = volume := by
  have h1 : ((unitMeasure C).snd).map (Subtype.val : unitInterval → ℝ) = unitUniformMeasure := by
    rw [Measure.snd, Measure.map_map measurable_subtype_coe measurable_snd]
    have hcomp : (Subtype.val : unitInterval → ℝ) ∘ Prod.snd = Prod.snd ∘ unitProdVal := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurableEmbedding_unitProdVal.measurable,
      map_unitProdVal_unitMeasure C]
    exact C.snd_measure
  have h2 : (volume : Measure unitInterval).map (Subtype.val : unitInterval → ℝ) =
      unitUniformMeasure :=
    unitInterval.measurePreserving_coe.map_eq.trans unitUniformMeasure_def.symm
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective (h1.trans h2.symm)

/-- First marginal mass of `unitMeasure C` on measurable sets. -/
theorem unitMeasure_prod_univ (C : Copula) {s : Set unitInterval} (hs : MeasurableSet s) :
    unitMeasure C (s ×ˢ Set.univ) = volume s := by
  rw [show s ×ˢ Set.univ = Prod.fst ⁻¹' s from by ext p; simp,
    ← Measure.fst_apply hs, fst_unitMeasure C]

/-- Second marginal mass of `unitMeasure C` on measurable sets. -/
theorem unitMeasure_univ_prod (C : Copula) {s : Set unitInterval} (hs : MeasurableSet s) :
    unitMeasure C (Set.univ ×ˢ s) = volume s := by
  rw [show Set.univ ×ˢ s = Prod.snd ⁻¹' s from by ext p; simp,
    ← Measure.snd_apply hs, snd_unitMeasure C]

/-- Real-valued first marginal mass of `unitMeasure C` on measurable sets. -/
theorem unitMeasure_real_prod_univ (C : Copula) {s : Set unitInterval} (hs : MeasurableSet s) :
    (unitMeasure C).real (s ×ˢ Set.univ) = volume.real s := by
  rw [measureReal_def, unitMeasure_prod_univ C hs, measureReal_def]

/-- Real-valued second marginal mass of `unitMeasure C` on measurable sets. -/
theorem unitMeasure_real_univ_prod (C : Copula) {s : Set unitInterval} (hs : MeasurableSet s) :
    (unitMeasure C).real (Set.univ ×ˢ s) = volume.real s := by
  rw [measureReal_def, unitMeasure_univ_prod C hs, measureReal_def]

/-- The map `C ↦ unitMeasure C` is injective. -/
theorem unitMeasure_injective : Function.Injective unitMeasure := by
  intro C₁ C₂ h
  exact Copula.measure_injective
    (by rw [← map_unitProdVal_unitMeasure C₁, ← map_unitProdVal_unitMeasure C₂, h])

end Copula

end PaperLib.ProbabilityTheory

/-! ### 2. Total-Variation Banach Bridge and Jordan Positivity Inequalities -/

section

open MeasureTheory.SignedMeasure

namespace PaperLib.MeasureTheory.SignedMeasure

section BanachTV

variable {X : Type*} [MeasurableSpace X]

/-- The total variation norm `‖μ‖_TV = |μ|(X)` of a signed measure on `X`. -/
def tvNorm (μ : SignedMeasure X) : ℝ := μ.variation.real Set.univ

/-- Definitional unfolding of `PaperLib.MeasureTheory.SignedMeasure.tvNorm`. -/
theorem tvNorm_def (μ : SignedMeasure X) : tvNorm μ = μ.variation.real Set.univ := (rfl)

/-- Every signed measure has nonnegative total variation norm. -/
theorem tvNorm_nonneg (μ : SignedMeasure X) : 0 ≤ tvNorm μ := measureReal_nonneg

/-- `tvNorm` is invariant under negation. -/
@[simp] theorem tvNorm_neg (μ : SignedMeasure X) : tvNorm (-μ) = tvNorm μ := by
  simp [tvNorm_def]

/-- `tvNorm` vanishes identically on `0`. -/
@[simp] theorem tvNorm_zero : tvNorm (0 : SignedMeasure X) = 0 := by simp [tvNorm_def]

/-- `tvNorm` is homogeneous under real scalar multiplication. -/
@[simp] theorem tvNorm_smul (c : ℝ) (μ : SignedMeasure X) : tvNorm (c • μ) = |c| * tvNorm μ := by
  simp [tvNorm_def, VectorMeasure.variation_smul, measureReal_def]

/-- Triangle inequality for `tvNorm`. -/
theorem tvNorm_add_le (μ ν : SignedMeasure X) : tvNorm (μ + ν) ≤ tvNorm μ + tvNorm ν := by
  simp only [tvNorm_def, measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le Set.univ)

/-- Difference triangle inequality for `tvNorm`. -/
theorem tvNorm_sub_le (μ ν : SignedMeasure X) : tvNorm (μ - ν) ≤ tvNorm μ + tvNorm ν := by
  simpa only [sub_eq_add_neg, tvNorm_neg] using tvNorm_add_le μ (-ν)

/-- A signed measure has zero total variation norm iff it is the zero signed measure. -/
@[simp] theorem tvNorm_eq_zero_iff (μ : SignedMeasure X) : tvNorm μ = 0 ↔ μ = 0 := by
  rw [tvNorm_def, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero,
    VectorMeasure.variation_eq_zero]

/-- Pointwise bound `|μ A| ≤ |μ|.real A`. -/
theorem abs_apply_le_variation_real (μ : SignedMeasure X) (s : Set X) :
    |μ s| ≤ μ.variation.real s := by
  rw [← totalVariation_eq_variation]
  exact μ.norm_le_totalVariation s

/-- Global total variation bound `|μ A| ≤ tvNorm μ`. -/
theorem abs_apply_le_tvNorm (μ : SignedMeasure X) (s : Set X) : |μ s| ≤ tvNorm μ :=
  (abs_apply_le_variation_real μ s).trans (measureReal_mono (Set.subset_univ s))

/-- Formula `tvNorm μ = μ⁺.real Set.univ + μ⁻.real Set.univ`. -/
theorem tvNorm_eq_posPart_add_negPart (μ : SignedMeasure X) :
    tvNorm μ = μ.toJordanDecomposition.posPart.real Set.univ +
      μ.toJordanDecomposition.negPart.real Set.univ := by
  rw [tvNorm_def, ← totalVariation_eq_variation, totalVariation, measureReal_add_apply]

/-- Downward continuity of a signed measure along antitone measurable intersections. -/
theorem tendsto_iInter_atTop (μ : SignedMeasure X) {s : ℕ → Set X}
    (hs : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) :
    Tendsto (fun n ↦ μ (s n)) atTop (𝓝 (μ (⋂ n, s n))) := by
  have hpos := tendsto_measure_iInter_atTop (μ := μ.toJordanDecomposition.posPart)
    (fun n ↦ (hs n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hneg := tendsto_measure_iInter_atTop (μ := μ.toJordanDecomposition.negPart)
    (fun n ↦ (hs n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hpos_r : Tendsto (fun n ↦ μ.toJordanDecomposition.posPart.real (s n)) atTop
      (𝓝 (μ.toJordanDecomposition.posPart.real (⋂ n, s n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hpos
  have hneg_r : Tendsto (fun n ↦ μ.toJordanDecomposition.negPart.real (s n)) atTop
      (𝓝 (μ.toJordanDecomposition.negPart.real (⋂ n, s n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hneg
  have hfun : (fun n ↦ μ (s n)) = fun n ↦ μ.toJordanDecomposition.posPart.real (s n) -
      μ.toJordanDecomposition.negPart.real (s n) :=
    funext fun n ↦ μ.apply_eq_posPart_real_sub_negPart_real (hs n)
  rw [hfun, μ.apply_eq_posPart_real_sub_negPart_real (MeasurableSet.iInter hs)]
  exact hpos_r.sub hneg_r

/-- Canonical embedding of a `SignedMeasure X` into the total-variation Banach space
`VectorMeasure.boundedVariationSubmodule X ℝ`. -/
def toBV (μ : SignedMeasure X) : VectorMeasure.boundedVariationSubmodule X ℝ :=
  ⟨μ, VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.SignedMeasure.toBV`. -/
theorem toBV_def (μ : SignedMeasure X) :
    toBV μ = ⟨μ, VectorMeasure.mem_boundedVariationSubmodule.mpr inferInstance⟩ := (rfl)

/-- Coercing `toBV μ` back to `SignedMeasure X` recovers `μ`. -/
@[simp] theorem coe_toBV (μ : SignedMeasure X) : (toBV μ : SignedMeasure X) = μ := (rfl)

/-- `toBV` preserves `0`. -/
@[simp] theorem toBV_zero : toBV (0 : SignedMeasure X) = 0 := Subtype.ext rfl

/-- `toBV` preserves addition. -/
@[simp] theorem toBV_add (μ ν : SignedMeasure X) : toBV (μ + ν) = toBV μ + toBV ν :=
  Subtype.ext rfl

/-- `toBV` preserves negation. -/
@[simp] theorem toBV_neg (μ : SignedMeasure X) : toBV (-μ) = -toBV μ := Subtype.ext rfl

/-- `toBV` preserves subtraction. -/
@[simp] theorem toBV_sub (μ ν : SignedMeasure X) : toBV (μ - ν) = toBV μ - toBV ν :=
  Subtype.ext rfl

/-- `toBV` preserves scalar multiplication. -/
@[simp] theorem toBV_smul (c : ℝ) (μ : SignedMeasure X) : toBV (c • μ) = c • toBV μ :=
  Subtype.ext rfl

/-- `toBV` is injective. -/
theorem toBV_injective : Function.Injective (toBV (X := X)) := fun _ _ h ↦ congrArg Subtype.val h

/-- The norm of `toBV μ` in `boundedVariationSubmodule` equals `tvNorm μ`. -/
@[simp] theorem norm_toBV (μ : SignedMeasure X) : ‖toBV μ‖ = tvNorm μ :=
  VectorMeasure.boundedVariationSubmodule.norm_def (toBV μ)

/-- The distance between `toBV μ` and `toBV ν` equals `tvNorm (μ - ν)`. -/
theorem dist_toBV (μ ν : SignedMeasure X) : dist (toBV μ) (toBV ν) = tvNorm (μ - ν) := by
  rw [dist_eq_norm, ← toBV_sub, norm_toBV]

/-- Convergence of signed measures in `tvNorm` coincides with convergence of their images in
`boundedVariationSubmodule`. -/
theorem tendsto_tvNorm_iff_tendsto_toBV {ι : Type*} {l : Filter ι} (μs : ι → SignedMeasure X)
    (μ : SignedMeasure X) :
    Tendsto (fun i ↦ tvNorm (μs i - μ)) l (𝓝 0) ↔
      Tendsto (fun i ↦ toBV (μs i)) l (𝓝 (toBV μ)) := by
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_toBV]

/-- Continuous linear evaluation `μ ↦ μ s` as a bounded linear functional on
`boundedVariationSubmodule X ℝ`. -/
def evalCLM (s : Set X) : VectorMeasure.boundedVariationSubmodule X ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ (μ : SignedMeasure X) s
      map_add' := fun μ ν ↦ by simp
      map_smul' := fun c μ ↦ by simp }
    1
    fun μ ↦ by simpa using VectorMeasure.boundedVariationSubmodule.norm_apply_le μ s

/-- Evaluation of `evalCLM`. -/
@[simp] theorem evalCLM_apply (s : Set X) (μ : VectorMeasure.boundedVariationSubmodule X ℝ) :
    evalCLM s μ = (μ : SignedMeasure X) s := (rfl)

/-- If a family of signed measures converges in total variation norm to `μ`, then it converges
setwise on every set `s : Set X`. -/
theorem tendsto_apply_of_tendsto_tvNorm {ι : Type*} {l : Filter ι} (μs : ι → SignedMeasure X)
    (μ : SignedMeasure X) (h : Tendsto (fun i ↦ tvNorm (μs i - μ)) l (𝓝 0)) (s : Set X) :
    Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)) :=
  (evalCLM s).continuous.continuousAt.tendsto.comp
    ((tendsto_tvNorm_iff_tendsto_toBV μs μ).mp h)

/-- If `HasSum (fun i ↦ toBV (τ i)) (toBV μ)`, then `HasSum (fun i ↦ τ i s) (μ s)` for all `s`. -/
theorem hasSum_apply_of_hasSum_toBV {ι : Type*} {τ : ι → SignedMeasure X} {μ : SignedMeasure X}
    (h : HasSum (fun i ↦ toBV (τ i)) (toBV μ)) (s : Set X) : HasSum (fun i ↦ τ i s) (μ s) :=
  h.map (evalCLM s) (evalCLM s).continuous

/-- For any finite measure `μ`, the Jordan decomposition of `μ.toSignedMeasure` is `(μ, 0)`. -/
theorem toJordanDecomposition_toSignedMeasure (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ := by
  refine toJordanDecomposition_eq ?_
  simp [JordanDecomposition.toSignedMeasure]

/-- For two finite positive measures `α, β`, `(α.toSignedMeasure - β.toSignedMeasure)⁺ ≤ α`. -/
theorem posPart_sub_le (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    (α.toSignedMeasure - β.toSignedMeasure).toJordanDecomposition.posPart ≤ α := by
  obtain ⟨P, hP, hpos, _, hposPart, _⟩ :=
    (α.toSignedMeasure - β.toSignedMeasure).toJordanDecomposition_spec
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  calc (α.toSignedMeasure - β.toSignedMeasure).toJordanDecomposition.posPart A
      = (α.toSignedMeasure - β.toSignedMeasure).toMeasureOfZeroLE P hP hpos A := by rw [hposPart]
    _ = ENNReal.ofReal ((α.toSignedMeasure - β.toSignedMeasure) (P ∩ A)) := by
        rw [toMeasureOfZeroLE_apply _ _ hP hA, ENNReal.ofReal_eq_coe_nnreal]
    _ = ENNReal.ofReal (α.real (P ∩ A) - β.real (P ∩ A)) := by
        rw [Measure.toSignedMeasure_sub_apply (hP.inter hA)]
    _ ≤ ENNReal.ofReal (α.real (P ∩ A)) :=
        ENNReal.ofReal_le_ofReal (sub_le_self _ measureReal_nonneg)
    _ = α (P ∩ A) := ofReal_measureReal
    _ ≤ α A := measure_mono Set.inter_subset_right

/-- Subadditivity of Jordan positive parts: `(μ₁ + μ₂)⁺ ≤ μ₁⁺ + μ₂⁺`. -/
theorem posPart_add_le (μ₁ μ₂ : SignedMeasure X) :
    (μ₁ + μ₂).toJordanDecomposition.posPart ≤
      μ₁.toJordanDecomposition.posPart + μ₂.toJordanDecomposition.posPart := by
  have heq : μ₁ + μ₂ =
      (μ₁.toJordanDecomposition.posPart + μ₂.toJordanDecomposition.posPart).toSignedMeasure -
      (μ₁.toJordanDecomposition.negPart + μ₂.toJordanDecomposition.negPart).toSignedMeasure := by
    ext A hA
    rw [add_apply, Measure.toSignedMeasure_sub_apply hA,
      μ₁.apply_eq_posPart_real_sub_negPart_real hA,
      μ₂.apply_eq_posPart_real_sub_negPart_real hA,
      measureReal_add_apply, measureReal_add_apply]
    ring
  rw [heq]
  exact posPart_sub_le _ _

/-- Jordan positive part under scalar multiplication by a nonnegative scalar `0 ≤ c`. -/
theorem posPart_smul_of_nonneg (μ : SignedMeasure X) {c : ℝ} (hc : 0 ≤ c) :
    (c • μ).toJordanDecomposition.posPart = ENNReal.ofReal c • μ.toJordanDecomposition.posPart := by
  rw [toJordanDecomposition_smul_real, JordanDecomposition.real_smul_posPart_nonneg _ _ hc]
  ext s _
  simp [Real.toNNReal_of_nonneg hc, ENNReal.ofReal_eq_coe_nnreal hc]

/-- Jordan positive part under restriction to a measurable set `S`. -/
theorem posPart_restrict_le (μ : SignedMeasure X) {S : Set X} (hS : MeasurableSet S) :
    (toJordanDecomposition (μ.restrict S)).posPart ≤
      μ.toJordanDecomposition.posPart.restrict S := by
  let ν : SignedMeasure X := μ.restrict S
  change ν.toJordanDecomposition.posPart ≤ _
  obtain ⟨P, hP, hpos, _, hposPart, _⟩ := toJordanDecomposition_spec ν
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  calc ν.toJordanDecomposition.posPart A
      = ν.toMeasureOfZeroLE P hP hpos A := by rw [hposPart]
    _ = ENNReal.ofReal (ν (P ∩ A)) := by
        rw [toMeasureOfZeroLE_apply _ _ hP hA, ENNReal.ofReal_eq_coe_nnreal]
    _ = ENNReal.ofReal (μ (P ∩ A ∩ S)) := by
        rw [VectorMeasure.restrict_apply _ hS (hP.inter hA)]
    _ = ENNReal.ofReal (μ.toJordanDecomposition.posPart.real (P ∩ A ∩ S) -
          μ.toJordanDecomposition.negPart.real (P ∩ A ∩ S)) := by
        rw [μ.apply_eq_posPart_real_sub_negPart_real ((hP.inter hA).inter hS)]
    _ ≤ ENNReal.ofReal (μ.toJordanDecomposition.posPart.real (P ∩ A ∩ S)) :=
        ENNReal.ofReal_le_ofReal (sub_le_self _ measureReal_nonneg)
    _ = μ.toJordanDecomposition.posPart (P ∩ A ∩ S) := ofReal_measureReal
    _ ≤ μ.toJordanDecomposition.posPart (A ∩ S) := by
        refine measure_mono fun x hx ↦ ⟨hx.1.2, hx.2⟩
    _ = (μ.toJordanDecomposition.posPart.restrict S) A := by
        rw [Measure.restrict_apply hA]

/-- Countable subadditivity of Jordan positive parts under a total-variation convergent series. -/
theorem posPart_le_tsum_of_hasSum_toBV {ι : Type*}
    {τ : ι → SignedMeasure X} {μ : SignedMeasure X} (h : HasSum (fun i ↦ toBV (τ i)) (toBV μ))
    {B : Set X} (hB : MeasurableSet B) :
    μ.toJordanDecomposition.posPart B ≤ ∑' i : ι, (τ i).toJordanDecomposition.posPart B := by
  by_cases htop : (∑' i : ι, (τ i).toJordanDecomposition.posPart B) = ∞
  · exact htop ▸ le_top
  · have hne : ∀ i : ι, (τ i).toJordanDecomposition.posPart B ≠ ∞ := fun _ ↦ measure_ne_top _ _
    have hsum_real : HasSum (fun i ↦ (τ i).toJordanDecomposition.posPart.real B)
        (∑' i : ι, (τ i).toJordanDecomposition.posPart B).toReal := by
      rw [ENNReal.tsum_toReal_eq hne]
      exact (ENNReal.summable_toReal htop).hasSum
    obtain ⟨P, hP, hpos, _, hposPart, _⟩ := μ.toJordanDecomposition_spec
    have hμ_pos : μ.toJordanDecomposition.posPart.real B = μ (P ∩ B) := by
      rw [measureReal_def, hposPart, toMeasureOfZeroLE_apply _ _ hP hB, ENNReal.coe_toReal]
      rfl
    have hsum_bp : HasSum (fun i ↦ τ i (P ∩ B)) (μ (P ∩ B)) :=
      hasSum_apply_of_hasSum_toBV h (P ∩ B)
    have hle_i : ∀ i : ι, τ i (P ∩ B) ≤ (τ i).toJordanDecomposition.posPart.real B := fun i ↦ by
      rw [(τ i).apply_eq_posPart_real_sub_negPart_real (hP.inter hB)]
      exact (sub_le_self _ measureReal_nonneg).trans
        (measureReal_mono Set.inter_subset_right)
    have hreal_le : μ.toJordanDecomposition.posPart.real B ≤
        (∑' i : ι, (τ i).toJordanDecomposition.posPart B).toReal :=
      hμ_pos ▸ hasSum_le hle_i hsum_bp hsum_real
    calc μ.toJordanDecomposition.posPart B
        = ENNReal.ofReal (μ.toJordanDecomposition.posPart.real B) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (∑' i : ι, (τ i).toJordanDecomposition.posPart B).toReal :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ∑' i : ι, (τ i).toJordanDecomposition.posPart B := ENNReal.ofReal_toReal htop

end BanachTV

section Prod

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Product of a probability measure `ρ` with a signed measure `τ` decomposes via the Jordan
decomposition of `τ`. -/
theorem prod_eq_sub_of_prob (ρ : Measure X) [IsProbabilityMeasure ρ] (τ : SignedMeasure Y) :
    ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ) =
      (ρ.prod τ.toJordanDecomposition.posPart).toSignedMeasure -
        (ρ.prod τ.toJordanDecomposition.negPart).toSignedMeasure := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable (hs.prod ht),
    Measure.toSignedMeasure_apply_measurable (hs.prod ht),
    Measure.toSignedMeasure_apply_measurable hs, ContinuousLinearMap.mul_apply',
    measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, τ.apply_eq_posPart_real_sub_negPart_real ht]
  simp only [measureReal_def]
  ring

/-- The Jordan positive part of `ρ × τ` (for a probability measure `ρ`) is bounded above by
`ρ × τ⁺`. -/
theorem prod_posPart_le_of_prob (ρ : Measure X) [IsProbabilityMeasure ρ] (τ : SignedMeasure Y) :
    (toJordanDecomposition
        (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ))).posPart ≤
      ρ.prod τ.toJordanDecomposition.posPart := by
  rw [prod_eq_sub_of_prob]
  exact posPart_sub_le _ _

/-- Total variation bound `‖ρ × τ‖_TV ≤ ‖τ‖_TV` for a probability measure `ρ`. -/
theorem tvNorm_prod_le_of_prob (ρ : Measure X) [IsProbabilityMeasure ρ] (τ : SignedMeasure Y) :
    tvNorm (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)) ≤ tvNorm τ := by
  have hvar : (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).variation ≤
      ρ.prod τ.variation := by
    have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
      rw [ContinuousLinearMap.opENorm_mul]
    calc (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).variation
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ • ρ.toSignedMeasure.variation.prod τ.variation :=
          VectorMeasure.variation_prod_le
      _ ≤ (1 : ℝ≥0∞) • ρ.toSignedMeasure.variation.prod τ.variation := by
          intro s
          simp only [smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right hmul bot_le
      _ = ρ.prod τ.variation := by rw [Measure.variation_toSignedMeasure, one_smul]
  rw [tvNorm_def, tvNorm_def, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).variation Set.univ
      ≤ (ρ.prod τ.variation) Set.univ := hvar Set.univ
    _ = (ρ.prod τ.variation) (Set.univ ×ˢ Set.univ) := by rw [Set.univ_prod_univ]
    _ = ρ Set.univ * τ.variation Set.univ := Measure.prod_prod Set.univ Set.univ
    _ = τ.variation Set.univ := by rw [measure_univ, one_mul]

/-- The product of a signed measure `τ` with a probability measure `ρ` (`τ × ρ`) preserves
total variation and Jordan positive part up to swap. -/
theorem prod_comm_posPart_le_of_prob (τ : SignedMeasure X) (ρ : Measure Y)
    [IsProbabilityMeasure ρ] :
    (toJordanDecomposition
        (τ.prod ρ.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ))).posPart ≤
      τ.toJordanDecomposition.posPart.prod ρ := by
  have heq : τ.prod ρ.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ) =
      (τ.toJordanDecomposition.posPart.prod ρ).toSignedMeasure -
        (τ.toJordanDecomposition.negPart.prod ρ).toSignedMeasure := by
    refine VectorMeasure.prod_eq_of_forall_apply_prod fun s t hs ht ↦ ?_
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable (hs.prod ht),
      Measure.toSignedMeasure_apply_measurable (hs.prod ht),
      Measure.toSignedMeasure_apply_measurable ht, ContinuousLinearMap.mul_apply',
      measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul, τ.apply_eq_posPart_real_sub_negPart_real hs]
    simp only [measureReal_def]
    ring
  rw [heq]
  exact posPart_sub_le _ _

/-- Total variation bound `‖τ × ρ‖_TV ≤ ‖τ‖_TV` for a probability measure `ρ`. -/
theorem tvNorm_prod_comm_le_of_prob (τ : SignedMeasure X) (ρ : Measure Y)
    [IsProbabilityMeasure ρ] :
    tvNorm (τ.prod ρ.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ)) ≤ tvNorm τ := by
  have hmap : τ.prod ρ.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ) =
      (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).map Prod.swap := by
    have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ :=
      ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
    have h := (VectorMeasure.map_prod_swap (μ := ρ.toSignedMeasure) (ν := τ)
      (B := ContinuousLinearMap.mul ℝ ℝ)).symm
    rw [hflip] at h
    exact h
  rw [hmap]
  calc tvNorm ((ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).map Prod.swap)
      = ((ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).map Prod.swap).variation.real
          Set.univ := rfl
    _ ≤ (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).variation.real Set.univ := by
        rw [measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        have hle : ((ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).map
            Prod.swap).variation ≤ (ρ.toSignedMeasure.prod τ
              (ContinuousLinearMap.mul ℝ ℝ)).variation.map Prod.swap :=
          VectorMeasure.variation_map_le
        calc ((ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).map Prod.swap).variation
              Set.univ
            ≤ ((ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).variation.map Prod.swap)
                Set.univ := hle Set.univ
          _ = (ρ.toSignedMeasure.prod τ (ContinuousLinearMap.mul ℝ ℝ)).variation Set.univ := by
              rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ]
    _ ≤ tvNorm τ := tvNorm_prod_le_of_prob ρ τ

end Prod

end PaperLib.MeasureTheory.SignedMeasure

end

/-! ### 3. Measure-Inducing Quasi-Copulas, Uniqueness, and Slice Nullity -/

namespace PaperLib.ProbabilityTheory

namespace QuasiCopula

/-- Predicate asserting that a bivariate quasi-copula `Q` induces the signed Borel measure `μ`
on `unitInterval × unitInterval`, i.e., `μ ([0, u] × [0, v]) = Q u v` for all `u, v`. -/
def InducesMeasure (Q : QuasiCopula) (μ : SignedMeasure (unitInterval × unitInterval)) : Prop :=
  ∀ u v : unitInterval, μ (Set.Iic u ×ˢ Set.Iic v) = Q u v

/-- Characterization of `QuasiCopula.InducesMeasure`. -/
@[grind =] theorem inducesMeasure_iff {Q : QuasiCopula}
    {μ : SignedMeasure (unitInterval × unitInterval)} :
    Q.InducesMeasure μ ↔ ∀ u v : unitInterval, μ (Set.Iic u ×ˢ Set.Iic v) = Q u v :=
  Iff.rfl

end QuasiCopula

namespace Copula

/-- Every embedded copula `Copula.toQuasiCopula C` induces the signed measure associated with
`Copula.unitMeasure C`. -/
theorem toQuasiCopula_inducesMeasure (C : Copula) :
    (Copula.toQuasiCopula C).InducesMeasure (Copula.unitMeasure C).toSignedMeasure := by
  intro u v
  rw [Measure.toSignedMeasure_apply_measurable (measurableSet_Iic.prod measurableSet_Iic),
    unitMeasure_real_Iic_prod_Iic C u v, Copula.toQuasiCopula_apply]

/-- Total variation norm of the unit-square copula measure equals `1`. -/
theorem tvNorm_unitMeasure (C : Copula) :
    PaperLib.MeasureTheory.SignedMeasure.tvNorm (unitMeasure C).toSignedMeasure = 1 := by
  rw [PaperLib.MeasureTheory.SignedMeasure.tvNorm_def, Measure.variation_toSignedMeasure,
    measureReal_def, measure_univ, ENNReal.toReal_one]

end Copula

namespace QuasiCopula

private lemma isPiSystem_Iic_prod_Iic :
    IsPiSystem (Set.image2 (fun s t : Set unitInterval ↦ s ×ˢ t)
      (Set.range Set.Iic) (Set.range Set.Iic)) := by
  rintro _ ⟨_, ⟨u₁, rfl⟩, _, ⟨v₁, rfl⟩, rfl⟩ _ ⟨_, ⟨u₂, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩ _
  refine ⟨Set.Iic (min u₁ u₂), ⟨min u₁ u₂, rfl⟩, Set.Iic (min v₁ v₂), ⟨min v₁ v₂, rfl⟩, ?_⟩
  ext ⟨x, y⟩; simp [le_min_iff]

private lemma generateFrom_Iic_prod_Iic :
    MeasurableSpace.generateFrom
        (Set.image2 (fun s t : Set unitInterval ↦ s ×ˢ t)
          (Set.range Set.Iic) (Set.range Set.Iic)) =
      (inferInstance : MeasurableSpace (unitInterval × unitInterval)) := by
  have hI : (inferInstance : MeasurableSpace unitInterval) =
      MeasurableSpace.generateFrom (Set.range Set.Iic) :=
    (BorelSpace.measurable_eq (α := unitInterval)).trans (borel_eq_generateFrom_Iic unitInterval)
  have hcs : IsCountablySpanning (Set.range (Set.Iic : unitInterval → Set unitInterval)) :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨1, Set.ext fun x ↦ by simp [unitInterval.le_one' (t := x)]⟩,
      Set.iUnion_const _⟩
  have hprod := @generateFrom_prod_eq unitInterval unitInterval
    (Set.range Set.Iic) (Set.range Set.Iic) hcs hcs
  calc MeasurableSpace.generateFrom
        (Set.image2 (fun s t : Set unitInterval ↦ s ×ˢ t)
          (Set.range Set.Iic) (Set.range Set.Iic))
      = @Prod.instMeasurableSpace unitInterval unitInterval
          (MeasurableSpace.generateFrom (Set.range Set.Iic))
          (MeasurableSpace.generateFrom (Set.range Set.Iic)) := hprod.symm
    _ = (inferInstance : MeasurableSpace (unitInterval × unitInterval)) := by
        rw [← hI]

/-- **Uniqueness of induced signed measure**: any bivariate quasi-copula `Q` induces at most one
signed Borel measure on `unitInterval × unitInterval`. -/
theorem InducesMeasure.eq {Q : QuasiCopula}
    {μ₁ μ₂ : SignedMeasure (unitInterval × unitInterval)}
    (h₁ : Q.InducesMeasure μ₁) (h₂ : Q.InducesMeasure μ₂) : μ₁ = μ₂ := by
  refine VectorMeasure.ext_of_generateFrom
    (Set.image2 (fun s t : Set unitInterval ↦ s ×ˢ t) (Set.range Set.Iic) (Set.range Set.Iic))
    ?_ generateFrom_Iic_prod_Iic.symm isPiSystem_Iic_prod_Iic ?_
  · rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    rw [h₁ u v, h₂ u v]
  · have huniv : Set.univ = Set.Iic (1 : unitInterval) ×ˢ Set.Iic (1 : unitInterval) := by
      ext ⟨x, y⟩; simp [unitInterval.le_one']
    rw [huniv, h₁ 1 1, h₂ 1 1]

namespace InducesMeasure

variable {Q : QuasiCopula} {μ : SignedMeasure (unitInterval × unitInterval)}

/-- Coordinate transposition commutes with induced signed measures. -/
theorem map_swap (hμ : Q.InducesMeasure μ) : Q.swap.InducesMeasure (μ.map Prod.swap) := by
  intro u v
  have hpre : Prod.swap ⁻¹' (Set.Iic u ×ˢ Set.Iic v) = Set.Iic v ×ˢ Set.Iic u := by
    ext ⟨x, y⟩; simp [and_comm]
  rw [μ.map_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic), hpre, hμ v u,
    swap_apply]

/-- Total mass `μ Set.univ = 1`. -/
theorem univ_eq_one (hμ : Q.InducesMeasure μ) : μ Set.univ = 1 := by
  have huniv : Set.univ = Set.Iic (1 : unitInterval) ×ˢ Set.Iic (1 : unitInterval) := by
    ext ⟨x, y⟩; simp [unitInterval.le_one']
  rw [huniv, hμ 1 1, Q.one_one]

/-- Value of `μ` on `[0, u] × (v₁, v₂]` for `v₁ ≤ v₂`. -/
theorem apply_Iic_prod_Ioc (hμ : Q.InducesMeasure μ) (u : unitInterval) {v₁ v₂ : unitInterval}
    (hv : v₁ ≤ v₂) : μ (Set.Iic u ×ˢ Set.Ioc v₁ v₂) = Q u v₂ - Q u v₁ := by
  have hunion : Set.Iic u ×ˢ Set.Iic v₂ =
      (Set.Iic u ×ˢ Set.Iic v₁) ∪ (Set.Iic u ×ˢ Set.Ioc v₁ v₂) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨hx, hy2⟩
      rcases le_or_gt y v₁ with hy1 | hy1
      · exact Or.inl ⟨hx, hy1⟩
      · exact Or.inr ⟨hx, hy1, hy2⟩
    · rintro (⟨hx, hy1⟩ | ⟨hx, _, hy2⟩)
      · exact ⟨hx, hy1.trans hv⟩
      · exact ⟨hx, hy2⟩
  have hdisj : Disjoint (Set.Iic u ×ˢ Set.Iic v₁) (Set.Iic u ×ˢ Set.Ioc v₁ v₂) :=
    Set.disjoint_left.mpr fun _ ⟨_, hy1⟩ ⟨_, hy2, _⟩ ↦ hy2.not_ge hy1
  have hadd := μ.of_union hdisj (measurableSet_Iic.prod measurableSet_Iic)
    (measurableSet_Iic.prod measurableSet_Ioc)
  rw [← hunion, hμ u v₂, hμ u v₁] at hadd
  linarith

/-- Value of `μ` on `(u₁, u₂] × [0, v]` for `u₁ ≤ u₂`. -/
theorem apply_Ioc_prod_Iic (hμ : Q.InducesMeasure μ) {u₁ u₂ : unitInterval} (hu : u₁ ≤ u₂)
    (v : unitInterval) : μ (Set.Ioc u₁ u₂ ×ˢ Set.Iic v) = Q u₂ v - Q u₁ v := by
  have hunion : Set.Iic u₂ ×ˢ Set.Iic v =
      (Set.Iic u₁ ×ˢ Set.Iic v) ∪ (Set.Ioc u₁ u₂ ×ˢ Set.Iic v) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨hx2, hy⟩
      rcases le_or_gt x u₁ with hx1 | hx1
      · exact Or.inl ⟨hx1, hy⟩
      · exact Or.inr ⟨⟨hx1, hx2⟩, hy⟩
    · rintro (⟨hx1, hy⟩ | ⟨⟨_, hx2⟩, hy⟩)
      · exact ⟨hx1.trans hu, hy⟩
      · exact ⟨hx2, hy⟩
  have hdisj : Disjoint (Set.Iic u₁ ×ˢ Set.Iic v) (Set.Ioc u₁ u₂ ×ˢ Set.Iic v) :=
    Set.disjoint_left.mpr fun _ ⟨hx1, _⟩ ⟨⟨hx2, _⟩, _⟩ ↦ hx2.not_ge hx1
  have hadd := μ.of_union hdisj (measurableSet_Iic.prod measurableSet_Iic)
    (measurableSet_Ioc.prod measurableSet_Iic)
  rw [← hunion, hμ u₂ v, hμ u₁ v] at hadd
  linarith

/-- Value of `μ` on `(u₁, u₂] × (v₁, v₂]` equals `Q.rectVol u₁ u₂ v₁ v₂` for `u₁ ≤ u₂, v₁ ≤ v₂`. -/
theorem apply_Ioc_prod_Ioc (hμ : Q.InducesMeasure μ) {u₁ u₂ v₁ v₂ : unitInterval}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    μ (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) = Q.rectVol u₁ u₂ v₁ v₂ := by
  have hunion : Set.Ioc u₁ u₂ ×ˢ Set.Iic v₂ =
      (Set.Ioc u₁ u₂ ×ˢ Set.Iic v₁) ∪ (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Iic, Set.mem_union]
    constructor
    · rintro ⟨hx, hy2⟩
      rcases le_or_gt y v₁ with hy1 | hy1
      · exact Or.inl ⟨hx, hy1⟩
      · exact Or.inr ⟨hx, hy1, hy2⟩
    · rintro (⟨hx, hy1⟩ | ⟨hx, _, hy2⟩)
      · exact ⟨hx, hy1.trans hv⟩
      · exact ⟨hx, hy2⟩
  have hdisj : Disjoint (Set.Ioc u₁ u₂ ×ˢ Set.Iic v₁) (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) :=
    Set.disjoint_left.mpr fun _ ⟨_, hy1⟩ ⟨_, hy2, _⟩ ↦ hy2.not_ge hy1
  have hadd := μ.of_union hdisj (measurableSet_Ioc.prod measurableSet_Iic)
    (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [← hunion, hμ.apply_Ioc_prod_Iic hu v₂, hμ.apply_Ioc_prod_Iic hu v₁] at hadd
  rw [rectVol_def]
  linarith

private lemma apply_singleton_prod_Iic (hμ : Q.InducesMeasure μ) (u₀ v : unitInterval) :
    μ ({u₀} ×ˢ Set.Iic v) = 0 := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u₀)) with hu0 | hu0
  · have hzero : u₀ = 0 := hu0.symm
    subst hzero
    have heq : ({(0 : unitInterval)} : Set unitInterval) = Set.Iic 0 := by
      ext x; exact ⟨fun h ↦ h.symm ▸ le_rfl, fun h ↦ le_antisymm h (unitInterval.nonneg' (t := x))⟩
    rw [heq, hμ 0 v, Q.zero_left v]
  · let a : ℕ → unitInterval := fun n ↦
      Set.projIcc 0 1 zero_le_one ((u₀ : ℝ) - 1 / ((n : ℝ) + 1))
    have ha_le : ∀ n : ℕ, a n ≤ u₀ := fun n ↦ by
      rw [← Subtype.coe_le_coe]; dsimp [a]; rw [Set.coe_projIcc]
      refine max_le (unitInterval.nonneg u₀) (min_le_of_right_le ?_)
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have ha_anti : Monotone a := fun m n hmn ↦ by
      refine Set.monotone_projIcc zero_le_one (sub_le_sub_left ?_ _)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    let S : ℕ → Set (unitInterval × unitInterval) := fun n ↦ Set.Ioc (a n) u₀ ×ˢ Set.Iic v
    have hS_anti : Antitone S := fun m n hmn p hp ↦
      ⟨⟨(ha_anti hmn).trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
    have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_Ioc.prod measurableSet_Iic
    have hS_inter : (⋂ n, S n) = {u₀} ×ˢ Set.Iic v := by
      ext ⟨x, y⟩
      simp only [Set.mem_iInter, S, Set.mem_prod, Set.mem_Ioc, Set.mem_Iic, Set.mem_singleton_iff]
      constructor
      · intro h
        refine ⟨le_antisymm (h 0).1.2 ?_, (h 0).2⟩
        by_contra hlt; push Not at hlt
        have hlt' : (x : ℝ) < (u₀ : ℝ) := Subtype.coe_lt_coe.mpr hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt')
        have hcoe_lt : (a n : ℝ) < x := (h n).1.1
        dsimp [a] at hcoe_lt; rw [Set.coe_projIcc] at hcoe_lt
        have hle1 : (u₀ : ℝ) - 1 / ((n : ℝ) + 1) ≤ 1 := by
          linarith [unitInterval.le_one u₀, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
        rw [min_eq_right hle1] at hcoe_lt
        linarith [le_max_right (0 : ℝ) ((u₀ : ℝ) - 1 / ((n : ℝ) + 1))]
      · rintro ⟨rfl, hy⟩ n
        refine ⟨⟨?_, le_rfl⟩, hy⟩
        rw [← Subtype.coe_lt_coe]; dsimp [a]; rw [Set.coe_projIcc]
        exact max_lt hu0 (lt_of_le_of_lt (min_le_right _ _)
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    have hlim := PaperLib.MeasureTheory.SignedMeasure.tendsto_iInter_atTop μ hS_meas hS_anti
    rw [hS_inter, show (fun n ↦ μ (S n)) = fun n ↦ Q u₀ v - Q (a n) v from
      funext fun n ↦ hμ.apply_Ioc_prod_Iic (ha_le n) v] at hlim
    have ha_tendsto : Tendsto a atTop (𝓝 u₀) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr (ha_le n)))]
      have hsub : (u₀ : ℝ) - (a n : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
        dsimp [a]; rw [Set.coe_projIcc]
        have hle1 : (u₀ : ℝ) - 1 / ((n : ℝ) + 1) ≤ 1 := by
          linarith [unitInterval.le_one u₀, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
        rw [min_eq_right hle1]
        linarith [le_max_right (0 : ℝ) ((u₀ : ℝ) - 1 / ((n : ℝ) + 1))]
      have hdiv_lt : (1 : ℝ) / ((n : ℝ) + 1) < ε :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
      linarith
    have hQ_lim : Tendsto (fun n ↦ Q u₀ v - Q (a n) v) atTop (𝓝 0) := by
      have hcont : Continuous (fun x : unitInterval ↦ Q x v) :=
        Q.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
      have hsub : Tendsto (fun n ↦ Q u₀ v - Q (a n) v) atTop (𝓝 (Q u₀ v - Q u₀ v)) :=
        tendsto_const_nhds.sub (hcont.continuousAt.tendsto.comp ha_tendsto)
      rwa [sub_self] at hsub
    exact tendsto_nhds_unique hlim hQ_lim

private lemma apply_singleton_prod_eq_zero (hμ : Q.InducesMeasure μ) (u₀ : unitInterval)
    {B : Set unitInterval} (hB : MeasurableSet B) : μ ({u₀} ×ˢ B) = 0 := by
  classical
  let ν : SignedMeasure unitInterval :=
    { measureOf' := fun s ↦ if MeasurableSet s then μ ({u₀} ×ˢ s) else 0
      empty' := by simp
      not_measurable' := fun s hs ↦ by simp only [hs, ite_false]
      m_iUnion' := fun f hf hdisj ↦ by
        have hum : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
        simp only [hum, hf, ite_true, Set.prod_iUnion]
        exact μ.m_iUnion (fun i ↦ (measurableSet_singleton u₀).prod (hf i))
          (fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦
            Set.disjoint_left.mp (hdisj hij) hi hj) }
  have hν_zero : ν = 0 := by
    have hI : (inferInstance : MeasurableSpace unitInterval) =
        MeasurableSpace.generateFrom (Set.range Set.Iic) :=
      (BorelSpace.measurable_eq (α := unitInterval)).trans (borel_eq_generateFrom_Iic unitInterval)
    refine VectorMeasure.ext_of_generateFrom (Set.range Set.Iic) ?_ hI ?_ ?_
    · rintro _ ⟨v, rfl⟩
      change (if MeasurableSet (Set.Iic v) then μ ({u₀} ×ˢ Set.Iic v) else 0) = 0
      simp only [measurableSet_Iic, ite_true, hμ.apply_singleton_prod_Iic u₀ v]
    · rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ _
      exact ⟨min v₁ v₂, by ext y; simp [le_min_iff]⟩
    · have huniv : (Set.univ : Set unitInterval) = Set.Iic 1 := by
        ext x; simp [unitInterval.le_one']
      change (if MeasurableSet (Set.univ : Set unitInterval) then μ ({u₀} ×ˢ Set.univ) else 0) = 0
      rw [huniv]
      simp only [hμ.apply_singleton_prod_Iic u₀ 1, ite_self]
  have hval := congrArg (fun ρ : SignedMeasure unitInterval ↦ ρ B) hν_zero
  change (if MeasurableSet B then μ ({u₀} ×ˢ B) else 0) = 0 at hval
  simpa only [hB, ite_true] using hval

/-- Every vertical slice `{u₀} × Set.univ` has zero total variation under `μ`. -/
theorem variation_singleton_prod_univ_eq_zero (hμ : Q.InducesMeasure μ)
    (u₀ : unitInterval) : μ.variation ({u₀} ×ˢ Set.univ) = 0 := by
  obtain ⟨P, hP, hpos, hneg, hposPart, hnegPart⟩ := μ.toJordanDecomposition_spec
  have hm : MeasurableSet ({u₀} ×ˢ (Set.univ : Set unitInterval)) :=
    (measurableSet_singleton u₀).prod MeasurableSet.univ
  have h1 : μ.toJordanDecomposition.posPart ({u₀} ×ˢ Set.univ) = 0 := by
    have hinter : P ∩ ({u₀} ×ˢ (Set.univ : Set unitInterval)) = {u₀} ×ˢ (Prod.mk u₀ ⁻¹' P) := by
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
        and_true, Set.mem_preimage]
      exact ⟨fun ⟨h, rfl⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨h, rfl⟩⟩
    rw [hposPart, μ.toMeasureOfZeroLE_apply hpos hP hm, ENNReal.coe_eq_zero]
    ext
    change μ (P ∩ ({u₀} ×ˢ Set.univ)) = 0
    rw [hinter, hμ.apply_singleton_prod_eq_zero u₀ (measurable_prodMk_left hP)]
  have h2 : μ.toJordanDecomposition.negPart ({u₀} ×ˢ Set.univ) = 0 := by
    have hinter : Pᶜ ∩ ({u₀} ×ˢ (Set.univ : Set unitInterval)) =
        {u₀} ×ˢ (Prod.mk u₀ ⁻¹' Pᶜ) := by
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
        and_true, Set.mem_preimage]
      exact ⟨fun ⟨h, rfl⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨h, rfl⟩⟩
    rw [hnegPart, μ.toMeasureOfLEZero_apply hneg hP.compl hm, ENNReal.coe_eq_zero]
    ext
    change -μ (Pᶜ ∩ ({u₀} ×ˢ Set.univ)) = 0
    rw [hinter, hμ.apply_singleton_prod_eq_zero u₀ (measurable_prodMk_left hP.compl),
      neg_zero]
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    add_apply, h1, h2, zero_add]

/-- Every horizontal slice `Set.univ × {v₀}` has zero total variation under `μ`. -/
theorem variation_univ_prod_singleton_eq_zero (hμ : Q.InducesMeasure μ)
    (v₀ : unitInterval) : μ.variation (Set.univ ×ˢ {v₀}) = 0 := by
  have hmap : (μ.map Prod.swap).map Prod.swap = μ := by
    ext s hs
    rw [VectorMeasure.map_apply _ measurable_swap hs,
      VectorMeasure.map_apply _ measurable_swap (measurable_swap hs), Set.preimage_preimage]
    simp
  have hle : ((μ.map Prod.swap).map Prod.swap).variation ≤
      (μ.map Prod.swap).variation.map Prod.swap := VectorMeasure.variation_map_le
  have h0 : μ.variation (Set.univ ×ˢ {v₀}) ≤ 0 := by
    calc μ.variation (Set.univ ×ˢ {v₀})
        = ((μ.map Prod.swap).map Prod.swap).variation (Set.univ ×ˢ {v₀}) := by rw [hmap]
      _ ≤ ((μ.map Prod.swap).variation.map Prod.swap) (Set.univ ×ˢ {v₀}) := hle _
      _ = (μ.map Prod.swap).variation (Prod.swap ⁻¹' (Set.univ ×ˢ {v₀})) :=
          Measure.map_apply measurable_swap (MeasurableSet.univ.prod (measurableSet_singleton v₀))
      _ = (μ.map Prod.swap).variation ({v₀} ×ˢ Set.univ) := by
          congr 1; ext ⟨x, y⟩; simp
      _ = 0 := hμ.map_swap.variation_singleton_prod_univ_eq_zero v₀
  exact le_antisymm h0 bot_le

/-- Any product rectangle `(s₁ ×ˢ s₂)` sandwiched between `(a, b) × (c, d)` and `[a, b] × [c, d]`
has `μ`-measure equal to `Q.rectVol a b c d` (whenever `a ≤ b, c ≤ d`). -/
theorem apply_prod_eq_of_Ioo_Icc (hμ : Q.InducesMeasure μ) {a b c d : unitInterval}
    (hab : a ≤ b) (hcd : c ≤ d) {s₁ s₂ : Set unitInterval}
    (hs₁_lo : Set.Ioo a b ⊆ s₁) (hs₁_hi : s₁ ⊆ Set.Icc a b)
    (hs₂_lo : Set.Ioo c d ⊆ s₂) (hs₂_hi : s₂ ⊆ Set.Icc c d) :
    μ (s₁ ×ˢ s₂) = Q.rectVol a b c d := by
  let t := Set.Ioc a b ×ˢ Set.Ioc c d
  let bnd := ({a} ×ˢ (Set.univ : Set unitInterval)) ∪ ({b} ×ˢ Set.univ) ∪
    (Set.univ ×ˢ {c}) ∪ (Set.univ ×ˢ {d})
  have hbnd_zero : μ.variation bnd = 0 := by
    have hle := measure_union_le (μ := μ.variation) ({a} ×ˢ Set.univ ∪ {b} ×ˢ Set.univ ∪
      Set.univ ×ˢ {c}) (Set.univ ×ˢ {d})
    have hle2 := measure_union_le (μ := μ.variation) ({a} ×ˢ Set.univ ∪ {b} ×ˢ Set.univ)
      (Set.univ ×ˢ {c})
    have hle3 := measure_union_le (μ := μ.variation) ({a} ×ˢ Set.univ) ({b} ×ˢ Set.univ)
    simp only [hμ.variation_singleton_prod_univ_eq_zero,
      hμ.variation_univ_prod_singleton_eq_zero, add_zero] at hle hle2 hle3
    exact le_antisymm (hle.trans (hle2.trans hle3)) bot_le
  have hsub1 : (s₁ ×ˢ s₂) \ t ⊆ bnd := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hnt⟩
    have hxIcc := hs₁_hi hx1
    have hyIcc := hs₂_hi hx2
    by_cases hxa : x = a
    · exact Or.inl (Or.inl (Or.inl ⟨hxa, trivial⟩))
    · by_cases hyc : y = c
      · exact Or.inl (Or.inr ⟨trivial, hyc⟩)
      · exfalso; apply hnt
        exact ⟨⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hxa), hxIcc.2⟩,
          ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hyc), hyIcc.2⟩⟩
  have hsub2 : t \ (s₁ ×ˢ s₂) ⊆ bnd := by
    rintro ⟨x, y⟩ ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, hns⟩
    by_cases hxb_eq : x = b
    · exact Or.inl (Or.inl (Or.inr ⟨hxb_eq, trivial⟩))
    · by_cases hyd_eq : y = d
      · exact Or.inr ⟨trivial, hyd_eq⟩
      · exfalso; apply hns
        exact ⟨hs₁_lo ⟨hax, lt_of_le_of_ne hxb hxb_eq⟩,
          hs₂_lo ⟨hcy, lt_of_le_of_ne hyd hyd_eq⟩⟩
  have hnull1 : μ ((s₁ ×ˢ s₂) \ t) = 0 :=
    SignedMeasure.null_of_totalVariation_zero μ
      (by rw [SignedMeasure.totalVariation_eq_variation]; exact measure_mono_null hsub1 hbnd_zero)
  have hnull2 : μ (t \ (s₁ ×ˢ s₂)) = 0 :=
    SignedMeasure.null_of_totalVariation_zero μ
      (by rw [SignedMeasure.totalVariation_eq_variation]; exact measure_mono_null hsub2 hbnd_zero)
  have hs₁ : MeasurableSet s₁ := by
    have hs1_eq : s₁ = Set.Ioo a b ∪ (s₁ ∩ {a, b}) := by
      ext x; constructor
      · intro hx
        rcases eq_or_lt_of_le (hs₁_hi hx).1 with rfl | hax
        · exact Or.inr ⟨hx, Or.inl rfl⟩
        · rcases eq_or_lt_of_le (hs₁_hi hx).2 with rfl | hxb
          · exact Or.inr ⟨hx, Or.inr rfl⟩
          · exact Or.inl ⟨hax, hxb⟩
      · rintro (h | ⟨hx, _⟩) <;> [exact hs₁_lo h; exact hx]
    rw [hs1_eq]
    exact measurableSet_Ioo.union
      ((Set.Finite.subset (Set.toFinite ({a, b} : Set unitInterval))
        Set.inter_subset_right).measurableSet)
  have hs₂ : MeasurableSet s₂ := by
    have hs2_eq : s₂ = Set.Ioo c d ∪ (s₂ ∩ {c, d}) := by
      ext y; constructor
      · intro hy
        rcases eq_or_lt_of_le (hs₂_hi hy).1 with rfl | hcy
        · exact Or.inr ⟨hy, Or.inl rfl⟩
        · rcases eq_or_lt_of_le (hs₂_hi hy).2 with rfl | hyd
          · exact Or.inr ⟨hy, Or.inr rfl⟩
          · exact Or.inl ⟨hcy, hyd⟩
      · rintro (h | ⟨hy, _⟩) <;> [exact hs₂_lo h; exact hy]
    rw [hs2_eq]
    exact measurableSet_Ioo.union
      ((Set.Finite.subset (Set.toFinite ({c, d} : Set unitInterval))
        Set.inter_subset_right).measurableSet)
  have hs : MeasurableSet (s₁ ×ˢ s₂) := hs₁.prod hs₂
  have ht_meas : MeasurableSet t := measurableSet_Ioc.prod measurableSet_Ioc
  have hd1 : Disjoint ((s₁ ×ˢ s₂) ∩ t) ((s₁ ×ˢ s₂) \ t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hd2 : Disjoint (t ∩ (s₁ ×ˢ s₂)) (t \ (s₁ ×ˢ s₂)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hm1 : μ (s₁ ×ˢ s₂) = μ ((s₁ ×ˢ s₂) ∩ t) + μ ((s₁ ×ˢ s₂) \ t) := by
    rw [← μ.of_union hd1 (hs.inter ht_meas) (hs.diff ht_meas), Set.inter_union_sdiff]
  have hm2 : μ t = μ ((s₁ ×ˢ s₂) ∩ t) + μ (t \ (s₁ ×ˢ s₂)) := by
    rw [Set.inter_comm (s₁ ×ˢ s₂) t, ← μ.of_union hd2 (ht_meas.inter hs) (ht_meas.diff hs),
      Set.inter_union_sdiff]
  have heq : μ (s₁ ×ˢ s₂) = μ t := by linarith
  exact heq.trans (hμ.apply_Ioc_prod_Ioc hab hcd)

/-- Volume of an open rectangle `Set.Ioo a b ×ˢ Set.Ioo c d` under `μ` (`a ≤ b, c ≤ d`). -/
theorem apply_Ioo_prod_Ioo (hμ : Q.InducesMeasure μ) {a b c d : unitInterval}
    (hab : a ≤ b) (hcd : c ≤ d) :
    μ (Set.Ioo a b ×ˢ Set.Ioo c d) = Q.rectVol a b c d :=
  hμ.apply_prod_eq_of_Ioo_Icc hab hcd Subset.rfl Set.Ioo_subset_Icc_self
    Subset.rfl Set.Ioo_subset_Icc_self

/-- Volume of a closed rectangle `Set.Icc a b ×ˢ Set.Icc c d` under `μ` (`a ≤ b, c ≤ d`). -/
theorem apply_Icc_prod_Icc (hμ : Q.InducesMeasure μ) {a b c d : unitInterval}
    (hab : a ≤ b) (hcd : c ≤ d) :
    μ (Set.Icc a b ×ˢ Set.Icc c d) = Q.rectVol a b c d :=
  hμ.apply_prod_eq_of_Ioo_Icc hab hcd Set.Ioo_subset_Icc_self Subset.rfl
    Set.Ioo_subset_Icc_self Subset.rfl

/-- `1`-Lipschitz strip bound `|μ (s ×ˢ Set.Iic y)| ≤ volume.real s` for any interval `s`
between `Ioo a b` and `Icc a b` (`a ≤ b`). -/
theorem abs_apply_prod_Iic_le (hμ : Q.InducesMeasure μ) {a b : unitInterval} (hab : a ≤ b)
    {s : Set unitInterval} (hs_lo : Set.Ioo a b ⊆ s) (hs_hi : s ⊆ Set.Icc a b)
    (y : unitInterval) : |μ (s ×ˢ Set.Iic y)| ≤ volume.real s := by
  have heq := hμ.apply_prod_eq_of_Ioo_Icc hab (unitInterval.nonneg' (t := y))
    hs_lo hs_hi (fun _ hz ↦ hz.2.le) (fun z (hz : z ∈ Set.Iic y) ↦
      ⟨unitInterval.nonneg' (t := z), hz⟩)
  rw [heq, rectVol_def, Q.zero_right, Q.zero_right, sub_zero, add_zero]
  have hvol : volume.real s = (b : ℝ) - a := by
    have hle1 : volume (Set.Ioo a b) ≤ volume s := measure_mono hs_lo
    have hle2 : volume s ≤ volume (Set.Icc a b) := measure_mono hs_hi
    rw [unitInterval.volume_Ioo] at hle1
    rw [unitInterval.volume_Icc] at hle2
    have hvol_eq : volume s = ENNReal.ofReal ((b : ℝ) - a) := le_antisymm hle2 hle1
    have hba : (0 : ℝ) ≤ (b : ℝ) - a := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab)
    rw [measureReal_def, hvol_eq, ENNReal.toReal_ofReal hba]
  rw [hvol]
  exact (Q.abs_sub_left a b y).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))])

/-- Symmetric `1`-Lipschitz strip bound `|μ (Set.Iic x ×ˢ t)| ≤ volume.real t`. -/
theorem abs_Iic_prod_apply_le (hμ : Q.InducesMeasure μ) (x : unitInterval)
    {c d : unitInterval} (hcd : c ≤ d) {t : Set unitInterval}
    (ht_lo : Set.Ioo c d ⊆ t) (ht_hi : t ⊆ Set.Icc c d) :
    |μ (Set.Iic x ×ˢ t)| ≤ volume.real t := by
  have hpre : Prod.swap ⁻¹' (t ×ˢ Set.Iic x) = Set.Iic x ×ˢ t := by ext ⟨u, v⟩; simp
  rw [← hpre, ← (μ.map_apply measurable_swap _)]
  · exact hμ.map_swap.abs_apply_prod_Iic_le hcd ht_lo ht_hi x
  · have ht_eq : t = Set.Ioo c d ∪ (t ∩ {c, d}) := by
      ext y; constructor
      · intro hy
        rcases eq_or_lt_of_le (ht_hi hy).1 with rfl | hcy
        · exact Or.inr ⟨hy, Or.inl rfl⟩
        · rcases eq_or_lt_of_le (ht_hi hy).2 with rfl | hyd
          · exact Or.inr ⟨hy, Or.inr rfl⟩
          · exact Or.inl ⟨hcy, hyd⟩
      · rintro (h | ⟨hy, _⟩) <;> [exact ht_lo h; exact hy]
    have ht_meas : MeasurableSet t := ht_eq ▸ measurableSet_Ioo.union
      ((Set.Finite.subset (Set.toFinite ({c, d} : Set unitInterval))
        Set.inter_subset_right).measurableSet)
    exact ht_meas.prod measurableSet_Iic

/-- Any induced signed measure is doubly stochastic: first marginal equals `volume`. -/
theorem apply_prod_univ (hμ : Q.InducesMeasure μ) {s : Set unitInterval}
    (hs : MeasurableSet s) : μ (s ×ˢ Set.univ) = volume.real s := by
  classical
  let ν : SignedMeasure unitInterval :=
    { measureOf' := fun A ↦ if MeasurableSet A then μ (A ×ˢ Set.univ) else 0
      empty' := by simp
      not_measurable' := fun A hA ↦ by simp only [hA, ite_false]
      m_iUnion' := fun f hf hdisj ↦ by
        have hum : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
        simp only [hum, hf, ite_true, Set.iUnion_prod_const]
        exact μ.m_iUnion (fun i ↦ (hf i).prod MeasurableSet.univ)
          (fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨hi, _⟩ ⟨hj, _⟩ ↦
            Set.disjoint_left.mp (hdisj hij) hi hj) }
  have hν_eq : ν = (volume : Measure unitInterval).toSignedMeasure := by
    have hI : (inferInstance : MeasurableSpace unitInterval) =
        MeasurableSpace.generateFrom (Set.range Set.Iic) :=
      (BorelSpace.measurable_eq (α := unitInterval)).trans (borel_eq_generateFrom_Iic unitInterval)
    refine VectorMeasure.ext_of_generateFrom (Set.range Set.Iic) ?_ hI ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have huniv : (Set.univ : Set unitInterval) = Set.Iic 1 := by
        ext y; simp [unitInterval.le_one']
      change (if MeasurableSet (Set.Iic u) then μ (Set.Iic u ×ˢ Set.univ) else 0) =
        (volume : Measure unitInterval).toSignedMeasure (Set.Iic u)
      simp only [measurableSet_Iic, ite_true, huniv, hμ u 1, Q.one_right u,
        Measure.toSignedMeasure_apply_measurable, measureReal_def,
        unitInterval.volume_Iic, ENNReal.toReal_ofReal (unitInterval.nonneg u)]
    · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ _
      exact ⟨min u₁ u₂, by ext x; simp [le_min_iff]⟩
    · change (if MeasurableSet (Set.univ : Set unitInterval) then μ (Set.univ ×ˢ Set.univ) else 0) =
        (volume : Measure unitInterval).toSignedMeasure Set.univ
      simp only [MeasurableSet.univ, ite_true, Set.univ_prod_univ, hμ.univ_eq_one,
        Measure.toSignedMeasure_apply_measurable, measureReal_def,
        measure_univ, ENNReal.toReal_one]
  have hval := congrArg (fun ρ : SignedMeasure unitInterval ↦ ρ s) hν_eq
  change (if MeasurableSet s then μ (s ×ˢ Set.univ) else 0) =
    (volume : Measure unitInterval).toSignedMeasure s at hval
  simpa only [hs, ite_true, Measure.toSignedMeasure_apply_measurable hs] using hval

/-- Any induced signed measure is doubly stochastic: second marginal equals `volume`. -/
theorem apply_univ_prod (hμ : Q.InducesMeasure μ) {t : Set unitInterval}
    (ht : MeasurableSet t) : μ (Set.univ ×ˢ t) = volume.real t := by
  have hpre : Prod.swap ⁻¹' (t ×ˢ (Set.univ : Set unitInterval)) = Set.univ ×ˢ t := by
    ext ⟨u, v⟩; simp
  rw [← hpre, ← μ.map_apply measurable_swap (ht.prod MeasurableSet.univ)]
  exact hμ.map_swap.apply_prod_univ ht

/-- `μ⁺([0, 1]²) - μ⁻([0, 1]²) = 1`. -/
theorem posPart_univ_sub_negPart_univ (hμ : Q.InducesMeasure μ) :
    μ.toJordanDecomposition.posPart.real Set.univ -
      μ.toJordanDecomposition.negPart.real Set.univ = 1 := by
  rw [← μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, hμ.univ_eq_one]

/-- Every induced signed measure has positive Jordan mass `μ⁺([0, 1]²) ≥ 1`. -/
theorem one_le_posPart_univ (hμ : Q.InducesMeasure μ) :
    1 ≤ μ.toJordanDecomposition.posPart.real Set.univ := by
  have hsub := hμ.posPart_univ_sub_negPart_univ
  linarith [measureReal_nonneg (μ := μ.toJordanDecomposition.negPart) (s := Set.univ)]

/-- Every induced signed measure has strictly positive Jordan mass `0 < μ⁺([0, 1]²)`. -/
theorem posPart_univ_pos (hμ : Q.InducesMeasure μ) :
    0 < μ.toJordanDecomposition.posPart.real Set.univ :=
  zero_lt_one.trans_le hμ.one_le_posPart_univ

end InducesMeasure

/-- Non-tautology witness: no bivariate quasi-copula induces the zero signed measure. -/
theorem not_inducesMeasure_zero (Q : QuasiCopula) : ¬ Q.InducesMeasure 0 := fun h ↦ by
  have h1 := h 1 1
  simp at h1

end QuasiCopula

end PaperLib.ProbabilityTheory
