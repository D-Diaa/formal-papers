module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.Basic
public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian Density, Gaussian Perimeter, Unconditional Symmetry, and Isoperimetric Conjecture

This module develops the geometric measure theory infrastructure for standard Gaussian space:

1. **Gaussian density and standard Gaussian measure** (`MeasureTheory.gaussianDensity`,
   `MeasureTheory.stdGaussian_eq_weightedMeasure_gaussianDensity`): positivity, evenness,
   linear-isometry invariance, smoothness (`C^∞`), mutual absolute continuity with Lebesgue volume,
   and representation of `ProbabilityTheory.stdGaussian E` as a
   `PaperLib.Geometry.MeasureTheory.weightedMeasure`.
2. **Gaussian perimeter** (`MeasureTheory.gaussianPerimeter`): definitional API, empty/univ/
   complement rules, a.e. congruence, domain monotonicity, directed inner continuity, linear
   isometry invariance, lower semicontinuity, and distributional supremum characterization.
3. **Coordinate reflections and symmetry predicates** (`MeasureTheory.coordReflection`,
   `MeasureTheory.IsAECentrallySymmetric`, `MeasureTheory.IsAEUnconditionalWRT`,
   `MeasureTheory.IsAEUnconditional`): reflection across coordinate hyperplanes, a.e. central
   symmetry, a.e. unconditionality, and the implication from unconditionality to central symmetry.
4. **Round cylinders and open conjectures / hypotheses** (`MeasureTheory.roundCylinder`,
   `MeasureTheory.SymmetricGaussianIsoperimetricConjecture`,
   `MeasureTheory.BCJPlanarUnconditionalMinimizerHypothesis`): round cylinders `(ball 0 r) × ℝⁿ⁻ᵏ`
   with finiteness of Gaussian perimeter, the symmetric Gaussian isoperimetric conjecture (Barthe;
   Heilman), and the planar unconditional minimizer classification hypothesis (Barchiesi–Cagnetti–
   Julin).

## Main declarations

- `MeasureTheory.gaussianDensity`, `MeasureTheory.stdGaussian_eq_weightedMeasure_gaussianDensity`
- `MeasureTheory.gaussianPerimeter`, `MeasureTheory.gaussianPerimeter_linearIsometryEquiv_preimage`
- `MeasureTheory.coordReflection`, `MeasureTheory.IsAECentrallySymmetric`
- `MeasureTheory.IsAEUnconditionalWRT`, `MeasureTheory.IsAEUnconditional`
- `MeasureTheory.roundCylinder`, `MeasureTheory.gaussianPerimeter_roundCylinder_lt_top`
- `MeasureTheory.SymmetricGaussianIsoperimetricConjecture`
- `MeasureTheory.BCJPlanarUnconditionalMinimizerHypothesis`
-/

@[expose] public section

noncomputable section

open Set Filter Metric Module ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff ContDiff

namespace MeasureTheory

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Gaussian Density and Standard Gaussian Measure -/

section GaussianDensity

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The standard Gaussian density `(2π)^(-dim(E)/2) exp(-‖x‖² / 2)` on a finite-dimensional real
inner-product space `E`. -/
def gaussianDensity (x : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2)

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `MeasureTheory.gaussianDensity`. -/
theorem gaussianDensity_def :
    gaussianDensity E =
      fun x : E ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Evaluation formula for `MeasureTheory.gaussianDensity`. -/
@[simp, grind =]
theorem gaussianDensity_apply (x : E) :
    gaussianDensity E x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2) :=
  rfl

variable {E}

omit [FiniteDimensional ℝ E] in
/-- `MeasureTheory.gaussianDensity` is strictly positive everywhere. -/
theorem gaussianDensity_pos (x : E) : 0 < gaussianDensity E x := by
  rw [gaussianDensity_apply]
  positivity

omit [FiniteDimensional ℝ E] in
/-- `MeasureTheory.gaussianDensity` is an even function. -/
theorem gaussianDensity_neg (x : E) : gaussianDensity E (-x) = gaussianDensity E x := by
  simp [gaussianDensity_apply]

omit [FiniteDimensional ℝ E] in
/-- `MeasureTheory.gaussianDensity` is invariant under linear isometry equivalences. -/
theorem gaussianDensity_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    gaussianDensity F (e x) = gaussianDensity E x := by
  rw [gaussianDensity_apply, gaussianDensity_apply, e.toLinearEquiv.finrank_eq, e.norm_map]

variable (E)

omit [FiniteDimensional ℝ E] in
/-- `MeasureTheory.gaussianDensity` is smooth (`C^∞`). -/
theorem contDiff_gaussianDensity : ContDiff ℝ ∞ (gaussianDensity E) := by
  rw [gaussianDensity_def]
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2))

omit [FiniteDimensional ℝ E] in
/-- `MeasureTheory.gaussianDensity` is continuous. -/
theorem continuous_gaussianDensity : Continuous (gaussianDensity E) :=
  (contDiff_gaussianDensity E).continuous

end GaussianDensity

section StdGaussianMeasure

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma pi_gaussianReal_eq_withDensity (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ ∏ i : Fin n, gaussianPDF 0 1 (x i)) := by
  have hmeas_prod : Measurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDF 0 1 (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind_eq (x : Fin n → ℝ) :
      (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, gaussianPDF 0 1 (y i)) x =
        ENNReal.ofReal
          ((Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, gaussianPDFReal 0 1 (y i)) x) := by
    by_cases hx : x ∈ Set.univ.pi s
    · simp [indicator_of_mem hx, gaussianPDF_def,
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i))]
    · simp [hx]
  have hprod_ind (x : Fin n → ℝ) :
      (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, gaussianPDFReal 0 1 (y i)) x =
        ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦
        (indicator_of_mem (hx i (mem_univ i)) (gaussianPDFReal 0 1)).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.mp (by simpa [mem_univ_pi] using hx)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  let g : Fin n → ℝ → ℝ := fun i y ↦ (s i).indicator (gaussianPDFReal 0 1) y
  have hint_ind : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i (x i)) volume := by
    change Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i (x i))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
    exact Integrable.fin_nat_prod (E := fun _ : Fin n ↦ ℝ)
      (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
      fun i ↦ (integrable_gaussianPDFReal 0 1).indicator (hs i)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind_eq, hprod_ind]
  change (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, g i (x i))) =
    ∏ i : Fin n, gaussianReal 0 1 (s i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ind
    (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ by
      dsimp only [g]; by_cases hi : x i ∈ s i <;> simp [hi, gaussianPDFReal_nonneg]),
    integral_fin_nat_prod_volume_eq_prod g,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun y ↦ by
      dsimp only [g]; by_cases hi : y ∈ s i <;> simp [hi, gaussianPDFReal_nonneg]]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hs i), gaussianReal_apply_eq_integral _ one_ne_zero]

/-- The standard Gaussian measure on `E` equals `PaperLib.Geometry.MeasureTheory.weightedMeasure`
with density `ENNReal.ofReal ∘ gaussianDensity E`. -/
theorem stdGaussian_eq_weightedMeasure_gaussianDensity :
    ProbabilityTheory.stdGaussian E =
      weightedMeasure (fun x ↦ ENNReal.ofReal (gaussianDensity E x)) := by
  let n := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin n → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans b.repr.symm.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin n))
  have hmap_eq : (fun x : Fin n → ℝ ↦ ∑ i, x i • b i) = ⇑e := by
    ext x
    change ∑ i, x i • b i = b.repr.symm (WithLp.toLp 2 x)
    apply b.repr.injective
    rw [b.repr.apply_symm_apply]
    ext i
    simp [map_sum, map_smul, b.repr_self, Pi.single_apply]
  have hpi_norm (y : E) :
      ∏ i : Fin n, gaussianPDF 0 1 ((e.symm y) i) = ENNReal.ofReal (gaussianDensity E y) := by
    have hprod_nonneg : ∀ i : Fin n, 0 ≤ gaussianPDFReal 0 1 ((e.symm y) i) :=
      fun i ↦ gaussianPDFReal_nonneg 0 1 _
    simp_rw [gaussianPDF_def]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hprod_nonneg i]
    congr 1
    simp_rw [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hpow : (√(2 * Real.pi))⁻¹ ^ n = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast,
        ← Real.rpow_mul h2pi.le]
      congr 1
      ring
    have hsum : (∑ i : Fin n, -((e.symm y i) ^ 2) / 2) = -(‖y‖ ^ 2) / 2 := by
      have hnorm : ∑ i : Fin n, (e.symm y i) ^ 2 = ‖y‖ ^ 2 := by
        have hrepr : ‖b.repr y‖ ^ 2 = ‖y‖ ^ 2 := by rw [b.repr.norm_map]
        rw [EuclideanSpace.real_norm_sq_eq] at hrepr
        exact hrepr
      have hneg_div : (∑ i : Fin n, -((e.symm y i) ^ 2) / 2) =
          -(∑ i : Fin n, (e.symm y i) ^ 2) / 2 := by
        simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [hneg_div, hnorm]
    rw [hpow, hsum, gaussianDensity_apply]
  ext s hs
  rw [ProbabilityTheory.stdGaussian, hmap_eq, e.map_apply s, pi_gaussianReal_eq_withDensity n,
    withDensity_apply _ (e.measurableSet_preimage.mpr hs), weightedMeasure_apply _ hs]
  have h1 : ∫⁻ x in e ⁻¹' s, ∏ i : Fin n, gaussianPDF 0 1 (x i) =
      ∫⁻ y in s, ∏ i : Fin n, gaussianPDF 0 1 ((e.symm y) i) := by
    have hmp := he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun y : E ↦ ∏ i : Fin n, gaussianPDF 0 1 ((e.symm y) i)) s
    simpa [e.symm_apply_apply] using hmp
  rw [h1]
  exact setLIntegral_congr_fun hs fun y _ ↦ hpi_norm y

variable {E}

/-- `ProbabilityTheory.stdGaussian E` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem stdGaussian_absolutelyContinuous_volume :
    ProbabilityTheory.stdGaussian E ≪ (volume : Measure E) := by
  rw [stdGaussian_eq_weightedMeasure_gaussianDensity, weightedMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue `volume` is absolutely continuous with respect to `ProbabilityTheory.stdGaussian E`. -/
theorem volume_absolutelyContinuous_stdGaussian :
    (volume : Measure E) ≪ ProbabilityTheory.stdGaussian E := by
  rw [stdGaussian_eq_weightedMeasure_gaussianDensity, weightedMeasure_def]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (continuous_gaussianDensity E).measurable.ennreal_ofReal.aemeasurable
  · exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (gaussianDensity_pos x)).ne'

/-- Almost-everywhere equality with respect to `ProbabilityTheory.stdGaussian E` is equivalent to
almost-everywhere equality with respect to Lebesgue `volume`. -/
theorem stdGaussian_ae_iff_volume_ae {α : Type*} {p q : E → α} :
    p =ᵐ[ProbabilityTheory.stdGaussian E] q ↔ p =ᵐ[volume] q :=
  ⟨fun h ↦ volume_absolutelyContinuous_stdGaussian.ae_eq h,
    fun h ↦ stdGaussian_absolutelyContinuous_volume.ae_eq h⟩

/-- Restricted `ProbabilityTheory.stdGaussian E` and restricted Lebesgue `volume` yield identical
almost-everywhere equality of predicates. -/
theorem stdGaussian_restrict_ae_iff_volume_restrict_ae {α : Type*} (Ω : Opens E) {p q : E → α} :
    p =ᵐ[(ProbabilityTheory.stdGaussian E).restrict Ω] q ↔ p =ᵐ[volume.restrict Ω] q :=
  ⟨fun h ↦ (volume_absolutelyContinuous_stdGaussian.restrict _).ae_eq h,
    fun h ↦ (stdGaussian_absolutelyContinuous_volume.restrict _).ae_eq h⟩

/-- Null-measurability with respect to `ProbabilityTheory.stdGaussian E` is equivalent to
null-measurability with respect to Lebesgue `volume`. -/
theorem nullMeasurableSet_stdGaussian_iff_volume {s : Set E} :
    NullMeasurableSet s (ProbabilityTheory.stdGaussian E) ↔ NullMeasurableSet s volume :=
  ⟨fun h ↦ h.mono_ac volume_absolutelyContinuous_stdGaussian,
    fun h ↦ h.mono_ac stdGaussian_absolutelyContinuous_volume⟩

/-- Any linear isometry equivalence preserves `ProbabilityTheory.stdGaussian` on arbitrary sets. -/
theorem stdGaussian_linearIsometryEquiv_preimage {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : Set F) :
    ProbabilityTheory.stdGaussian E (e ⁻¹' s) = ProbabilityTheory.stdGaussian F s := by
  change ProbabilityTheory.stdGaussian E (e.toHomeomorph.toMeasurableEquiv ⁻¹' s) =
    ProbabilityTheory.stdGaussian F s
  rw [← e.toHomeomorph.toMeasurableEquiv.map_apply s]
  change (ProbabilityTheory.stdGaussian E).map e s = ProbabilityTheory.stdGaussian F s
  rw [ProbabilityTheory.stdGaussian_map e]

/-- `ProbabilityTheory.stdGaussian` is measure-preserving under linear isometry equivalences. -/
theorem measurePreserving_linearIsometryEquiv_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving e (ProbabilityTheory.stdGaussian E) (ProbabilityTheory.stdGaussian F) :=
  ⟨e.continuous.measurable, ProbabilityTheory.stdGaussian_map e⟩

/-- `ProbabilityTheory.stdGaussian E` is invariant under central inversion `x ↦ -x`. -/
theorem stdGaussian_neg_preimage (s : Set E) :
    ProbabilityTheory.stdGaussian E ((fun x : E ↦ -x) ⁻¹' s) = ProbabilityTheory.stdGaussian E s :=
  stdGaussian_linearIsometryEquiv_preimage (LinearIsometryEquiv.neg ℝ) s

end StdGaussianMeasure

/-! ### 2. Gaussian Perimeter -/

section GaussianPerimeter

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Gaussian perimeter** of `s ⊆ E` in an open set `Ω ⊆ E`, defined as the
`PaperLib.Geometry.MeasureTheory.weightedPerimeter` with respect to
`MeasureTheory.gaussianDensity E`. -/
def gaussianPerimeter (Ω : Opens E) (s : Set E) : ℝ≥0∞ :=
  weightedPerimeter (fun x ↦ ENNReal.ofReal (gaussianDensity E x)) Ω s

/-- Definitional unfolding of `MeasureTheory.gaussianPerimeter`. -/
theorem gaussianPerimeter_def (Ω : Opens E) (s : Set E) :
    gaussianPerimeter E Ω s =
      weightedPerimeter (fun x ↦ ENNReal.ofReal (gaussianDensity E x)) Ω s :=
  rfl

variable {E}

/-- The empty set has zero Gaussian perimeter. -/
@[simp]
theorem gaussianPerimeter_empty (Ω : Opens E) : gaussianPerimeter E Ω ∅ = 0 :=
  weightedPerimeter_empty _ _

/-- The whole space has zero Gaussian perimeter. -/
@[simp]
theorem gaussianPerimeter_univ (Ω : Opens E) : gaussianPerimeter E Ω univ = 0 :=
  weightedPerimeter_univ _ _

/-- Complements have identical Gaussian perimeter. -/
@[simp]
theorem gaussianPerimeter_compl (Ω : Opens E) (s : Set E) :
    gaussianPerimeter E Ω sᶜ = gaussianPerimeter E Ω s :=
  weightedPerimeter_compl _ _ _

/-- Modifying `s` on a `(ProbabilityTheory.stdGaussian E).restrict Ω`-null set preserves
`MeasureTheory.gaussianPerimeter`. -/
theorem gaussianPerimeter_congr_ae {Ω : Opens E} {s t : Set E}
    (hst : s =ᵐ[(ProbabilityTheory.stdGaussian E).restrict Ω] t) :
    gaussianPerimeter E Ω s = gaussianPerimeter E Ω t :=
  weightedPerimeter_congr_ae <| Filter.eventuallyEqSet_iff'.mpr <|
    (stdGaussian_restrict_ae_iff_volume_restrict_ae Ω).mp (Filter.eventuallyEqSet_iff'.mp hst)

/-- Modifying `s` on a `ProbabilityTheory.stdGaussian E`-null set preserves
`MeasureTheory.gaussianPerimeter`. -/
theorem gaussianPerimeter_congr_ae_stdGaussian {Ω : Opens E} {s t : Set E}
    (hst : s =ᵐ[ProbabilityTheory.stdGaussian E] t) :
    gaussianPerimeter E Ω s = gaussianPerimeter E Ω t :=
  gaussianPerimeter_congr_ae (ae_restrict_of_ae hst)

/-- Domain monotonicity of `MeasureTheory.gaussianPerimeter`. -/
theorem gaussianPerimeter_mono {Ω' Ω : Opens E} (h : Ω' ≤ Ω) (s : Set E) :
    gaussianPerimeter E Ω' s ≤ gaussianPerimeter E Ω s :=
  weightedPerimeter_mono h s

/-- Distributional supremum characterization of `MeasureTheory.gaussianPerimeter`. -/
theorem gaussianPerimeter_eq_iSup_div {Ω : Opens E} {s : Set E}
    (hsm : NullMeasurableSet (s ∩ Ω) (ProbabilityTheory.stdGaussian E)) :
    gaussianPerimeter E Ω s =
      ⨆ (X : E → E) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : tsupport X ⊆ Ω)
        (_ : ∀ x, ‖X x‖ ≤ 1),
        ENNReal.ofReal
          (∫ x in s,
            LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ gaussianDensity E y • X y) x : E →ₗ[ℝ] E)) :=
  weightedPerimeter_eq_iSup_div_of_contDiffOn
    ((contDiff_gaussianDensity E).contDiffOn.of_le (by simp))
    (fun x _ ↦ gaussianDensity_pos x) (nullMeasurableSet_stdGaussian_iff_volume.mp hsm)

/-- Inner continuity of `MeasureTheory.gaussianPerimeter` in directed open exhaustions. -/
theorem gaussianPerimeter_iSup {ι : Type*} {Ω : ι → Opens E} (hΩ : Directed (· ≤ ·) Ω)
    (s : Set E) :
    gaussianPerimeter E (⨆ i, Ω i) s = ⨆ i, gaussianPerimeter E (Ω i) s := by
  by_cases hnm : ∀ i, NullMeasurableSet (s ∩ (Ω i : Set E)) (ProbabilityTheory.stdGaussian E)
  · have hnm_sup :
        NullMeasurableSet (s ∩ (⨆ i, Ω i : Opens E)) (ProbabilityTheory.stdGaussian E) := by
      rcases TopologicalSpace.isOpen_iUnion_countable (fun i ↦ (Ω i : Set E))
        (fun i ↦ (Ω i).isOpen) with ⟨T, hTc, hTu⟩
      have hcoe : ((⨆ i, Ω i : Opens E) : Set E) = ⋃ i ∈ T, (Ω i : Set E) := by
        simpa [Opens.coe_iSup] using hTu.symm
      rw [hcoe, inter_iUnion₂]
      exact NullMeasurableSet.biUnion hTc fun i _ ↦ hnm i
    rw [gaussianPerimeter_eq_iSup_div hnm_sup]
    simp_rw [fun i ↦ gaussianPerimeter_eq_iSup_div (hnm i)]
    refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
    · refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hcX ↦ iSup_le fun hsupp ↦
        iSup_le fun hnorm ↦ ?_
      rcases isEmpty_or_nonempty ι with hι | hι
      · have hbot : (⨆ i, Ω i : Opens E) = ⊥ := iSup_of_empty _
        have hts : tsupport X = ∅ := subset_empty_iff.mp (by simpa [hbot] using hsupp)
        have hX0 : X = 0 := by
          ext x
          by_contra hx
          have hmem : x ∈ tsupport X := subset_tsupport X (Function.mem_support.mpr hx)
          simp [hts] at hmem
        simp [hX0]
      · have hcov : tsupport X ⊆ ⋃ i, (Ω i : Set E) := by
          simpa [Opens.coe_iSup] using hsupp
        obtain ⟨i, hi⟩ := hcX.isCompact.elim_directed_cover (fun i ↦ (Ω i : Set E))
          (fun i ↦ (Ω i).isOpen) hcov (hΩ.mono_comp _ fun _ _ h ↦ h)
        exact le_iSup_of_le i <| le_iSup_of_le X <| le_iSup_of_le hX <|
          le_iSup_of_le hcX <| le_iSup_of_le hi <| le_iSup_of_le hnorm le_rfl
    · exact iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hcX ↦ iSup_le fun hsupp ↦
        iSup_le fun hnorm ↦
          le_iSup_of_le X <| le_iSup_of_le hX <| le_iSup_of_le hcX <|
            le_iSup_of_le (hsupp.trans (le_iSup Ω i)) <| le_iSup_of_le hnorm le_rfl
  · push Not at hnm
    obtain ⟨i, hi⟩ := hnm
    have hi_vol : ¬ NullMeasurableSet (s ∩ (Ω i : Set E)) volume :=
      fun h ↦ hi (nullMeasurableSet_stdGaussian_iff_volume.mpr h)
    have hnot : ¬ HasLocallyFinitePerimeterOn volume (Ω i) s :=
      fun h ↦ hi_vol h.nullMeasurableSet_inter
    have htop_i : gaussianPerimeter E (Ω i) s = ⊤ :=
      weightedPerimeter_of_not_hasLocallyFinitePerimeterOn hnot
    have htop_sup : gaussianPerimeter E (⨆ j, Ω j) s = ⊤ :=
      top_unique (htop_i ▸ gaussianPerimeter_mono (le_iSup Ω i) s)
    rw [htop_sup, eq_comm, eq_top_iff]
    exact htop_i ▸ le_iSup (fun j ↦ gaussianPerimeter E (Ω j) s) i

private lemma transport_div_gaussianDensity {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B]
    (f : A ≃ₗᵢ[ℝ] B) (U : Opens B) (t : Set B)
    (X : A → A) (hX : ContDiff ℝ 1 X) (hcX : HasCompactSupport X)
    (hsuppX : tsupport X ⊆ Opens.comap (f : C(A, B)) U) (hnormX : ∀ x, ‖X x‖ ≤ 1) :
    ∃ (Y : B → B) (_ : ContDiff ℝ 1 Y) (_ : HasCompactSupport Y) (_ : tsupport Y ⊆ U)
      (_ : ∀ y, ‖Y y‖ ≤ 1),
      ∫ x in f ⁻¹' t,
        LinearMap.trace ℝ A (fderiv ℝ (fun z ↦ gaussianDensity A z • X z) x : A →ₗ[ℝ] A) =
      ∫ y in t,
        LinearMap.trace ℝ B (fderiv ℝ (fun w ↦ gaussianDensity B w • Y w) y : B →ₗ[ℝ] B) := by
  let Y : B → B := fun y ↦ f (X (f.symm y))
  have hY : ContDiff ℝ 1 Y :=
    f.toContinuousLinearEquiv.contDiff.comp (hX.comp f.symm.toContinuousLinearEquiv.contDiff)
  have hcY : HasCompactSupport Y := by
    refine HasCompactSupport.of_support_subset_isCompact (hcX.isCompact.image f.continuous) ?_
    intro y hy
    have hne : X (f.symm y) ≠ 0 := fun h0 ↦ hy (by simp [Y, h0])
    exact ⟨f.symm y, subset_tsupport X (Function.mem_support.mpr hne), f.apply_symm_apply y⟩
  have hsuppY : tsupport Y ⊆ U := by
    have hsub : tsupport Y ⊆ f '' tsupport X := by
      refine closure_minimal (fun y hy ↦ ?_) (hcX.isCompact.image f.continuous).isClosed
      have hne : X (f.symm y) ≠ 0 := fun h0 ↦ hy (by simp [Y, h0])
      exact ⟨f.symm y, subset_tsupport X (Function.mem_support.mpr hne), f.apply_symm_apply y⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsub hy
    exact Opens.mem_comap.mp (hsuppX hx)
  have hnormY (y : B) : ‖Y y‖ ≤ 1 := by simpa [Y, f.norm_map] using hnormX (f.symm y)
  refine ⟨Y, hY, hcY, hsuppY, hnormY, ?_⟩
  let Φ : A → A := fun z ↦ gaussianDensity A z • X z
  let Ψ : B → B := fun w ↦ gaussianDensity B w • Y w
  have hΨ_diff : ContDiff ℝ 1 Ψ :=
    ((contDiff_gaussianDensity B).of_le (by simp)).smul hY
  have hconj (x : A) : Φ x = f.symm (Ψ (f x)) := by
    dsimp only [Φ, Ψ, Y]
    rw [← gaussianDensity_linearIsometryEquiv f x, f.symm_apply_apply, map_smul,
      f.symm_apply_apply]
  have hfderiv (x : A) :
      (fderiv ℝ Φ x : A →ₗ[ℝ] A) =
        f.symm.toLinearEquiv.conj (fderiv ℝ Ψ (f x) : B →ₗ[ℝ] B) := by
    have hd : HasFDerivAt Φ
        (f.symm.toContinuousLinearMap ∘L fderiv ℝ Ψ (f x) ∘L f.toContinuousLinearMap) x := by
      have h1 := (hΨ_diff.differentiable (by simp) (f x)).hasFDerivAt.comp x
        f.toContinuousLinearMap.hasFDerivAt
      have h2 := f.symm.toContinuousLinearMap.hasFDerivAt.comp x h1
      exact h2.congr_of_eventuallyEq (Eventually.of_forall hconj)
    ext v
    rw [hd.fderiv]
    rfl
  have htr (x : A) :
      LinearMap.trace ℝ A (fderiv ℝ Φ x : A →ₗ[ℝ] A) =
        LinearMap.trace ℝ B (fderiv ℝ Ψ (f x) : B →ₗ[ℝ] B) := by
    rw [hfderiv x, LinearMap.trace_conj']
  change ∫ x in f ⁻¹' t, LinearMap.trace ℝ A (fderiv ℝ Φ x : A →ₗ[ℝ] A) =
    ∫ y in t, LinearMap.trace ℝ B (fderiv ℝ Ψ y : B →ₗ[ℝ] B)
  simp_rw [htr]
  exact f.measurePreserving.setIntegral_preimage_emb f.toHomeomorph.measurableEmbedding
    (fun y : B ↦ LinearMap.trace ℝ B (fderiv ℝ Ψ y : B →ₗ[ℝ] B)) t

/-- Pullback invariance of `MeasureTheory.gaussianPerimeter` along linear isometry equivalences
on arbitrary open sets. -/
theorem gaussianPerimeter_linearIsometryEquiv_comap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (Ω : Opens F) (s : Set F) :
    gaussianPerimeter E (Opens.comap (e : C(E, F)) Ω) (e ⁻¹' s) = gaussianPerimeter F Ω s := by
  let V : Opens E := Opens.comap (e : C(E, F)) Ω
  have hpre_inter : (e ⁻¹' s) ∩ (V : Set E) = e ⁻¹' (s ∩ (Ω : Set F)) := by
    ext x; simp [V]
  have hnm_iff :
      NullMeasurableSet ((e ⁻¹' s) ∩ (V : Set E)) (ProbabilityTheory.stdGaussian E) ↔
        NullMeasurableSet (s ∩ (Ω : Set F)) (ProbabilityTheory.stdGaussian F) := by
    rw [hpre_inter]
    exact ⟨fun h ↦ by
        rw [← e.image_preimage (s ∩ (Ω : Set F))]
        have h' : NullMeasurableSet (e.symm ⁻¹' (e ⁻¹' (s ∩ (Ω : Set F))))
            (ProbabilityTheory.stdGaussian F) :=
          h.preimage
            (measurePreserving_linearIsometryEquiv_stdGaussian e.symm).quasiMeasurePreserving
        rwa [← e.image_eq_preimage_symm] at h',
      fun h ↦ h.preimage
        (measurePreserving_linearIsometryEquiv_stdGaussian e).quasiMeasurePreserving⟩
  by_cases hnm : NullMeasurableSet (s ∩ (Ω : Set F)) (ProbabilityTheory.stdGaussian F)
  · have hnmV : NullMeasurableSet ((e ⁻¹' s) ∩ (V : Set E)) (ProbabilityTheory.stdGaussian E) :=
      hnm_iff.mpr hnm
    rw [gaussianPerimeter_eq_iSup_div hnmV, gaussianPerimeter_eq_iSup_div hnm]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hcX ↦ iSup_le fun hsuppX ↦
        iSup_le fun hnormX ↦ ?_
      obtain ⟨Y, hY, hcY, hsuppY, hnormY, heq⟩ :=
        transport_div_gaussianDensity e Ω s X hX hcX hsuppX hnormX
      rw [heq]
      exact le_iSup_of_le Y <| le_iSup_of_le hY <| le_iSup_of_le hcY <|
        le_iSup_of_le hsuppY <| le_iSup_of_le hnormY le_rfl
    · refine iSup_le fun Y ↦ iSup_le fun hY ↦ iSup_le fun hcY ↦ iSup_le fun hsuppY ↦
        iSup_le fun hnormY ↦ ?_
      have hsuppY' : tsupport Y ⊆ Opens.comap (e.symm : C(F, E)) V := by
        intro y hy
        simpa [V] using hsuppY hy
      obtain ⟨X, hX, hcX, hsuppX, hnormX, heq⟩ :=
        transport_div_gaussianDensity e.symm V (e ⁻¹' s) Y hY hcY hsuppY' hnormY
      have heq_set : e.symm ⁻¹' (e ⁻¹' s) = s := by ext y; simp
      rw [heq_set] at heq
      rw [heq]
      exact le_iSup_of_le X <| le_iSup_of_le hX <| le_iSup_of_le hcX <|
        le_iSup_of_le hsuppX <| le_iSup_of_le hnormX le_rfl
  · have hnmV : ¬ NullMeasurableSet ((e ⁻¹' s) ∩ (V : Set E)) (ProbabilityTheory.stdGaussian E) :=
      fun h ↦ hnm (hnm_iff.mp h)
    have h1 : ¬ HasLocallyFinitePerimeterOn volume V (e ⁻¹' s) := fun h ↦
      hnmV (nullMeasurableSet_stdGaussian_iff_volume.mpr h.nullMeasurableSet_inter)
    have h2 : ¬ HasLocallyFinitePerimeterOn volume Ω s := fun h ↦
      hnm (nullMeasurableSet_stdGaussian_iff_volume.mpr h.nullMeasurableSet_inter)
    rw [gaussianPerimeter_def, weightedPerimeter_of_not_hasLocallyFinitePerimeterOn h1,
      gaussianPerimeter_def, weightedPerimeter_of_not_hasLocallyFinitePerimeterOn h2]

/-- Preimage invariance of `MeasureTheory.gaussianPerimeter` on the whole space under linear
isometry equivalences. -/
theorem gaussianPerimeter_linearIsometryEquiv_preimage {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : Set F) :
    gaussianPerimeter E ⊤ (e ⁻¹' s) = gaussianPerimeter F ⊤ s := by
  simpa using gaussianPerimeter_linearIsometryEquiv_comap e ⊤ s

/-- Image invariance of `MeasureTheory.gaussianPerimeter` on the whole space under linear isometry
equivalences. -/
theorem gaussianPerimeter_linearIsometryEquiv_image {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : Set E) :
    gaussianPerimeter F ⊤ (e '' s) = gaussianPerimeter E ⊤ s := by
  rw [e.image_eq_preimage_symm]
  exact gaussianPerimeter_linearIsometryEquiv_preimage e.symm s

/-- Lower semicontinuity of `MeasureTheory.gaussianPerimeter` under local convergence in Gaussian
measure on compact subsets of `Ω`. -/
theorem gaussianPerimeter_le_liminf {ι : Type*} {l : Filter ι} {Ω : Opens E} {s : ι → Set E}
    {s₀ : Set E}
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i ∩ Ω) (ProbabilityTheory.stdGaussian E))
    (hs₀ : NullMeasurableSet (s₀ ∩ Ω) (ProbabilityTheory.stdGaussian E))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ProbabilityTheory.stdGaussian E (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ K)) l (𝓝 0)) :
    gaussianPerimeter E Ω s₀ ≤ liminf (fun i ↦ gaussianPerimeter E Ω (s i)) l := by
  refine weightedPerimeter_le_liminf
    ((contDiff_gaussianDensity E).contDiffOn.of_le (by simp))
    (fun x _ ↦ gaussianDensity_pos x)
    (hs.mono fun _ h ↦ nullMeasurableSet_stdGaussian_iff_volume.mp h)
    (nullMeasurableSet_stdGaussian_iff_volume.mp hs₀) fun K hK hKΩ ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨z₀, _, hz₀_min⟩ :=
      hK.exists_isMinOn hKne (continuous_gaussianDensity E).continuousOn
    set c : ℝ := gaussianDensity E z₀
    have hc_pos : 0 < c := gaussianDensity_pos z₀
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hbound (i : ι) :
        volume (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ K) ≤
          (ENNReal.ofReal c)⁻¹ * ProbabilityTheory.stdGaussian E (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ K) := by
      let A : Set E := ((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ K
      have hstd_ge : ENNReal.ofReal c * volume A ≤ ProbabilityTheory.stdGaussian E A := by
        rw [stdGaussian_eq_weightedMeasure_gaussianDensity, weightedMeasure_def,
          withDensity_apply']
        have hconst : ENNReal.ofReal c * volume A = ∫⁻ _ in A, ENNReal.ofReal c := by
          rw [setLIntegral_const]
        rw [hconst]
        refine lintegral_mono_ae ?_
        have hK_ae : ∀ᵐ x ∂(volume.restrict K),
            ENNReal.ofReal c ≤ ENNReal.ofReal (gaussianDensity E x) :=
          ae_restrict_of_forall_mem hK.isClosed.measurableSet fun x hx ↦
            ENNReal.ofReal_le_ofReal (hz₀_min hx)
        exact hK_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
      calc volume A = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * volume A) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal c)⁻¹ * ProbabilityTheory.stdGaussian E A :=
            mul_le_mul_right hstd_ge _
    have htend0 : Tendsto
        (fun i ↦ (ENNReal.ofReal c)⁻¹ *
          ProbabilityTheory.stdGaussian E (((s i ∩ Ω) ∆ (s₀ ∩ Ω)) ∩ K))
        l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hconv K hK hKΩ)
        (Or.inr (ENNReal.inv_ne_top.mpr hc0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 bot_le hbound
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    simpa using tendsto_const_nhds

end GaussianPerimeter

/-! ### 3. Coordinate Reflections and Symmetry Predicates -/

section CoordinateReflections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection across the hyperplane `(b i)⊥` orthogonal to the `i`-th basis vector of an
orthonormal basis `b : OrthonormalBasis (Fin n) ℝ E`. -/
def coordReflection {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) : E ≃ₗᵢ[ℝ] E where
  toFun x := x - (2 * ⟪x, b i⟫) • b i
  map_add' x y := by
    simp only [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    ring_nf
  invFun x := x - (2 * ⟪x, b i⟫) • b i
  left_inv x := by
    have hnb : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbb : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnb, one_pow]
    simp only [inner_sub_left, real_inner_smul_left, hbb, mul_one]
    module
  right_inv x := by
    have hnb : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbb : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnb, one_pow]
    simp only [inner_sub_left, real_inner_smul_left, hbb, mul_one]
    module
  norm_map' x := by
    have hnb : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbb : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnb, one_pow]
    have hsq : ‖x - (2 * ⟪x, b i⟫) • b i‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnb, mul_one, real_inner_smul_right,
        sq_abs]
      ring
    dsimp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional unfolding of `MeasureTheory.coordReflection`. -/
theorem coordReflection_def {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) :
    (coordReflection b i : E → E) = fun x ↦ x - (2 * ⟪x, b i⟫) • b i :=
  rfl

/-- Evaluation formula for `MeasureTheory.coordReflection`. -/
@[simp, grind =]
theorem coordReflection_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) (x : E) :
    coordReflection b i x = x - (2 * ⟪x, b i⟫) • b i :=
  rfl

/-- Applying `MeasureTheory.coordReflection b i` twice returns the original point. -/
theorem coordReflection_apply_self {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n)
    (x : E) :
    coordReflection b i (coordReflection b i x) = x :=
  (coordReflection b i).left_inv x

/-- Every coordinate reflection squares to the identity. -/
@[simp]
theorem coordReflection_sq {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) :
    coordReflection b i ^ 2 = 1 := by
  ext x
  rw [sq, LinearIsometryEquiv.coe_mul, Function.comp_apply, coordReflection_apply_self]
  rfl

/-- Every coordinate reflection is self-inverse. -/
@[simp]
theorem coordReflection_symm {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) :
    (coordReflection b i).symm = coordReflection b i :=
  rfl

/-- Action of `MeasureTheory.coordReflection b i` on the basis vectors of `b`. -/
theorem coordReflection_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i j : Fin n) :
    coordReflection b i (b j) = if j = i then -b i else b j := by
  rw [coordReflection_apply]
  by_cases hji : j = i
  · subst hji
    have hbb : ⟪b j, b j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    simp only [hbb, mul_one, ↓reduceIte]
    module
  · have hbj : ⟪b j, b i⟫ = 0 := b.orthonormal.2 hji
    simp [hji, hbj]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `ProbabilityTheory.stdGaussian E` is invariant under coordinate reflections. -/
theorem stdGaussian_coordReflection_preimage {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (i : Fin n) (s : Set E) :
    ProbabilityTheory.stdGaussian E ((coordReflection b i) ⁻¹' s) =
      ProbabilityTheory.stdGaussian E s :=
  stdGaussian_linearIsometryEquiv_preimage (coordReflection b i) s

/-- `MeasureTheory.gaussianPerimeter E ⊤` is invariant under coordinate reflections. -/
theorem gaussianPerimeter_coordReflection_preimage {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (i : Fin n) (s : Set E) :
    gaussianPerimeter E ⊤ ((coordReflection b i) ⁻¹' s) = gaussianPerimeter E ⊤ s :=
  gaussianPerimeter_linearIsometryEquiv_preimage (coordReflection b i) s

end CoordinateReflections

section SymmetryPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set `s ⊆ E` is **a.e. centrally symmetric** (with respect to
`ProbabilityTheory.stdGaussian E`) if `-s` and `s` agree almost everywhere under
`ProbabilityTheory.stdGaussian E`. -/
def IsAECentrallySymmetric (s : Set E) : Prop :=
  (fun x : E ↦ -x) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s

omit [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.IsAECentrallySymmetric`. -/
theorem isAECentrallySymmetric_def (s : Set E) :
    IsAECentrallySymmetric s = ((fun x : E ↦ -x) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s) :=
  rfl

omit [BorelSpace E] in
/-- Characterization of `MeasureTheory.IsAECentrallySymmetric`. -/
@[simp, grind =]
theorem isAECentrallySymmetric_iff {s : Set E} :
    IsAECentrallySymmetric s ↔ (fun x : E ↦ -x) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s :=
  Iff.rfl

omit [BorelSpace E] in
/-- Complements preserve `MeasureTheory.IsAECentrallySymmetric`. -/
theorem IsAECentrallySymmetric.compl {s : Set E} (hs : IsAECentrallySymmetric s) :
    IsAECentrallySymmetric sᶜ := by
  rw [isAECentrallySymmetric_iff] at hs ⊢
  exact hs.compl

omit [BorelSpace E] in
/-- Equivalence of `MeasureTheory.IsAECentrallySymmetric` for `s` and `sᶜ`. -/
theorem isAECentrallySymmetric_compl_iff {s : Set E} :
    IsAECentrallySymmetric sᶜ ↔ IsAECentrallySymmetric s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, IsAECentrallySymmetric.compl⟩

omit [BorelSpace E] in
/-- Exact central symmetry `(fun x ↦ -x) ⁻¹' s = s` implies
`MeasureTheory.IsAECentrallySymmetric`. -/
theorem IsAECentrallySymmetric.of_neg_preimage {s : Set E} (hs : (fun x : E ↦ -x) ⁻¹' s = s) :
    IsAECentrallySymmetric s := by
  rw [isAECentrallySymmetric_iff, hs]

/-- Linear isometry equivalences preserve `MeasureTheory.IsAECentrallySymmetric` under images. -/
theorem IsAECentrallySymmetric.linearIsometryEquiv_image {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {s : Set E} (hs : IsAECentrallySymmetric s) (e : E ≃ₗᵢ[ℝ] F) :
    IsAECentrallySymmetric (e '' s) := by
  rw [isAECentrallySymmetric_iff, Filter.eventuallyEqSet_iff'] at hs ⊢
  have hmp := measurePreserving_linearIsometryEquiv_stdGaussian e.symm
  have hpull : (fun x : E ↦ (x ∈ (fun z ↦ -z) ⁻¹' s)) ∘ e.symm =ᵐ[ProbabilityTheory.stdGaussian F]
      (fun x : E ↦ (x ∈ s)) ∘ e.symm :=
    hmp.quasiMeasurePreserving.ae_eq_comp hs
  have he_mem (z : F) : z ∈ e '' s ↔ e.symm z ∈ s :=
    ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hw ↦ ⟨e.symm z, hw, e.apply_symm_apply z⟩⟩
  filter_upwards [hpull] with y hy
  change (-y ∈ e '' s) = (y ∈ e '' s)
  simpa [he_mem, map_neg] using hy

/-- A set `s ⊆ E` is **a.e. unconditional** with respect to an orthonormal basis
`b : OrthonormalBasis (Fin n) ℝ E` if it is a.e. invariant under every coordinate reflection
`coordReflection b i`. -/
def IsAEUnconditionalWRT {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (s : Set E) : Prop :=
  ∀ i : Fin n, (coordReflection b i) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s

omit [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.IsAEUnconditionalWRT`. -/
theorem isAEUnconditionalWRT_def {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (s : Set E) :
    IsAEUnconditionalWRT b s =
      (∀ i : Fin n, (coordReflection b i) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s) :=
  rfl

omit [BorelSpace E] in
/-- Characterization of `MeasureTheory.IsAEUnconditionalWRT`. -/
@[simp, grind =]
theorem isAEUnconditionalWRT_iff {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (s : Set E) :
    IsAEUnconditionalWRT b s ↔
      ∀ i : Fin n, (coordReflection b i) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s :=
  Iff.rfl

omit [BorelSpace E] in
/-- Complements preserve `MeasureTheory.IsAEUnconditionalWRT`. -/
theorem IsAEUnconditionalWRT.compl {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ E} {s : Set E}
    (hs : IsAEUnconditionalWRT b s) : IsAEUnconditionalWRT b sᶜ :=
  fun i ↦ (hs i).compl

/-- A set `s ⊆ EuclideanSpace ℝ (Fin n)` is **a.e. unconditional** if it is a.e. unconditional
with respect to the canonical orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
def IsAEUnconditional {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsAEUnconditionalWRT (EuclideanSpace.basisFun (Fin n) ℝ) s

/-- Definitional unfolding of `MeasureTheory.IsAEUnconditional`. -/
theorem isAEUnconditional_def {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsAEUnconditional s = IsAEUnconditionalWRT (EuclideanSpace.basisFun (Fin n) ℝ) s :=
  rfl

/-- Characterization of `MeasureTheory.IsAEUnconditional`. -/
@[simp, grind =]
theorem isAEUnconditional_iff {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsAEUnconditional s ↔
      ∀ i : Fin n,
        (coordReflection (EuclideanSpace.basisFun (Fin n) ℝ) i) ⁻¹' s =ᵐ[
          ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))] s :=
  Iff.rfl

/-- Complements preserve `MeasureTheory.IsAEUnconditional`. -/
theorem IsAEUnconditional.compl {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsAEUnconditional s) : IsAEUnconditional sᶜ :=
  IsAEUnconditionalWRT.compl hs

private def foldrCoordReflection {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    List (Fin n) → E ≃ₗᵢ[ℝ] E
  | [] => LinearIsometryEquiv.refl ℝ E
  | i :: l => (coordReflection b i).trans (foldrCoordReflection b l)

private lemma ae_preimage_foldrCoordReflection {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : Set E} (hs : IsAEUnconditionalWRT b s) :
    ∀ l : List (Fin n),
      (foldrCoordReflection b l) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s
  | [] => Filter.EventuallyEqSet.rfl
  | i :: l => by
      have hT : (foldrCoordReflection b l) ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s :=
        ae_preimage_foldrCoordReflection b hs l
      have hmp : MeasurePreserving (coordReflection b i) (ProbabilityTheory.stdGaussian E)
          (ProbabilityTheory.stdGaussian E) :=
        measurePreserving_linearIsometryEquiv_stdGaussian (coordReflection b i)
      have hstep : (fun x ↦ x ∈ (foldrCoordReflection b l) ⁻¹' s) ∘ (coordReflection b i) =ᵐ[
          ProbabilityTheory.stdGaussian E]
          (fun x ↦ x ∈ s) ∘ (coordReflection b i) :=
        hmp.quasiMeasurePreserving.ae_eq_comp (Filter.eventuallyEqSet_iff'.mp hT)
      have hcomp : (foldrCoordReflection b (i :: l)) ⁻¹' s =
          (coordReflection b i) ⁻¹' ((foldrCoordReflection b l) ⁻¹' s) := rfl
      rw [hcomp]
      exact (Filter.eventuallyEqSet_iff'.mpr hstep).trans (hs i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma foldrCoordReflection_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    ∀ (l : List (Fin n)) (j : Fin n),
      foldrCoordReflection b l (b j) =
        if l.count j % 2 = 1 then -b j else b j
  | [], j => by simp [foldrCoordReflection]
  | i :: l, j => by
      change foldrCoordReflection b l (coordReflection b i (b j)) = _
      rw [coordReflection_basis]
      have ih := foldrCoordReflection_basis b l j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, map_neg, ih, List.count_cons_self]
        split_ifs with h1 h2 <;> simp_all [Nat.add_mod]
      · simp only [hji, ↓reduceIte, ih, List.count_cons_of_ne (Ne.symm hji)]

/-- Every a.e. unconditional set is a.e. centrally symmetric. -/
theorem isAECentrallySymmetric_of_isAEUnconditionalWRT {n : ℕ}
    {b : OrthonormalBasis (Fin n) ℝ E} {s : Set E} (hs : IsAEUnconditionalWRT b s) :
    IsAECentrallySymmetric s := by
  let R : E ≃ₗᵢ[ℝ] E := foldrCoordReflection b (List.finRange n)
  have hR_basis (j : Fin n) : R (b j) = -b j := by
    have hcount : (List.finRange n).count j = 1 := by
      rw [(List.nodup_finRange n).count, ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_finRange j) h]
    have h := foldrCoordReflection_basis b (List.finRange n) j
    simpa [R, hcount] using h
  have hR_neg : (R : E → E) = fun x : E ↦ -x := by
    ext x
    have hx : x = ∑ j : Fin n, ⟪b j, x⟫ • b j := (b.sum_repr' x).symm
    calc R x = R (∑ j : Fin n, ⟪b j, x⟫ • b j) := by rw [← hx]
      _ = ∑ j : Fin n, ⟪b j, x⟫ • R (b j) := by simp [map_sum, map_smul]
      _ = ∑ j : Fin n, -(⟪b j, x⟫ • b j) := by simp_rw [hR_basis, smul_neg]
      _ = -x := by rw [Finset.sum_neg_distrib, ← hx]
  have hR_ae : R ⁻¹' s =ᵐ[ProbabilityTheory.stdGaussian E] s :=
    ae_preimage_foldrCoordReflection b hs (List.finRange n)
  rw [isAECentrallySymmetric_iff, ← hR_neg]
  exact hR_ae

/-- Every a.e. unconditional set in `EuclideanSpace ℝ (Fin n)` is a.e. centrally symmetric. -/
theorem isAECentrallySymmetric_of_isAEUnconditional {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsAEUnconditional s) :
    IsAECentrallySymmetric s :=
  isAECentrallySymmetric_of_isAEUnconditionalWRT hs

end SymmetryPredicates

/-! ### 4. Round Cylinders and Isoperimetric Conjecture / Hypotheses -/

section RoundCylinders

/-- The `k`-dimensional **round cylinder** `{x ∈ ℝⁿ | ∑_{i < k} xᵢ² < r²}` in
`EuclideanSpace ℝ (Fin n)`. -/
def roundCylinder (n k : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin n, (if (i : ℕ) < k then (x i) ^ 2 else 0) < r ^ 2}

/-- Definitional unfolding of `MeasureTheory.roundCylinder`. -/
theorem roundCylinder_def (n k : ℕ) (r : ℝ) :
    roundCylinder n k r =
      {x | ∑ i : Fin n, (if (i : ℕ) < k then (x i) ^ 2 else 0) < r ^ 2} :=
  rfl

/-- Membership characterization for `MeasureTheory.roundCylinder`. -/
@[simp, grind =]
theorem mem_roundCylinder {n k : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ roundCylinder n k r ↔ ∑ i : Fin n, (if (i : ℕ) < k then (x i) ^ 2 else 0) < r ^ 2 :=
  Iff.rfl

/-- When `k = n` and `0 ≤ r`, `MeasureTheory.roundCylinder n n r` equals `Metric.ball 0 r`. -/
theorem roundCylinder_full {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    roundCylinder n n r = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
  ext x
  simp only [mem_roundCylinder, Metric.mem_ball, dist_zero_right]
  have hsum : (∑ i : Fin n, if (i : ℕ) < n then (x i) ^ 2 else 0) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  rw [hsum, sq_lt_sq, abs_of_nonneg (norm_nonneg x), abs_of_nonneg hr]

/-- In dimension `2`, `MeasureTheory.roundCylinder 2 1 r` is the symmetric vertical strip
`{x | |x 0| < r}` for `0 < r`. -/
theorem roundCylinder_one {r : ℝ} (hr : 0 < r) :
    roundCylinder 2 1 r = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r} := by
  ext x
  simp only [mem_roundCylinder, Fin.sum_univ_two, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
    Fin.val_one, lt_self_iff_false, add_zero, Set.mem_ofPred_eq]
  rw [sq_lt_sq, abs_of_pos hr]

/-- Every `MeasureTheory.roundCylinder n k r` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_roundCylinder (n k : ℕ) (r : ℝ) : IsOpen (roundCylinder n k r) := by
  have heq : roundCylinder n k r =
      {x : EuclideanSpace ℝ (Fin n) |
        ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), (x i) ^ 2 < r ^ 2} := by
    ext x
    simp [Finset.sum_filter]
  rw [heq]
  refine isOpen_lt ?_ continuous_const
  fun_prop

/-- Every `MeasureTheory.roundCylinder n k r` is Borel measurable. -/
theorem measurableSet_roundCylinder (n k : ℕ) (r : ℝ) : MeasurableSet (roundCylinder n k r) :=
  (isOpen_roundCylinder n k r).measurableSet

/-- Every `MeasureTheory.roundCylinder n k r` is a.e. unconditional. -/
theorem isAEUnconditional_roundCylinder (n k : ℕ) (r : ℝ) :
    IsAEUnconditional (roundCylinder n k r) := by
  intro i
  have hpre : (coordReflection (EuclideanSpace.basisFun (Fin n) ℝ) i) ⁻¹'
      roundCylinder n k r = roundCylinder n k r := by
    ext x
    simp only [mem_preimage, mem_roundCylinder]
    have hcoord (j : Fin n) :
        ((coordReflection (EuclideanSpace.basisFun (Fin n) ℝ) i x) j) ^ 2 = (x j) ^ 2 := by
      rw [coordReflection_apply]
      by_cases hji : j = i
      · subst hji
        simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
        ring
      · simp [EuclideanSpace.basisFun_apply, hji]
    simp_rw [hcoord]
  rw [hpre]

private lemma integrable_gaussian_bound_prod {m k : ℕ} (i : Fin (m + 1)) (r : ℝ) :
    Integrable (fun y : Fin m → ℝ ↦
      ∏ j : Fin m,
        (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
          Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
        else Real.exp (-(y j) ^ 2 / 2))) volume := by
  let f : Fin m → ℝ → ℝ := fun j t ↦
    if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
      Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) t
    else Real.exp (-(t ^ 2) / 2)
  change Integrable (fun y : Fin m → ℝ ↦ ∏ j : Fin m, f j (y j))
    (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
  refine Integrable.fin_nat_prod fun j ↦ ?_
  dsimp only [f]
  by_cases hj : ((i.succAbove j : Fin (m + 1)) : ℕ) < k
  · simp only [hj, ↓reduceIte]
    exact (integrableOn_const (by simp : volume (Set.Icc (-r) r) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  · simp only [hj, ↓reduceIte]
    have heq : (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) = fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2) := by
      ext t; ring_nf
    simpa [heq] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma hasDerivAt_toLp_insertNth (m : ℕ) (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (i.insertNth s y))
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) t := by
  have hfun : (fun s : ℝ ↦ WithLp.toLp 2 (i.insertNth s y)) =
      fun s : ℝ ↦
        WithLp.toLp 2 (i.insertNth 0 y) + s • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i := by
    funext s
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases hj : j = i
    · subst hj
      simp [Fin.insertNth_apply_same]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne i j']
  rw [hfun]
  simpa [EuclideanSpace.basisFun_apply] using
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (WithLp.toLp 2 (i.insertNth 0 y))

private lemma roundCylinder_coord_integral_le {m k : ℕ} {r : ℝ} (hr : 0 < r)
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (hΦ_diff : ContDiff ℝ 1 Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_norm : ∀ x, ‖Φ x‖ ≤ gaussianDensity (EuclideanSpace ℝ (Fin (m + 1))) x)
    (i : Fin (m + 1)) :
    ∫ x in roundCylinder (m + 1) k r,
      ⟪EuclideanSpace.basisFun (Fin (m + 1)) ℝ i,
        fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)⟫ ≤
      2 * (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
        ∫ y : Fin m → ℝ,
          ∏ j : Fin m,
            (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
              Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
            else Real.exp (-(y j) ^ 2 / 2)) := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ ⟪b i, fderiv ℝ Φ x (b i)⟫
  have hg_cont : Continuous g :=
    continuous_const.inner ((hΦ_diff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun x hx ↦ ?_
    by_contra hxnot
    have h0 : fderiv ℝ Φ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hxnot).fderiv_eq.trans (by simp)
    exact hx (by simp [g, h0])
  have hg_int : IntegrableOn g (roundCylinder (m + 1) k r) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn
  let e_lp : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  have hmp_lp : MeasurePreserving e_lp volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
  let e_i : (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hmp_i : MeasurePreserving e_i (volume.prod volume) volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i).symm
  let F : ℝ × (Fin m → ℝ) → ℝ :=
    fun p ↦ (e_lp ⁻¹' roundCylinder (m + 1) k r).indicator (fun z ↦ g (e_lp z)) (e_i p)
  have hF_int : Integrable F (volume.prod volume) := by
    have hgi_int :
        Integrable ((e_lp ⁻¹' roundCylinder (m + 1) k r).indicator (fun z ↦ g (e_lp z)))
          volume := by
      have hcomp :
          ((roundCylinder (m + 1) k r).indicator g) ∘ e_lp =
            (e_lp ⁻¹' roundCylinder (m + 1) k r).indicator (fun z ↦ g (e_lp z)) := by
        ext z; by_cases hz : e_lp z ∈ roundCylinder (m + 1) k r <;> simp [hz]
      rw [← hcomp]
      exact (hmp_lp.integrable_comp_emb e_lp.measurableEmbedding).mpr
        (hg_int.integrable_indicator (measurableSet_roundCylinder (m + 1) k r))
    exact (hmp_i.integrable_comp_emb e_i.measurableEmbedding).mpr hgi_int
  have h_fubini :
      ∫ x in roundCylinder (m + 1) k r, g x = ∫ y : Fin m → ℝ, ∫ t : ℝ, F (t, y) := by
    rw [← integral_indicator (measurableSet_roundCylinder (m + 1) k r)]
    have h1 :
        ∫ x, (roundCylinder (m + 1) k r).indicator g x =
          ∫ z, (e_lp ⁻¹' roundCylinder (m + 1) k r).indicator (fun z ↦ g (e_lp z)) z :=
      (hmp_lp.integral_comp' ((roundCylinder (m + 1) k r).indicator g)).symm
    rw [h1, ← hmp_i.integral_comp']
    exact integral_prod_symm F hF_int
  rw [h_fubini]
  let ψ (y : Fin m → ℝ) (t : ℝ) : ℝ := ⟪b i, Φ (e_lp (i.insertNth t y))⟫
  have hψ_deriv (y : Fin m → ℝ) (t : ℝ) :
      HasDerivAt (ψ y) (g (e_lp (i.insertNth t y))) t := by
    have hΦ_at := (hΦ_diff.differentiable (by simp) (e_lp (i.insertNth t y))).hasFDerivAt
    exact (hasDerivAt_const t (b i)).inner ℝ
      (hΦ_at.comp_hasDerivAt t (hasDerivAt_toLp_insertNth m i y t)) |>.congr_deriv
      (by simp [g, b])
  have hcont_line (y : Fin m → ℝ) : Continuous (fun s : ℝ ↦ g (e_lp (i.insertNth s y))) :=
    hg_cont.comp (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_toLp_insertNth m i y s).continuousAt)
  obtain ⟨R₀, hR₀_sub⟩ :=
    hΦ_supp.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R : ℝ := max R₀ 1
  have hR_sub : tsupport Φ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
    hR₀_sub.trans (ball_subset_ball (le_max_left R₀ 1))
  have hR_pos : 0 < R := by positivity
  have hnot_supp (y : Fin m → ℝ) {t : ℝ} (ht : R ≤ |t|) :
      e_lp (i.insertNth t y) ∉ tsupport Φ := fun hmem ↦ by
    have hnorm_t : R ≤ ‖e_lp (i.insertNth t y)‖ := by
      refine ht.trans ?_
      have hsq0 : t ^ 2 ≤ ‖e_lp (i.insertNth t y)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have heq : t ^ 2 = ((i.insertNth t y : Fin (m + 1) → ℝ) i) ^ 2 := by
          rw [Fin.insertNth_apply_same]
        rw [heq]
        exact Finset.single_le_sum
          (f := fun j : Fin (m + 1) ↦ ((i.insertNth t y : Fin (m + 1) → ℝ) j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsq : |t| ^ 2 ≤ ‖e_lp (i.insertNth t y)‖ ^ 2 := by simpa [sq_abs] using hsq0
      nlinarith [abs_nonneg t, norm_nonneg (e_lp (i.insertNth t y))]
    have hb := mem_ball_zero_iff.mp (hR_sub hmem)
    linarith
  have hψ_zero (y : Fin m → ℝ) {t : ℝ} (ht : R ≤ |t|) : ψ y t = 0 := by
    simp [ψ, image_eq_zero_of_notMem_tsupport (hnot_supp y ht)]
  by_cases hi_lt : (i : ℕ) < k
  · have hinner_le (y : Fin m → ℝ) :
        ∫ t : ℝ, F (t, y) ≤
          2 * (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
            ∏ j : Fin m,
              (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
                Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
              else Real.exp (-(y j) ^ 2 / 2)) := by
      let Sy : ℝ :=
        ∑ j : Fin m,
          if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then (y j) ^ 2 else 0
      have hC_iff (t : ℝ) :
          e_lp (i.insertNth t y) ∈ roundCylinder (m + 1) k r ↔ t ^ 2 + Sy < r ^ 2 := by
        rw [mem_roundCylinder, Fin.sum_univ_succAbove _ i]
        simp [e_lp, hi_lt, Sy]
      by_cases hSy : r ^ 2 ≤ Sy
      · have hF0 (t : ℝ) : F (t, y) = 0 := by
          have hnot : e_lp (i.insertNth t y) ∉ roundCylinder (m + 1) k r := by
            rw [hC_iff]; linarith [sq_nonneg t]
          simp [F, e_i, hnot]
        simp_rw [hF0, integral_zero]
        refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ ?_)
        split_ifs
        · by_cases hy : y j ∈ Set.Icc (-r) r <;> simp [hy]
        · exact (Real.exp_pos _).le
      · push Not at hSy
        let a : ℝ := Real.sqrt (r ^ 2 - Sy)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hSy)
        have hasq : a ^ 2 = r ^ 2 - Sy := Real.sq_sqrt (sub_pos.mpr hSy).le
        have hIoo (t : ℝ) : F (t, y) =
            (Set.Ioo (-a) a).indicator (fun s ↦ g (e_lp (i.insertNth s y))) t := by
          have heq_mem : e_lp (i.insertNth t y) ∈ roundCylinder (m + 1) k r ↔
              t ∈ Set.Ioo (-a) a := by
            rw [hC_iff, Set.mem_Ioo, ← abs_lt, ← lt_sub_iff_add_lt, ← hasq, sq_lt_sq,
              abs_of_pos ha_pos]
          by_cases ht : t ∈ Set.Ioo (-a) a
          · simp [F, e_i, ht, heq_mem.mpr ht]
          · have hnot : e_lp (i.insertNth t y) ∉ roundCylinder (m + 1) k r :=
              fun hc ↦ ht (heq_mem.mp hc)
            simp [F, e_i, ht, hnot]
        simp_rw [hIoo]
        rw [integral_indicator measurableSet_Ioo,
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hψ_deriv y s) ((hcont_line y).intervalIntegrable (-a) a)]
        have hψ_le (s : ℝ) :
            |ψ y s| ≤ (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
              ∏ j : Fin m,
                (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
                  Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
                else Real.exp (-(y j) ^ 2 / 2)) := by
          have hcs : |ψ y s| ≤ ‖Φ (e_lp (i.insertNth s y))‖ :=
            (abs_real_inner_le_norm (b i) _).trans_eq (by rw [b.orthonormal.1 i, one_mul])
          have hnorm_ge : ∑ j : Fin m,
              (if ¬ ((i.succAbove j : Fin (m + 1)) : ℕ) < k then (y j) ^ 2 else 0) ≤
              ‖e_lp (i.insertNth s y)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
            simp only [e_lp, MeasurableEquiv.coe_toLp, PiLp.toLp_apply,
              Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            refine le_add_of_nonneg_of_le (sq_nonneg s) (Finset.sum_le_sum fun j _ ↦ ?_)
            split_ifs <;> simp [sq_nonneg]
          have hexp_le : Real.exp (-(‖e_lp (i.insertNth s y)‖ ^ 2) / 2) ≤
              ∏ j : Fin m,
                (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
                  Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
                else Real.exp (-(y j) ^ 2 / 2)) := by
            have hterm (j : Fin m) :
                (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
                  Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
                else Real.exp (-(y j) ^ 2 / 2)) =
                Real.exp (-(if ¬ ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
                  (y j) ^ 2 else 0) / 2) := by
              by_cases hj : ((i.succAbove j : Fin (m + 1)) : ℕ) < k
              · have hyj_sq : (y j) ^ 2 ≤ Sy :=
                  Finset.single_le_sum (f := fun j' ↦
                    if ((i.succAbove j' : Fin (m + 1)) : ℕ) < k then (y j') ^ 2 else 0)
                    (fun j' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j) |>.trans_eq'
                    (by simp [hj])
                have hyj_abs : |y j| ≤ r := by
                  rw [← abs_of_pos hr, ← sq_le_sq]
                  linarith
                have hyj_mem : y j ∈ Set.Icc (-r) r := abs_le.mp hyj_abs
                simp [hj, hyj_mem]
              · simp [hj]
            rw [Finset.prod_congr rfl fun j _ ↦ hterm j, ← Real.exp_sum, ← Finset.sum_div,
              Real.exp_le_exp]
            simp only [Finset.sum_neg_distrib]
            linarith
          refine hcs.trans ((hΦ_norm _).trans ?_)
          rw [gaussianDensity_apply]
          have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
          rw [hfinrank]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have h1 := hψ_le a
        have h2 := hψ_le (-a)
        linarith [le_abs_self (ψ y a), neg_le_abs (ψ y (-a))]
    rw [← integral_const_mul]
    exact integral_mono hF_int.integral_prod_right
      ((integrable_gaussian_bound_prod i r).const_mul _) hinner_le
  · have hinner_zero (y : Fin m → ℝ) : ∫ t : ℝ, F (t, y) = 0 := by
      have hC_indep (t : ℝ) : e_lp (i.insertNth t y) ∈ roundCylinder (m + 1) k r ↔
          (∑ j : Fin m,
            if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then (y j) ^ 2 else 0) < r ^ 2 := by
        rw [mem_roundCylinder, Fin.sum_univ_succAbove _ i]
        simp [e_lp, hi_lt]
      by_cases hCy : (∑ j : Fin m,
          if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then (y j) ^ 2 else 0) < r ^ 2
      · have hF_eq (t : ℝ) : F (t, y) = g (e_lp (i.insertNth t y)) := by
          simp [F, e_i, (hC_indep t).mpr hCy]
        simp_rw [hF_eq]
        have hsupp_line (t : ℝ) (ht : t ∉ Set.Ioc (-R) R) : g (e_lp (i.insertNth t y)) = 0 := by
          have hR_le : R ≤ |t| := by
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with h | h
            · exact (by linarith : R ≤ -t).trans (neg_le_abs t)
            · exact (by linarith : R ≤ t).trans (le_abs_self t)
          have h0 : fderiv ℝ Φ (e_lp (i.insertNth t y)) = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp (hnot_supp y hR_le)).fderiv_eq.trans (by simp)
          simp [g, h0]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_line,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hψ_deriv y s) ((hcont_line y).intervalIntegrable (-R) R),
          hψ_zero y (by rw [abs_of_pos hR_pos]),
          hψ_zero y (by rw [abs_neg, abs_of_pos hR_pos]), sub_self]
      · have hF0 (t : ℝ) : F (t, y) = 0 := by simp [F, e_i, (hC_indep t).not.mpr hCy]
        simp_rw [hF0, integral_zero]
    simp_rw [hinner_zero, integral_zero]
    refine mul_nonneg (by positivity) (integral_nonneg fun y ↦ Finset.prod_nonneg fun j _ ↦ ?_)
    split_ifs
    · by_cases hy : y j ∈ Set.Icc (-r) r <;> simp [hy]
    · exact (Real.exp_pos _).le

private lemma roundCylinder_integral_div_le {m k : ℕ} {r : ℝ} (hr : 0 < r)
    (X : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (hX : ContDiff ℝ 1 X) (hcX : HasCompactSupport X) (hnormX : ∀ x, ‖X x‖ ≤ 1) :
    ∫ x in roundCylinder (m + 1) k r,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (fderiv ℝ (fun y ↦ gaussianDensity (EuclideanSpace ℝ (Fin (m + 1))) y • X y) x :
          EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ≤
      ∑ i : Fin (m + 1),
        2 * (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
          ∫ y : Fin m → ℝ,
            ∏ j : Fin m,
              (if ((i.succAbove j : Fin (m + 1)) : ℕ) < k then
                Set.indicator (Set.Icc (-r) r) (fun _ ↦ (1 : ℝ)) (y j)
              else Real.exp (-(y j) ^ 2 / 2)) := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ gaussianDensity (EuclideanSpace ℝ (Fin (m + 1))) y • X y
  have hΦ_diff : ContDiff ℝ 1 Φ :=
    ((contDiff_gaussianDensity (EuclideanSpace ℝ (Fin (m + 1)))).of_le (by simp)).smul hX
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact hcX.isCompact fun x hx ↦
      subset_tsupport X (Function.mem_support.mpr fun h0 ↦ hx (by simp [Φ, h0]))
  have hΦ_norm (x : EuclideanSpace ℝ (Fin (m + 1))) :
      ‖Φ x‖ ≤ gaussianDensity (EuclideanSpace ℝ (Fin (m + 1))) x := by
    rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_pos x).le]
    exact mul_le_of_le_one_right (gaussianDensity_pos x).le (hnormX x)
  have hg_int (i : Fin (m + 1)) :
      IntegrableOn (fun x ↦ ⟪b i, fderiv ℝ Φ x (b i)⟫) (roundCylinder (m + 1) k r) volume := by
    refine (Continuous.integrable_of_hasCompactSupport
      (continuous_const.inner ((hΦ_diff.continuous_fderiv (by simp)).clm_apply continuous_const))
      (HasCompactSupport.of_support_subset_isCompact hcX.isCompact fun x hx ↦ ?_)).integrableOn
    by_contra hxnot
    have hΦ_ev : Φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxnot] with z hz
      simp [Φ, hz]
    have h0 : fderiv ℝ Φ x = 0 := hΦ_ev.fderiv_eq.trans (by simp)
    exact hx (by dsimp only; rw [h0]; simp)
  have htrace (x : EuclideanSpace ℝ (Fin (m + 1))) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (ContinuousLinearMap.toLinearMap (fderiv ℝ Φ x)) =
        ∑ i : Fin (m + 1), ⟪b i, fderiv ℝ Φ x (b i)⟫ :=
    LinearMap.trace_eq_sum_inner (ContinuousLinearMap.toLinearMap (fderiv ℝ Φ x)) b
  change ∫ x in roundCylinder (m + 1) k r,
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (ContinuousLinearMap.toLinearMap (fderiv ℝ Φ x)) ≤ _
  simp_rw [htrace]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
  exact Finset.sum_le_sum fun i _ ↦
    roundCylinder_coord_integral_le hr Φ hΦ_diff hΦ_supp hΦ_norm i

/-- Every round cylinder `roundCylinder n k r` (`1 ≤ k ≤ n`, `0 < r`) has finite Gaussian
perimeter on `⊤`. -/
theorem gaussianPerimeter_roundCylinder_lt_top {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n)
    {r : ℝ} (hr : 0 < r) :
    gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ (roundCylinder n k r) < ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [gaussianPerimeter_eq_iSup_div
    (nullMeasurableSet_stdGaussian_iff_volume.mpr
      (by simpa using (measurableSet_roundCylinder (m + 1) k r).nullMeasurableSet))]
  refine (iSup_le fun X ↦ iSup_le fun hX ↦ iSup_le fun hcX ↦ iSup_le fun _ ↦
    iSup_le fun hnormX ↦
      ENNReal.ofReal_le_ofReal (roundCylinder_integral_div_le hr X hX hcX hnormX)).trans_lt
    ENNReal.ofReal_lt_top

/-- **Symmetric Gaussian Isoperimetric Conjecture** (Barthe; Heilman): in every dimension
`n ≥ 1` and for every Gaussian volume `v ∈ (0, 1)`, centered round cylinders `(ball 0 r) × ℝⁿ⁻ᵏ`
or their complements (up to orthogonal transformation) minimize Gaussian perimeter among all
measurable a.e. centrally symmetric sets of Gaussian volume `v`, and any minimizer is a.e. of this
form. -/
def SymmetricGaussianIsoperimetricConjecture (n : ℕ) : Prop :=
  1 ≤ n →
    ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (r : ℝ) (_ : 0 < r)
        (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Bool),
        let C : Set (EuclideanSpace ℝ (Fin n)) :=
          if b then U '' roundCylinder n k r else (U '' roundCylinder n k r)ᶜ
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real C = v ∧
        ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → IsAECentrallySymmetric E →
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real E = v →
          gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ C ≤
            gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ E ∧
          (gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ E =
              gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ C →
            ∃ (k' : ℕ) (_ : 1 ≤ k') (_ : k' ≤ n) (r' : ℝ) (_ : 0 < r')
              (V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b' : Bool),
              E =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))]
                if b' then V '' roundCylinder n k' r' else (V '' roundCylinder n k' r')ᶜ)

/-- Definitional unfolding of `MeasureTheory.SymmetricGaussianIsoperimetricConjecture`. -/
theorem symmetricGaussianIsoperimetricConjecture_def (n : ℕ) :
    SymmetricGaussianIsoperimetricConjecture n =
      (1 ≤ n →
        ∀ v ∈ Set.Ioo (0 : ℝ) 1,
          ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (r : ℝ) (_ : 0 < r)
            (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Bool),
            let C : Set (EuclideanSpace ℝ (Fin n)) :=
              if b then U '' roundCylinder n k r else (U '' roundCylinder n k r)ᶜ
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real C = v ∧
            ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → IsAECentrallySymmetric E →
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real E = v →
              gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ C ≤
                gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ E ∧
              (gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ E =
                  gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ C →
                ∃ (k' : ℕ) (_ : 1 ≤ k') (_ : k' ≤ n) (r' : ℝ) (_ : 0 < r')
                  (V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b' : Bool),
                  E =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))]
                    if b' then V '' roundCylinder n k' r' else (V '' roundCylinder n k' r')ᶜ)) :=
  rfl

/-- Characterization of `MeasureTheory.SymmetricGaussianIsoperimetricConjecture`. -/
theorem symmetricGaussianIsoperimetricConjecture_iff (n : ℕ) :
    SymmetricGaussianIsoperimetricConjecture n ↔
      (1 ≤ n →
        ∀ v ∈ Set.Ioo (0 : ℝ) 1,
          ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (r : ℝ) (_ : 0 < r)
            (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Bool),
            let C : Set (EuclideanSpace ℝ (Fin n)) :=
              if b then U '' roundCylinder n k r else (U '' roundCylinder n k r)ᶜ
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real C = v ∧
            ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → IsAECentrallySymmetric E →
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real E = v →
              gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ C ≤
                gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ E ∧
              (gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ E =
                  gaussianPerimeter (EuclideanSpace ℝ (Fin n)) ⊤ C →
                ∃ (k' : ℕ) (_ : 1 ≤ k') (_ : k' ≤ n) (r' : ℝ) (_ : 0 < r')
                  (V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b' : Bool),
                  E =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))]
                    if b' then V '' roundCylinder n k' r' else (V '' roundCylinder n k' r')ᶜ)) :=
  Iff.rfl

/-- **Planar unconditional Gaussian perimeter minimizer classification hypothesis**
(Barchiesi–Cagnetti–Julin): every measurable a.e. unconditional set `E ⊆ ℝ²` with Gaussian
volume `v ∈ (0, 1)` minimizing Gaussian perimeter among all measurable a.e. unconditional sets
of Gaussian volume `v` has an open representative `K` (for either `E` or `Eᶜ`) that is either a
symmetric coordinate strip, a centered open disk, or the interior of an unconditional smooth
strictly convex closed curve `γ` whose outer normal `u(ψ)` never equals `γ(ψ) / ‖γ(ψ)‖` for
`ψ ∈ (0, π / 2)`. -/
def BCJPlanarUnconditionalMinimizerHypothesis : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet E → IsAEUnconditional E →
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real E ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → IsAEUnconditional F →
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real F =
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real E →
      gaussianPerimeter (EuclideanSpace ℝ (Fin 2)) ⊤ E ≤
        gaussianPerimeter (EuclideanSpace ℝ (Fin 2)) ⊤ F) →
    ∃ (b : Bool) (K : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen K ∧
      K =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))] (if b then E else Eᶜ) ∧
      ((∃ r : ℝ, 0 < r ∧
          (K = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r} ∨
           K = {x : EuclideanSpace ℝ (Fin 2) | |x 1| < r})) ∨
       (∃ r : ℝ, 0 < r ∧ K = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ∨
       (∃ γ : Geometry.SupportConvexCurve,
          ContDiff ℝ ∞ γ.h ∧
          (∀ ψ : ℝ, γ.h (-ψ) = γ.h ψ) ∧
          (∀ ψ : ℝ, γ.h (Real.pi - ψ) = γ.h ψ) ∧
          K = interior γ.body ∧
          ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2),
            Geometry.unitOuterNormal ψ ≠ ‖γ.point ψ‖⁻¹ • γ.point ψ))

/-- Definitional unfolding of `MeasureTheory.BCJPlanarUnconditionalMinimizerHypothesis`. -/
theorem bcjPlanarUnconditionalMinimizerHypothesis_def :
    BCJPlanarUnconditionalMinimizerHypothesis =
      (∀ E : Set (EuclideanSpace ℝ (Fin 2)),
        MeasurableSet E → IsAEUnconditional E →
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real E ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → IsAEUnconditional F →
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real F =
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real E →
          gaussianPerimeter (EuclideanSpace ℝ (Fin 2)) ⊤ E ≤
            gaussianPerimeter (EuclideanSpace ℝ (Fin 2)) ⊤ F) →
        ∃ (b : Bool) (K : Set (EuclideanSpace ℝ (Fin 2))),
          IsOpen K ∧
          K =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))] (if b then E else Eᶜ) ∧
          ((∃ r : ℝ, 0 < r ∧
              (K = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r} ∨
               K = {x : EuclideanSpace ℝ (Fin 2) | |x 1| < r})) ∨
           (∃ r : ℝ, 0 < r ∧ K = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ∨
           (∃ γ : Geometry.SupportConvexCurve,
              ContDiff ℝ ∞ γ.h ∧
              (∀ ψ : ℝ, γ.h (-ψ) = γ.h ψ) ∧
              (∀ ψ : ℝ, γ.h (Real.pi - ψ) = γ.h ψ) ∧
              K = interior γ.body ∧
              ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2),
                Geometry.unitOuterNormal ψ ≠ ‖γ.point ψ‖⁻¹ • γ.point ψ))) :=
  rfl

/-- Characterization of `MeasureTheory.BCJPlanarUnconditionalMinimizerHypothesis`. -/
theorem bcjPlanarUnconditionalMinimizerHypothesis_iff :
    BCJPlanarUnconditionalMinimizerHypothesis ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin 2)),
        MeasurableSet E → IsAEUnconditional E →
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real E ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → IsAEUnconditional F →
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real F =
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real E →
          gaussianPerimeter (EuclideanSpace ℝ (Fin 2)) ⊤ E ≤
            gaussianPerimeter (EuclideanSpace ℝ (Fin 2)) ⊤ F) →
        ∃ (b : Bool) (K : Set (EuclideanSpace ℝ (Fin 2))),
          IsOpen K ∧
          K =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))] (if b then E else Eᶜ) ∧
          ((∃ r : ℝ, 0 < r ∧
              (K = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r} ∨
               K = {x : EuclideanSpace ℝ (Fin 2) | |x 1| < r})) ∨
           (∃ r : ℝ, 0 < r ∧ K = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ∨
           (∃ γ : Geometry.SupportConvexCurve,
              ContDiff ℝ ∞ γ.h ∧
              (∀ ψ : ℝ, γ.h (-ψ) = γ.h ψ) ∧
              (∀ ψ : ℝ, γ.h (Real.pi - ψ) = γ.h ψ) ∧
              K = interior γ.body ∧
              ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2),
                Geometry.unitOuterNormal ψ ≠ ‖γ.point ψ‖⁻¹ • γ.point ψ)) :=
  Iff.rfl

/-- Equivalence between `unitOuterNormal ψ ≠ ‖γ.point ψ‖⁻¹ • γ.point ψ` and `deriv γ.h ψ ≠ 0`
whenever `0 < γ.h ψ`. -/
theorem unitOuterNormal_ne_inv_norm_smul_point_iff_deriv_ne_zero
    {γ : Geometry.SupportConvexCurve} {ψ : ℝ} (hpos : 0 < γ.h ψ) :
    Geometry.unitOuterNormal ψ ≠ ‖γ.point ψ‖⁻¹ • γ.point ψ ↔ deriv γ.h ψ ≠ 0 := by
  have hnorm_sq : ‖γ.point ψ‖ ^ 2 = γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Geometry.SupportConvexCurve.point_apply, inner_add_left,
      inner_add_right, inner_add_right]
    simp_rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      Geometry.norm_unitOuterNormal, Geometry.norm_unitTangent]
    have h0 : ⟪Geometry.unitTangent ψ, Geometry.unitOuterNormal ψ⟫ = 0 := by
      rw [real_inner_comm]
      exact Geometry.inner_unitOuterNormal_unitTangent ψ
    rw [h0, Geometry.inner_unitOuterNormal_unitTangent]
    ring
  have hnorm_pos : 0 < ‖γ.point ψ‖ :=
    norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq
      nlinarith [sq_pos_of_pos hpos, sq_nonneg (deriv γ.h ψ)]
  rw [not_iff_not]
  constructor
  · intro heq
    have h1 := congrArg (fun v ↦ ⟪v, Geometry.unitTangent ψ⟫) heq
    rw [Geometry.inner_unitOuterNormal_unitTangent, real_inner_smul_left,
      Geometry.SupportConvexCurve.point_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, Geometry.inner_unitOuterNormal_unitTangent,
      real_inner_self_eq_norm_sq, Geometry.norm_unitTangent] at h1
    simp only [mul_zero, zero_add, one_pow, mul_one, zero_eq_mul, inv_eq_zero] at h1
    exact h1.resolve_left hnorm_pos.ne'
  · intro hd0
    have hpt : γ.point ψ = γ.h ψ • Geometry.unitOuterNormal ψ := by
      rw [Geometry.SupportConvexCurve.point_apply, hd0, zero_smul, add_zero]
    have hnorm_eq : ‖γ.point ψ‖ = γ.h ψ := by
      rw [hpt, norm_smul, Real.norm_of_nonneg hpos.le, Geometry.norm_unitOuterNormal, mul_one]
    rw [hnorm_eq, hpt, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end RoundCylinders

end MeasureTheory
