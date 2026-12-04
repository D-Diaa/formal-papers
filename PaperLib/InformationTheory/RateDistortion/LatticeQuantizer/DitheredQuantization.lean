module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Product
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration

/-!
# Per-Dimension Moments, Uniform Region Measures, and Dithered Quantization

Develops per-dimension quantization second moments, uniform probability measures on measurable
finite-volume regions, and the Zamir–Feder subtractive dithered quantization theorem (crypto
lemma) on top of `PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Product`:

1. **Per-dimension second moments**: `quantizerPerDimSecondMoment` and `voronoiPerDimSecondMoment`
   (`E(Q) / n` and `E(L) / n`), nonnegativity, strict positivity, scalar dilation, orthogonal
   direct-sum invariance when component per-dimension moments agree, and `ℤⁿ` evaluation
   (`1 / 12`).
2. **Uniform region probability measures**: `uniformRegionMeasure s = (vol s)⁻¹ • vol.restrict s`,
   probability-space certification on `Ω(Q)` and `V(L)`, equivalence `Ω(Q) = V(L)` a.e. for
   minimum-distance quantizers, and expectation / second-moment / centroid integral formulas.
3. **Zamir–Feder Crypto Lemma (fixed input `u`)**: `ditherRemainder Q u d = (u + d) - Q (u + d)`
   and `ditherError Q u d = Q (u + d) - (u + d)` preserve `uniformRegionMeasure` on
   `quantizerRegion Q` for every lattice quantizer (respectively minimum-distance quantizer),
   yielding zero mean and second moment `voronoiSecondMoment L`.
4. **Independent random vector + dither**: when `U` is `AEMeasurable`, `D` is uniformly
   distributed on `Ω(Q)`, and `U ⟂ᵢ[P] D`, the dithered quantization error `ditherError Q U D`
   remains uniform on `Ω(Q)`, is independent of `U`, has zero mean and second moment
   `voronoiSecondMoment L`, and is orthogonal in `L²` to every measurable integrable function
   `g (U ·)`.

## Main declarations

- `PaperLib.InformationTheory.quantizerPerDimSecondMoment`,
  `PaperLib.InformationTheory.voronoiPerDimSecondMoment`,
  `PaperLib.InformationTheory.voronoiPerDimSecondMoment_smul`,
  `PaperLib.InformationTheory.voronoiPerDimSecondMoment_orthSumFin_eq`,
  `PaperLib.InformationTheory.voronoiPerDimSecondMoment_stdEuclideanLattice`
- `PaperLib.InformationTheory.uniformRegionMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_uniformRegionMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_uniformRegionMeasure_quantizerRegion`,
  `PaperLib.InformationTheory.isProbabilityMeasure_uniformRegionMeasure_voronoiCell`,
  `PaperLib.InformationTheory.uniformRegionMeasure_quantizerRegion_eq_voronoiCell`,
  `PaperLib.InformationTheory.integral_uniformRegionMeasure`,
  `PaperLib.InformationTheory.setIntegral_uniformRegionMeasure`
- `PaperLib.InformationTheory.ditherRemainder`, `PaperLib.InformationTheory.ditherError`,
  `PaperLib.InformationTheory.measurePreserving_ditherRemainder`,
  `PaperLib.InformationTheory.measurePreserving_neg_uniformRegionMeasure_voronoiCell`,
  `PaperLib.InformationTheory.measurePreserving_ditherError`,
  `PaperLib.InformationTheory.integral_ditherError_eq_zero`,
  `PaperLib.InformationTheory.integral_norm_sq_ditherError`,
  `PaperLib.InformationTheory.integral_norm_sq_ditherError_eq_finrank_mul`
- `PaperLib.InformationTheory.hasLaw_ditherError_comp`,
  `PaperLib.InformationTheory.indepFun_ditherError_comp`,
  `PaperLib.InformationTheory.integral_ditherError_comp_eq_zero`,
  `PaperLib.InformationTheory.integral_norm_sq_ditherError_comp`,
  `PaperLib.InformationTheory.integral_inner_ditherError_comp_eq_zero`
-/

public section

open Filter Function MeasureTheory Module ProbabilityTheory Set Submodule
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

section PerDimSecondMoment

section GeneralSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Per-dimension second moment `E(Q) / dim E` of a map `Q : E → E`. -/
def quantizerPerDimSecondMoment (Q : E → E) : ℝ :=
  quantizerSecondMoment Q / (Module.finrank ℝ E : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.quantizerPerDimSecondMoment`. -/
theorem quantizerPerDimSecondMoment_def (Q : E → E) :
    quantizerPerDimSecondMoment Q = quantizerSecondMoment Q / (Module.finrank ℝ E : ℝ) := by
  rw [quantizerPerDimSecondMoment]

/-- Nonnegativity of `quantizerPerDimSecondMoment`. -/
theorem quantizerPerDimSecondMoment_nonneg (Q : E → E) :
    0 ≤ quantizerPerDimSecondMoment Q := by
  rw [quantizerPerDimSecondMoment_def]
  exact div_nonneg (quantizerSecondMoment_nonneg Q) (Nat.cast_nonneg _)

/-- Strict positivity of `quantizerPerDimSecondMoment` for a full discrete lattice quantizer in
positive dimension. -/
theorem quantizerPerDimSecondMoment_pos (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    0 < quantizerPerDimSecondMoment Q := by
  rw [quantizerPerDimSecondMoment_def]
  exact div_pos (quantizerSecondMoment_pos hdim hQ hInt) (Nat.cast_pos.mpr hdim)

/-- Per-dimension Voronoi second moment `E(L) / dim E` of a lattice `L ⊆ E`. -/
def voronoiPerDimSecondMoment (L : Submodule ℤ E) : ℝ :=
  voronoiSecondMoment L / (Module.finrank ℝ E : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiPerDimSecondMoment`. -/
theorem voronoiPerDimSecondMoment_def (L : Submodule ℤ E) :
    voronoiPerDimSecondMoment L = voronoiSecondMoment L / (Module.finrank ℝ E : ℝ) := by
  rw [voronoiPerDimSecondMoment]

/-- Nonnegativity of `voronoiPerDimSecondMoment`. -/
theorem voronoiPerDimSecondMoment_nonneg (L : Submodule ℤ E) :
    0 ≤ voronoiPerDimSecondMoment L := by
  rw [voronoiPerDimSecondMoment_def]
  exact div_nonneg (voronoiSecondMoment_nonneg L) (Nat.cast_nonneg _)

/-- Strict positivity of `voronoiPerDimSecondMoment` for a full discrete lattice in positive
dimension. -/
theorem voronoiPerDimSecondMoment_pos (hdim : 0 < Module.finrank ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : 0 < voronoiPerDimSecondMoment L := by
  rw [voronoiPerDimSecondMoment_def]
  exact div_pos (voronoiSecondMoment_pos hdim L) (Nat.cast_pos.mpr hdim)

/-- Positive scalar dilation law for the per-dimension Voronoi second moment:
`voronoiPerDimSecondMoment (a • L) = a ^ 2 * voronoiPerDimSecondMoment L`. -/
theorem voronoiPerDimSecondMoment_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (ha : 0 < a) :
    voronoiPerDimSecondMoment (a • L) = a ^ 2 * voronoiPerDimSecondMoment L := by
  rw [voronoiPerDimSecondMoment_def, voronoiPerDimSecondMoment_def,
    voronoiSecondMoment_smul L ha, mul_div_assoc]

/-- Every minimum-distance quantizer shares the canonical per-dimension Voronoi second moment. -/
theorem IsMinDistQuantizer.quantizerPerDimSecondMoment_eq_voronoiPerDimSecondMoment
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) :
    quantizerPerDimSecondMoment Q = voronoiPerDimSecondMoment L := by
  rw [quantizerPerDimSecondMoment_def, voronoiPerDimSecondMoment_def,
    hQ.quantizerSecondMoment_eq_voronoiSecondMoment]

/-- Minimum-distance optimality for per-dimension second moments. -/
theorem voronoiPerDimSecondMoment_le_quantizerPerDimSecondMoment {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    voronoiPerDimSecondMoment L ≤ quantizerPerDimSecondMoment Q := by
  rw [voronoiPerDimSecondMoment_def, quantizerPerDimSecondMoment_def]
  exact div_le_div_of_nonneg_right (voronoiSecondMoment_le_quantizerSecondMoment hQ hInt)
    (Nat.cast_nonneg _)

end GeneralSpace

section ProductAndCubic
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Linear isometry equivalence pullback preserves the per-dimension Voronoi second moment. -/
theorem voronoiPerDimSecondMoment_comap_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F)
    (M : Submodule ℤ F) :
    voronoiPerDimSecondMoment (ZLattice.comap ℝ M f.toLinearMap) =
      voronoiPerDimSecondMoment M := by
  rw [voronoiPerDimSecondMoment_def, voronoiPerDimSecondMoment_def,
    voronoiSecondMoment_comap_linearIsometryEquiv, f.toLinearEquiv.finrank_eq]

/-- Equal per-dimension Voronoi second moments are preserved under orthogonal direct sums
`ZLattice.orthSum L₁ L₂` in positive dimensions. -/
theorem voronoiPerDimSecondMoment_orthSum_eq (h₁ : 0 < Module.finrank ℝ E)
    (h₂ : 0 < Module.finrank ℝ F) (L₁ : Submodule ℤ E) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ F) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (heq : voronoiPerDimSecondMoment L₁ = voronoiPerDimSecondMoment L₂) :
    voronoiPerDimSecondMoment (ZLattice.orthSum L₁ L₂) = voronoiPerDimSecondMoment L₁ := by
  have hn₁ : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr h₁).ne'
  have hn₂ : (Module.finrank ℝ F : ℝ) ≠ 0 := (Nat.cast_pos.mpr h₂).ne'
  have hfin : Module.finrank ℝ (WithLp 2 (E × F)) =
      Module.finrank ℝ E + Module.finrank ℝ F :=
    (WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq.trans Module.finrank_prod
  have hsum_ne : (Module.finrank ℝ E : ℝ) + (Module.finrank ℝ F : ℝ) ≠ 0 := by positivity
  have hE1 : voronoiSecondMoment L₁ =
      (Module.finrank ℝ E : ℝ) * voronoiPerDimSecondMoment L₁ := by
    rw [voronoiPerDimSecondMoment_def]; field_simp [hn₁]
  have hE2 : voronoiSecondMoment L₂ =
      (Module.finrank ℝ F : ℝ) * voronoiPerDimSecondMoment L₁ := by
    rw [heq, voronoiPerDimSecondMoment_def]; field_simp [hn₂]
  rw [voronoiPerDimSecondMoment_def, hfin, voronoiSecondMoment_orthSum L₁ L₂, hE1, hE2,
    Nat.cast_add, ← add_mul, mul_div_cancel_left₀ _ hsum_ne]

/-- Equal per-dimension Voronoi second moments are preserved under coordinate product lattices
`orthSumFin L₁ L₂` in positive dimensions. -/
theorem voronoiPerDimSecondMoment_orthSumFin_eq {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (heq : voronoiPerDimSecondMoment L₁ = voronoiPerDimSecondMoment L₂) :
    voronoiPerDimSecondMoment (orthSumFin L₁ L₂) = voronoiPerDimSecondMoment L₁ := by
  rw [orthSumFin_def, voronoiPerDimSecondMoment_comap_linearIsometryEquiv]
  exact voronoiPerDimSecondMoment_orthSum_eq
    (by simpa [finrank_euclideanSpace_fin] using hn₁)
    (by simpa [finrank_euclideanSpace_fin] using hn₂) L₁ L₂ heq

/-- The per-dimension Voronoi second moment of the standard cubic lattice `ℤⁿ` equals `1 / 12`
for every `0 < n`. -/
theorem voronoiPerDimSecondMoment_stdEuclideanLattice {n : ℕ} (hn : 0 < n) :
    voronoiPerDimSecondMoment (ZLattice.stdEuclideanLattice n) = 1 / 12 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [voronoiPerDimSecondMoment_def, voronoiSecondMoment_stdEuclideanLattice,
    finrank_euclideanSpace_fin, div_div, mul_comm (12 : ℝ) (n : ℝ), ← div_div,
    div_self hn0]

end ProductAndCubic
end PerDimSecondMoment

section UniformRegionMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform probability measure `(volume s)⁻¹ • volume.restrict s` supported on `s : Set E`. -/
def uniformRegionMeasure (s : Set E) : Measure E :=
  (volume s)⁻¹ • volume.restrict s

/-- Definitional unfolding of `PaperLib.InformationTheory.uniformRegionMeasure`. -/
theorem uniformRegionMeasure_def (s : Set E) :
    uniformRegionMeasure s = (volume s)⁻¹ • volume.restrict s := by
  rw [uniformRegionMeasure]

/-- Evaluation of `uniformRegionMeasure s` on a measurable set `t`. -/
theorem uniformRegionMeasure_apply (s : Set E) {t : Set E} (ht : MeasurableSet t) :
    uniformRegionMeasure s t = (volume s)⁻¹ * volume (t ∩ s) := by
  rw [uniformRegionMeasure_def, smul_apply, Measure.restrict_apply ht, smul_eq_mul]

/-- Evaluation of `uniformRegionMeasure s` on any set `t` when `s` is measurable. -/
theorem uniformRegionMeasure_apply_of_measurableSet {s : Set E} (hs : MeasurableSet s)
    (t : Set E) : uniformRegionMeasure s t = (volume s)⁻¹ * volume (t ∩ s) := by
  rw [uniformRegionMeasure_def, smul_apply, Measure.restrict_apply' hs, smul_eq_mul]

/-- Almost-everywhere equal sets induce identical `uniformRegionMeasure`s. -/
theorem uniformRegionMeasure_congr_set {s t : Set E} (h : s =ᵐ[volume] t) :
    uniformRegionMeasure s = uniformRegionMeasure t := by
  rw [uniformRegionMeasure_def, uniformRegionMeasure_def, measure_congr h,
    Measure.restrict_congr_set h]

/-- For every set `s : Set E`, `uniformRegionMeasure s` is either `0` or a probability measure. -/
theorem isZeroOrProbabilityMeasure_uniformRegionMeasure (s : Set E) :
    IsZeroOrProbabilityMeasure (uniformRegionMeasure s) := by
  refine ⟨?_⟩
  rw [uniformRegionMeasure_apply s MeasurableSet.univ, Set.univ_inter]
  rcases eq_or_ne (volume s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (volume s) ⊤ with htop | htop
  · simp [htop]
  exact Or.inr (ENNReal.inv_mul_cancel h0 htop)

/-- If `volume s ≠ 0` and `volume s ≠ ⊤`, then `uniformRegionMeasure s` is a probability
measure. -/
theorem isProbabilityMeasure_uniformRegionMeasure {s : Set E} (hs0 : volume s ≠ 0)
    (hs_top : volume s ≠ ⊤) : IsProbabilityMeasure (uniformRegionMeasure s) :=
  ⟨by rw [uniformRegionMeasure_apply s MeasurableSet.univ, Set.univ_inter,
    ENNReal.inv_mul_cancel hs0 hs_top]⟩

/-- The uniform measure on the fundamental region `Ω(Q)` of a full lattice quantizer is a
probability measure. -/
theorem isProbabilityMeasure_uniformRegionMeasure_quantizerRegion {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q) :
    IsProbabilityMeasure (uniformRegionMeasure (quantizerRegion Q)) :=
  isProbabilityMeasure_uniformRegionMeasure hQ.volume_quantizerRegion_pos.ne'
    hQ.volume_quantizerRegion_ne_top

/-- The uniform measure on the closed Voronoi cell `V(L)` of a full discrete lattice is a
probability measure. -/
theorem isProbabilityMeasure_uniformRegionMeasure_voronoiCell (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsProbabilityMeasure (uniformRegionMeasure (ZLattice.voronoiCell L)) := by
  refine isProbabilityMeasure_uniformRegionMeasure ?_
    (ZLattice.isCompact_voronoiCell L).measure_lt_top.ne
  have hpos : 0 < volume.real (ZLattice.voronoiCell L) := by
    rw [ZLattice.volume_voronoiCell_eq_covolume]; exact ZLattice.covolume_pos L volume
  rw [measureReal_def] at hpos
  exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'

/-- Any minimum-distance quantizer shares the uniform measure on the canonical Voronoi cell. -/
theorem uniformRegionMeasure_quantizerRegion_eq_voronoiCell {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    uniformRegionMeasure (quantizerRegion Q) = uniformRegionMeasure (ZLattice.voronoiCell L) :=
  uniformRegionMeasure_congr_set hQ.quantizerRegion_ae_eq_voronoiCell

/-- Any function integrable on `s` with respect to `volume` is integrable with respect to
`uniformRegionMeasure s`. -/
theorem integrable_uniformRegionMeasure_of_integrableOn {F : Type*}
    [NormedAddCommGroup F] {s : Set E} {f : E → F} (hf : IntegrableOn f s volume) :
    Integrable f (uniformRegionMeasure s) := by
  rw [uniformRegionMeasure_def]
  rcases eq_or_ne (volume s) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.mpr h0, smul_zero]; exact integrable_zero_measure
  · exact hf.integrable.smul_measure (ENNReal.inv_ne_top.mpr h0)

/-- Expectation under `uniformRegionMeasure s` equals `(volume.real s)⁻¹ • ∫ x in s, f x`. -/
theorem integral_uniformRegionMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (f : E → F) :
    ∫ x, f x ∂(uniformRegionMeasure s) = (volume.real s)⁻¹ • ∫ x in s, f x := by
  rw [uniformRegionMeasure_def, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

/-- Set expectation under `uniformRegionMeasure s` over a measurable set `t`. -/
theorem setIntegral_uniformRegionMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) {t : Set E} (ht : MeasurableSet t) (f : E → F) :
    ∫ x in t, f x ∂(uniformRegionMeasure s) = (volume.real s)⁻¹ • ∫ x in t ∩ s, f x := by
  rw [uniformRegionMeasure_def, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict ht, ENNReal.toReal_inv, measureReal_def]

/-- The second moment under `uniformRegionMeasure (quantizerRegion Q)` equals
`quantizerSecondMoment Q`. -/
theorem integral_norm_sq_uniformRegionMeasure_quantizerRegion (Q : E → E) :
    ∫ x, ‖x‖ ^ 2 ∂(uniformRegionMeasure (quantizerRegion Q)) = quantizerSecondMoment Q := by
  rw [integral_uniformRegionMeasure, smul_eq_mul, inv_mul_eq_div, quantizerSecondMoment_def]

/-- The second moment under `uniformRegionMeasure (ZLattice.voronoiCell L)` equals
`voronoiSecondMoment L`. -/
theorem integral_norm_sq_uniformRegionMeasure_voronoiCell (L : Submodule ℤ E) :
    ∫ x, ‖x‖ ^ 2 ∂(uniformRegionMeasure (ZLattice.voronoiCell L)) = voronoiSecondMoment L := by
  rw [integral_uniformRegionMeasure, smul_eq_mul, inv_mul_eq_div, voronoiSecondMoment_def]

/-- The centroid (mean) of `uniformRegionMeasure (ZLattice.voronoiCell L)` vanishes. -/
theorem integral_id_uniformRegionMeasure_voronoiCell (L : Submodule ℤ E) :
    ∫ x, x ∂(uniformRegionMeasure (ZLattice.voronoiCell L)) = 0 := by
  rw [integral_uniformRegionMeasure, integral_voronoiCell_eq_zero, smul_zero]

/-- The centroid of `uniformRegionMeasure (quantizerRegion Q)` vanishes for every
minimum-distance quantizer. -/
theorem integral_id_uniformRegionMeasure_quantizerRegion {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    ∫ x, x ∂(uniformRegionMeasure (quantizerRegion Q)) = 0 := by
  rw [uniformRegionMeasure_quantizerRegion_eq_voronoiCell hQ,
    integral_id_uniformRegionMeasure_voronoiCell]

end UniformRegionMeasure

section CryptoLemma

section Algebraic
variable {E : Type*}

/-- Subtractive dither modulo-lattice remainder `(u + d) - Q (u + d)`. -/
def ditherRemainder [Add E] [Sub E] (Q : E → E) (u d : E) : E :=
  (u + d) - Q (u + d)

/-- Applied evaluation of `PaperLib.InformationTheory.ditherRemainder`. -/
@[simp, grind =] theorem ditherRemainder_apply [Add E] [Sub E] (Q : E → E) (u d : E) :
    ditherRemainder Q u d = (u + d) - Q (u + d) := by
  rw [ditherRemainder]

/-- Definitional unfolding of `PaperLib.InformationTheory.ditherRemainder`. -/
theorem ditherRemainder_def [Add E] [Sub E] (Q : E → E) (u : E) :
    ditherRemainder Q u = fun d ↦ (u + d) - Q (u + d) := by
  funext d; exact ditherRemainder_apply Q u d

/-- The dither remainder `(u + d) - Q (u + d)` always lies in `quantizerRegion Q`. -/
theorem ditherRemainder_mem_quantizerRegion [AddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsLatticeQuantizer L Q) (u d : E) :
    ditherRemainder Q u d ∈ quantizerRegion Q := by
  rw [ditherRemainder_apply]
  exact hQ.sub_map_mem_quantizerRegion (u + d)

/-- Subtractive dither quantization error `Q (u + d) - (u + d)`. -/
def ditherError [Add E] [Sub E] (Q : E → E) (u d : E) : E :=
  Q (u + d) - (u + d)

/-- Applied evaluation of `PaperLib.InformationTheory.ditherError`. -/
@[simp, grind =] theorem ditherError_apply [Add E] [Sub E] (Q : E → E) (u d : E) :
    ditherError Q u d = Q (u + d) - (u + d) := by
  rw [ditherError]

/-- Definitional unfolding of `PaperLib.InformationTheory.ditherError`. -/
theorem ditherError_def [Add E] [Sub E] (Q : E → E) (u : E) :
    ditherError Q u = fun d ↦ Q (u + d) - (u + d) := by
  funext d; exact ditherError_apply Q u d

/-- The dither quantization error is the negation of the dither remainder. -/
theorem ditherError_eq_neg_ditherRemainder [AddGroup E] (Q : E → E) (u d : E) :
    ditherError Q u d = -ditherRemainder Q u d := by
  rw [ditherError_apply, ditherRemainder_apply, neg_sub]

/-- For a minimum-distance quantizer, the dither quantization error always lies in the closed
Voronoi cell `ZLattice.voronoiCell L`. -/
theorem ditherError_mem_voronoiCell [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) (u d : E) :
    ditherError Q u d ∈ ZLattice.voronoiCell L := by
  rw [ditherError_eq_neg_ditherRemainder, ditherRemainder_apply]
  exact ZLattice.neg_mem_voronoiCell (hQ.sub_map_mem_voronoiCell (u + d))

end Algebraic

section FixedInput
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `ditherRemainder Q u` for a lattice quantizer `Q`. -/
theorem measurable_ditherRemainder {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) (u : E) : Measurable (ditherRemainder Q u) := by
  rw [ditherRemainder_def]
  exact (measurable_const_add u).sub (hQ.measurable.comp (measurable_const_add u))

/-- Borel measurability of `ditherError Q u` for a lattice quantizer `Q`. -/
theorem measurable_ditherError {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) (u : E) : Measurable (ditherError Q u) := by
  rw [ditherError_def]
  exact (hQ.measurable.comp (measurable_const_add u)).sub (measurable_const_add u)

/-- **Zamir–Feder Crypto Lemma (remainder form)**: for any discrete lattice quantizer `Q` and
fixed vector `u : E`, `d ↦ (u + d) - Q (u + d)` preserves
`uniformRegionMeasure (quantizerRegion Q)`. -/
theorem measurePreserving_ditherRemainder {L : Submodule ℤ E} [DiscreteTopology L]
    {Q : E → E} (hQ : IsLatticeQuantizer L Q) (u : E) :
    MeasurePreserving (ditherRemainder Q u)
      (uniformRegionMeasure (quantizerRegion Q))
      (uniformRegionMeasure (quantizerRegion Q)) := by
  have hL_cnt : Countable L := countable_of_Lindelof_of_discrete
  have _ : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  refine ⟨measurable_ditherRemainder hQ u, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply (measurable_ditherRemainder hQ u) ht,
    uniformRegionMeasure_apply _ (measurable_ditherRemainder hQ u ht),
    uniformRegionMeasure_apply _ ht]
  let t' : Set E := t ∩ quantizerRegion Q
  have ht' : MeasurableSet t' := ht.inter hQ.measurableSet_quantizerRegion
  have hpre : (ditherRemainder Q u) ⁻¹' t ∩ quantizerRegion Q =
      ⋃ g : L, (g +ᵥ ((-u) +ᵥ t')) ∩ quantizerRegion Q := by
    ext d
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hd_t, hd_reg⟩
      refine ⟨⟨Q (u + d), hQ.map_mem (u + d)⟩, ?_, hd_reg⟩
      refine Set.mem_vadd_set.mpr ⟨(-u) + ditherRemainder Q u d, ?_, ?_⟩
      · exact Set.mem_vadd_set.mpr ⟨ditherRemainder Q u d,
          ⟨hd_t, ditherRemainder_mem_quantizerRegion hQ u d⟩, rfl⟩
      · change Q (u + d) + (-u + ditherRemainder Q u d) = d
        rw [ditherRemainder_apply]; abel
    · rintro ⟨g, hg_mem, hd_reg⟩
      rcases Set.mem_vadd_set.mp hg_mem with ⟨w, hw_mem, hwd⟩
      rcases Set.mem_vadd_set.mp hw_mem with ⟨y, ⟨hy_t, hy_reg⟩, hyw⟩
      have hud : u + d = y + (g : E) := by
        change (g : E) + w = d at hwd
        change (-u) + y = w at hyw
        rw [← hwd, ← hyw]; abel
      have hQud : Q (u + d) = (g : E) := by
        rw [hud, hQ.map_add_mem y g.2, mem_quantizerRegion_iff.mp hy_reg, zero_add]
      have hrem : ditherRemainder Q u d = y := by
        rw [ditherRemainder_apply, hQud, hud, add_sub_cancel_right]
      exact ⟨hrem ▸ hy_t, hd_reg⟩
  have hdisj : Pairwise (Disjoint on fun g : L ↦ (g +ᵥ ((-u) +ᵥ t')) ∩ quantizerRegion Q) := by
    intro g₁ g₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro d ⟨hg₁_mem, _⟩ ⟨hg₂_mem, _⟩
    rcases Set.mem_vadd_set.mp hg₁_mem with ⟨w₁, hw₁_mem, hw₁d⟩
    rcases Set.mem_vadd_set.mp hw₁_mem with ⟨y₁, ⟨_, hy₁_reg⟩, hy₁w⟩
    rcases Set.mem_vadd_set.mp hg₂_mem with ⟨w₂, hw₂_mem, hw₂d⟩
    rcases Set.mem_vadd_set.mp hw₂_mem with ⟨y₂, ⟨_, hy₂_reg⟩, hy₂w⟩
    have h1 : Q (u + d) = (g₁ : E) := by
      have hud : u + d = y₁ + (g₁ : E) := by
        change (g₁ : E) + w₁ = d at hw₁d
        change (-u) + y₁ = w₁ at hy₁w
        rw [← hw₁d, ← hy₁w]; abel
      rw [hud, hQ.map_add_mem y₁ g₁.2, mem_quantizerRegion_iff.mp hy₁_reg, zero_add]
    have h2 : Q (u + d) = (g₂ : E) := by
      have hud : u + d = y₂ + (g₂ : E) := by
        change (g₂ : E) + w₂ = d at hw₂d
        change (-u) + y₂ = w₂ at hy₂w
        rw [← hw₂d, ← hy₂w]; abel
      rw [hud, hQ.map_add_mem y₂ g₂.2, mem_quantizerRegion_iff.mp hy₂_reg, zero_add]
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hmeas_piece : ∀ g : L,
      MeasurableSet ((g +ᵥ ((-u) +ᵥ t')) ∩ quantizerRegion Q) := fun g ↦
    ((ht'.const_vadd (-u)).const_vadd g).inter hQ.measurableSet_quantizerRegion
  have hvol_eq : volume ((ditherRemainder Q u) ⁻¹' t ∩ quantizerRegion Q) =
      volume (t ∩ quantizerRegion Q) := by
    rw [hpre, measure_iUnion hdisj hmeas_piece,
      ← (hQ.isAddFundamentalDomain volume).measure_eq_tsum ((-u) +ᵥ t'), measure_vadd]
  rw [hvol_eq]

private lemma volume_preserving_neg :
    MeasurePreserving (fun x : E ↦ -x) volume volume := by
  refine ⟨measurable_neg, ?_⟩
  have hsmul : (fun x : E ↦ -x) = ((-1 : ℝ) • ·) := by ext x; simp
  rw [hsmul, Measure.map_addHaar_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

/-- Negation `x ↦ -x` preserves the uniform probability measure on `ZLattice.voronoiCell L`. -/
theorem measurePreserving_neg_uniformRegionMeasure_voronoiCell (L : Submodule ℤ E) :
    MeasurePreserving (fun x : E ↦ -x)
      (uniformRegionMeasure (ZLattice.voronoiCell L))
      (uniformRegionMeasure (ZLattice.voronoiCell L)) := by
  refine ⟨measurable_neg, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply measurable_neg ht, uniformRegionMeasure_apply _ (measurable_neg ht),
    uniformRegionMeasure_apply _ ht]
  have hpre : ((fun x : E ↦ -x) ⁻¹' t) ∩ ZLattice.voronoiCell L =
      (fun x : E ↦ -x) ⁻¹' (t ∩ ZLattice.voronoiCell L) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun _ ↦ ⟨fun hx ↦ ZLattice.neg_mem_voronoiCell hx,
      fun hx ↦ by simpa using ZLattice.neg_mem_voronoiCell hx⟩
  rw [hpre, (volume_preserving_neg).measure_preimage
    (ht.inter (ZLattice.isClosed_voronoiCell L).measurableSet).nullMeasurableSet]

/-- **Zamir–Feder Crypto Lemma (error form)**: for any minimum-distance quantizer `Q` of a full
discrete lattice `L`, `d ↦ Q (u + d) - (u + d)` preserves
`uniformRegionMeasure (quantizerRegion Q)`. -/
theorem measurePreserving_ditherError {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) (u : E) :
    MeasurePreserving (ditherError Q u)
      (uniformRegionMeasure (quantizerRegion Q))
      (uniformRegionMeasure (quantizerRegion Q)) := by
  have hcomp : ditherError Q u = (fun x : E ↦ -x) ∘ ditherRemainder Q u := by
    ext d; exact ditherError_eq_neg_ditherRemainder Q u d
  have hneg : MeasurePreserving (fun x : E ↦ -x)
      (uniformRegionMeasure (quantizerRegion Q))
      (uniformRegionMeasure (quantizerRegion Q)) := by
    simpa only [uniformRegionMeasure_quantizerRegion_eq_voronoiCell hQ] using
      measurePreserving_neg_uniformRegionMeasure_voronoiCell L
  rw [hcomp]
  exact hneg.comp (measurePreserving_ditherRemainder hQ.toIsLatticeQuantizer u)

/-- Zero mean of the subtractive dither error for any fixed input `u : E`. -/
theorem integral_ditherError_eq_zero {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) (u : E) :
    ∫ d, ditherError Q u d ∂(uniformRegionMeasure (quantizerRegion Q)) = 0 := by
  have hmp := measurePreserving_ditherError hQ u
  have h := hmp.hasLaw.integral_comp (f := id) aestronglyMeasurable_id
  dsimp only [Function.comp_def, id_eq] at h
  rw [h, integral_id_uniformRegionMeasure_quantizerRegion hQ]

/-- Second moment of the subtractive dither error for any fixed input `u : E`. -/
theorem integral_norm_sq_ditherError {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) (u : E) :
    ∫ d, ‖ditherError Q u d‖ ^ 2 ∂(uniformRegionMeasure (quantizerRegion Q)) =
      voronoiSecondMoment L := by
  have hmp := measurePreserving_ditherError hQ u
  have h := hmp.hasLaw.integral_comp (f := fun x : E ↦ ‖x‖ ^ 2)
    (continuous_norm.pow 2).aestronglyMeasurable
  dsimp only [Function.comp_def] at h
  rw [h, integral_norm_sq_uniformRegionMeasure_quantizerRegion,
    hQ.quantizerSecondMoment_eq_voronoiSecondMoment]

/-- Per-dimension second moment factorization of the fixed-input dither error second moment. -/
theorem integral_norm_sq_ditherError_eq_finrank_mul (hdim : 0 < Module.finrank ℝ E)
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) (u : E) :
    ∫ d, ‖ditherError Q u d‖ ^ 2 ∂(uniformRegionMeasure (quantizerRegion Q)) =
      (Module.finrank ℝ E : ℝ) * voronoiPerDimSecondMoment L := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  rw [integral_norm_sq_ditherError hQ u, voronoiPerDimSecondMoment_def, mul_div_cancel₀ _ hn]

end FixedInput
end CryptoLemma

section IndependentDither
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma measurePreserving_prod_ditherError {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) (ν : Measure E)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : E × E ↦ (p.1, ditherError Q p.1 p.2))
      (ν.prod (uniformRegionMeasure (quantizerRegion Q)))
      (ν.prod (uniformRegionMeasure (quantizerRegion Q))) := by
  let μD := uniformRegionMeasure (quantizerRegion Q)
  have _ : IsProbabilityMeasure μD :=
    isProbabilityMeasure_uniformRegionMeasure_quantizerRegion hQ.toIsLatticeQuantizer
  have hmeas : Measurable (fun p : E × E ↦ (p.1, ditherError Q p.1 p.2)) := by
    refine measurable_fst.prodMk ?_
    have hadd : Measurable (fun p : E × E ↦ p.1 + p.2) := continuous_add.measurable
    have hsub : (fun p : E × E ↦ ditherError Q p.1 p.2) =
        fun p ↦ Q (p.1 + p.2) - (p.1 + p.2) := by
      ext p; exact ditherError_apply Q p.1 p.2
    rw [hsub]
    exact (hQ.measurable.comp hadd).sub hadd
  refine ⟨hmeas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht))]
  have hfib : ∀ u : E,
      μD (Prod.mk u ⁻¹' ((fun p : E × E ↦ (p.1, ditherError Q p.1 p.2)) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ μD t) u := fun u ↦ by
    by_cases hu : u ∈ s
    · rw [Set.indicator_of_mem hu]
      have hset : Prod.mk u ⁻¹'
          ((fun p : E × E ↦ (p.1, ditherError Q p.1 p.2)) ⁻¹' (s ×ˢ t)) =
          ditherError Q u ⁻¹' t := by
        ext d; simp only [Set.mem_preimage, Set.mem_prod, hu, true_and]
      rw [hset, ← Measure.map_apply (measurable_ditherError hQ.toIsLatticeQuantizer u) ht,
        (measurePreserving_ditherError hQ u).map_eq]
    · rw [Set.indicator_of_notMem hu]
      have hset : Prod.mk u ⁻¹'
          ((fun p : E × E ↦ (p.1, ditherError Q p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext d; exact ⟨fun h ↦ absurd h.1 hu, False.elim⟩
      rw [hset, measure_empty]
  rw [lintegral_congr_ae (ae_of_all _ hfib), lintegral_indicator hs, setLIntegral_const,
    mul_comm]

private lemma hasLaw_prod_ditherError_comp {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E}
    (hU : AEMeasurable U P) (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P)
    (hUD : U ⟂ᵢ[P] D) :
    HasLaw (fun ω ↦ (U ω, ditherError Q (U ω) (D ω)))
      ((P.map U).prod (uniformRegionMeasure (quantizerRegion Q))) P := by
  have _ : IsProbabilityMeasure (uniformRegionMeasure (quantizerRegion Q)) :=
    isProbabilityMeasure_uniformRegionMeasure_quantizerRegion hQ.toIsLatticeQuantizer
  have _ : IsProbabilityMeasure P := hD.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_of_aemeasurable hU
  have hjoint : HasLaw (fun ω ↦ (U ω, D ω))
      ((P.map U).prod (uniformRegionMeasure (quantizerRegion Q))) P :=
    hUD.hasLaw_prod (hasLaw_map hU) hD
  exact (measurePreserving_prod_ditherError hQ (P.map U)).fun_comp_hasLaw hjoint

/-- **Marginal law of the dithered quantization error**: if `U` is a.e.-measurable, `D` is
uniform on `Ω(Q)`, and `U ⟂ᵢ[P] D`, then `ditherError Q (U ·) (D ·)` is uniform on `Ω(Q)`. -/
theorem hasLaw_ditherError_comp {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E} (hU : AEMeasurable U P)
    (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P) (hUD : U ⟂ᵢ[P] D) :
    HasLaw (fun ω ↦ ditherError Q (U ω) (D ω)) (uniformRegionMeasure (quantizerRegion Q)) P := by
  have _ : IsProbabilityMeasure (uniformRegionMeasure (quantizerRegion Q)) :=
    isProbabilityMeasure_uniformRegionMeasure_quantizerRegion hQ.toIsLatticeQuantizer
  have _ : IsProbabilityMeasure P := hD.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_of_aemeasurable hU
  exact (MeasureTheory.measurePreserving_snd (μ := P.map U)
    (ν := uniformRegionMeasure (quantizerRegion Q))).fun_comp_hasLaw
      (hasLaw_prod_ditherError_comp hQ hU hD hUD)

/-- **Independence of the dithered quantization error from the source**:
`U ⟂ᵢ[P] ditherError Q U D`. -/
theorem indepFun_ditherError_comp {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E} (hU : AEMeasurable U P)
    (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P) (hUD : U ⟂ᵢ[P] D) :
    U ⟂ᵢ[P] (fun ω ↦ ditherError Q (U ω) (D ω)) := by
  have _ : IsProbabilityMeasure (uniformRegionMeasure (quantizerRegion Q)) :=
    isProbabilityMeasure_uniformRegionMeasure_quantizerRegion hQ.toIsLatticeQuantizer
  have _ : IsProbabilityMeasure P := hD.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hU)
    (hasLaw_ditherError_comp hQ hU hD hUD)).mpr (hasLaw_prod_ditherError_comp hQ hU hD hUD)

/-- Integrability of the dithered quantization error `ω ↦ ditherError Q (U ω) (D ω)`. -/
theorem integrable_ditherError_comp {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E} (hU : AEMeasurable U P)
    (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P) (hUD : U ⟂ᵢ[P] D) :
    Integrable (fun ω ↦ ditherError Q (U ω) (D ω)) P := by
  have hIntV : Integrable id (uniformRegionMeasure (ZLattice.voronoiCell L)) :=
    integrable_uniformRegionMeasure_of_integrableOn (integrableOn_id_voronoiCell L)
  rw [← uniformRegionMeasure_quantizerRegion_eq_voronoiCell hQ] at hIntV
  exact (hasLaw_ditherError_comp hQ hU hD hUD).integrable hIntV

/-- Zero mean of the dithered quantization error `E[ditherError Q U D] = 0`. -/
theorem integral_ditherError_comp_eq_zero {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E}
    (hU : AEMeasurable U P) (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P)
    (hUD : U ⟂ᵢ[P] D) :
    ∫ ω, ditherError Q (U ω) (D ω) ∂P = 0 := by
  rw [(hasLaw_ditherError_comp hQ hU hD hUD).integral_eq,
    integral_id_uniformRegionMeasure_quantizerRegion hQ]

/-- Mean squared error of the dithered quantization error equals `voronoiSecondMoment L`. -/
theorem integral_norm_sq_ditherError_comp {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E}
    (hU : AEMeasurable U P) (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P)
    (hUD : U ⟂ᵢ[P] D) :
    ∫ ω, ‖ditherError Q (U ω) (D ω)‖ ^ 2 ∂P = voronoiSecondMoment L := by
  have hlaw := hasLaw_ditherError_comp hQ hU hD hUD
  have h := hlaw.integral_comp (f := fun x : E ↦ ‖x‖ ^ 2)
    (continuous_norm.pow 2).aestronglyMeasurable
  dsimp only [Function.comp_def] at h
  rw [h, integral_norm_sq_uniformRegionMeasure_quantizerRegion,
    hQ.quantizerSecondMoment_eq_voronoiSecondMoment]

/-- Per-dimension factorization of the mean squared dithered quantization error. -/
theorem integral_norm_sq_ditherError_comp_eq_finrank_mul (hdim : 0 < Module.finrank ℝ E)
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) {U D : Ω → E} (hU : AEMeasurable U P)
    (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P) (hUD : U ⟂ᵢ[P] D) :
    ∫ ω, ‖ditherError Q (U ω) (D ω)‖ ^ 2 ∂P =
      (Module.finrank ℝ E : ℝ) * voronoiPerDimSecondMoment L := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdim).ne'
  rw [integral_norm_sq_ditherError_comp hQ hU hD hUD, voronoiPerDimSecondMoment_def,
    mul_div_cancel₀ _ hn]

/-- Orthogonality of the dithered quantization error to any `(P.map U)`-measurable function
`g` with `Integrable (g ∘ U) P`: `∫ ω, ⟪g (U ω), ditherError Q (U ω) (D ω)⟫ ∂P = 0`. -/
theorem integral_inner_ditherError_comp_eq_zero {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E}
    (hU : AEMeasurable U P) (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P)
    (hUD : U ⟂ᵢ[P] D) {g : E → E} (hg : AEMeasurable g (P.map U))
    (hg_int : Integrable (fun ω ↦ g (U ω)) P) :
    ∫ ω, ⟪g (U ω), ditherError Q (U ω) (D ω)⟫ ∂P = 0 := by
  have hind := (indepFun_ditherError_comp hQ hU hD hUD).comp₀ hU
    (hasLaw_ditherError_comp hQ hU hD hUD).aemeasurable hg aemeasurable_id
  have hE_int := integrable_ditherError_comp hQ hU hD hUD
  have hbilin := hind.integral_bilin hg_int hE_int (innerSL ℝ)
  change ∫ ω, ⟪g (U ω), ditherError Q (U ω) (D ω)⟫ ∂P =
    ⟪∫ ω, g (U ω) ∂P, ∫ ω, ditherError Q (U ω) (D ω) ∂P⟫ at hbilin
  rw [hbilin, integral_ditherError_comp_eq_zero hQ hU hD hUD, inner_zero_right]

/-- Orthogonality of `U` and the dithered quantization error:
`∫ ω, ⟪U ω, ditherError Q (U ω) (D ω)⟫ ∂P = 0` whenever `Integrable U P`. -/
theorem integral_inner_id_ditherError_comp_eq_zero {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E}
    (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P) (hUD : U ⟂ᵢ[P] D)
    (hU_int : Integrable U P) :
    ∫ ω, ⟪U ω, ditherError Q (U ω) (D ω)⟫ ∂P = 0 :=
  integral_inner_ditherError_comp_eq_zero hQ hU_int.aemeasurable hD hUD aemeasurable_id hU_int

/-- Additive second-moment identity for subtractive dithered reconstruction
`Q (U + D) - D = U + ditherError Q U D`: when `‖U‖ ^ 2` is integrable,
`E[‖U + ditherError Q U D‖²] = E[‖U‖²] + E(L)`. -/
theorem integral_norm_sq_add_ditherError_comp {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsMinDistQuantizer L Q) {U D : Ω → E}
    (hU : AEMeasurable U P) (hD : HasLaw D (uniformRegionMeasure (quantizerRegion Q)) P)
    (hUD : U ⟂ᵢ[P] D) (hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P) :
    ∫ ω, ‖U ω + ditherError Q (U ω) (D ω)‖ ^ 2 ∂P =
      (∫ ω, ‖U ω‖ ^ 2 ∂P) + voronoiSecondMoment L := by
  have _ : IsProbabilityMeasure P :=
    have _ : IsProbabilityMeasure (uniformRegionMeasure (quantizerRegion Q)) :=
      isProbabilityMeasure_uniformRegionMeasure_quantizerRegion hQ.toIsLatticeQuantizer
    hD.isProbabilityMeasure
  have hU_memLp : MemLp U 2 P :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr hU_sq
  have hU_int : Integrable U P := hU_memLp.integrable (by norm_num)
  have hE_sq : Integrable (fun ω ↦ ‖ditherError Q (U ω) (D ω)‖ ^ 2) P := by
    have hIntV : Integrable (fun x : E ↦ ‖x‖ ^ 2)
        (uniformRegionMeasure (ZLattice.voronoiCell L)) :=
      integrable_uniformRegionMeasure_of_integrableOn (integrableOn_norm_sq_voronoiCell L)
    rw [← uniformRegionMeasure_quantizerRegion_eq_voronoiCell hQ] at hIntV
    exact (hasLaw_ditherError_comp hQ hU hD hUD).integrable_comp hIntV
  have hE_int : Integrable (fun ω ↦ ditherError Q (U ω) (D ω)) P :=
    integrable_ditherError_comp hQ hU hD hUD
  have h_inner_int : Integrable (fun ω ↦ 2 * ⟪U ω, ditherError Q (U ω) (D ω)⟫) P :=
    ((indepFun_ditherError_comp hQ hU hD hUD).integrable_bilin hU_int hE_int
      (innerSL ℝ)).const_mul 2
  have hexp : (fun ω ↦ ‖U ω + ditherError Q (U ω) (D ω)‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 + 2 * ⟪U ω, ditherError Q (U ω) (D ω)⟫) +
        ‖ditherError Q (U ω) (D ω)‖ ^ 2 := by
    ext ω; rw [norm_add_sq_real]
  have hadd1 : ∫ ω, ((‖U ω‖ ^ 2 + 2 * ⟪U ω, ditherError Q (U ω) (D ω)⟫) +
      ‖ditherError Q (U ω) (D ω)‖ ^ 2) ∂P =
      (∫ ω, (‖U ω‖ ^ 2 + 2 * ⟪U ω, ditherError Q (U ω) (D ω)⟫) ∂P) +
        ∫ ω, ‖ditherError Q (U ω) (D ω)‖ ^ 2 ∂P :=
    integral_add (hU_sq.add h_inner_int) hE_sq
  have hadd2 : ∫ ω, (‖U ω‖ ^ 2 + 2 * ⟪U ω, ditherError Q (U ω) (D ω)⟫) ∂P =
      (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, 2 * ⟪U ω, ditherError Q (U ω) (D ω)⟫ ∂P :=
    integral_add hU_sq h_inner_int
  rw [hexp, hadd1, hadd2, integral_const_mul,
    integral_inner_id_ditherError_comp_eq_zero hQ hD hUD hU_int, mul_zero, add_zero,
    integral_norm_sq_ditherError_comp hQ hU hD hUD]

end IndependentDither

end PaperLib.InformationTheory
end
