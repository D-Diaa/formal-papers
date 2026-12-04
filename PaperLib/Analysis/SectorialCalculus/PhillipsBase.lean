module

public import PaperLib.Analysis.OperatorSemigroup.ComplexDual
public import PaperLib.Analysis.SectorialCalculus.SemigroupLaplace
public import PaperLib.Analysis.SectorialCalculus.SpectralMapping
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Normed.Module.Dual.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Complex-Measure Phillips Calculus and Shift-Reflection Spectral Laws

Foundational complex-measure Hille–Phillips semigroup operators, complex Laplace–Stieltjes
transforms on `[0, ∞)`, and shift-reflection spectral identities for `c I - A`:

1. **Complex Laplace–Stieltjes transforms** (`MeasureTheory.complexLaplaceMeasure`) of complex Borel
   measures `ν : ComplexMeasure ℝ` on `[0, ∞)`, agreement with `laplaceMeasure` on positive
   measures, Radon–Nikodym representation against `ν.variation`, half-plane boundedness, and
   holomorphy on `{z : ℂ | -a < z.re}`.
2. **Shift-reflection spectral laws** for `c I - A = -LinearPMap.subScalar A c` across `spectrum`,
   `pointSpectrum`, `essentialSpectrum`, `extendedSpectrum`, and `extendedEssentialSpectrum`.
3. **Hille–Phillips complex-measure semigroup operators**
   (`StronglyContinuousSemigroup.complexMeasureSemigroupOp`) acting by vector-measure orbit
   integrals `∫_{[0, ∞)} S(t) x dν(t)`, total-variation operator-norm bounds, agreement with
   `semigroupAverage`, **Banach-transpose spectral invariance**, and **Davies–Phillips reflexive
   complex dual compatibility** `(∫ S(t) dν(t))* = ∫ S*(t) dν(t)`.
4. **Non-vacuity and hypothesis-sharpness witnesses**: non-positive signed Dirac difference
   `δ_1 - δ_2` and non-extensibility of `ℒ(δ_1)(z) = e^{-z}` to `E(Σ_θ)` for `θ ∈ (π / 2, π)`.

Haase compatibility with `extendedSectorCalc` and the resulting spectral and essential-spectral
mapping theorems are established in `PaperLib.Analysis.SectorialCalculus.PhillipsCalculus`.

## Main declarations

* `MeasureTheory.complexLaplaceMeasure`, `MeasureTheory.norm_complexLaplaceMeasure_le`,
  `MeasureTheory.differentiableOn_complexLaplaceMeasure_halfPlane`.
* `LinearPMap.spectrum_neg_subScalar`, `LinearPMap.pointSpectrum_neg_subScalar`,
  `LinearPMap.essentialSpectrum_neg_subScalar`, `LinearPMap.extendedSpectrum_neg_subScalar`,
  `LinearPMap.extendedEssentialSpectrum_neg_subScalar`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexMeasureSemigroupOp`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_complexMeasureSemigroupOp_le`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.complexMeasureSemigroupOp_withDensityᵥ_one`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.spectrum_precomp_complexMeasureSemigroupOp`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.precomp_complexMeasureSemigroupOp_eq`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexMeasureSemigroupOp_sub_dirac_witness`,
  `MeasureTheory.not_exists_extendedHInftySubalg_eq_complexLaplaceMeasure_dirac_one`.

## Source correspondence

* E. Hille and R. S. Phillips, *Functional Analysis and Semi-Groups*, AMS Colloq. Publ. 31, 1957,
  Chapter XV; E. B. Davies, *One-Parameter Semigroups*, Theorem 1.34.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open Complex (openSector closedSector sectorRay bcfZeroExtend HInftyBanachAlg
  extendedHInftySubalg I exp)
open scoped ENNReal NNReal Real OnePoint

/-! ### Part 1: Complex Laplace–Stieltjes transform of `ComplexMeasure ℝ` on `[0, ∞)` -/

namespace MeasureTheory

/-- Complex Laplace–Stieltjes transform `ℒν(z) := ∫ᵛ t in [0, ∞), exp (-z t) ∂[mul ℝ ℂ; ν]` of a
complex Borel measure `ν : ComplexMeasure ℝ` on `[0, ∞)`. -/
def complexLaplaceMeasure (ν : ComplexMeasure ℝ) (z : ℂ) : ℂ :=
  ∫ᵛ t in Ici (0 : ℝ), exp (-z * (t : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]

/-- Definitional unfolding of `complexLaplaceMeasure`. -/
theorem complexLaplaceMeasure_def (ν : ComplexMeasure ℝ) (z : ℂ) :
    complexLaplaceMeasure ν z =
      ∫ᵛ t in Ici (0 : ℝ), exp (-z * (t : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  rw [complexLaplaceMeasure]

/-- At `z = 0`, `complexLaplaceMeasure ν 0` evaluates to `ν([0, ∞))`. -/
@[simp, grind =]
theorem complexLaplaceMeasure_zero (ν : ComplexMeasure ℝ) :
    complexLaplaceMeasure ν 0 = ν (Ici (0 : ℝ)) := by
  rw [complexLaplaceMeasure_def]
  simp only [neg_zero, zero_mul, Complex.exp_zero]
  rw [VectorMeasure.integral_const,
    VectorMeasure.restrict_apply ν measurableSet_Ici MeasurableSet.univ, univ_inter,
    ContinuousLinearMap.mul_apply', one_mul]

/-- Restriction of `μ.withDensityᵥ f` to `[0, ∞)` equals `(μ.restrict [0, ∞)).withDensityᵥ f`. -/
theorem withDensityᵥ_restrict_Ici {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (μ.withDensityᵥ f).restrict (Ici (0 : ℝ)) = (μ.restrict (Ici (0 : ℝ))).withDensityᵥ f := by
  ext s hs
  rw [VectorMeasure.restrict_apply (μ.withDensityᵥ f) measurableSet_Ici hs,
    withDensityᵥ_apply hf (hs.inter measurableSet_Ici),
    withDensityᵥ_apply hf.integrableOn hs, Measure.restrict_restrict hs]

/-- For a finite positive measure `μ` viewed as `μ.withDensityᵥ (fun _ ↦ 1)`,
`complexLaplaceMeasure` coincides with `laplaceMeasure μ`. -/
@[simp]
theorem complexLaplaceMeasure_withDensityᵥ_one (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℂ) :
    complexLaplaceMeasure (μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ)) z = laplaceMeasure μ z := by
  rw [complexLaplaceMeasure_def, laplaceMeasure_def]
  change (∫ᵛ t, exp (-z * (t : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ;
    (μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ)).restrict (Ici (0 : ℝ))]) = _
  rw [withDensityᵥ_restrict_Ici (integrable_const (1 : ℂ)),
    VectorMeasure.integral_mul_withDensityᵥ_one]

/-- Radon–Nikodym representation of `complexLaplaceMeasure ν z` against `ν.variation`. -/
theorem complexLaplaceMeasure_eq_integral_variation (ν : ComplexMeasure ℝ) (z : ℂ) :
    complexLaplaceMeasure ν z =
      ∫ t in Ici (0 : ℝ), exp (-z * (t : ℂ)) * VectorMeasure.scalarRNDeriv ν ν.variation t
        ∂ν.variation := by
  set μ := ν.variation
  set ρ := VectorMeasure.scalarRNDeriv ν μ
  have hν_eq : μ.withDensityᵥ ρ = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν μ Measure.AbsolutelyContinuous.rfl
  have hres : ν.restrict (Ici (0 : ℝ)) = (μ.restrict (Ici (0 : ℝ))).withDensityᵥ ρ := by
    rw [← hν_eq]
    exact withDensityᵥ_restrict_Ici (VectorMeasure.integrable_scalarRNDeriv ν μ)
  rw [complexLaplaceMeasure_def]
  change (∫ᵛ t, exp (-z * (t : ℂ)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν.restrict (Ici (0 : ℝ))]) = _
  rw [hres, VectorMeasure.integral_mul_withDensityᵥ
    (VectorMeasure.integrable_scalarRNDeriv ν μ).integrableOn]

/-- Half-plane norm bound `‖complexLaplaceMeasure ν z‖ ≤ ∫_{[0, ∞)} e^{a t} d|ν|(t)` whenever
`Re z ≥ -a`. -/
theorem norm_complexLaplaceMeasure_le {ν : ComplexMeasure ℝ} {a : ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation)
    {z : ℂ} (hz : -a ≤ z.re) :
    ‖complexLaplaceMeasure ν z‖ ≤ ∫ t in Ici (0 : ℝ), Real.exp (a * t) ∂ν.variation := by
  rw [complexLaplaceMeasure_eq_integral_variation]
  have hae_norm : ∀ᵐ t ∂ν.variation.restrict (Ici (0 : ℝ)),
      ‖VectorMeasure.scalarRNDeriv ν ν.variation t‖ = 1 :=
    ae_restrict_of_ae (VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν)
  refine norm_integral_le_of_norm_le hν ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici, hae_norm] with t (ht : 0 ≤ t) hρ
  rw [norm_mul, hρ, mul_one, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)

/-- **Holomorphy of the complex Laplace–Stieltjes transform on open half-planes**: if
`∫_{[0, ∞)} e^{a t} d|ν|(t) < ∞`, then `complexLaplaceMeasure ν` is complex differentiable on the
open right half-plane `{z : ℂ | -a < z.re}`. -/
theorem differentiableOn_complexLaplaceMeasure_halfPlane {ν : ComplexMeasure ℝ} {a : ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) :
    DifferentiableOn ℂ (complexLaplaceMeasure ν) {z : ℂ | -a < z.re} := by
  intro z₀ hz₀
  set μ₀ := ν.variation.restrict (Ici (0 : ℝ))
  set ρ := VectorMeasure.scalarRNDeriv ν ν.variation
  have hz₀_lt : -a < z₀.re := hz₀
  set δ : ℝ := (z₀.re + a) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hs_nhds : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ_pos
  have hρ_meas : AEStronglyMeasurable ρ μ₀ :=
    (VectorMeasure.integrable_scalarRNDeriv ν ν.variation).integrableOn.aestronglyMeasurable
  have hae_norm : ∀ᵐ t ∂μ₀, ‖ρ t‖ = 1 :=
    ae_restrict_of_ae (VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν)
  let bound : ℝ → ℝ := fun t ↦ |t| * Real.exp ((a - δ) * t)
  have hbound_int : Integrable bound μ₀ := by
    have hlin_le : ∀ t : ℝ, 0 ≤ t → t * Real.exp ((a - δ) * t) ≤ δ⁻¹ * Real.exp (a * t) :=
      fun t ht ↦ by
        have h1 : δ * t ≤ Real.exp (δ * t) := (Real.add_one_le_exp (δ * t)).trans' (by linarith)
        have h2 : t ≤ δ⁻¹ * Real.exp (δ * t) := by
          rw [← div_eq_inv_mul, le_div_iff₀' hδ_pos]; exact h1
        calc t * Real.exp ((a - δ) * t)
            ≤ (δ⁻¹ * Real.exp (δ * t)) * Real.exp ((a - δ) * t) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
          _ = δ⁻¹ * Real.exp (a * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine (hν.const_mul δ⁻¹).mono' ?_ ?_
    · exact ((continuous_abs.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
      dsimp only [bound]
      rw [abs_of_nonneg ht, Real.norm_of_nonneg (mul_nonneg ht (Real.exp_nonneg _))]
      exact hlin_le t ht
  let F : ℂ → ℝ → ℂ := fun z t ↦ exp (-z * (t : ℂ)) * ρ t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (-(t : ℂ) * exp (-z * (t : ℂ))) * ρ t
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ₀ := fun z ↦
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      ).aestronglyMeasurable).mul hρ_meas
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ₀ :=
    (((Complex.continuous_ofReal.neg).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).mul hρ_meas
  have hF_int : Integrable (F z₀) μ₀ := by
    refine hν.mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici, hae_norm] with t (ht : 0 ≤ t) hρt
    dsimp only [F]
    rw [norm_mul, hρt, mul_one, Complex.norm_exp, show (-z₀ * (t : ℂ)).re = -z₀.re * t by simp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  have h_bound : ∀ᵐ t ∂μ₀, ∀ z ∈ Metric.ball z₀ δ, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, hae_norm] with t (ht : 0 ≤ t) hρt z hz
    have hdist : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using hz
    have hre_sub : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hre_ge : -a + δ ≤ z.re := by
      have h1 := (abs_le.mp hre_sub).1
      dsimp [δ] at hdist ⊢; linarith
    dsimp only [F', bound]
    rw [norm_mul, hρt, mul_one, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)) (abs_nonneg t)
  have h_diff : ∀ᵐ t ∂μ₀, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · t) (F' z t) z := by
    refine Eventually.of_forall fun t z _ ↦ ?_
    have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
      have h0 := ((hasDerivAt_id z).mul_const (-(t : ℂ)))
      refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun w : ℂ ↦ ?_)).congr_deriv ?_
      · dsimp only [id]; ring
      · simp
    exact (hd1.cexp.congr_deriv (mul_comm _ _)).mul_const (ρ t)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq : complexLaplaceMeasure ν = fun z ↦ ∫ t, F z t ∂μ₀ :=
    funext fun z ↦ complexLaplaceMeasure_eq_integral_variation ν z
  rw [heq]
  exact hd.differentiableAt.differentiableWithinAt

end MeasureTheory

/-! ### Part 2: Shift-reflection spectral laws for `c I - A = -LinearPMap.subScalar A c` -/

namespace LinearPMap

section NegSubScalarSpectra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Domain equality `(-subScalar A c).domain = A.domain`. -/
private lemma neg_subScalar_domain (A : X →ₗ.[ℂ] X) (c : ℂ) :
    (-subScalar A c).domain = A.domain := by
  rw [neg_domain, subScalar_domain]

/-- Membership equivalence `v ∈ (-subScalar A c).domain ↔ v ∈ A.domain`. -/
private lemma mem_neg_subScalar_domain_iff (A : X →ₗ.[ℂ] X) (c : ℂ) {v : X} :
    v ∈ (-subScalar A c).domain ↔ v ∈ A.domain := by
  rw [neg_subScalar_domain]

/-- Resolvent-set reflection `z ∈ (-subScalar A c).resolventSet ↔ c - z ∈ A.resolventSet`. -/
@[simp]
theorem mem_resolventSet_neg_subScalar_iff (A : X →ₗ.[ℂ] X) (c z : ℂ) :
    z ∈ (-subScalar A c).resolventSet ↔ c - z ∈ A.resolventSet := by
  rw [show z = -(-z) from (neg_neg z).symm, mem_resolventSet_neg_iff,
    TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, neg_neg, add_comm, sub_eq_add_neg]

/-- **Spectrum reflection under `c I - A`**:
`(-subScalar A c).spectrum = (fun w : ℂ ↦ c - w) '' A.spectrum`. -/
theorem spectrum_neg_subScalar (A : X →ₗ.[ℂ] X) (c : ℂ) :
    (-subScalar A c).spectrum = (fun w : ℂ ↦ c - w) '' A.spectrum := by
  ext z
  rw [mem_spectrum_iff, mem_resolventSet_neg_subScalar_iff, ← mem_spectrum_iff]
  refine ⟨fun hz ↦ ⟨c - z, hz, sub_sub_cancel c z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩; rwa [sub_sub_cancel]

/-- **Point-spectrum reflection under `c I - A`**:
`(-subScalar A c).pointSpectrum = (fun w : ℂ ↦ c - w) '' A.pointSpectrum`. -/
theorem pointSpectrum_neg_subScalar (A : X →ₗ.[ℂ] X) (c : ℂ) :
    (-subScalar A c).pointSpectrum = (fun w : ℂ ↦ c - w) '' A.pointSpectrum := by
  ext z
  simp only [mem_pointSpectrum_iff, mem_image]
  constructor
  · rintro ⟨x, hx0, hAx⟩
    have hxA : (x : X) ∈ A.domain := (mem_neg_subScalar_domain_iff A c).mp x.2
    have hneg : -(A ⟨x, hxA⟩ - c • (x : X)) = z • (x : X) := by
      simpa only [neg_apply, subScalar_apply] using hAx
    have h1 : A ⟨x, hxA⟩ = (c - z) • (x : X) := by
      rw [sub_smul]
      exact sub_eq_zero.mp (by rw [← hneg]; abel)
    exact ⟨c - z, ⟨⟨x, hxA⟩, hx0, h1⟩, sub_sub_cancel c z⟩
  · rintro ⟨w, ⟨x, hx0, hAx⟩, rfl⟩
    refine ⟨⟨x, (mem_neg_subScalar_domain_iff A c).mpr x.2⟩, hx0, ?_⟩
    rw [neg_apply, subScalar_apply]
    change -(A x - c • (x : X)) = (c - w) • (x : X)
    rw [hAx, sub_smul]; abel

/-- Pointwise identity `(-subScalar A c).shiftLinearMap z x = -A.shiftLinearMap (c - z) x`. -/
theorem shiftLinearMap_neg_subScalar_apply (A : X →ₗ.[ℂ] X) (c z : ℂ) (x : A.domain) :
    (-subScalar A c).shiftLinearMap z ⟨x, by rw [neg_domain, subScalar_domain]; exact x.2⟩ =
      -A.shiftLinearMap (c - z) x := by
  rw [shiftLinearMap_apply, shiftLinearMap_apply, neg_apply, subScalar_apply]
  change z • (x : X) - (-(A x - c • (x : X))) = -((c - z) • (x : X) - A x)
  rw [sub_smul]; abel

/-- Range equality for `(-subScalar A c).shiftLinearMap z` and `A.shiftLinearMap (c - z)`. -/
theorem range_shiftLinearMap_neg_subScalar (A : X →ₗ.[ℂ] X) (c z : ℂ) :
    LinearMap.range ((-subScalar A c).shiftLinearMap z) =
      LinearMap.range (A.shiftLinearMap (c - z)) := by
  ext y
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    have hxA : (x : X) ∈ A.domain := (mem_neg_subScalar_domain_iff A c).mp x.2
    let xA : A.domain := ⟨x, hxA⟩
    refine ⟨-xA, ?_⟩
    have hsub : x = ⟨xA, (mem_neg_subScalar_domain_iff A c).mpr xA.2⟩ := Subtype.ext rfl
    rw [(A.shiftLinearMap (c - z)).map_neg, ← shiftLinearMap_neg_subScalar_apply A c z xA,
      ← hsub, hx]
  · rintro ⟨x, hx⟩
    let x' : (-subScalar A c).domain := ⟨x, (mem_neg_subScalar_domain_iff A c).mpr x.2⟩
    refine ⟨-x', ?_⟩
    rw [((-subScalar A c).shiftLinearMap z).map_neg,
      shiftLinearMap_neg_subScalar_apply A c z x, neg_neg, hx]

/-- Fredholm equivalence `(-subScalar A c).IsFredholmShift z ↔ A.IsFredholmShift (c - z)`. -/
theorem isFredholmShift_neg_subScalar_iff (A : X →ₗ.[ℂ] X) (c z : ℂ) :
    (-subScalar A c).IsFredholmShift z ↔ A.IsFredholmShift (c - z) := by
  rw [isFredholmShift_iff, isFredholmShift_iff, range_shiftLinearMap_neg_subScalar]
  let e : LinearMap.ker ((-subScalar A c).shiftLinearMap z) ≃ₗ[ℂ]
      LinearMap.ker (A.shiftLinearMap (c - z)) :=
    { toFun := fun x ↦
        let hxA : (x.1 : X) ∈ A.domain := (mem_neg_subScalar_domain_iff A c).mp x.1.2
        ⟨⟨x.1, hxA⟩, LinearMap.mem_ker.mpr <| neg_eq_zero.mp <| by
          have hsub : x.1 = ⟨x.1, (mem_neg_subScalar_domain_iff A c).mpr hxA⟩ := Subtype.ext rfl
          rw [← shiftLinearMap_neg_subScalar_apply A c z ⟨x.1, hxA⟩, ← hsub]
          exact LinearMap.mem_ker.mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, (mem_neg_subScalar_domain_iff A c).mpr x.1.2⟩,
        LinearMap.mem_ker.mpr <| by
          rw [shiftLinearMap_neg_subScalar_apply A c z x.1, LinearMap.mem_ker.mp x.2, neg_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  exact and_congr_right' (and_congr_left'
    ⟨fun hfd ↦ @LinearEquiv.finiteDimensional _ _ _ _ _ _ _ _ e hfd,
      fun hfd ↦ @LinearEquiv.finiteDimensional _ _ _ _ _ _ _ _ e.symm hfd⟩)

/-- **Essential-spectrum reflection under `c I - A`**:
`(-subScalar A c).essentialSpectrum = (fun w : ℂ ↦ c - w) '' A.essentialSpectrum`. -/
theorem essentialSpectrum_neg_subScalar (A : X →ₗ.[ℂ] X) (c : ℂ) :
    (-subScalar A c).essentialSpectrum = (fun w : ℂ ↦ c - w) '' A.essentialSpectrum := by
  ext z
  rw [mem_essentialSpectrum_iff, isFredholmShift_neg_subScalar_iff, ← mem_essentialSpectrum_iff]
  refine ⟨fun hz ↦ ⟨c - z, hz, sub_sub_cancel c z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩; rwa [sub_sub_cancel]

/-- **Extended-spectrum reflection under `c I - A`**:
`(-subScalar A c).extendedSpectrum = OnePoint.map (fun w : ℂ ↦ c - w) '' A.extendedSpectrum`. -/
theorem extendedSpectrum_neg_subScalar (A : X →ₗ.[ℂ] X) (c : ℂ) :
    (-subScalar A c).extendedSpectrum =
      OnePoint.map (fun w : ℂ ↦ c - w) '' A.extendedSpectrum := by
  ext p
  cases p with
  | infty =>
    simp only [infty_mem_extendedSpectrum_iff, neg_subScalar_domain, mem_image]
    constructor
    · intro hinf
      refine ⟨∞, (infty_mem_extendedSpectrum_iff A).mpr fun ⟨hdom, T, hT⟩ ↦ hinf ⟨hdom,
        c • ContinuousLinearMap.id ℂ X - T, fun x ↦ ?_⟩, rfl⟩
      have hxA : (x : X) ∈ A.domain := (mem_neg_subScalar_domain_iff A c).mp x.2
      rw [neg_apply, subScalar_apply, FunLike.coe_sub, Pi.sub_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
      change -(A ⟨x, hxA⟩ - c • (x : X)) = c • (x : X) - T x
      rw [hT ⟨x, hxA⟩]; abel
    · rintro ⟨q, hq, hmap⟩
      cases q with
      | coe w => simp at hmap
      | infty =>
        rw [infty_mem_extendedSpectrum_iff] at hq
        refine fun ⟨hdom, T, hT⟩ ↦ hq ⟨hdom, c • ContinuousLinearMap.id ℂ X - T, fun x ↦ ?_⟩
        have h1 : -(A x - c • (x : X)) = T x := by
          simpa only [neg_apply, subScalar_apply] using
            hT ⟨x, (mem_neg_subScalar_domain_iff A c).mpr x.2⟩
        rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply]
        exact sub_eq_zero.mp (by rw [← h1]; abel)
  | coe z =>
    simp only [coe_mem_extendedSpectrum_iff, spectrum_neg_subScalar, mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w : OnePoint ℂ), (coe_mem_extendedSpectrum_iff A w).mpr hw, rfl⟩
    · rintro ⟨q, hq, hmap⟩
      cases q with
      | infty => simp at hmap
      | coe w =>
        rw [OnePoint.map_some, OnePoint.coe_eq_coe] at hmap
        exact ⟨w, (coe_mem_extendedSpectrum_iff A w).mp hq, hmap⟩

/-- **Extended essential-spectrum reflection under `c I - A`**:
`(-subScalar A c).extendedEssentialSpectrum =
OnePoint.map (fun w : ℂ ↦ c - w) '' A.extendedEssentialSpectrum`. -/
theorem extendedEssentialSpectrum_neg_subScalar (A : X →ₗ.[ℂ] X) (c : ℂ) :
    (-subScalar A c).extendedEssentialSpectrum =
      OnePoint.map (fun w : ℂ ↦ c - w) '' A.extendedEssentialSpectrum := by
  ext p
  cases p with
  | infty =>
    rw [infty_mem_extendedEssentialSpectrum_iff, neg_subScalar_domain]
    simp only [mem_image]
    constructor
    · intro hinf
      exact ⟨∞, (infty_mem_extendedEssentialSpectrum_iff A).mpr hinf, rfl⟩
    · rintro ⟨q, hq, hmap⟩
      cases q with
      | coe w => simp at hmap
      | infty => exact (infty_mem_extendedEssentialSpectrum_iff A).mp hq
  | coe z =>
    simp only [coe_mem_extendedEssentialSpectrum_iff, essentialSpectrum_neg_subScalar, mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w : OnePoint ℂ), (coe_mem_extendedEssentialSpectrum_iff A w).mpr hw, rfl⟩
    · rintro ⟨q, hq, hmap⟩
      cases q with
      | infty => simp at hmap
      | coe w =>
        rw [OnePoint.map_some, OnePoint.coe_eq_coe] at hmap
        exact ⟨w, (coe_mem_extendedEssentialSpectrum_iff A w).mp hq, hmap⟩

end NegSubScalarSpectra
end LinearPMap

/-! ### Part 3: Hille–Phillips complex-measure semigroup operator and complex dual compatibility -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Vector-measure integrability of every semigroup orbit `t ↦ S.realOperator t x` on `[0, ∞)`
whenever `t ↦ e^{a t}` is integrable on `[0, ∞)` against `ν.variation`. -/
theorem integrableOn_complexMeasure_orbit (S : StronglyContinuousSemigroup X) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) (x : X) :
    ν.IntegrableOn (fun t : ℝ ↦ S.realOperator t x) (Ici 0) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ici]
  exact S.integrableOn_semigroup_orbit hbound hν x

/-- Polar Radon–Nikodym representation of the vector-measure semigroup orbit integral as a Bochner
integral against `ν.variation`. -/
theorem vectorMeasure_setIntegral_realOperator_eq_bochner (S : StronglyContinuousSemigroup X)
    {a M : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) (x : X) :
    (∫ᵛ t in Ici (0 : ℝ), S.realOperator t x
        ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν]) =
      ∫ t in Ici (0 : ℝ),
        VectorMeasure.scalarRNDeriv ν ν.variation t • S.realOperator t x ∂ν.variation := by
  set μ := ν.variation
  set ρ := VectorMeasure.scalarRNDeriv ν μ
  have hν_eq : μ.withDensityᵥ ρ = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν μ Measure.AbsolutelyContinuous.rfl
  have hres : ν.restrict (Ici (0 : ℝ)) = (μ.restrict (Ici (0 : ℝ))).withDensityᵥ ρ := by
    rw [← hν_eq]
    exact withDensityᵥ_restrict_Ici (VectorMeasure.integrable_scalarRNDeriv ν μ)
  have hint_w : ((μ.restrict (Ici (0 : ℝ))).withDensityᵥ ρ).Integrable
      (fun t : ℝ ↦ S.realOperator t x) := by
    rw [← hres]; exact S.integrableOn_complexMeasure_orbit hbound hν x
  change (∫ᵛ t, S.realOperator t x
    ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν.restrict (Ici (0 : ℝ))]) = _
  rw [hres, VectorMeasure.integral_withDensityᵥ _
    (VectorMeasure.integrable_scalarRNDeriv ν μ).integrableOn hint_w]
  rfl

/-- **Hille–Phillips complex-measure semigroup operator**
`∫_{[0, ∞)} S(t) dν(t) ∈ X →L[ℂ] X` for an exponentially bounded complex-linear `C₀`-semigroup `S`
and a complex Borel measure `ν : ComplexMeasure ℝ` with `∫_{[0, ∞)} e^{a t} d|ν|(t) < ∞`. -/
def complexMeasureSemigroupOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {a M : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) :
    X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ᵛ t in Ici (0 : ℝ), S.realOperator t x
        ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν]
      map_add' := fun x y ↦ by
        simp only [ContinuousLinearMap.map_add]
        exact VectorMeasure.integral_fun_add
          (S.integrableOn_complexMeasure_orbit hbound hν x)
          (S.integrableOn_complexMeasure_orbit hbound hν y)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [S.vectorMeasure_setIntegral_realOperator_eq_bochner hbound hν (c • x),
          S.vectorMeasure_setIntegral_realOperator_eq_bochner hbound hν x,
          ← integral_smul c]
        refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
        rw [hS.realOperator_map_smul, smul_comm] }
    (M * ∫ t in Ici (0 : ℝ), Real.exp (a * t) ∂ν.variation) (fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [S.vectorMeasure_setIntegral_realOperator_eq_bochner hbound hν x]
      have hae_norm : ∀ᵐ t ∂ν.variation.restrict (Ici (0 : ℝ)),
          ‖VectorMeasure.scalarRNDeriv ν ν.variation t‖ = 1 :=
        ae_restrict_of_ae (VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν)
      refine (norm_integral_le_of_norm_le (hν.const_mul (M * ‖x‖)) ?_).trans_eq
        (by rw [integral_const_mul]; ring)
      filter_upwards [ae_restrict_mem measurableSet_Ici, hae_norm] with t (ht : 0 ≤ t) hρ
      rw [norm_smul, hρ, one_mul]
      exact ((S.realOperator t).le_opNorm x).trans <|
        (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x)).trans_eq (by ring))

/-- Pointwise evaluation of `complexMeasureSemigroupOp`. -/
@[simp, grind =]
theorem complexMeasureSemigroupOp_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) (x : X) :
    S.complexMeasureSemigroupOp hS hbound hν x =
      ∫ᵛ t in Ici (0 : ℝ), S.realOperator t x
        ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν] := by
  rw [complexMeasureSemigroupOp]; rfl

/-- Definitional characterization of `complexMeasureSemigroupOp`. -/
theorem complexMeasureSemigroupOp_def (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) (x : X) :
    S.complexMeasureSemigroupOp hS hbound hν x =
      ∫ᵛ t in Ici (0 : ℝ), S.realOperator t x
        ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν] :=
  S.complexMeasureSemigroupOp_apply hS hbound hν x

/-- Total-variation operator-norm bound
`‖S.complexMeasureSemigroupOp hS hbound hν‖ ≤ M * ∫_{[0, ∞)} e^{a t} d|ν|(t)`. -/
theorem norm_complexMeasureSemigroupOp_le (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) :
    ‖S.complexMeasureSemigroupOp hS hbound hν‖ ≤
      M * ∫ t in Ici (0 : ℝ), Real.exp (a * t) ∂ν.variation :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg
    ((norm_nonneg (S.realOperator 0)).trans (by simpa using hbound 0 le_rfl))
    (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ Real.exp_nonneg _)) _

/-- For a finite positive measure `μ` viewed as `μ.withDensityᵥ (fun _ ↦ 1)`,
`complexMeasureSemigroupOp` agrees with `semigroupAverage`. -/
@[simp]
theorem complexMeasureSemigroupOp_withDensityᵥ_one (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) μ) :
    S.complexMeasureSemigroupOp hS hbound
        (ν := μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ))
        (by simpa [Measure.variation_withDensityᵥ_one] using hμ) =
      S.semigroupAverage hS hbound hμ := by
  ext x
  have hν' : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0)
      (μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ)).variation := by
    simpa [Measure.variation_withDensityᵥ_one] using hμ
  rw [complexMeasureSemigroupOp_apply, semigroupAverage_apply,
    S.vectorMeasure_setIntegral_realOperator_eq_bochner hbound hν' x]
  have hvar : (μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ)).variation = μ :=
    Measure.variation_withDensityᵥ_one
  have hrn : VectorMeasure.scalarRNDeriv (μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ)) μ =ᵐ[μ]
      fun _ : ℝ ↦ (1 : ℂ) :=
    ((VectorMeasure.withDensityᵥ_eq_iff_ae_eq_scalarRNDeriv
      (μ.withDensityᵥ fun _ : ℝ ↦ (1 : ℂ)) μ
      (by rw [hvar]) (integrable_const (1 : ℂ))).mp rfl).symm
  rw [hvar]
  refine setIntegral_congr_ae measurableSet_Ici (hrn.mono fun t ht _ ↦ ?_)
  rw [ht, one_smul]

/-- **Unconditional Banach-transpose spectral invariance for Hille–Phillips operators** on any
complex Banach space `X`: `σ((∫ S(t) dν(t))*) = σ(∫ S(t) dν(t))`. -/
theorem spectrum_precomp_complexMeasureSemigroupOp
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) :
    _root_.spectrum ℂ
        (ContinuousLinearMap.precomp ℂ (S.complexMeasureSemigroupOp hS hbound hν) :
          StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      _root_.spectrum ℂ (S.complexMeasureSemigroupOp hS hbound hν) :=
  ContinuousLinearMap.spectrum_precomp (S.complexMeasureSemigroupOp hS hbound hν)

/-- **Davies–Phillips reflexive complex dual compatibility for Hille–Phillips operators**: when `X`
is reflexive over `ℂ`, the Banach transpose `(∫_{[0, ∞)} S(t) dν(t))*` equals the Hille–Phillips
operator `∫_{[0, ∞)} S*(t) dν(t)` of `S.complexDualSemigroup hS hrefl`. -/
theorem precomp_complexMeasureSemigroupOp_eq
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {a M : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : ComplexMeasure ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν.variation) :
    ContinuousLinearMap.precomp ℂ (S.complexMeasureSemigroupOp hS hbound hν) =
      (S.complexDualSemigroup hS hrefl).complexMeasureSemigroupOp
        (S.isComplexLinear_complexDualSemigroup hS hrefl)
        (M := M)
        (fun t ht ↦ by rw [S.norm_complexDualSemigroup_realOperator hS hrefl]; exact hbound t ht)
        hν := by
  ext φ x
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    complexMeasureSemigroupOp_apply, complexMeasureSemigroupOp_apply]
  have hbd_dual : ∀ t : ℝ, 0 ≤ t →
      ‖(S.complexDualSemigroup hS hrefl).realOperator t‖ ≤ M * Real.exp (a * t) :=
    fun t ht ↦ by rw [S.norm_complexDualSemigroup_realOperator hS hrefl]; exact hbound t ht
  have hφ_int : ν.IntegrableOn
      (fun t : ℝ ↦ (S.complexAdjointRealOp hS t).restrictScalars ℝ φ) (Ici 0) := by
    simpa only [S.complexDualSemigroup_realOperator hS hrefl] using
      (S.complexDualSemigroup hS hrefl).integrableOn_complexMeasure_orbit hbd_dual hν φ
  have h_eq := S.apply_vectorMeasure_setIntegral_realOperator hS φ x
    (S.integrableOn_complexMeasure_orbit hbound hν x) hφ_int
  simpa only [S.complexDualSemigroup_realOperator hS hrefl] using h_eq

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Part 4: Non-vacuity and hypothesis-sharpness witnesses -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Non-vacuity witness on a genuine non-positive signed complex measure `ν = δ_1 - δ_2`: for the
exponential semigroup `S(t) = e^{-t} id_X` on any nontrivial complex Banach space `X`,
`S.complexMeasureSemigroupOp` evaluates to `(e^{-1} - e^{-2}) • id_X ≠ 0`. -/
theorem complexMeasureSemigroupOp_sub_dirac_witness
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] :
    let S := (StronglyContinuousSemigroup.id X).expShift 1
    have hS : S.IsComplexLinear :=
      (StronglyContinuousSemigroup.id X).isComplexLinear_iff.mpr
        (fun t c x ↦ by rw [id_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply])
        |>.expShift 1
    have hbd : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ 1 * Real.exp (0 * t) := fun t ht ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      rw [show S = (StronglyContinuousSemigroup.id X).expShift 1 from rfl,
        (StronglyContinuousSemigroup.id X).expShift_realOperator_of_nonneg 1 t ht,
        norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hid_le : ‖(StronglyContinuousSemigroup.id X).realOperator t‖ ≤ 1 := by
        rw [realOperator_def, id_apply]; exact ContinuousLinearMap.norm_id_le
      exact (mul_le_mul_of_nonneg_left hid_le (Real.exp_nonneg _)).trans
        (by rw [mul_one, Real.exp_le_one_iff]; linarith)
    let ν : ComplexMeasure ℝ :=
      (Measure.dirac (1 : ℝ)).withDensityᵥ (fun _ ↦ (1 : ℂ)) -
        (Measure.dirac (2 : ℝ)).withDensityᵥ (fun _ ↦ (1 : ℂ))
    have hν : IntegrableOn (fun t : ℝ ↦ Real.exp (0 * t)) (Ici 0) ν.variation := by
      have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
      simpa only [zero_mul, Real.exp_zero] using
        (integrable_const (1 : ℝ) (μ := ν.variation)).integrableOn
    S.complexMeasureSemigroupOp hS hbd hν =
        (((Real.exp (-1) - Real.exp (-2) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ X ∧
      S.complexMeasureSemigroupOp hS hbd hν ≠ 0 := by
  intro S hS hbd ν hν
  have heq : S.complexMeasureSemigroupOp hS hbd hν =
      (((Real.exp (-1) - Real.exp (-2) : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ X := by
    let ν₁ : ComplexMeasure ℝ := (Measure.dirac (1 : ℝ)).withDensityᵥ (fun _ ↦ (1 : ℂ))
    let ν₂ : ComplexMeasure ℝ := (Measure.dirac (2 : ℝ)).withDensityᵥ (fun _ ↦ (1 : ℂ))
    have hbd_dir (c : ℝ) : IntegrableOn (fun t : ℝ ↦ Real.exp (0 * t)) (Ici 0)
        (Measure.dirac c) := by
      simpa only [zero_mul, Real.exp_zero] using
        (integrable_const (1 : ℝ) (μ := Measure.dirac c)).integrableOn
    ext x
    rw [complexMeasureSemigroupOp_apply]
    have hres_sub : ν.restrict (Ici 0) = ν₁.restrict (Ici 0) - ν₂.restrict (Ici 0) := by
      ext s hs; simp [ν, ν₁, ν₂]
    have hi1 : (ν₁.restrict (Ici 0)).Integrable (fun t : ℝ ↦ S.realOperator t x) :=
      S.integrableOn_complexMeasure_orbit hbd
        (ν := ν₁) (by simp [ν₁, Measure.variation_withDensityᵥ_one]) x
    have hi2 : (ν₂.restrict (Ici 0)).Integrable (fun t : ℝ ↦ S.realOperator t x) :=
      S.integrableOn_complexMeasure_orbit hbd
        (ν := ν₂) (by simp [ν₂, Measure.variation_withDensityᵥ_one]) x
    change (∫ᵛ t, S.realOperator t x
      ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] X →L[ℝ] X).flip; ν.restrict (Ici 0)]) = _
    rw [hres_sub, VectorMeasure.integral_sub_vectorMeasure hi1 hi2]
    change ((S.complexMeasureSemigroupOp hS hbd (by simp)) x) -
      ((S.complexMeasureSemigroupOp hS hbd (by simp)) x) = _
    rw [congrArg (fun T : X →L[ℂ] X ↦ T x)
          (S.complexMeasureSemigroupOp_withDensityᵥ_one hS hbd (hbd_dir 1)),
        congrArg (fun T : X →L[ℂ] X ↦ T x)
          (S.complexMeasureSemigroupOp_withDensityᵥ_one hS hbd (hbd_dir 2)),
        semigroupAverage_apply, semigroupAverage_apply,
        setIntegral_dirac (fun t ↦ S.realOperator t x) 1 (Ici (0 : ℝ)),
        setIntegral_dirac (fun t ↦ S.realOperator t x) 2 (Ici (0 : ℝ))]
    simp only [mem_Ici, zero_le_one, zero_le_two, ↓reduceIte]
    dsimp only [S]
    rw [(StronglyContinuousSemigroup.id X).expShift_realOperator_apply_of_nonneg 1 1 zero_le_one,
      (StronglyContinuousSemigroup.id X).expShift_realOperator_apply_of_nonneg 1 2 zero_le_two]
    simp only [realOperator_def, id_apply, ContinuousLinearMap.id_apply, mul_one, one_mul,
      ← Complex.coe_smul, Complex.ofReal_sub, sub_smul, sub_apply, smul_apply]
  refine ⟨heq, ?_⟩
  rw [heq]
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  intro h0
  have hx0 := congrArg (fun T : X →L[ℂ] X ↦ T x) h0
  simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply,
    smul_eq_zero, Complex.ofReal_eq_zero] at hx0
  rcases hx0 with hsc | hxx
  · exact (ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)))) hsc
  · exact hx hxx

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace MeasureTheory

/-- **Hypothesis-sharpness witness**: the Dirac shift measure `ν = δ_1` is a finite Borel measure on
`[0, ∞)` whose Laplace transform `ℒν(z) = e^{-z}` is bounded and holomorphic on `{Re z > 0}`, yet
for every `θ ∈ (π / 2, π)` there is **no** bounded holomorphic symbol `g ∈ E(Σ_θ)` agreeing with
`ℒν` on `Σ_θ ∩ {Re z > 0}` (as `|e^{-z}| = e^{-Re z} → +∞` along rays in `Σ_θ` with `Re z < 0`).
-/
theorem not_exists_extendedHInftySubalg_eq_complexLaplaceMeasure_dirac_one
    {θ : ℝ} (hθ_lo : π / 2 < θ) (hθ_hi : θ < π) :
    ¬ ∃ g : HInftyBanachAlg (openSector θ), g ∈ extendedHInftySubalg θ hθ_hi ∧
      ∀ z ∈ openSector θ, 0 < z.re →
        bcfZeroExtend g.1 z =
          complexLaplaceMeasure ((Measure.dirac (1 : ℝ)).withDensityᵥ fun _ ↦ (1 : ℂ)) z := by
  rintro ⟨g, _, hg_lap⟩
  have hθ0 : 0 < θ := by linarith [Real.pi_pos]
  have hlap_eval : ∀ z : ℂ,
      complexLaplaceMeasure ((Measure.dirac (1 : ℝ)).withDensityᵥ fun _ ↦ (1 : ℂ)) z = exp (-z) :=
    fun z ↦ by
      rw [complexLaplaceMeasure_withDensityᵥ_one, laplaceMeasure_def,
        setIntegral_dirac (fun t : ℝ ↦ exp (-z * (t : ℂ))) 1 (Ici (0 : ℝ))]
      simp only [mem_Ici, zero_le_one, ↓reduceIte, Complex.ofReal_one, mul_one]
  set F : ℂ → ℂ := fun z ↦ bcfZeroExtend g.1 z - exp (-z)
  have hF_an : AnalyticOnNhd ℂ F (openSector θ) :=
    (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_openSector θ)).mpr
      (g.2.sub (Complex.differentiable_exp.comp differentiable_neg).differentiableOn)
  have h1_mem : (1 : ℂ) ∈ openSector θ := by
    simpa only [Complex.ofReal_one] using Complex.ofReal_mem_openSector zero_lt_one hθ0
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = 0 := by
    have hev : ∀ᶠ z in 𝓝 (1 : ℂ), F z = 0 := by
      have hopen : IsOpen (openSector θ ∩ {z : ℂ | 0 < z.re}) :=
        (Complex.isOpen_openSector θ).inter (isOpen_lt continuous_const Complex.continuous_re)
      filter_upwards [hopen.mem_nhds ⟨h1_mem, by simp⟩] with z ⟨hz_sec, hz_re⟩
      dsimp only [F]
      rw [hg_lap z hz_sec hz_re, hlap_eval z, sub_self]
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  set φ := (π / 2 + θ) / 2
  have hφ_lo : π / 2 < φ := by dsimp [φ]; linarith
  have hφ_lt_pi : φ < π := by dsimp [φ]; linarith [Real.pi_pos]
  have hφ_hi : |φ| < θ := by rw [abs_of_pos (by linarith [Real.pi_pos])]; dsimp [φ]; linarith
  have hcos_neg : Real.cos φ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hφ_lo (by linarith [Real.pi_pos, hφ_lt_pi])
  have hden_pos : 0 < -Real.cos φ := neg_pos.mpr hcos_neg
  have hlog_nn : 0 ≤ Real.log (‖g‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg g])
  set t₀ : ℝ := (Real.log (‖g‖ + 2)) / (-Real.cos φ) + 1
  have ht₀_pos : 0 < t₀ := add_pos_of_nonneg_of_pos (div_nonneg hlog_nn hden_pos.le) zero_lt_one
  set z₀ : ℂ := sectorRay φ t₀
  have hz₀_mem : z₀ ∈ openSector θ := Complex.sectorRay_mem_openSector ht₀_pos hφ_hi
  have hFz₀ : F z₀ = 0 := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (Complex.isPreconnected_openSector θ) h1_mem hfreq hz₀_mem
  have hgz₀_eq : bcfZeroExtend g.1 z₀ = exp (-z₀) := sub_eq_zero.mp hFz₀
  have hbd_g : ‖exp (-z₀)‖ ≤ ‖g‖ := by
    rw [← hgz₀_eq]
    exact Complex.norm_bcfZeroExtend_le_of_mem_openSector g hz₀_mem
  have hre_neg_z₀ : (-z₀).re = t₀ * (-Real.cos φ) := by
    simp [z₀, Complex.sectorRay_def, Complex.exp_ofReal_mul_I_re]
  have hgt : ‖g‖ + 2 < ‖exp (-z₀)‖ := by
    rw [Complex.norm_exp, hre_neg_z₀]
    have hprod_gt : Real.log (‖g‖ + 2) < t₀ * (-Real.cos φ) := by
      dsimp [t₀]
      rw [add_mul, div_mul_cancel₀ _ hden_pos.ne', one_mul]
      linarith
    calc ‖g‖ + 2 = Real.exp (Real.log (‖g‖ + 2)) :=
          (Real.exp_log (by linarith [norm_nonneg g])).symm
      _ < Real.exp (t₀ * (-Real.cos φ)) := Real.exp_lt_exp.mpr hprod_gt
  linarith

end MeasureTheory
end
