module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Renyi.Salicru

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Jaynes Relative Differential Entropy, Weighted Measures, and the Up-Hill Entropy Flip

Real-valued density differential entropy, Jaynes invariant-measure differential entropy, weighted
measures, and weighted ensemble averages on general measurable spaces, reusing the canonical
`InformationTheory.densityRelEntropy` from `PaperLib.InformationTheory.Renyi.Salicru`, together
with direct bridges to `TauCeti.boltzmannEntropy` and `InformationTheory.relDiffEntropy`, the
Gibbs / Klein inequality and uniqueness, coordinate covariance and scaling laws on `Fin n → ℝ`,
the exact log-ratio decomposition refuting the missing-log formula (`S̃ = Σ + ⟨λ⟩`), and the
up-hill entropy flip.

## Main definitions

- `PaperLib.InformationTheory.densityDiffEntropy`, `PaperLib.InformationTheory.jaynesEntropy`,
  `PaperLib.InformationTheory.weightedMeasure`, `PaperLib.InformationTheory.weightedDiffEntropy`,
  `PaperLib.InformationTheory.ensembleAvg`, `PaperLib.InformationTheory.weightedEnsembleAvg`
  (reusing `InformationTheory.densityRelEntropy`).

## Main results

- Bridges: `PaperLib.InformationTheory.relDiffEntropy_withDensity_eq_densityDiffEntropy`,
  `PaperLib.InformationTheory.boltzmannEntropy_weightedMeasure_eq_densityRelEntropy`,
  `PaperLib.InformationTheory.relDiffEntropy_weightedMeasure_eq_jaynesEntropy`.
- Gibbs / Klein: `PaperLib.InformationTheory.densityRelEntropy_nonneg`,
  `PaperLib.InformationTheory.densityRelEntropy_eq_zero_iff`,
  `PaperLib.InformationTheory.jaynesEntropy_nonpos`,
  `PaperLib.InformationTheory.jaynesEntropy_eq_zero_iff`.
- Covariance & scaling:
  `PaperLib.InformationTheory.densityDiffEntropy_eq_jaynesEntropy_of_measurePreserving`,
  `PaperLib.InformationTheory.densityDiffEntropy_eq_add_integral_mul_log_of_measurePreserving`,
  `PaperLib.InformationTheory.jaynesEntropy_eq_of_measurePreserving`,
  `PaperLib.InformationTheory.densityDiffEntropy_univ_comp_smul`,
  `PaperLib.InformationTheory.densityDiffEntropy_univ_comp_smul_ne`,
  `PaperLib.InformationTheory.jaynesEntropy_univ_comp_smul`.
- Decomposition & refutation: `PaperLib.InformationTheory.jaynesEntropy_mul_eq_weightedDiffEntropy`,
  `PaperLib.InformationTheory.densityDiffEntropy_div_eq_weightedDiffEntropy_add_log`,
  `PaperLib.InformationTheory.densityDiffEntropy_div_lt_weightedDiffEntropy_add_avg`.
- Maximization & flip: `PaperLib.InformationTheory.densityDiffEntropy_le_log_measure_univ`,
  `PaperLib.InformationTheory.weightedDiffEntropy_le_log_integral`,
  `PaperLib.InformationTheory.weightedDiffEntropy_initial_lt_equilibrium_iff`,
  `PaperLib.InformationTheory.densityDiffEntropy_equilibrium_lt_initial_iff`.

## References

- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Physical Review 106 (1957),
  620–630. `doi:10.1103/physrev.106.620`
- S. Kullback and R. A. Leibler, *On Information and Sufficiency*, Annals of Mathematical
  Statistics 22 (1951), 79–86. `doi:10.1214/aoms/1177729694`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006.
  `doi:10.1002/047174882x`
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021.
  `doi:10.1007/978-3-030-61871-1`
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2013. `doi:10.1007/978-3-319-00227-9`
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### 1. Density entropy functionals, weighted measures, and ensemble averages -/

section Functionals
variable {α : Type*} [MeasurableSpace α]

/-- Real-valued differential entropy `-∫ x, p x * log (p x) ∂μ` of a density `p` w.r.t. `μ`. -/
noncomputable def densityDiffEntropy (μ : Measure α) (p : α → ℝ) : ℝ :=
  -∫ x, p x * Real.log (p x) ∂μ

/-- Definitional unfolding of `densityDiffEntropy`. -/
theorem densityDiffEntropy_def (μ : Measure α) (p : α → ℝ) :
    densityDiffEntropy μ p = -∫ x, p x * Real.log (p x) ∂μ := by rfl

@[simp, grind =] theorem densityDiffEntropy_zero (μ : Measure α) :
    densityDiffEntropy μ 0 = 0 := by simp [densityDiffEntropy_def]

@[simp, grind =] theorem densityDiffEntropy_zero_measure (p : α → ℝ) :
    densityDiffEntropy (0 : Measure α) p = 0 := by simp [densityDiffEntropy_def]

/-- `densityDiffEntropy` depends only on the `μ`-a.e. equivalence class of the density. -/
theorem densityDiffEntropy_congr_ae {μ : Measure α} {p q : α → ℝ} (h : p =ᵐ[μ] q) :
    densityDiffEntropy μ p = densityDiffEntropy μ q := by
  rw [densityDiffEntropy_def, densityDiffEntropy_def]
  exact congrArg Neg.neg (integral_congr_ae (h.mono fun _ hx ↦ by simp only [hx]))

/-- Jaynes relative differential entropy `-∫ x, p x * log (p x / m x) ∂μ` w.r.t. `m`. -/
noncomputable def jaynesEntropy (μ : Measure α) (p m : α → ℝ) : ℝ :=
  -∫ x, p x * Real.log (p x / m x) ∂μ

/-- Definitional unfolding of `jaynesEntropy`. -/
theorem jaynesEntropy_def (μ : Measure α) (p m : α → ℝ) :
    jaynesEntropy μ p m = -∫ x, p x * Real.log (p x / m x) ∂μ := by rfl

@[simp, grind =] theorem jaynesEntropy_one_right (μ : Measure α) (p : α → ℝ) :
    jaynesEntropy μ p 1 = densityDiffEntropy μ p := by
  simp [jaynesEntropy_def, densityDiffEntropy_def]

@[simp, grind =] theorem jaynesEntropy_zero_left (μ : Measure α) (m : α → ℝ) :
    jaynesEntropy μ 0 m = 0 := by simp [jaynesEntropy_def]

@[simp, grind =] theorem jaynesEntropy_zero_measure (p m : α → ℝ) :
    jaynesEntropy (0 : Measure α) p m = 0 := by simp [jaynesEntropy_def]

@[simp, grind =] theorem jaynesEntropy_self (μ : Measure α) (p : α → ℝ) :
    jaynesEntropy μ p p = 0 := by simp [jaynesEntropy_def]

/-- `jaynesEntropy` respects `μ`-a.e. equality in both `p` and `m`. -/
theorem jaynesEntropy_congr_ae {μ : Measure α} {p₁ p₂ m₁ m₂ : α → ℝ}
    (hp : p₁ =ᵐ[μ] p₂) (hm : m₁ =ᵐ[μ] m₂) : jaynesEntropy μ p₁ m₁ = jaynesEntropy μ p₂ m₂ := by
  rw [jaynesEntropy_def, jaynesEntropy_def]
  exact congrArg Neg.neg
    (integral_congr_ae (hp.mp (hm.mono fun _ hmx hpx ↦ by simp only [hpx, hmx])))

/-- Jaynes entropy is the negation of density relative entropy (from `Renyi.Salicru`). -/
theorem jaynesEntropy_eq_neg_densityRelEntropy (μ : Measure α) (p m : α → ℝ) :
    jaynesEntropy μ p m = -densityRelEntropy μ p m := by
  rw [jaynesEntropy_def, densityRelEntropy_def]

/-- Density relative entropy is the negation of Jaynes entropy. -/
theorem densityRelEntropy_eq_neg_jaynesEntropy (μ : Measure α) (p q : α → ℝ) :
    densityRelEntropy μ p q = -jaynesEntropy μ p q := by
  rw [jaynesEntropy_eq_neg_densityRelEntropy, neg_neg]

@[simp, grind =] theorem densityRelEntropy_self (μ : Measure α) (p : α → ℝ) :
    densityRelEntropy μ p p = 0 := by simp [densityRelEntropy_def]

@[simp, grind =] theorem densityRelEntropy_zero_left (μ : Measure α) (q : α → ℝ) :
    densityRelEntropy μ 0 q = 0 := by simp [densityRelEntropy_def]

@[simp, grind =] theorem densityRelEntropy_zero_measure (p q : α → ℝ) :
    densityRelEntropy (0 : Measure α) p q = 0 := by simp [densityRelEntropy_def]

/-- `densityRelEntropy` respects `μ`-a.e. equality in both arguments. -/
theorem densityRelEntropy_congr_ae {μ : Measure α} {p₁ p₂ q₁ q₂ : α → ℝ}
    (hp : p₁ =ᵐ[μ] p₂) (hq : q₁ =ᵐ[μ] q₂) :
    densityRelEntropy μ p₁ q₁ = densityRelEntropy μ p₂ q₂ := by
  rw [densityRelEntropy_eq_neg_jaynesEntropy, densityRelEntropy_eq_neg_jaynesEntropy,
    jaynesEntropy_congr_ae hp hq]

/-- Weighted measure `w • μ := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))`. -/
noncomputable def weightedMeasure (μ : Measure α) (w : α → ℝ) : Measure α :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `weightedMeasure`. -/
theorem weightedMeasure_def (μ : Measure α) (w : α → ℝ) :
    weightedMeasure μ w = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by rfl

@[simp, grind =] theorem weightedMeasure_one (μ : Measure α) : weightedMeasure μ 1 = μ := by
  rw [weightedMeasure_def, show (fun x : α ↦ ENNReal.ofReal ((1 : α → ℝ) x)) = (1 : α → ℝ≥0∞) by
    ext x; simp, withDensity_one]

@[simp, grind =] theorem weightedMeasure_zero (μ : Measure α) : weightedMeasure μ 0 = 0 := by
  rw [weightedMeasure_def, show (fun x : α ↦ ENNReal.ofReal ((0 : α → ℝ) x)) = (0 : α → ℝ≥0∞) by
    ext x; simp, withDensity_zero]

@[simp, grind =] theorem weightedMeasure_zero_measure (w : α → ℝ) :
    weightedMeasure (0 : Measure α) w = 0 := by simp [weightedMeasure_def]

/-- `weightedMeasure` respects `μ`-a.e. equality of weights. -/
theorem weightedMeasure_congr_ae {μ : Measure α} {w₁ w₂ : α → ℝ} (h : w₁ =ᵐ[μ] w₂) :
    weightedMeasure μ w₁ = weightedMeasure μ w₂ :=
  withDensity_congr_ae (h.mono fun _ hx ↦ by simp only [hx])

/-- Every weighted measure is absolutely continuous with respect to its base measure. -/
theorem weightedMeasure_absolutelyContinuous (μ : Measure α) (w : α → ℝ) :
    weightedMeasure μ w ≪ μ := withDensity_absolutelyContinuous _ _

/-- When `w` is `AEMeasurable` and strictly positive `μ`-a.e., `μ ≪ weightedMeasure μ w`. -/
theorem absolutelyContinuous_weightedMeasure_of_pos {μ : Measure α} {w : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) : μ ≪ weightedMeasure μ w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [weightedMeasure_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff' hw_meas.ennreal_ofReal.restrict] at h0
  have h' : ∀ᵐ x ∂μ, x ∈ s → False := by
    filter_upwards [hw_pos, (ae_restrict_iff' hs).mp h0] with _ hxpos hx0 hxs
    exact (ENNReal.ofReal_pos.mpr hxpos).ne' (hx0 hxs)
  exact measure_mono_null (fun _ hx ↦ by simpa using hx) (by simpa [ae_iff] using h')

/-- Under `AEMeasurable w μ` and `0 <ᵐ[μ] w`, `weightedMeasure μ w` and `μ` share null sets. -/
theorem ae_weightedMeasure_iff_of_pos {μ : Measure α} {w : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) {p : α → Prop} :
    (∀ᵐ x ∂weightedMeasure μ w, p x) ↔ ∀ᵐ x ∂μ, p x :=
  ⟨fun h ↦ (absolutelyContinuous_weightedMeasure_of_pos hw_meas hw_pos) h,
    fun h ↦ (weightedMeasure_absolutelyContinuous μ w) h⟩

/-- `weightedMeasure μ w` inherits `SigmaFinite` from `μ` for every real weight `w`. -/
instance instSigmaFiniteWeightedMeasure (μ : Measure α) [SigmaFinite μ] (w : α → ℝ) :
    SigmaFinite (weightedMeasure μ w) := SigmaFinite.withDensity_ofReal w

/-- `weightedMeasure μ w` is a finite measure whenever `w` is integrable against `μ`. -/
theorem isFiniteMeasure_weightedMeasure {μ : Measure α} {w : α → ℝ} (hw : Integrable w μ) :
    IsFiniteMeasure (weightedMeasure μ w) := isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral

/-- Integrability against `weightedMeasure μ w` matches integrability of `w • f` against `μ`. -/
theorem integrable_weightedMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {w : α → ℝ} (hw_meas : AEMeasurable w μ) (hw_nonneg : 0 ≤ᵐ[μ] w)
    {f : α → E} : Integrable f (weightedMeasure μ w) ↔ Integrable (fun x ↦ w x • f x) μ := by
  rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (hw_nonneg.mono fun _ hx ↦ by dsimp only; rw [ENNReal.toReal_ofReal hx])

/-- Bochner integration against `weightedMeasure μ w` multiplies the integrand by `w`. -/
theorem integral_weightedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {w : α → ℝ} (hw_meas : AEMeasurable w μ) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (f : α → E) : ∫ x, f x ∂weightedMeasure μ w = ∫ x, w x • f x ∂μ := by
  rw [weightedMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hw_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hw_nonneg.mono fun _ hx ↦ by dsimp only; rw [ENNReal.toReal_ofReal hx])

/-- Total real mass of `weightedMeasure μ w` equals `∫ x, w x ∂μ` for integrable `0 ≤ᵐ[μ] w`. -/
theorem weightedMeasure_real_univ {μ : Measure α} {w : α → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw_int : Integrable w μ) :
    (weightedMeasure μ w).real Set.univ = ∫ x, w x ∂μ := by
  rw [Measure.real, weightedMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hw_nonneg)]

/-- Weighted differential entropy `densityDiffEntropy (weightedMeasure μ w) P`. -/
noncomputable def weightedDiffEntropy (μ : Measure α) (w P : α → ℝ) : ℝ :=
  densityDiffEntropy (weightedMeasure μ w) P

/-- Definitional unfolding of `weightedDiffEntropy`. -/
theorem weightedDiffEntropy_def (μ : Measure α) (w P : α → ℝ) :
    weightedDiffEntropy μ w P = densityDiffEntropy (weightedMeasure μ w) P := by rfl

@[simp, grind =] theorem weightedDiffEntropy_one_left (μ : Measure α) (P : α → ℝ) :
    weightedDiffEntropy μ 1 P = densityDiffEntropy μ P := by
  rw [weightedDiffEntropy_def, weightedMeasure_one]

@[simp, grind =] theorem weightedDiffEntropy_zero_right (μ : Measure α) (w : α → ℝ) :
    weightedDiffEntropy μ w 0 = 0 := by simp [weightedDiffEntropy_def]

/-- `weightedDiffEntropy` respects `μ`-a.e. equality in both `w` and `P`. -/
theorem weightedDiffEntropy_congr_ae {μ : Measure α} {w₁ w₂ P₁ P₂ : α → ℝ}
    (hw : w₁ =ᵐ[μ] w₂) (hP : P₁ =ᵐ[μ] P₂) :
    weightedDiffEntropy μ w₁ P₁ = weightedDiffEntropy μ w₂ P₂ := by
  rw [weightedDiffEntropy_def, weightedDiffEntropy_def, weightedMeasure_congr_ae hw]
  exact densityDiffEntropy_congr_ae ((weightedMeasure_absolutelyContinuous μ w₂) hP)

/-- Explicit integral formula for `weightedDiffEntropy` under `AEMeasurable w μ` and `0 ≤ᵐ w`. -/
theorem weightedDiffEntropy_eq_neg_integral {μ : Measure α} {w P : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_nonneg : 0 ≤ᵐ[μ] w) :
    weightedDiffEntropy μ w P = -∫ x, w x * (P x * Real.log (P x)) ∂μ := by
  rw [weightedDiffEntropy_def, densityDiffEntropy_def,
    integral_weightedMeasure hw_meas hw_nonneg (fun x ↦ P x * Real.log (P x))]
  simp only [smul_eq_mul]

/-- Ensemble average `∫ x, P x * φ x ∂μ` of observable `φ` against density `P` over `μ`. -/
noncomputable def ensembleAvg (μ : Measure α) (P φ : α → ℝ) : ℝ := ∫ x, P x * φ x ∂μ

/-- Definitional unfolding of `ensembleAvg`. -/
theorem ensembleAvg_def (μ : Measure α) (P φ : α → ℝ) :
    ensembleAvg μ P φ = ∫ x, P x * φ x ∂μ := by rfl

@[simp, grind =] theorem ensembleAvg_zero_right (μ : Measure α) (P : α → ℝ) :
    ensembleAvg μ P 0 = 0 := by simp [ensembleAvg_def]

@[simp, grind =] theorem ensembleAvg_zero_left (μ : Measure α) (φ : α → ℝ) :
    ensembleAvg μ 0 φ = 0 := by simp [ensembleAvg_def]

/-- Ensemble average of a constant observable `c` equals `c * ∫ x, P x ∂μ`. -/
theorem ensembleAvg_const_right (μ : Measure α) (P : α → ℝ) (c : ℝ) :
    ensembleAvg μ P (fun _ ↦ c) = c * ∫ x, P x ∂μ := by
  rw [ensembleAvg_def, integral_mul_const, mul_comm]

/-- Additivity of `ensembleAvg` in the observable under integrability of both products. -/
theorem ensembleAvg_add_right {μ : Measure α} {P φ ψ : α → ℝ}
    (hφ : Integrable (fun x ↦ P x * φ x) μ) (hψ : Integrable (fun x ↦ P x * ψ x) μ) :
    ensembleAvg μ P (φ + ψ) = ensembleAvg μ P φ + ensembleAvg μ P ψ := by
  simp_rw [ensembleAvg_def, Pi.add_apply, mul_add]; exact integral_add hφ hψ

/-- Scalar homogeneity of `ensembleAvg` in the observable. -/
theorem ensembleAvg_smul_right (μ : Measure α) (P : α → ℝ) (c : ℝ) (φ : α → ℝ) :
    ensembleAvg μ P (c • φ) = c * ensembleAvg μ P φ := by
  rw [ensembleAvg_def, ensembleAvg_def, ← integral_const_mul]
  congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `ensembleAvg` respects `μ`-a.e. equality in both `P` and `φ`. -/
theorem ensembleAvg_congr_ae {μ : Measure α} {P₁ P₂ φ₁ φ₂ : α → ℝ}
    (hP : P₁ =ᵐ[μ] P₂) (hφ : φ₁ =ᵐ[μ] φ₂) : ensembleAvg μ P₁ φ₁ = ensembleAvg μ P₂ φ₂ := by
  rw [ensembleAvg_def, ensembleAvg_def]
  exact integral_congr_ae (hP.mp (hφ.mono fun _ hφx hPx ↦ by simp only [hPx, hφx]))

/-- Weighted ensemble average `ensembleAvg (weightedMeasure μ w) P φ`. -/
noncomputable def weightedEnsembleAvg (μ : Measure α) (w P φ : α → ℝ) : ℝ :=
  ensembleAvg (weightedMeasure μ w) P φ

/-- Definitional unfolding of `weightedEnsembleAvg`. -/
theorem weightedEnsembleAvg_def (μ : Measure α) (w P φ : α → ℝ) :
    weightedEnsembleAvg μ w P φ = ensembleAvg (weightedMeasure μ w) P φ := by rfl

@[simp, grind =] theorem weightedEnsembleAvg_one_left (μ : Measure α) (P φ : α → ℝ) :
    weightedEnsembleAvg μ 1 P φ = ensembleAvg μ P φ := by
  rw [weightedEnsembleAvg_def, weightedMeasure_one]

@[simp, grind =] theorem weightedEnsembleAvg_zero_right (μ : Measure α) (w P : α → ℝ) :
    weightedEnsembleAvg μ w P 0 = 0 := by simp [weightedEnsembleAvg_def]

/-- Explicit integral formula for `weightedEnsembleAvg` under `AEMeasurable w μ` and `0 ≤ᵐ w`. -/
theorem weightedEnsembleAvg_eq_integral {μ : Measure α} {w P φ : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_nonneg : 0 ≤ᵐ[μ] w) :
    weightedEnsembleAvg μ w P φ = ∫ x, w x * (P x * φ x) ∂μ := by
  rw [weightedEnsembleAvg_def, ensembleAvg_def,
    integral_weightedMeasure hw_meas hw_nonneg (fun x ↦ P x * φ x)]
  simp only [smul_eq_mul]

/-- `weightedEnsembleAvg` respects `μ`-a.e. equality in `w`, `P`, and `φ`. -/
theorem weightedEnsembleAvg_congr_ae {μ : Measure α} {w₁ w₂ P₁ P₂ φ₁ φ₂ : α → ℝ}
    (hw : w₁ =ᵐ[μ] w₂) (hP : P₁ =ᵐ[μ] P₂) (hφ : φ₁ =ᵐ[μ] φ₂) :
    weightedEnsembleAvg μ w₁ P₁ φ₁ = weightedEnsembleAvg μ w₂ P₂ φ₂ := by
  rw [weightedEnsembleAvg_def, weightedEnsembleAvg_def, weightedMeasure_congr_ae hw]
  exact ensembleAvg_congr_ae ((weightedMeasure_absolutelyContinuous μ w₂) hP)
    ((weightedMeasure_absolutelyContinuous μ w₂) hφ)
end Functionals

/-! ### 2. Direct bridges to `TauCeti.boltzmannEntropy` and `relDiffEntropy` -/

section Bridges
variable {α : Type*} [MeasurableSpace α]

/-- Bridge between `relDiffEntropy μ (weightedMeasure μ p)` and `densityDiffEntropy μ p`. -/
theorem relDiffEntropy_withDensity_eq_densityDiffEntropy {μ : Measure α} [SigmaFinite μ]
    {p : α → ℝ} (hp_meas : AEMeasurable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    relDiffEntropy μ (weightedMeasure μ p) = ((densityDiffEntropy μ p : ℝ) : EReal) := by
  let f : α → ℝ≥0 := fun x ↦ (p x).toNNReal
  have hwd : weightedMeasure μ p = μ.withDensity (fun x ↦ (f x : ℝ≥0∞)) := rfl
  have hae : (fun x ↦ (f x : ℝ) * Real.log (f x)) =ᵐ[μ] fun x ↦ p x * Real.log (p x) :=
    hp_nonneg.mono fun _ hx ↦ by dsimp only [f]; rw [Real.coe_toNNReal _ hx]
  rw [relDiffEntropy_def, hwd, TauCeti.boltzmannEntropy_withDensity hp_meas.real_toNNReal,
    TauCeti.potentialEnergy_congr_ae hae, TauCeti.potentialEnergy_of_integrable hp_log,
    ← EReal.coe_neg, ← densityDiffEntropy_def]

/-- Bridge between `TauCeti.boltzmannEntropy (weightedMeasure μ m) (weightedMeasure μ p)` and
`densityRelEntropy μ p m` for `σ`-finite `μ` and `0 <ᵐ[μ] m`. -/
theorem boltzmannEntropy_weightedMeasure_eq_densityRelEntropy {μ : Measure α} [SigmaFinite μ]
    {p m : α → ℝ} (hm_meas : AEMeasurable m μ) (hm_pos : ∀ᵐ x ∂μ, 0 < m x)
    (hp_meas : AEMeasurable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / m x)) μ) :
    TauCeti.boltzmannEntropy (weightedMeasure μ m) (weightedMeasure μ p) =
      ((densityRelEntropy μ p m : ℝ) : EReal) := by
  let q : α → ℝ≥0 := fun x ↦ (p x / m x).toNNReal
  have hq_meas_μ : AEMeasurable q μ := (hp_meas.div hm_meas).real_toNNReal
  have hwd : weightedMeasure μ p = (weightedMeasure μ m).withDensity (fun x ↦ (q x : ℝ≥0∞)) := by
    rw [weightedMeasure_def, weightedMeasure_def,
      ← withDensity_mul₀ hm_meas.ennreal_ofReal hq_meas_μ.coe_nnreal_ennreal]
    refine withDensity_congr_ae ?_
    filter_upwards [hm_pos] with x hmx
    dsimp only [Pi.mul_apply, q]
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul hmx.le, mul_div_cancel₀ _ hmx.ne']
  have hm_nonneg : 0 ≤ᵐ[μ] m := hm_pos.mono fun _ h ↦ h.le
  have hae_μ : (fun x ↦ m x * ((q x : ℝ) * Real.log (q x))) =ᵐ[μ]
      fun x ↦ p x * Real.log (p x / m x) := by
    filter_upwards [hm_pos, hp_nonneg] with x hmx hpx
    dsimp only [q]
    rw [Real.coe_toNNReal _ (div_nonneg hpx hmx.le), ← mul_assoc, mul_div_cancel₀ _ hmx.ne']
  have hq_int : Integrable (fun x ↦ (q x : ℝ) * Real.log (q x)) (weightedMeasure μ m) := by
    rw [integrable_weightedMeasure_iff hm_meas hm_nonneg]; exact hlog_int.congr hae_μ.symm
  rw [hwd, TauCeti.boltzmannEntropy_withDensity
      (hq_meas_μ.mono_ac (weightedMeasure_absolutelyContinuous μ m)),
    TauCeti.potentialEnergy_of_integrable hq_int,
    integral_weightedMeasure hm_meas hm_nonneg (fun x ↦ (q x : ℝ) * Real.log (q x))]
  simp only [smul_eq_mul]; rw [integral_congr_ae hae_μ, ← densityRelEntropy_def]

/-- Bridge between `relDiffEntropy (weightedMeasure μ m) (weightedMeasure μ p)` and
`jaynesEntropy μ p m` for `σ`-finite `μ` and `0 <ᵐ[μ] m`. -/
theorem relDiffEntropy_weightedMeasure_eq_jaynesEntropy {μ : Measure α} [SigmaFinite μ]
    {p m : α → ℝ} (hm_meas : AEMeasurable m μ) (hm_pos : ∀ᵐ x ∂μ, 0 < m x)
    (hp_meas : AEMeasurable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / m x)) μ) :
    relDiffEntropy (weightedMeasure μ m) (weightedMeasure μ p) =
      ((jaynesEntropy μ p m : ℝ) : EReal) := by
  rw [relDiffEntropy_def,
    boltzmannEntropy_weightedMeasure_eq_densityRelEntropy hm_meas hm_pos hp_meas hp_nonneg hlog_int,
    ← EReal.coe_neg, ← jaynesEntropy_eq_neg_densityRelEntropy]
end Bridges

/-! ### 3. Gibbs / Klein inequality via `TauCeti.Analysis.SpecialFunctions.Log.MulLog` -/

section GibbsKlein
variable {α : Type*} [MeasurableSpace α]

private lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · rw [Real.log_div ha_pos.ne' (fun h ↦ ha_pos.ne' (hab h)), mul_sub]
    exact Real.sub_le_mul_log_sub_mul_log ha_pos.le hb hab

private lemma sq_sqrt_sub_sqrt_le_mul_log_div_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (√a - √b) ^ 2 ≤ a * Real.log (a / b) - (a - b) := by
  have hgap := TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hb ha
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [Real.log_zero, mul_zero, zero_sub, zero_div] at hgap ⊢; linarith
  · rw [Real.log_div ha_pos.ne' hb.ne']; linarith

/-- Integrated Klein inequality: `∫ p - ∫ q ≤ densityRelEntropy μ p q`. -/
theorem integral_sub_le_densityRelEntropy {μ : Measure α} {p q : α → ℝ}
    (hp_nonneg : 0 ≤ᵐ[μ] p) (hq_nonneg : 0 ≤ᵐ[μ] q) (hpq : ∀ᵐ x ∂μ, q x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    ∫ x, p x ∂μ - ∫ x, q x ∂μ ≤ densityRelEntropy μ p q := by
  rw [densityRelEntropy_def, ← integral_sub hp_int hq_int]
  refine integral_mono_ae (hp_int.sub hq_int) hlog_int ?_
  filter_upwards [hp_nonneg, hq_nonneg, hpq] with _ hpx hqx h using sub_le_mul_log_div hpx hqx h

/-- **Gibbs / Klein nonnegativity**: `0 ≤ densityRelEntropy μ p q` for equal-mass densities. -/
theorem densityRelEntropy_nonneg {μ : Measure α} {p q : α → ℝ}
    (hp_nonneg : 0 ≤ᵐ[μ] p) (hq_nonneg : 0 ≤ᵐ[μ] q) (hpq : ∀ᵐ x ∂μ, q x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hmass : ∫ x, p x ∂μ = ∫ x, q x ∂μ)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    0 ≤ densityRelEntropy μ p q := by
  linarith [integral_sub_le_densityRelEntropy hp_nonneg hq_nonneg hpq hp_int hq_int hlog_int]

/-- **Gibbs / Klein equality characterization**: `densityRelEntropy μ p q = 0 ↔ p =ᵐ[μ] q`. -/
theorem densityRelEntropy_eq_zero_iff {μ : Measure α} {p q : α → ℝ}
    (hp_nonneg : 0 ≤ᵐ[μ] p) (hq_nonneg : 0 ≤ᵐ[μ] q) (hpq : ∀ᵐ x ∂μ, q x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hmass : ∫ x, p x ∂μ = ∫ x, q x ∂μ)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    densityRelEntropy μ p q = 0 ↔ p =ᵐ[μ] q := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ by
    rw [densityRelEntropy_congr_ae hae EventuallyEq.rfl, densityRelEntropy_self]⟩
  let g : α → ℝ := fun x ↦ p x * Real.log (p x / q x) - (p x - q x)
  have hpq_int : Integrable (fun x ↦ p x - q x) μ := hp_int.sub hq_int
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [hp_nonneg, hq_nonneg, hpq] with _ hpx hqx h
    exact sub_nonneg.mpr (sub_le_mul_log_div hpx hqx h)
  have hg_zero : ∫ x, g x ∂μ = 0 := by
    dsimp only [g]
    rw [integral_sub hlog_int hpq_int, integral_sub hp_int hq_int, ← densityRelEntropy_def, h0,
      hmass, sub_self, sub_self]
  have hg_ae : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg (hlog_int.sub hpq_int)).mp hg_zero
  filter_upwards [hp_nonneg, hq_nonneg, hpq, hg_ae] with x hpx hqx h hgx
  dsimp only [Pi.zero_apply] at hpx hqx hgx
  rcases hqx.eq_or_lt with hqx0 | hqx_pos
  · rw [← hqx0, h hqx0.symm]
  · have hhell := sq_sqrt_sub_sqrt_le_mul_log_div_sub hpx hqx_pos
    have hgx0 : p x * Real.log (p x / q x) - (p x - q x) = 0 := hgx
    have hrt : √(p x) = √(q x) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [hhell, hgx0]) (sq_nonneg _)))
    rw [← Real.sq_sqrt hpx, hrt, Real.sq_sqrt hqx_pos.le]

/-- **Nonpositivity of Jaynes entropy**: `jaynesEntropy μ p m ≤ 0` for equal-mass densities. -/
theorem jaynesEntropy_nonpos {μ : Measure α} {p m : α → ℝ}
    (hp_nonneg : 0 ≤ᵐ[μ] p) (hm_nonneg : 0 ≤ᵐ[μ] m) (hpm : ∀ᵐ x ∂μ, m x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hm_int : Integrable m μ) (hmass : ∫ x, p x ∂μ = ∫ x, m x ∂μ)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / m x)) μ) :
    jaynesEntropy μ p m ≤ 0 := by
  rw [jaynesEntropy_eq_neg_densityRelEntropy, neg_nonpos]
  exact densityRelEntropy_nonneg hp_nonneg hm_nonneg hpm hp_int hm_int hmass hlog_int

/-- **Zero-entropy rigidity for Jaynes entropy**: `jaynesEntropy μ p m = 0 ↔ p =ᵐ[μ] m`. -/
theorem jaynesEntropy_eq_zero_iff {μ : Measure α} {p m : α → ℝ}
    (hp_nonneg : 0 ≤ᵐ[μ] p) (hm_nonneg : 0 ≤ᵐ[μ] m) (hpm : ∀ᵐ x ∂μ, m x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hm_int : Integrable m μ) (hmass : ∫ x, p x ∂μ = ∫ x, m x ∂μ)
    (hlog_int : Integrable (fun x ↦ p x * Real.log (p x / m x)) μ) :
    jaynesEntropy μ p m = 0 ↔ p =ᵐ[μ] m := by
  rw [jaynesEntropy_eq_neg_densityRelEntropy, neg_eq_zero]
  exact densityRelEntropy_eq_zero_iff hp_nonneg hm_nonneg hpm hp_int hm_int hmass hlog_int
end GibbsKlein

/-! ### 4. Coordinate covariance, non-covariance, and scaling on `Fin n → ℝ` -/

section Covariance
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma mul_log_div_eq_sub {a b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0; · simp [ha]
  · rw [Real.log_div ha hb, mul_sub]

/-- Decomposition `jaynesEntropy μ p m = densityDiffEntropy μ p + ∫ x, p x * log (m x) ∂μ`. -/
theorem jaynesEntropy_eq_densityDiffEntropy_add_integral_mul_log {μ : Measure α} {p m : α → ℝ}
    (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hm_log : Integrable (fun x ↦ p x * Real.log (m x)) μ) :
    jaynesEntropy μ p m = densityDiffEntropy μ p + ∫ x, p x * Real.log (m x) ∂μ := by
  have hae : (fun x ↦ p x * Real.log (p x / m x)) =ᵐ[μ]
      fun x ↦ p x * Real.log (p x) - p x * Real.log (m x) :=
    hm_pos.mono fun _ hmx ↦ mul_log_div_eq_sub hmx.ne'
  rw [jaynesEntropy_def, densityDiffEntropy_def, integral_congr_ae hae, integral_sub hp_log hm_log]
  ring

/-- Jaynes entropy against a positive constant shifts `densityDiffEntropy` by `log c * ∫ p`. -/
theorem jaynesEntropy_const_right {μ : Measure α} {p : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hp_int : Integrable p μ) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    jaynesEntropy μ p (fun _ ↦ c) = densityDiffEntropy μ p + Real.log c * ∫ x, p x ∂μ := by
  rw [jaynesEntropy_eq_densityDiffEntropy_add_integral_mul_log (ae_of_all _ fun _ ↦ hc) hp_log
    (hp_int.mul_const (Real.log c)), integral_mul_const, mul_comm]

/-- Change-of-variables law: `densityDiffEntropy ν p' = jaynesEntropy μ p J` when
`MeasurePreserving f (weightedMeasure μ J) ν` and `p' (f x) * J x = p x` `μ`-a.e. -/
theorem densityDiffEntropy_eq_jaynesEntropy_of_measurePreserving
    {μ : Measure α} {ν : Measure β} {f : α → β} {J p : α → ℝ} {p' : β → ℝ}
    (hJ_meas : AEMeasurable J μ) (hJ_pos : ∀ᵐ x ∂μ, 0 < J x)
    (hf : MeasurePreserving f (weightedMeasure μ J) ν)
    (hp'_meas : AEStronglyMeasurable (fun y ↦ p' y * Real.log (p' y)) ν)
    (hp : ∀ᵐ x ∂μ, p' (f x) * J x = p x) : densityDiffEntropy ν p' = jaynesEntropy μ p J := by
  rw [densityDiffEntropy_def, ← hf.map_eq,
    integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hp'_meas),
    integral_weightedMeasure hJ_meas (hJ_pos.mono fun _ h ↦ h.le)]
  simp only [smul_eq_mul]; rw [jaynesEntropy_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [hJ_pos, hp] with x hJx hpx
  rw [eq_div_of_mul_eq hJx.ne' hpx, ← mul_assoc, mul_div_cancel₀ _ hJx.ne']

/-- Explicit Jacobian shift for differential entropy under `MeasurePreserving f (J • μ) ν`. -/
theorem densityDiffEntropy_eq_add_integral_mul_log_of_measurePreserving
    {μ : Measure α} {ν : Measure β} {f : α → β} {J p : α → ℝ} {p' : β → ℝ}
    (hJ_meas : AEMeasurable J μ) (hJ_pos : ∀ᵐ x ∂μ, 0 < J x)
    (hf : MeasurePreserving f (weightedMeasure μ J) ν)
    (hp'_meas : AEStronglyMeasurable (fun y ↦ p' y * Real.log (p' y)) ν)
    (hp : ∀ᵐ x ∂μ, p' (f x) * J x = p x) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hJ_log : Integrable (fun x ↦ p x * Real.log (J x)) μ) :
    densityDiffEntropy ν p' = densityDiffEntropy μ p + ∫ x, p x * Real.log (J x) ∂μ := by
  rw [densityDiffEntropy_eq_jaynesEntropy_of_measurePreserving hJ_meas hJ_pos hf hp'_meas hp,
    jaynesEntropy_eq_densityDiffEntropy_add_integral_mul_log hJ_pos hp_log hJ_log]

/-- **Exact coordinate invariance of Jaynes entropy** under `MeasurePreserving f (J • μ) ν`. -/
theorem jaynesEntropy_eq_of_measurePreserving
    {μ : Measure α} {ν : Measure β} {f : α → β} {J p m : α → ℝ} {p' m' : β → ℝ}
    (hJ_meas : AEMeasurable J μ) (hJ_pos : ∀ᵐ x ∂μ, 0 < J x)
    (hf : MeasurePreserving f (weightedMeasure μ J) ν)
    (hg_meas : AEStronglyMeasurable (fun y ↦ p' y * Real.log (p' y / m' y)) ν)
    (hp : ∀ᵐ x ∂μ, p' (f x) * J x = p x) (hm : ∀ᵐ x ∂μ, m' (f x) * J x = m x) :
    jaynesEntropy ν p' m' = jaynesEntropy μ p m := by
  rw [jaynesEntropy_def, ← hf.map_eq,
    integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg_meas),
    integral_weightedMeasure hJ_meas (hJ_pos.mono fun _ h ↦ h.le)]
  simp only [smul_eq_mul]; rw [jaynesEntropy_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [hJ_pos, hp, hm] with x hJx hpx hmx
  have hratio : p' (f x) / m' (f x) = p x / m x := by
    rw [← hpx, ← hmx, mul_div_mul_right _ _ hJx.ne']
  rw [hratio, ← mul_assoc, mul_comm (J x) (p' (f x)), hpx]

/-- Linear scaling shift of Lebesgue differential entropy on `Fin n → ℝ` for `c > 0`. -/
theorem densityDiffEntropy_univ_comp_smul {n : ℕ} {p : (Fin n → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hp_int : Integrable p volume) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) volume) :
    densityDiffEntropy (volume : Measure (Fin n → ℝ)) (fun y ↦ (c ^ n)⁻¹ * p (c⁻¹ • y)) =
      densityDiffEntropy volume p + (n : ℝ) * Real.log c * ∫ x, p x ∂volume := by
  have hcn_ne : c ^ n ≠ 0 := (pow_pos hc n).ne'
  let g : (Fin n → ℝ) → ℝ := fun x ↦ ((c ^ n)⁻¹ * p x) * Real.log ((c ^ n)⁻¹ * p x)
  have hshift : ∀ x, c ^ n * g x = p x * Real.log (p x) - ((n : ℝ) * Real.log c) * p x := by
    intro x; dsimp only [g]
    by_cases hpx : p x = 0; · simp [hpx]
    · rw [Real.log_mul (inv_ne_zero hcn_ne) hpx, Real.log_inv, Real.log_pow]
      field_simp [hcn_ne]; ring
  have hvol : ∫ y : Fin n → ℝ, ((c ^ n)⁻¹ * p (c⁻¹ • y)) *
      Real.log ((c ^ n)⁻¹ * p (c⁻¹ • y)) ∂volume = ∫ y : Fin n → ℝ, g (c⁻¹ • y) ∂volume := rfl
  rw [densityDiffEntropy_def, hvol,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ))) g hc.le]
  simp only [Module.finrank_fin_fun, smul_eq_mul]
  rw [← integral_const_mul, show (fun x ↦ c ^ n * g x) =
    fun x ↦ p x * Real.log (p x) - ((n : ℝ) * Real.log c) * p x from funext hshift,
    integral_sub hp_log (hp_int.const_mul _), integral_const_mul, densityDiffEntropy_def]; ring

/-- Non-invariance of Lebesgue differential entropy under nontrivial scaling on `Fin n → ℝ`. -/
theorem densityDiffEntropy_univ_comp_smul_ne {n : ℕ} (hn : n ≠ 0) {p : (Fin n → ℝ) → ℝ}
    {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (hp_int : Integrable p volume)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) volume)
    (hmass : ∫ x, p x ∂volume ≠ 0) :
    densityDiffEntropy (volume : Measure (Fin n → ℝ)) (fun y ↦ (c ^ n)⁻¹ * p (c⁻¹ • y)) ≠
      densityDiffEntropy volume p := by
  rw [densityDiffEntropy_univ_comp_smul hc hp_int hp_log]; intro heq
  have hlog : Real.log c ≠ 0 := fun h0 ↦ by
    rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl
    · exact hc.ne' rfl
    · exact hc1 rfl
    · linarith
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hlog) hmass (by linarith)

/-- **Unconditional linear-scaling invariance of Jaynes entropy on `Fin n → ℝ`** for `c > 0`
(holds for all `p, m` including non-integrable functions under the Bochner convention). -/
theorem jaynesEntropy_univ_comp_smul {n : ℕ} (p m : (Fin n → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) :
    jaynesEntropy (volume : Measure (Fin n → ℝ))
      (fun y ↦ (c ^ n)⁻¹ * p (c⁻¹ • y)) (fun y ↦ (c ^ n)⁻¹ * m (c⁻¹ • y)) =
      jaynesEntropy volume p m := by
  have hcn_ne : c ^ n ≠ 0 := pow_ne_zero n hc.ne'
  rw [jaynesEntropy_def, jaynesEntropy_def]; congr 1
  have hsimp : (fun y : Fin n → ℝ ↦ ((c ^ n)⁻¹ * p (c⁻¹ • y)) *
      Real.log (((c ^ n)⁻¹ * p (c⁻¹ • y)) / ((c ^ n)⁻¹ * m (c⁻¹ • y)))) =
      fun y ↦ (c ^ n)⁻¹ * (p (c⁻¹ • y) * Real.log (p (c⁻¹ • y) / m (c⁻¹ • y))) := by
    ext y; rw [mul_div_mul_left _ _ (inv_ne_zero hcn_ne), mul_assoc]
  rw [hsimp, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
      (fun x ↦ p x * Real.log (p x / m x)) hc.le]
  simp only [Module.finrank_fin_fun, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcn_ne, one_mul]
end Covariance

/-! ### 5. Equivalence `S^J = Σ`, log-ratio decomposition, and missing-log refutation -/

section WeightedDecomposition
variable {α : Type*} [MeasurableSpace α]

/-- **Equivalence `S^J = Σ` (multiplicative form)**: `jaynesEntropy μ (P * w) w = Σ_w(P)`. -/
theorem jaynesEntropy_mul_eq_weightedDiffEntropy {μ : Measure α} {w P : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) :
    jaynesEntropy μ (fun x ↦ P x * w x) w = weightedDiffEntropy μ w P := by
  rw [jaynesEntropy_def, weightedDiffEntropy_eq_neg_integral hw_meas (hw_pos.mono fun _ h ↦ h.le)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hw_pos] with x hwx; rw [mul_div_cancel_right₀ _ hwx.ne']; ring

/-- **Equivalence `S^J = Σ` (ratio form)**: `jaynesEntropy μ p w = Σ_w(p / w)`. -/
theorem jaynesEntropy_eq_weightedDiffEntropy_div {μ : Measure α} {p w : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) :
    jaynesEntropy μ p w = weightedDiffEntropy μ w (fun x ↦ p x / w x) := by
  have hcongr : p =ᵐ[μ] fun x ↦ (p x / w x) * w x :=
    hw_pos.mono fun x hwx ↦ (div_mul_cancel₀ (p x) hwx.ne').symm
  rw [jaynesEntropy_congr_ae hcongr EventuallyEq.rfl,
    jaynesEntropy_mul_eq_weightedDiffEntropy hw_meas hw_pos]

/-- **Equivalence `S^J = Σ` (inverse-weight form)**: `jaynesEntropy μ (P / lam) lam⁻¹ = Σ`. -/
theorem jaynesEntropy_div_eq_weightedDiffEntropy {μ : Measure α} {lam P : α → ℝ}
    (hlam_meas : AEMeasurable lam μ) (hlam_pos : ∀ᵐ x ∂μ, 0 < lam x) :
    jaynesEntropy μ (fun x ↦ P x / lam x) (fun x ↦ (lam x)⁻¹) =
      weightedDiffEntropy μ (fun x ↦ (lam x)⁻¹) P := by
  rw [show (fun x ↦ P x / lam x) = fun x ↦ P x * (lam x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
  exact jaynesEntropy_mul_eq_weightedDiffEntropy hlam_meas.inv
    (hlam_pos.mono fun _ h ↦ inv_pos.mpr h)

private lemma mul_log_mul_eq_add {a b : ℝ} (hb : b ≠ 0) :
    (a * b) * Real.log (a * b) = b * (a * Real.log a) + b * (a * Real.log b) := by
  by_cases ha : a = 0; · simp [ha]
  · rw [Real.log_mul ha hb]; ring

/-- **Exact log-ratio decomposition (multiplicative form)**: `h(P * w) = Σ_w(P) - ⟨log w⟩_w`. -/
theorem densityDiffEntropy_mul_eq_weightedDiffEntropy_sub_log {μ : Measure α} {w P : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ)
    (hw_log : Integrable (fun x ↦ w x * (P x * Real.log (w x))) μ) :
    densityDiffEntropy μ (fun x ↦ P x * w x) =
      weightedDiffEntropy μ w P - weightedEnsembleAvg μ w P (fun x ↦ Real.log (w x)) := by
  have hw_nonneg : 0 ≤ᵐ[μ] w := hw_pos.mono fun _ h ↦ h.le
  have hae : (fun x ↦ (P x * w x) * Real.log (P x * w x)) =ᵐ[μ]
      fun x ↦ w x * (P x * Real.log (P x)) + w x * (P x * Real.log (w x)) :=
    hw_pos.mono fun _ hwx ↦ mul_log_mul_eq_add hwx.ne'
  rw [densityDiffEntropy_def, integral_congr_ae hae, integral_add hP_log hw_log,
    weightedDiffEntropy_eq_neg_integral hw_meas hw_nonneg,
    weightedEnsembleAvg_eq_integral hw_meas hw_nonneg]; ring

/-- **Exact sharp log-ratio decomposition (inverse-weight form)**:
`h(P / lam) = Σ_{lam⁻¹}(P) + ⟨log lam⟩_{lam⁻¹}`. -/
theorem densityDiffEntropy_div_eq_weightedDiffEntropy_add_log {μ : Measure α} {lam P : α → ℝ}
    (hlam_meas : AEMeasurable lam μ) (hlam_pos : ∀ᵐ x ∂μ, 0 < lam x)
    (hP_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (P x))) μ)
    (hlam_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (lam x))) μ) :
    densityDiffEntropy μ (fun x ↦ P x / lam x) =
      weightedDiffEntropy μ (fun x ↦ (lam x)⁻¹) P +
        weightedEnsembleAvg μ (fun x ↦ (lam x)⁻¹) P (fun x ↦ Real.log (lam x)) := by
  have hinv_meas : AEMeasurable (fun x ↦ (lam x)⁻¹) μ := hlam_meas.inv
  have hinv_pos : ∀ᵐ x ∂μ, 0 < (lam x)⁻¹ := hlam_pos.mono fun _ h ↦ inv_pos.mpr h
  have hinv_nonneg : 0 ≤ᵐ[μ] fun x ↦ (lam x)⁻¹ := hinv_pos.mono fun _ h ↦ h.le
  have hneg_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (lam x)⁻¹)) μ := by
    rw [show (fun x ↦ (lam x)⁻¹ * (P x * Real.log (lam x)⁻¹)) =
      fun x ↦ -((lam x)⁻¹ * (P x * Real.log (lam x))) from by ext x; rw [Real.log_inv]; ring]
    exact hlam_log.neg
  have hmul := densityDiffEntropy_mul_eq_weightedDiffEntropy_sub_log
    hinv_meas hinv_pos hP_log hneg_log
  rw [show (fun x ↦ P x / lam x) = fun x ↦ P x * (lam x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    hmul, weightedEnsembleAvg_eq_integral hinv_meas hinv_nonneg,
    weightedEnsembleAvg_eq_integral hinv_meas hinv_nonneg]
  have hneg_int : ∫ x, (lam x)⁻¹ * (P x * Real.log (lam x)⁻¹) ∂μ =
      -∫ x, (lam x)⁻¹ * (P x * Real.log (lam x)) ∂μ := by
    rw [← integral_neg]; congr 1; ext x; rw [Real.log_inv]; ring
  rw [hneg_int, sub_neg_eq_add]

/-- Sharp quantitative gap refuting the missing-log formula: deficit ≥ `∫ lam⁻¹ * P`. -/
theorem densityDiffEntropy_div_le_weightedDiffEntropy_add_avg_sub_mass {μ : Measure α}
    {lam P : α → ℝ} (hlam_meas : AEMeasurable lam μ) (hlam_pos : ∀ᵐ x ∂μ, 0 < lam x)
    (hP_nonneg : 0 ≤ᵐ[μ] P) (hP_div_int : Integrable (fun x ↦ (lam x)⁻¹ * P x) μ)
    (hP_int : Integrable P μ)
    (hP_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (P x))) μ)
    (hlam_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (lam x))) μ) :
    densityDiffEntropy μ (fun x ↦ P x / lam x) ≤
      weightedDiffEntropy μ (fun x ↦ (lam x)⁻¹) P +
        weightedEnsembleAvg μ (fun x ↦ (lam x)⁻¹) P lam - ∫ x, (lam x)⁻¹ * P x ∂μ := by
  have hinv_meas : AEMeasurable (fun x ↦ (lam x)⁻¹) μ := hlam_meas.inv
  have hinv_nonneg : 0 ≤ᵐ[μ] fun x ↦ (lam x)⁻¹ := hlam_pos.mono fun _ h ↦ (inv_pos.mpr h).le
  have havg_ae : P =ᵐ[μ] fun x ↦ (lam x)⁻¹ * (P x * lam x) :=
    hlam_pos.mono fun x h ↦ by field_simp [h.ne']
  have havg_int : Integrable (fun x ↦ (lam x)⁻¹ * (P x * lam x)) μ := hP_int.congr havg_ae
  rw [densityDiffEntropy_div_eq_weightedDiffEntropy_add_log hlam_meas hlam_pos hP_log hlam_log,
    weightedEnsembleAvg_eq_integral hinv_meas hinv_nonneg,
    weightedEnsembleAvg_eq_integral hinv_meas hinv_nonneg]
  have hineq : ∫ x, (lam x)⁻¹ * (P x * Real.log (lam x)) ∂μ ≤
      ∫ x, (lam x)⁻¹ * (P x * lam x) ∂μ - ∫ x, (lam x)⁻¹ * P x ∂μ := by
    rw [← integral_sub havg_int hP_div_int]
    refine integral_mono_ae hlam_log (havg_int.sub hP_div_int) ?_
    filter_upwards [hlam_pos, hP_nonneg] with x hlamx hPx
    calc (lam x)⁻¹ * (P x * Real.log (lam x))
        = ((lam x)⁻¹ * P x) * Real.log (lam x) := by ring
      _ ≤ ((lam x)⁻¹ * P x) * (lam x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hlamx)
          (mul_nonneg (inv_pos.mpr hlamx).le hPx)
      _ = (lam x)⁻¹ * (P x * lam x) - (lam x)⁻¹ * P x := by ring
  linarith

/-- **Universal refutation of the missing-log formula** (`S̃ = Σ + ⟨λ⟩`) for normalized `P`. -/
theorem densityDiffEntropy_div_lt_weightedDiffEntropy_add_avg {μ : Measure α}
    {lam P : α → ℝ} (hlam_meas : AEMeasurable lam μ) (hlam_pos : ∀ᵐ x ∂μ, 0 < lam x)
    (hP_nonneg : 0 ≤ᵐ[μ] P) (hmass : ∫ x, (lam x)⁻¹ * P x ∂μ = 1)
    (hP_div_int : Integrable (fun x ↦ (lam x)⁻¹ * P x) μ) (hP_int : Integrable P μ)
    (hP_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (P x))) μ)
    (hlam_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (lam x))) μ) :
    densityDiffEntropy μ (fun x ↦ P x / lam x) <
      weightedDiffEntropy μ (fun x ↦ (lam x)⁻¹) P +
        weightedEnsembleAvg μ (fun x ↦ (lam x)⁻¹) P lam := by
  linarith [densityDiffEntropy_div_le_weightedDiffEntropy_add_avg_sub_mass
    hlam_meas hlam_pos hP_nonneg hP_div_int hP_int hP_log hlam_log]

/-- Strict inequality corollary: the missing-log formula `S̃ = Σ + ⟨λ⟩` never holds. -/
theorem densityDiffEntropy_div_ne_weightedDiffEntropy_add_avg {μ : Measure α}
    {lam P : α → ℝ} (hlam_meas : AEMeasurable lam μ) (hlam_pos : ∀ᵐ x ∂μ, 0 < lam x)
    (hP_nonneg : 0 ≤ᵐ[μ] P) (hmass : ∫ x, (lam x)⁻¹ * P x ∂μ = 1)
    (hP_div_int : Integrable (fun x ↦ (lam x)⁻¹ * P x) μ) (hP_int : Integrable P μ)
    (hP_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (P x))) μ)
    (hlam_log : Integrable (fun x ↦ (lam x)⁻¹ * (P x * Real.log (lam x))) μ) :
    densityDiffEntropy μ (fun x ↦ P x / lam x) ≠
      weightedDiffEntropy μ (fun x ↦ (lam x)⁻¹) P +
        weightedEnsembleAvg μ (fun x ↦ (lam x)⁻¹) P lam :=
  ne_of_lt (densityDiffEntropy_div_lt_weightedDiffEntropy_add_avg
    hlam_meas hlam_pos hP_nonneg hmass hP_div_int hP_int hP_log hlam_log)
end WeightedDecomposition

/-! ### 6. Gibbs maximization and the up-hill entropy flip -/

section MaximizationAndFlip
variable {α : Type*} [MeasurableSpace α]

/-- Differential entropy of the uniform density `(μ.real Set.univ)⁻¹` is `log (μ.real univ)`. -/
theorem densityDiffEntropy_const_inv_measure_univ {μ : Measure α} (hμ : 0 < μ.real Set.univ) :
    densityDiffEntropy μ (fun _ ↦ (μ.real Set.univ)⁻¹) = Real.log (μ.real Set.univ) := by
  rw [densityDiffEntropy_def, integral_const, smul_eq_mul, Real.log_inv]; field_simp [hμ.ne']

/-- Exact gap between `densityDiffEntropy μ p` and the uniform maximum `log (μ.real univ)`. -/
theorem densityDiffEntropy_eq_log_measure_univ_sub_relEntropy {μ : Measure α}
    (hμ : 0 < μ.real Set.univ) {p : α → ℝ} (hp_int : Integrable p μ) (hmass : ∫ x, p x ∂μ = 1)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    densityDiffEntropy μ p =
      Real.log (μ.real Set.univ) - densityRelEntropy μ p (fun _ ↦ (μ.real Set.univ)⁻¹) := by
  have hj := jaynesEntropy_const_right (inv_pos.mpr hμ) hp_int hp_log
  rw [jaynesEntropy_eq_neg_densityRelEntropy, Real.log_inv, hmass, mul_one] at hj; linarith

private lemma integrable_mul_log_div_const {μ : Measure α} {p : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hp_int : Integrable p μ) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    Integrable (fun x ↦ p x * Real.log (p x / c)) μ :=
  (hp_log.sub (hp_int.mul_const (Real.log c))).congr
    (ae_of_all _ fun _ ↦ (mul_log_div_eq_sub hc.ne').symm)

/-- **Gibbs maximum-entropy inequality**: `densityDiffEntropy μ p ≤ log (μ.real univ)`. -/
theorem densityDiffEntropy_le_log_measure_univ {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {p : α → ℝ} (hp_nonneg : 0 ≤ᵐ[μ] p) (hp_int : Integrable p μ)
    (hmass : ∫ x, p x ∂μ = 1) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    densityDiffEntropy μ p ≤ Real.log (μ.real Set.univ) := by
  rw [densityDiffEntropy_eq_log_measure_univ_sub_relEntropy hμ hp_int hmass hp_log]
  have hu_pos : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr hμ
  have hu_mass : ∫ _ : α, (μ.real Set.univ)⁻¹ ∂μ = 1 := by
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hμ.ne']
  linarith [densityRelEntropy_nonneg hp_nonneg (ae_of_all _ fun _ ↦ hu_pos.le)
    (ae_of_all _ fun _ h0 ↦ absurd h0 hu_pos.ne') hp_int (integrable_const _)
    (hmass.trans hu_mass.symm) (integrable_mul_log_div_const hu_pos hp_int hp_log)]

/-- **Gibbs maximum-entropy uniqueness**: equality holds iff `p =ᵐ[μ] (μ.real univ)⁻¹`. -/
theorem densityDiffEntropy_eq_log_measure_univ_iff {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {p : α → ℝ} (hp_nonneg : 0 ≤ᵐ[μ] p) (hp_int : Integrable p μ)
    (hmass : ∫ x, p x ∂μ = 1) (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    densityDiffEntropy μ p = Real.log (μ.real Set.univ) ↔
      p =ᵐ[μ] fun _ ↦ (μ.real Set.univ)⁻¹ := by
  have hbridge := densityDiffEntropy_eq_log_measure_univ_sub_relEntropy hμ hp_int hmass hp_log
  have hu_pos : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr hμ
  have hu_mass : ∫ _ : α, (μ.real Set.univ)⁻¹ ∂μ = 1 := by
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hμ.ne']
  have hiff := densityRelEntropy_eq_zero_iff hp_nonneg (ae_of_all _ fun _ ↦ hu_pos.le)
    (ae_of_all _ fun _ h0 ↦ absurd h0 hu_pos.ne') hp_int (integrable_const _)
    (hmass.trans hu_mass.symm) (integrable_mul_log_div_const hu_pos hp_int hp_log)
  rw [hbridge]; exact ⟨fun heq ↦ hiff.mp (by linarith), fun hae ↦ by linarith [hiff.mpr hae]⟩

private lemma weighted_normalized_data {μ : Measure α} {w P : α → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw_int : Integrable w μ)
    (hP_int : Integrable (fun x ↦ w x * P x) μ) (hmass : ∫ x, w x * P x ∂μ = 1)
    (hP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ) :
    (weightedMeasure μ w).real Set.univ = ∫ x, w x ∂μ ∧
      Integrable P (weightedMeasure μ w) ∧ (∫ x, P x ∂weightedMeasure μ w = 1) ∧
      Integrable (fun x ↦ P x * Real.log (P x)) (weightedMeasure μ w) := by
  refine ⟨weightedMeasure_real_univ hw_nonneg hw_int,
    (integrable_weightedMeasure_iff hw_int.aemeasurable hw_nonneg).mpr (by simpa [smul_eq_mul]),
    ?_,
    (integrable_weightedMeasure_iff hw_int.aemeasurable hw_nonneg).mpr (by simpa [smul_eq_mul])⟩
  rw [integral_weightedMeasure hw_int.aemeasurable hw_nonneg]; simpa [smul_eq_mul] using hmass

/-- Weighted differential entropy of the equilibrium constant density `(∫ x, w x ∂μ)⁻¹`. -/
theorem weightedDiffEntropy_const_inv_integral {μ : Measure α} {w : α → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw_int : Integrable w μ) (hZ : 0 < ∫ x, w x ∂μ) :
    weightedDiffEntropy μ w (fun _ ↦ (∫ x, w x ∂μ)⁻¹) = Real.log (∫ x, w x ∂μ) := by
  have hreal : (weightedMeasure μ w).real Set.univ = ∫ x, w x ∂μ :=
    weightedMeasure_real_univ hw_nonneg hw_int
  rw [weightedDiffEntropy_def, ← hreal]
  exact densityDiffEntropy_const_inv_measure_univ (hreal.symm ▸ hZ)

/-- Exact gap formula between `weightedDiffEntropy μ w P` and `log (∫ x, w x ∂μ)`. -/
theorem weightedDiffEntropy_eq_log_integral_sub_relEntropy {μ : Measure α} {w P : α → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw_int : Integrable w μ) (hZ : 0 < ∫ x, w x ∂μ)
    (hP_int : Integrable (fun x ↦ w x * P x) μ) (hmass : ∫ x, w x * P x ∂μ = 1)
    (hP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ) :
    weightedDiffEntropy μ w P =
      Real.log (∫ x, w x ∂μ) -
        densityRelEntropy (weightedMeasure μ w) P (fun _ ↦ (∫ x, w x ∂μ)⁻¹) := by
  obtain ⟨hreal, hP_int_w, hmass_w, hP_log_w⟩ :=
    weighted_normalized_data hw_nonneg hw_int hP_int hmass hP_log
  rw [weightedDiffEntropy_def, ← hreal]
  exact densityDiffEntropy_eq_log_measure_univ_sub_relEntropy (hreal.symm ▸ hZ)
    hP_int_w hmass_w hP_log_w

/-- **Weighted Gibbs maximum-entropy inequality**: `weightedDiffEntropy μ w P ≤ log (∫ w)`. -/
theorem weightedDiffEntropy_le_log_integral {μ : Measure α} {w P : α → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw_int : Integrable w μ) (hZ : 0 < ∫ x, w x ∂μ)
    (hP_nonneg : 0 ≤ᵐ[μ] P) (hP_int : Integrable (fun x ↦ w x * P x) μ)
    (hmass : ∫ x, w x * P x ∂μ = 1)
    (hP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ) :
    weightedDiffEntropy μ w P ≤ Real.log (∫ x, w x ∂μ) := by
  have : IsFiniteMeasure (weightedMeasure μ w) := isFiniteMeasure_weightedMeasure hw_int
  obtain ⟨hreal, hP_int_w, hmass_w, hP_log_w⟩ :=
    weighted_normalized_data hw_nonneg hw_int hP_int hmass hP_log
  rw [weightedDiffEntropy_def, ← hreal]
  exact densityDiffEntropy_le_log_measure_univ (hreal.symm ▸ hZ)
    ((weightedMeasure_absolutelyContinuous μ w) hP_nonneg) hP_int_w hmass_w hP_log_w

/-- **Weighted Gibbs maximum-entropy uniqueness**: equality holds iff
`P =ᵐ[weightedMeasure μ w] fun _ ↦ (∫ x, w x ∂μ)⁻¹`. -/
theorem weightedDiffEntropy_eq_log_integral_iff {μ : Measure α} {w P : α → ℝ}
    (hw_nonneg : 0 ≤ᵐ[μ] w) (hw_int : Integrable w μ) (hZ : 0 < ∫ x, w x ∂μ)
    (hP_nonneg : 0 ≤ᵐ[μ] P) (hP_int : Integrable (fun x ↦ w x * P x) μ)
    (hmass : ∫ x, w x * P x ∂μ = 1)
    (hP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ) :
    weightedDiffEntropy μ w P = Real.log (∫ x, w x ∂μ) ↔
      P =ᵐ[weightedMeasure μ w] fun _ ↦ (∫ x, w x ∂μ)⁻¹ := by
  have : IsFiniteMeasure (weightedMeasure μ w) := isFiniteMeasure_weightedMeasure hw_int
  obtain ⟨hreal, hP_int_w, hmass_w, hP_log_w⟩ :=
    weighted_normalized_data hw_nonneg hw_int hP_int hmass hP_log
  rw [weightedDiffEntropy_def, ← hreal]
  exact densityDiffEntropy_eq_log_measure_univ_iff (hreal.symm ▸ hZ)
    ((weightedMeasure_absolutelyContinuous μ w) hP_nonneg) hP_int_w hmass_w hP_log_w

private lemma integral_pos_of_ae_pos {μ : Measure α}
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hw_int : Integrable w μ) : 0 < ∫ x, w x ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hw_pos.mono fun _ h ↦ h.le)) (fun h0 ↦ ?_)
  have hw0 : w =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hw_pos.mono fun _ h ↦ h.le) hw_int).mp h0.symm
  have hfalse : ∀ᵐ _ : α ∂μ, False := by
    filter_upwards [hw_pos, hw0] with _ hpos hzero; exact hpos.ne' hzero
  have huniv : μ Set.univ = 0 := by simpa [ae_iff] using hfalse
  rw [Measure.real, huniv, ENNReal.toReal_zero] at hμ; exact hμ.false

private lemma uphill_initial_integrands {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hlogw : Integrable (fun x ↦ Real.log (w x)) μ) :
    (0 ≤ᵐ[μ] fun x ↦ (μ.real Set.univ)⁻¹ / w x) ∧
      Integrable (fun x ↦ w x * ((μ.real Set.univ)⁻¹ / w x)) μ ∧
      (∫ x, w x * ((μ.real Set.univ)⁻¹ / w x) ∂μ = 1) ∧
      Integrable (fun x ↦ w x * (((μ.real Set.univ)⁻¹ / w x) *
        Real.log ((μ.real Set.univ)⁻¹ / w x))) μ := by
  have hv_pos : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr hμ
  have hmul : (fun x ↦ w x * ((μ.real Set.univ)⁻¹ / w x)) =ᵐ[μ] fun _ ↦ (μ.real Set.univ)⁻¹ :=
    hw_pos.mono fun _ hwx ↦ mul_div_cancel₀ _ hwx.ne'
  have hlog_ae : (fun x ↦ w x * (((μ.real Set.univ)⁻¹ / w x) *
      Real.log ((μ.real Set.univ)⁻¹ / w x))) =ᵐ[μ]
      fun x ↦ (μ.real Set.univ)⁻¹ * (Real.log (μ.real Set.univ)⁻¹ - Real.log (w x)) := by
    filter_upwards [hw_pos] with x hwx
    rw [← mul_assoc, mul_div_cancel₀ _ hwx.ne', Real.log_div hv_pos.ne' hwx.ne']
  refine ⟨hw_pos.mono fun _ hwx ↦ div_nonneg hv_pos.le hwx.le,
    (integrable_const _).congr hmul.symm, ?_,
    (((integrable_const _).sub hlogw).const_mul _).congr hlog_ae.symm⟩
  rw [integral_congr_ae hmul, integral_const, smul_eq_mul, mul_inv_cancel₀ hμ.ne']

private lemma uphill_equilibrium_integrands {μ : Measure α}
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hw_int : Integrable w μ) (hwlog : Integrable (fun x ↦ w x * Real.log (w x)) μ) :
    let Z := ∫ x, w x ∂μ
    0 < Z ∧ (0 ≤ᵐ[μ] fun x ↦ Z⁻¹ * w x) ∧ Integrable (fun x ↦ Z⁻¹ * w x) μ ∧
      (∫ x, Z⁻¹ * w x ∂μ = 1) ∧
      Integrable (fun x ↦ (Z⁻¹ * w x) * Real.log (Z⁻¹ * w x)) μ := by
  have hZ : 0 < ∫ x, w x ∂μ := integral_pos_of_ae_pos hμ hw_pos hw_int
  have hlog_ae : (fun x ↦ ((∫ y, w y ∂μ)⁻¹ * w x) * Real.log ((∫ y, w y ∂μ)⁻¹ * w x)) =ᵐ[μ]
      fun x ↦ (∫ y, w y ∂μ)⁻¹ * (Real.log (∫ y, w y ∂μ)⁻¹ * w x + w x * Real.log (w x)) := by
    filter_upwards [hw_pos] with x hwx; rw [Real.log_mul (inv_pos.mpr hZ).ne' hwx.ne']; ring
  refine ⟨hZ, hw_pos.mono fun _ hwx ↦ mul_nonneg (inv_pos.mpr hZ).le hwx.le,
    hw_int.const_mul _, ?_, (((hw_int.const_mul _).add hwlog).const_mul _).congr hlog_ae.symm⟩
  rw [integral_const_mul, inv_mul_cancel₀ hZ.ne']

/-- **Up-hill entropy flip (weighted / Jaynes side, non-strict)**: `weightedDiffEntropy` does not
decrease from `P₀ = (μ.real univ)⁻¹ / w` to `P∞ = (∫ w)⁻¹`. -/
theorem weightedDiffEntropy_initial_le_equilibrium {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hw_int : Integrable w μ) (hlogw : Integrable (fun x ↦ Real.log (w x)) μ) :
    weightedDiffEntropy μ w (fun x ↦ (μ.real Set.univ)⁻¹ / w x) ≤
      weightedDiffEntropy μ w (fun _ ↦ (∫ x, w x ∂μ)⁻¹) := by
  have hZ : 0 < ∫ x, w x ∂μ := integral_pos_of_ae_pos hμ hw_pos hw_int
  have hw_nonneg : 0 ≤ᵐ[μ] w := hw_pos.mono fun _ h ↦ h.le
  obtain ⟨hP0_nn, hP0_int, hP0_mass, hP0_log⟩ := uphill_initial_integrands hμ hw_pos hlogw
  rw [weightedDiffEntropy_const_inv_integral hw_nonneg hw_int hZ]
  exact weightedDiffEntropy_le_log_integral hw_nonneg hw_int hZ hP0_nn hP0_int hP0_mass hP0_log

/-- **Up-hill entropy flip (weighted / Jaynes side, strict characterization)**:
`weightedDiffEntropy` strictly increases from `P₀` to `P∞` iff `w` is not `μ`-a.e. constant. -/
theorem weightedDiffEntropy_initial_lt_equilibrium_iff {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hw_int : Integrable w μ) (hlogw : Integrable (fun x ↦ Real.log (w x)) μ) :
    weightedDiffEntropy μ w (fun x ↦ (μ.real Set.univ)⁻¹ / w x) <
      weightedDiffEntropy μ w (fun _ ↦ (∫ x, w x ∂μ)⁻¹) ↔
      ¬ (w =ᵐ[μ] fun _ ↦ (∫ x, w x ∂μ) / μ.real Set.univ) := by
  have hZ : 0 < ∫ x, w x ∂μ := integral_pos_of_ae_pos hμ hw_pos hw_int
  have hw_nonneg : 0 ≤ᵐ[μ] w := hw_pos.mono fun _ h ↦ h.le
  have hle := weightedDiffEntropy_initial_le_equilibrium hμ hw_pos hw_int hlogw
  obtain ⟨hP0_nn, hP0_int, hP0_mass, hP0_log⟩ := uphill_initial_integrands hμ hw_pos hlogw
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    weightedDiffEntropy_const_inv_integral hw_nonneg hw_int hZ,
    weightedDiffEntropy_eq_log_integral_iff hw_nonneg hw_int hZ hP0_nn hP0_int hP0_mass hP0_log]
  refine not_congr ?_
  change (∀ᵐ x ∂weightedMeasure μ w, (μ.real Set.univ)⁻¹ / w x = (∫ y, w y ∂μ)⁻¹) ↔
    ∀ᵐ x ∂μ, w x = (∫ y, w y ∂μ) / μ.real Set.univ
  rw [ae_weightedMeasure_iff_of_pos hw_int.aemeasurable hw_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    filter_upwards [hw_pos, h] with x _ hx; rw [hx]; field_simp [hμ.ne', hZ.ne']⟩
  filter_upwards [hw_pos, h] with x hwx hx
  have hmul : (μ.real Set.univ)⁻¹ * (∫ y, w y ∂μ) = w x := by
    have := (div_eq_iff hwx.ne').mp hx
    calc (μ.real Set.univ)⁻¹ * (∫ y, w y ∂μ)
        = ((∫ y, w y ∂μ)⁻¹ * w x) * (∫ y, w y ∂μ) := by rw [this]
      _ = w x := by field_simp [hZ.ne']
  rw [← hmul, div_eq_inv_mul]

/-- **Up-hill entropy flip (unweighted / Shannon side, non-strict)**: unweighted
`densityDiffEntropy` does not increase from `f₀ = (μ.real univ)⁻¹` to `f∞ = (∫ w)⁻¹ * w`. -/
theorem densityDiffEntropy_equilibrium_le_initial {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hw_int : Integrable w μ) (hwlog : Integrable (fun x ↦ w x * Real.log (w x)) μ) :
    densityDiffEntropy μ (fun x ↦ (∫ y, w y ∂μ)⁻¹ * w x) ≤
      densityDiffEntropy μ (fun _ ↦ (μ.real Set.univ)⁻¹) := by
  obtain ⟨_, hf_nn, hf_int, hf_mass, hf_log⟩ :=
    uphill_equilibrium_integrands hμ hw_pos hw_int hwlog
  rw [densityDiffEntropy_const_inv_measure_univ hμ]
  exact densityDiffEntropy_le_log_measure_univ hμ hf_nn hf_int hf_mass hf_log

/-- **Up-hill entropy flip (unweighted / Shannon side, strict characterization)**: unweighted
`densityDiffEntropy` strictly decreases from `f₀` to `f∞` iff `w` is not `μ`-a.e. constant. -/
theorem densityDiffEntropy_equilibrium_lt_initial_iff {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) {w : α → ℝ} (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    (hw_int : Integrable w μ) (hwlog : Integrable (fun x ↦ w x * Real.log (w x)) μ) :
    densityDiffEntropy μ (fun x ↦ (∫ y, w y ∂μ)⁻¹ * w x) <
      densityDiffEntropy μ (fun _ ↦ (μ.real Set.univ)⁻¹) ↔
      ¬ (w =ᵐ[μ] fun _ ↦ (∫ y, w y ∂μ) / μ.real Set.univ) := by
  have hle := densityDiffEntropy_equilibrium_le_initial hμ hw_pos hw_int hwlog
  obtain ⟨hZ, hf_nn, hf_int, hf_mass, hf_log⟩ :=
    uphill_equilibrium_integrands hμ hw_pos hw_int hwlog
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    densityDiffEntropy_const_inv_measure_univ hμ,
    densityDiffEntropy_eq_log_measure_univ_iff hμ hf_nn hf_int hf_mass hf_log]
  refine not_congr ?_
  change (∀ᵐ x ∂μ, (∫ y, w y ∂μ)⁻¹ * w x = (μ.real Set.univ)⁻¹) ↔
    ∀ᵐ x ∂μ, w x = (∫ y, w y ∂μ) / μ.real Set.univ
  refine ⟨fun h ↦ ?_, fun h ↦ by
    filter_upwards [h] with x hx; rw [hx]; field_simp [hZ.ne', hμ.ne']⟩
  filter_upwards [h] with x hx
  have : w x = (∫ y, w y ∂μ) * (μ.real Set.univ)⁻¹ := by
    calc w x = (∫ y, w y ∂μ) * ((∫ y, w y ∂μ)⁻¹ * w x) := by field_simp [hZ.ne']
      _ = (∫ y, w y ∂μ) * (μ.real Set.univ)⁻¹ := by rw [hx]
  rwa [← div_eq_mul_inv] at this
end MaximizationAndFlip

/-! ### 7. Nontrivial witness for the up-hill entropy flip -/

section Witness
/-- Concrete nontrivial two-point witness on `Bool` (counting measure, `w false = 1`,
`w true = 3`): both strict inequalities of the up-hill entropy flip hold simultaneously. -/
private theorem uphill_entropy_flip_bool_witness :
    let w : Bool → ℝ := fun b ↦ if b then 3 else 1
    let μ : Measure Bool := Measure.count
    weightedDiffEntropy μ w (fun b ↦ (μ.real Set.univ)⁻¹ / w b) <
        weightedDiffEntropy μ w (fun _ ↦ (∫ b, w b ∂μ)⁻¹) ∧
      densityDiffEntropy μ (fun b ↦ (∫ c, w c ∂μ)⁻¹ * w b) <
        densityDiffEntropy μ (fun _ ↦ (μ.real Set.univ)⁻¹) := by
  intro w μ
  have hμ : 0 < μ.real Set.univ := by
    rw [Measure.real, Measure.count_univ, ENat.card_eq_coe_fintype_card]; norm_num
  have hw_pos : ∀ᵐ b ∂μ, 0 < w b := ae_of_all _ fun b ↦ by cases b <;> norm_num [w]
  have hw_int : Integrable w μ := Integrable.of_finite
  have hlogw : Integrable (fun b ↦ Real.log (w b)) μ := Integrable.of_finite
  have hwlog : Integrable (fun b ↦ w b * Real.log (w b)) μ := Integrable.of_finite
  have hnc : ¬ (w =ᵐ[μ] fun _ ↦ (∫ c, w c ∂μ) / μ.real Set.univ) := by
    intro hae
    have hall : ∀ b : Bool, w b = (∫ c, w c ∂μ) / μ.real Set.univ := Measure.ae_count_iff.mp hae
    have hft : w false = w true := (hall false).trans (hall true).symm
    norm_num [w] at hft
  exact ⟨(weightedDiffEntropy_initial_lt_equilibrium_iff hμ hw_pos hw_int hlogw).mpr hnc,
    (densityDiffEntropy_equilibrium_lt_initial_iff hμ hw_pos hw_int hwlog).mpr hnc⟩
end Witness

end PaperLib.InformationTheory
